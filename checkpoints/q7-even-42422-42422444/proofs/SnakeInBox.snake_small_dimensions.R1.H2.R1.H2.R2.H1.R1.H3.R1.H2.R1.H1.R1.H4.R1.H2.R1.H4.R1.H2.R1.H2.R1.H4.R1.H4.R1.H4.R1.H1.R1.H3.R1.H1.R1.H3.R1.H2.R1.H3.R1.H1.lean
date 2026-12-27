import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H3_R1_H2_R1_H3_R1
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
private def s26478 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1080958477629521964) (lf 57349) (lf 57349)) (node (lf 10773348923200854310916) (lf 112158642372672) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 48933703852101) (lf 828743699054985236) (lf 48933703852101) (lf 48933703852101)) (lf 66527500738633)) (node (node (lf 109960357789828) (lf 900805692213428252) (lf 109960357789828) (lf 109960357789828)) (node (lf 12819243183) (lf 5682227753418909384712) (lf 12819243183) (lf 12819243183)) (node (lf 14027448523) (lf 7010501420816051503126) (lf 14027448523) (lf 14027448523)) (lf 2023543)) (node (node (lf 1812111379) (lf 125357748158536) (lf 1812111379) (lf 1812111379)) (node (lf 105015642841239) (lf 8781397851398063046664) (lf 105015642841239) (lf 105015642841239)) (node (lf 48934106488855) (lf 999906875724562464) (lf 48934106488855) (lf 48934106488855)) (lf 3522845)) (node (node (lf 85231410240267290920763402) (lf 8486457135990288580660) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 35738356162593) (lf 6125012663782550487052) (lf 35738356162593) (lf 35738356162593)) (node (lf 12913288357382309134366) (lf 855780693203468336) (lf 12913288357382309134366) (lf 12913288357382309134366)) (lf 3391829))) (node (node (node (lf 1335429) (lf 136348502523968) (lf 1335429) (lf 1335429)) (node (lf 88859811120685952352403462) (lf 1117024657037197376) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 119310502125705) (lf 6789149498030877360148) (lf 119310502125705) (lf 119310502125705)) (lf 1957999)) (node (node (lf 81000834017453136398098442) (lf 8634031075386093895708) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 132503030833297) (lf 7010429355525432049672) (lf 132503030833297) (lf 132503030833297)) (node (lf 114912858317001) (lf 7305793441184017317910) (lf 114912858317001) (lf 114912858317001)) (lf 16711876792)) (node (node (lf 5704491029) (lf 128657491050586) (lf 5704491029) (lf 5704491029)) (node (lf 8120639543) (lf 8191183105831576469512) (lf 8120639543) (lf 8120639543)) (node (lf 122609976533143) (lf 765702103586127908) (lf 122609976533143) (lf 122609976533143)) (lf 3211569)) (node (node (lf 18143888236565) (lf 9150422830154240180278) (lf 18143888236565) (lf 18143888236565)) (node (lf 8338874188302428700867) (lf 972854491231813644) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1859683) (lf 8781541992974418231352) (lf 1859683) (lf 1859683)) (lf 3514795))) (node (node (node (lf 4630585349) (lf 100066027552796) (lf 4630585349) (lf 4630585349)) (node (lf 8633913991695816810634) (lf 1080973870188331080) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 120410416439491) (lf 7305766418486741418004) (lf 120410416439491) (lf 120410416439491)) (lf 132507192090831)) (node (node (lf 1433745) (lf 12080119860) (lf 1433745) (lf 1433745)) (node (lf 12282388643) (lf 7231799291609604079624) (lf 12282388643) (lf 12282388643)) (node (lf 5839167571) (lf 936833390257373210) (lf 5839167571) (lf 5839167571)) (lf 3350935)) (node (node (lf 84023517546408279781031942) (lf 810742499382820908) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 12819325083) (lf 891787499989942280) (lf 12819325083) (lf 12819325083)) (node (lf 8120901705) (lf 7010555472807673069606) (lf 8120901705) (lf 8120901705)) (lf 3277119)) (node (node (lf 2080595991) (lf 1035927978309894198) (lf 2080595991) (lf 2080595991)) (node (lf 8412670172896167502018) (lf 7305739392490930634764) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1603338648727339076) (lf 936853183077679166) (lf 1603338648727339076) (lf 1603338648727339076)) (lf 3482023))) (node (node (node (lf 13221798021) (lf 774704906270769180) (lf 13221798021) (lf 13221798021)) (node (lf 11879686285) (lf 8634112170965712289876) (lf 11879686285) (lf 11879686285)) (node (lf 112713566560397) (lf 7969903248337021779988) (lf 112713566560397) (lf 112713566560397)) (lf 16175186128)) (node (node (lf 5435957261) (lf 128655343566906) (lf 5435957261) (lf 5435957261)) (node (lf 12148056213) (lf 855758700152094728) (lf 12148056213) (lf 12148056213)) (node (lf 1531272257522515988) (lf 972867685371379744) (lf 1531272257522515988) (lf 1531272257522515988)) (lf 3293455)) (node (node (lf 5972877321) (lf 963864886713696300) (lf 5972877321) (lf 5972877321)) (node (lf 69823350956087) (lf 6493920523659648335884) (lf 69823350956087) (lf 69823350956087)) (node (lf 1558297154224209946) (lf 8781559997477323096102) (lf 1558297154224209946) (lf 1558297154224209946)) (lf 3162443)) (node (node (lf 10625612834976808796176) (lf 954865384040333370) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 7896134315035445444742) (lf 7010438369321756573716) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 135805726941383) (lf 999907975907491910) (lf 135805726941383) (lf 135805726941383)) (lf 1116978478555529244)))) (node (node (node (node (lf 548869) (lf 963869285364187188) (lf 548869) (lf 548869)) (node (lf 125905692565637) (lf 1117009263874179136) (lf 125905692565637) (lf 125905692565637)) (node (lf 48933166948361) (lf 909808493555613716) (lf 48933166948361) (lf 48933166948361)) (lf 13282196226605860028488)) (node (node (lf 221195) (lf 981870486714056732) (lf 221195) (lf 221195)) (node (lf 16040452267) (lf 6493884492663606050824) (lf 16040452267) (lf 16040452267)) (node (lf 13893198023) (lf 7305658333195195957270) (lf 13893198023) (lf 13893198023)) (lf 16712130791)) (node (node (lf 12013707411) (lf 136352864600136) (lf 12013707411) (lf 12013707411)) (node (lf 135802505322647) (lf 7969759126551875895304) (lf 135802505322647) (lf 135802505322647)) (node (lf 122610110882003) (lf 972886377069330464) (lf 122610110882003) (lf 122610110882003)) (lf 3195173)) (node (node (lf 120407194837147) (lf 9150566944242804670516) (lf 120407194837147) (lf 120407194837147)) (node (lf 4765294659) (lf 7305604284502109274124) (lf 4765294659) (lf 4765294659)) (node (lf 14967070879) (lf 7674701319752812838968) (lf 14967070879) (lf 14967070879)) (lf 3539285))) (node (node (node (lf 1597575) (lf 963880277192015879) (lf 1597575) (lf 1597575)) (node (lf 819750800901554310) (lf 7896161336625625464904) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 972891882211819716) (lf 7305676346494193844244) (lf 972891882211819716) (lf 972891882211819716)) (lf 62129856897071)) (node (node (lf 7527046280383705464964) (lf 9150566931048665137180) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 1080961229026328720) (lf 7674512142180183867400) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 132505178595529) (lf 7453376400973216923670) (lf 132505178595529) (lf 132505178595529)) (lf 1040505)) (node (node (lf 117108525670547) (lf 131956697071716) (lf 117108525670547) (lf 117108525670547)) (node (lf 8120705081) (lf 7674701293364533772296) (lf 8120705081) (lf 8120705081)) (node (lf 8191327264458147414166) (lf 7010591500505180471332) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 3326257)) (node (node (lf 1279039888305635348) (lf 963870381587300406) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 55531042054213) (lf 7969732107153134878732) (lf 55531042054213) (lf 55531042054213)) (node (lf 15504023779) (lf 1071957873766760504) (lf 15504023779) (lf 15504023779)) (lf 3506533))) (node (node (node (lf 2483200005) (lf 112160655638556) (lf 2483200005) (lf 2483200005)) (node (lf 26941055131685) (lf 963882478899740748) (lf 26941055131685) (lf 26941055131685)) (node (lf 8634058123378647646346) (lf 855765300040679444) (lf 8634058123378647646346) (lf 8634058123378647646346)) (lf 1080995317913796814)) (node (node (lf 1695883) (lf 12214337590) (lf 1695883) (lf 1695883)) (node (lf 1482805) (lf 7969669054559328321544) (lf 1482805) (lf 1482805)) (node (lf 14698586323) (lf 7969759136447480545306) (lf 14698586323) (lf 14698586323)) (lf 3293449)) (node (node (lf 963857191810515078) (lf 837764092986343468) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 105015911211163) (lf 936823496263729160) (lf 105015911211163) (lf 105015911211163)) (node (lf 136903762043093) (lf 7453313359374526644262) (lf 136903762043093) (lf 136903762043093)) (lf 3178821)) (node (node (lf 6375596055) (lf 954865381221597242) (lf 6375596055) (lf 6375596055)) (node (lf 8412670172896167501956) (lf 7231979437793722482700) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 15369781412) (lf 7674737355146901635140) (lf 15369781412) (lf 15369781412)) (lf 3449251))) (node (node (node (lf 188423) (lf 8043591149838238384156) (lf 188423) (lf 188423)) (node (lf 3288719403) (lf 8486484176279750525014) (lf 3288719403) (lf 3288719403)) (node (lf 114362968211596) (lf 972858890352525332) (lf 114362968211596) (lf 114362968211596)) (lf 16174940336)) (node (node (lf 3288604689) (lf 14227767360) (lf 3288604689) (lf 3288604689)) (node (lf 34638441930775) (lf 936823494652723208) (lf 34638441930775) (lf 34638441930775)) (node (lf 119311307530437) (lf 972870983906312224) (lf 119311307530437) (lf 119311307530437)) (lf 3227927)) (node (node (lf 5972959253) (lf 7822239241346715402292) (lf 5972959253) (lf 5972959253)) (node (lf 96114251527134608588390430) (lf 7305577262904345001996) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 122610245001371) (lf 7969822195638356869162) (lf 122610245001371) (lf 122610245001371)) (lf 3375437)) (node (node (lf 2886000675) (lf 1035930177333149754) (lf 2886000675) (lf 2886000675)) (node (lf 8486466157489704943750) (lf 675621314945531924) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1108016365720846534) (lf 999917871512141912) (lf 1108016365720846534) (lf 1108016365720846534)) (lf 16107044871)))) (node (node (node (node (lf 548875) (lf 1080966174210916410) (lf 548875) (lf 548875)) (node (lf 1026915284114751620) (lf 119855223881792) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 57729796874249) (lf 6272631656766815633428) (lf 57729796874249) (lf 57729796874249)) (lf 131407411962059)) (node (node (lf 1269899) (lf 85770363207708) (lf 1269899) (lf 1269899)) (node (lf 8781505959783715651750) (lf 7969624018563054534664) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 16040714439) (lf 7010591492808599076886) (lf 16040714439) (lf 16040714439)) (lf 16577781943)) (node (node (lf 14161207443) (lf 131955086458956) (lf 14161207443) (lf 14161207443)) (node (lf 9076653869361651925142) (lf 7305703361494888349704) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 135804653084887) (lf 118754235842592) (lf 135804653084887) (lf 135804653084887)) (lf 3260711)) (node (node (lf 120409073901723) (lf 1116991672091082804) (lf 120409073901723) (lf 120409073901723)) (node (lf 13624713411) (lf 738667307118886924) (lf 13624713411) (lf 13624713411)) (node (lf 122610245099679) (lf 7305793459875714990136) (lf 122610245099679) (lf 122610245099679)) (lf 3440987))) (node (node (node (lf 1335443) (lf 1035945571099918422) (lf 1335443) (lf 1335443)) (node (lf 8486322024707295297670) (lf 9150548940839411433544) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1663051) (lf 7969786154746709934100) (lf 1663051) (lf 1663051)) (lf 69826438324303)) (node (node (lf 647185) (lf 1116978477951549468) (lf 647185) (lf 647185)) (node (lf 3691421747) (lf 8781316786604770230280) (lf 3691421747) (lf 3691421747)) (node (lf 16174948557) (lf 936831192845123606) (lf 16174948557) (lf 16174948557)) (lf 991297)) (node (node (lf 810733704834072708) (lf 136354877866086) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 136351858475188) (lf 7305793433487435923464) (lf 136351858475188) (lf 136351858475188)) (node (lf 9076798001593970114710) (lf 7969849213937586257956) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3506485)) (node (node (lf 10537361549) (lf 7822320307239519846454) (lf 10537361549) (lf 10537361549)) (node (lf 125907571876035) (lf 7010528436916257636364) (lf 125907571876035) (lf 125907571876035)) (node (lf 15772475619) (lf 882809987549134910) (lf 15772475619) (lf 15772475619)) (lf 3359083))) (node (node (node (lf 10000343173) (lf 125354795368476) (lf 10000343173) (lf 10000343173)) (node (lf 97318390292645) (lf 1053954471447314508) (lf 97318390292645) (lf 97318390292645)) (node (lf 44535388921869) (lf 8191237155624174780436) (lf 44535388921869) (lf 44535388921869)) (lf 1076488969238724782)) (node (node (lf 1433759) (lf 119858981978166) (lf 1433759) (lf 1433759)) (node (lf 1387139475112755220) (lf 693629111553441800) (lf 1387139475112755220) (lf 1387139475112755220)) (node (lf 14430134467) (lf 7969822186842263846938) (lf 14430134467) (lf 14430134467)) (lf 3244301)) (node (node (lf 2214780949) (lf 1026915279751872556) (lf 2214780949) (lf 2214780949)) (node (lf 1532077) (lf 999873891047030792) (lf 1532077) (lf 1532077)) (node (lf 14564368585) (lf 828753597881057318) (lf 14564368585) (lf 14564368585)) (lf 3162439)) (node (node (lf 14966579355) (lf 1053944574500143162) (lf 14966579355) (lf 14966579355)) (node (lf 98531217785703672605851654) (lf 7305793435686459179020) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1892455) (lf 936856481612562500) (lf 1892455) (lf 1892455)) (lf 3383707))) (node (node (node (lf 1237127) (lf 810733703289798684) (lf 1237127) (lf 1237127)) (node (lf 3154468903) (lf 1117012562812010586) (lf 3154468903) (lf 3154468903)) (node (lf 6376005711) (lf 792716001010778134) (lf 6376005711) (lf 6376005711)) (lf 1666396739890462770)) (node (node (lf 11879456909) (lf 15435874368) (lf 11879456909) (lf 11879456909)) (node (lf 101717107957927) (lf 6272631650169745866760) (lf 101717107957927) (lf 101717107957927)) (node (lf 118761551708356) (lf 972878680487821344) (lf 118761551708356) (lf 118761551708356)) (lf 3162395)) (node (node (lf 5972959241) (lf 954862082686713908) (lf 5972959241) (lf 5972959241)) (node (lf 860289795624386718) (lf 8191020978444014092300) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 120410617757850) (lf 7010591507102250238000) (lf 120410617757850) (lf 120410617757850)) (lf 3539277)) (node (node (lf 15235063971) (lf 963880277192015936) (lf 15235063971) (lf 15235063971)) (node (lf 57729259987013) (lf 7231817312605183361044) (lf 57729259987013) (lf 57729259987013)) (lf 1108016365720617126) (lf 1138814)))) (node (node (node (node (lf 77978150488493595035746308) (lf 126452897726528) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 10846928735012479320070) (lf 125352782102592) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 119310502125765) (lf 7305649324896429572116) (lf 119310502125765) (lf 119310502125765)) (lf 130857656139978)) (node (node (lf 42334217805837) (lf 918820094346887196) (lf 42334217805837) (lf 42334217805837)) (node (lf 11215908654132681342992) (lf 666607513789169672) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 12396576851988690042896) (lf 7305766419586253045782) (lf 12396576851988690042896) (lf 12396576851988690042896)) (lf 136905775325369)) (node (node (lf 1220629) (lf 14228111444) (lf 1220629) (lf 1220629)) (node (lf 1515577) (lf 7231952413996934955016) (lf 1515577) (lf 1515577)) (node (lf 135804250415255) (lf 7010510435711887654948) (lf 135804250415255) (lf 135804250415255)) (lf 3195179)) (node (node (lf 8043618172539944263818) (lf 7822257256844736544822) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 14161600707) (lf 882782497342226444) (lf 14161600707) (lf 14161600707)) (node (lf 1818840) (lf 882806689014251576) (lf 1818840) (lf 1818840)) (lf 3244383))) (node (node (node (lf 1089541) (lf 131950456062064) (lf 1089541) (lf 1089541)) (node (lf 90068884478223274941366282) (lf 8855473093253559795784) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 99740291233317385855918090) (lf 7305739396888977145876) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (lf 110621361578709332567638062)) (node (node (lf 81605370723245044590002182) (lf 126455380754476) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 12550840499) (lf 6124994647185017716744) (lf 12550840499) (lf 12550840499)) (node (lf 14027399313) (lf 828746997589868570) (lf 14027399313) (lf 14027399313)) (lf 3195139)) (node (node (lf 7822230220957683957892) (lf 136355548954736) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 34638576050203) (lf 882780300735184904) (lf 34638576050203) (lf 34638576050203)) (node (lf 5973401673) (lf 7305793448880598712356) (lf 5973401673) (lf 5973401673)) (lf 3440955)) (node (node (lf 2214846491) (lf 918834387998048310) (lf 2214846491) (lf 2214846491)) (node (lf 125907571875973) (lf 7969786150348663422988) (lf 125907571875973) (lf 125907571875973)) (node (lf 15772442787) (lf 891817186803892286) (lf 15772442787) (lf 15772442787)) (lf 3260783))) (node (node (node (lf 11074117765) (lf 10470015004) (lf 11074117765) (lf 11074117765)) (node (lf 95119232770189) (lf 963886876946251860) (lf 95119232770189) (lf 95119232770189)) (node (lf 1495237412451287052) (lf 8191246162823429537812) (lf 1495237412451287052) (lf 1495237412451287052)) (lf 62129856716849)) (node (node (lf 1187857) (lf 12482773050) (lf 1187857) (lf 1187857)) (node (lf 99517816152213) (lf 693629116385280008) (lf 99517816152213) (lf 99517816152213)) (node (lf 8043744303020015894674) (lf 7969903251635556663322) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 3162383)) (node (node (lf 2214780937) (lf 7822320301741961707564) (lf 2214780937) (lf 2214780937)) (node (lf 1417373) (lf 666609712812425228) (lf 1417373) (lf 1417373)) (node (lf 1794139) (lf 7674701309857208188966) (lf 1794139) (lf 1794139)) (lf 3293511)) (node (node (lf 2214846493) (lf 7896107285733515526202) (lf 2214846493) (lf 2214846493)) (node (lf 127008023060679) (lf 6051207677487115059220) (lf 127008023060679) (lf 127008023060679)) (node (lf 61029808136231) (lf 7969930297422576746566) (lf 61029808136231) (lf 61029808136231)) (lf 954848892238331932))) (node (node (node (lf 9740205138888510980100) (lf 819740902544556060) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 7449468967) (lf 1117019159881777254) (lf 7449468967) (lf 7449468967)) (node (lf 7449731147) (lf 972859988789952534) (lf 7449731147) (lf 7449731147)) (lf 1859795)) (node (node (lf 14027202705) (lf 112163608428616) (lf 14027202705) (lf 14027202705)) (node (lf 135802505339063) (lf 7305658325498614562824) (lf 135802505339063) (lf 135802505339063)) (node (lf 118761551593620) (lf 104460584468512) (lf 118761551593620) (lf 118761551593620)) (lf 3293467)) (node (node (lf 32437673631771) (lf 98964502741044) (lf 32437673631771) (lf 32437673631771)) (node (lf 105015575691422) (lf 6051207673089068548108) (lf 105015575691422) (lf 105015575691422)) (node (lf 69825364451415) (lf 7231979457584931782704) (lf 69825364451415) (lf 69825364451415)) (lf 3260753)) (node (node (lf 12013887651) (lf 109959619084352) (lf 12013887651) (lf 12013887651)) (node (lf 44535120453641) (lf 693635713455046676) (lf 44535120453641) (lf 44535120453641)) (lf 62129454243913) (lf 963864887317676076))))) (node (node (node (node (node (lf 90117) (lf 94567060717612) (lf 90117) (lf 90117)) (node (lf 125905692565667) (lf 963886874261880896) (lf 125905692565667) (lf 125905692565667)) (node (lf 57729796874309) (lf 855765297221861396) (lf 57729796874309) (lf 57729796874309)) (lf 66528037642313)) (node (node (lf 109960827576454) (lf 918820090991345692) (lf 109960827576454) (lf 109960827576454)) (node (lf 16040468655) (lf 630578716770140168) (lf 16040468655) (lf 16040468655)) (node (lf 14027448519) (lf 7969732112650693017622) (lf 14027448519) (lf 14027448519)) (lf 8523800663)) (node (node (lf 1812127763) (lf 126457259802696) (lf 1812127763) (lf 1812127763)) (node (lf 100617327796375) (lf 6494019600652427411464) (lf 100617327796375) (lf 100617327796375)) (node (lf 52232641372183) (lf 107759119400992) (lf 52232641372183) (lf 52232641372183)) (lf 3178785)) (node (node (lf 85232590831888008332066826) (lf 8634031088580233429044) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 4362592289) (lf 6789095450437302304780) (lf 4362592289) (lf 4362592289)) (node (lf 105785658223678075989245982) (lf 8781505959779352690736) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (lf 3424597))) (node (node (node (lf 1597573) (lf 136348770959424) (lf 1597573) (lf 1597573)) (node (lf 100617059360931) (lf 131949851967552) (lf 100617059360931) (lf 100617059360931)) (node (lf 114912455598217) (lf 7010510426915794632724) (lf 114912455598217) (lf 114912455598217)) (lf 62129856929895)) (node (node (lf 112710479126669) (lf 9150539909450900865052) (lf 112710479126669) (lf 112710479126669)) (node (lf 97318457409680) (lf 7231790284410349322248) (lf 97318457409680) (lf 97318457409680)) (node (lf 14027448525) (lf 7674728322658879438870) (lf 14027448525) (lf 14027448525)) (lf 8523735135)) (node (node (lf 5704687637) (lf 136354072559706) (lf 5704687637) (lf 5704687637)) (node (lf 4362543157) (lf 828737105206640648) (lf 4362543157) (lf 4362543157)) (node (lf 135804653068439) (lf 7010555471708161441828) (lf 135804653068439) (lf 135804653068439)) (lf 3244337)) (node (node (lf 18143888236557) (lf 900819985864589366) (lf 18143888236557) (lf 18143888236557)) (node (lf 1613893) (lf 7010501415318493364236) (lf 1613893) (lf 1613893)) (node (lf 6913040483) (lf 7674755362948341383224) (lf 6913040483) (lf 6913040483)) (lf 3375461))) (node (node (node (lf 1409392645) (lf 102265050841116) (lf 1409392645) (lf 1409392645)) (node (lf 8633913990596238000266) (lf 1117002667207360584) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 8043708269824413548682) (lf 7453340371076686266388) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 132507192090799)) (node (node (lf 1695889) (lf 136351522422836) (lf 1695889) (lf 1695889)) (node (lf 12282388627) (lf 7305586267904576503816) (lf 12282388627) (lf 12282388627)) (node (lf 6107603027) (lf 972862187813208090) (lf 6107603027) (lf 6107603027)) (lf 3178761)) (node (node (lf 118209782145171) (lf 6863008545114027376684) (lf 118209782145171) (lf 118209782145171)) (node (lf 12550758555) (lf 8781541966586139164680) (lf 12550758555) (lf 12550758555)) (node (lf 12691900403601495457864) (lf 7010591501604692099110) (lf 12691900403601495457864) (lf 12691900403601495457864)) (lf 3309887)) (node (node (lf 4228112411) (lf 1116992771602710582) (lf 4228112411) (lf 4228112411)) (node (lf 7822338331541218279556) (lf 7453313345080875483148) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1603336999258325028) (lf 972881980096708670) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3359091))) (node (node (node (lf 7231862348606289805445) (lf 6715425576528734748700) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 11611185293) (lf 8855473099850629562452) (lf 11611185293) (lf 11611185293)) (node (lf 114912724033677) (lf 8191264177221939052564) (lf 114912724033677) (lf 114912724033677)) (lf 16175186096)) (node (node (lf 2214731785) (lf 136351925076026) (lf 2214731785) (lf 2214731785)) (node (lf 828761849185206420) (lf 882780298318970888) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 12544182333624451366932) (lf 828753594659684384) (lf 12544182333624451366932) (lf 12544182333624451366932)) (lf 3326223)) (node (node (lf 5973155863) (lf 1026915281496997932) (lf 5973155863) (lf 5973155863)) (node (lf 69823350956063) (lf 6789068428839538032652) (lf 69823350956063) (lf 69823350956063)) (node (lf 1558295504352788506) (lf 7010555475006696325162) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3195211)) (node (node (lf 1335331) (lf 8043744288718243676218) (lf 1335331) (lf 1335331)) (node (lf 8486430125394151096454) (lf 7305586274501646270484) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 135805726941351) (lf 972888577166475338) (lf 135805726941351) (lf 135805726941351)) (lf 524299)))) (node (node (node (node (lf 548871) (lf 1035926879402246196) (lf 548871) (lf 548871)) (node (lf 125906229436549) (lf 116556688949312) (lf 125906229436549) (lf 125906229436549)) (node (lf 57729259970569) (lf 936830091722489876) (lf 57729259970569) (lf 57729259970569)) (lf 1925227)) (node (node (lf 352267) (lf 1026906483658850332) (lf 352267) (lf 352267)) (node (lf 12819226791) (lf 6789032397843495747592) (lf 12819226791) (lf 12819226791)) (node (lf 14966972619) (lf 7969741119849947774998) (lf 14966972619) (lf 14966972619)) (lf 16712130775)) (node (node (lf 14161191059) (lf 13422805064) (lf 14161191059) (lf 14161191059)) (node (lf 135801968320663) (lf 765686710423339016) (lf 135801968320663) (lf 135801968320663)) (node (lf 119311441748167) (lf 108858631045152) (lf 119311441748167) (lf 119311441748167)) (lf 3162407)) (node (node (lf 120407060603027) (lf 1026919679543509044) (lf 120407060603027) (lf 120407060603027)) (node (lf 5033730115) (lf 7453178237092054122508) (lf 5033730115) (lf 5033730115)) (node (lf 14967038159) (lf 7969849224932702535736) (lf 14967038159) (lf 14967038159)) (lf 3359063))) (node (node (node (lf 1204363) (lf 109960223506504) (lf 1204363) (lf 1204363)) (node (lf 1035923583015338118) (lf 8412670170690432434248) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 936859236700815496) (lf 7969759133148945661972) (lf 936859236700815496) (lf 936859236700815496)) (lf 69826572574767)) (node (node (lf 7527046286980976582794) (lf 981870489130188828) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 131953275027600) (lf 7969660047360073564168) (lf 131953275027600) (lf 131953275027600)) (node (lf 16174948559) (lf 7674737329858134196246) (lf 16174948559) (lf 16174948559)) (lf 1040497)) (node (node (lf 117110136283283) (lf 136354743648356) (lf 117110136283283) (lf 117110136283283)) (node (lf 136901614297269) (lf 7969849198544423469064) (lf 136901614297269) (lf 136901614297269)) (node (lf 9076798002144061571222) (lf 7231979450987862016036) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3375413)) (node (node (lf 1279038238836817932) (lf 1026920777310011446) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 55531042086981) (lf 8191093036038052151308) (lf 55531042086981) (lf 55531042086981)) (node (lf 15772459235) (lf 7305793463174249873470) (lf 15772459235) (lf 15772459235)) (lf 3228009))) (node (node (node (lf 4630683653) (lf 116558702215196) (lf 4630683653) (lf 4630683653)) (node (lf 26941055131661) (lf 8634103159368411021388) (lf 26941055131661) (lf 26941055131661)) (node (lf 8634058124478159274122) (lf 8781505944386189901844) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 1080995317913796782)) (node (node (lf 1302663) (lf 109963377180726) (lf 1302663) (lf 1302663)) (node (lf 1387139475112869924) (lf 8191029983444245594120) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 14295916739) (lf 7969786158045244817434) (lf 14295916739) (lf 14295916739)) (lf 3326217)) (node (node (lf 963870385950048390) (lf 837764097147093036) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 102816351084699) (lf 8781587002582412951560) (lf 102816351084699) (lf 102816351084699)) (node (lf 14564384969) (lf 7674674288259443916838) (lf 14564384969) (lf 14564384969)) (lf 3195205)) (node (node (lf 6375858207) (lf 963872580610555962) (lf 6375858207) (lf 6375858207)) (node (lf 47834058006599) (lf 7674701295563557027852) (lf 47834058006599) (lf 47834058006599)) (node (lf 125909249589412) (lf 7969885260326791331908) (lf 125909249589412) (lf 125909249589412)) (lf 3187075))) (node (node (node (lf 319495) (lf 8486313007608072929308) (lf 319495) (lf 319495)) (node (lf 3288719399) (lf 8634112172065223917654) (lf 3288719399) (lf 3288719399)) (node (lf 1695823) (lf 8781623037976501747732) (lf 1695823) (lf 1695823)) (lf 811091)) (node (node (lf 5436088337) (lf 14362001472) (lf 5436088337) (lf 5436088337)) (node (lf 31339772698647) (lf 972852292208558088) (lf 31339772698647) (lf 31339772698647)) (node (lf 119311307530389) (lf 855785088431357984) (lf 119311307530389) (lf 119311307530389)) (lf 3277079)) (node (node (lf 3825377289) (lf 7822257255745224917044) (lf 3825377289) (lf 3825377289)) (node (lf 96114251522628260181950494) (lf 7453151215494289850380) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 122060489244874) (lf 7231979454286396899370) (lf 122060489244874) (lf 122060489244874)) (lf 3440973)) (node (node (lf 11208532131) (lf 1053944575842664506) (lf 11208532131) (lf 11208532131)) (node (lf 1646665) (lf 6125012668180596998164) (lf 1646665) (lf 1646665)) (node (lf 1108016365720846502) (lf 1071975465952804952) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 16107044875)))) (node (node (node (node (lf 286739) (lf 109960223064128) (lf 286739) (lf 286739)) (node (lf 1026919682161262724) (lf 1053967664244621376) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 57730333745161) (lf 6493992585651732906004) (lf 57730333745161) (lf 57730333745161)) (lf 131407411962027)) (node (node (lf 1400971) (lf 7822320292945868685340) (lf 1400971) (lf 1400971)) (node (lf 1450033) (lf 630578721601978376) (lf 1450033) (lf 1450033)) (node (lf 16040845519) (lf 7305739397988488773654) (lf 16040845519) (lf 16040845519)) (lf 16577650871)) (node (node (lf 12013756563) (lf 136353133035596) (lf 12013756563) (lf 12013756563)) (node (lf 9076626847213796245654) (lf 7969786148149640167432) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 122610110881943) (lf 1071975465952673824) (lf 122610110881943) (lf 122610110881943)) (lf 3309863)) (node (node (lf 120409073868947) (lf 837769590544482358) (lf 120409073868947) (lf 120409073868947)) (node (lf 14161584323) (lf 747674506507845644) (lf 14161584323) (lf 14161584323)) (node (lf 1004422578034032798) (lf 7453367412465659838520) (lf 1004422578034032798) (lf 1004422578034032798)) (lf 3473755))) (node (node (node (lf 1597587) (lf 117656200593419) (lf 1597587) (lf 1597587)) (node (lf 1400875) (lf 963880279876485192) (lf 1400875) (lf 1400875)) (node (lf 58829979623499) (lf 792714905257377812) (lf 58829979623499) (lf 58829979623499)) (lf 69826438291503)) (node (node (lf 385035) (lf 11543248940) (lf 385035) (lf 385035)) (node (lf 3959857203) (lf 5682272789415183171592) (lf 3959857203) (lf 3959857203)) (node (lf 14027432081) (lf 972859989864153110) (lf 14027432081) (lf 14027432081)) (lf 925761)) (node (node (lf 954848892909928580) (lf 15436071014) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 16644513974) (lf 7674728314962298044424) (lf 16644513974) (lf 16644513974)) (node (lf 1777753) (lf 8191210142822503530532) (lf 1777753) (lf 1777753)) (lf 3522869)) (node (node (lf 10537312397) (lf 7896107283534492270646) (lf 10537312397) (lf 10537312397)) (node (lf 125907840311491) (lf 7969759128750899150860) (lf 125907840311491) (lf 125907840311491)) (node (lf 15504007363) (lf 8781532989073698357310) (lf 15504007363) (lf 15504007363)) (lf 3457387))) (node (node (node (lf 11074084997) (lf 126454307012636) (lf 11074084997) (lf 11074084997)) (node (lf 11879686315) (lf 1080976069211586636) (lf 11879686315) (lf 11879686315)) (node (lf 42336231399437) (lf 882786897804951572) (lf 42336231399437) (lf 42336231399437)) (lf 1974385)) (node (node (lf 1695903) (lf 126456051843126) (lf 1695903) (lf 1695903)) (node (lf 12416622771) (lf 6789095448238279049224) (lf 12416622771) (lf 12416622771)) (node (lf 14430134419) (lf 8191183115727181119514) (lf 14430134419) (lf 14430134419)) (lf 3260685)) (node (node (lf 1543675913) (lf 1053936877918748716) (lf 1543675913) (lf 1543675913)) (node (lf 1532061) (lf 1071931485487693832) (lf 1532061) (lf 1532061)) (node (lf 16711885013) (lf 8781478932684030279718) (lf 16711885013) (lf 16711885013)) (lf 3211591)) (node (node (lf 12819095703) (lf 1116994970222854202) (lf 12819095703) (lf 12819095703)) (node (lf 98531217821732469624815622) (lf 8191237151226128269324) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 61029942616135) (lf 972885278631592004) (lf 61029942616135) (lf 61029942616135)) (lf 810733703893778460))) (node (node (node (lf 1368199) (lf 6863008536317934354460) (lf 1368199) (lf 1368199)) (node (lf 4228243499) (lf 1053967665586847844) (lf 4228243499) (lf 4228243499)) (node (lf 7449747535) (lf 828744798566613014) (lf 7449747535) (lf 7449747535)) (lf 2023651)) (node (node (lf 14026940557) (lf 16107044928) (lf 14026940557) (lf 14026940557)) (node (lf 101717107957911) (lf 6493992579054663139336) (lf 101717107957911) (lf 101717107957911)) (node (lf 118761551708308) (lf 882809985133166624) (lf 118761551708308) (lf 118761551708308)) (lf 3195163)) (node (node (lf 5973155873) (lf 1026919677798383668) (lf 5973155873) (lf 5973155873)) (node (lf 105015844192430) (lf 666609717644263436) (lf 105015844192430) (lf 105015844192430)) (node (lf 999919527894007962) (lf 7231952435987167510576) (lf 999919527894007962) (lf 999919527894007962)) (lf 3178833)) (node (node (lf 11476983971) (lf 1026930672914726976) (lf 11476983971) (lf 11476983971)) (node (lf 40136939708425) (lf 7305604288900155785236) (lf 40136939708425) (lf 40136939708425)) (lf 62129454243941) (lf 837764097751072812)))) (node (node (node (node (lf 1106053) (lf 126450682822667) (lf 1106053) (lf 1106053)) (node (lf 10847144907794593103878) (lf 1117019159478976576) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 110514274869385) (lf 7969732111551181389844) (lf 110514274869385) (lf 110514274869385)) (lf 130857656139946)) (node (node (lf 80999653353768227677749252) (lf 7896161312436369653788) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 11216124826914795126800) (lf 6124985639985762959368) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 101553901283135817486237712) (lf 7674701301061115166742) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (lf 16712122584)) (node (node (lf 1946329107) (lf 136353804124246) (lf 1946329107) (lf 1946329107)) (node (lf 35737953558581) (lf 7305739390291907379208) (lf 35737953558581) (lf 35737953558581)) (node (lf 122609976631495) (lf 6494019616045590200356) (lf 122609976631495) (lf 122609976631495)) (lf 3260715)) (node (node (lf 8043618171440365453450) (lf 7896044233139708969014) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 15235342531) (lf 891789696731185164) (lf 15235342531) (lf 15235342531)) (node (lf 1818832) (lf 7674737348549831868472) (lf 1818832) (lf 1818832)) (lf 3277151))) (node (node (node (lf 872488965) (lf 136348771008632) (lf 872488965) (lf 872488965)) (node (lf 90068884532267569981440010) (lf 1035937873914544200) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 99740291233317385788735498) (lf 7674674278363839266836) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 110621361578709332299202606)) (node (node (lf 1187979) (lf 136350985551916) (lf 1187979) (lf 1187979)) (node (lf 12148170915) (lf 6493929528659879837704) (lf 12148170915) (lf 12148170915)) (node (lf 16174948497) (lf 855768595756744730) (lf 16174948497) (lf 16174948497)) (lf 3252619)) (node (node (lf 954862087519248516) (lf 16107159664) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 1414164371814629402) (lf 7674737322161552801800) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 8120901719) (lf 8191237164420267802660) (lf 8120901719) (lf 8120901719)) (lf 3162431)) (node (node (lf 2214846487) (lf 954863185017077814) (lf 2214846487) (lf 2214846487)) (node (lf 125908377247941) (lf 792710507210866700) (lf 125908377247941) (lf 125908377247941)) (node (lf 8634112179769926238370) (lf 8781541996272953114686) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3285391))) (node (node (node (lf 13221601413) (lf 774704902110019612) (lf 13221601413) (lf 13221601413)) (node (lf 11611234445) (lf 9150566961834990714964) (lf 11611234445) (lf 11611234445)) (node (lf 1495239061920055308) (lf 891794097059708948) (lf 1495239061920055308) (lf 1495239061920055308)) (lf 7584161873)) (node (node (lf 1140957193) (lf 109963645616186) (lf 1140957193) (lf 1140957193)) (node (lf 12416622757) (lf 747672307484590088) (lf 12416622757) (lf 12416622757)) (node (lf 1744981) (lf 972862188887408666) (lf 1744981) (lf 1744981)) (lf 3211535)) (node (node (lf 3825475607) (lf 918828890439909420) (lf 3825475607) (lf 3825475607)) (node (lf 102266662387868) (lf 6051198665889813790732) (lf 102266662387868) (lf 102266662387868)) (node (lf 52232909840411) (lf 855775195645329446) (lf 52232909840411) (lf 52232909840411)) (lf 3342663)) (node (node (lf 2214830097) (lf 900822188511789114) (lf 2214830097) (lf 2214830097)) (node (lf 127007486173379) (lf 6124994653782087483412) (lf 127007486173379) (lf 127007486173379)) (node (lf 131407143526599) (lf 936857581124190278) (lf 131407143526599) (lf 131407143526599)) (lf 963856091224653852))) (node (node (node (lf 79174032212100) (lf 837755296893321244) (lf 79174032212100) (lf 79174032212100)) (node (lf 7449600047) (lf 1117024657439916144) (lf 7449600047) (lf 7449600047)) (node (lf 6375989319) (lf 82470351667222) (lf 6375989319) (lf 6375989319)) (lf 1859763)) (node (node (lf 936845489248239752) (lf 116561655005256) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 101717107859607) (lf 7674593206973476683784) (lf 101717107859607) (lf 101717107859607)) (node (lf 1761367) (lf 891820483057057824) (lf 1761367) (lf 1761367)) (lf 3375389)) (node (node (lf 32437539397651) (lf 7822320306140008218676) (lf 32437539397651) (lf 32437539397651)) (node (lf 860289795624386718) (lf 6272568601973985820684) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 69825364418639) (lf 7305766433879904206896) (lf 69825364418639) (lf 69825364418639)) (lf 3293521)) (node (node (lf 15235113123) (lf 954875276826345536) (lf 15235113123) (lf 15235113123)) (node (lf 57730333745223) (lf 738671705165398036) (lf 57730333745223) (lf 57730333745223)) (lf 66527500755017) (lf 1026915282100977708))))) (node (node (node (node (node (lf 155653) (lf 954862086109429812) (lf 155653) (lf 155653)) (node (lf 125906229436579) (lf 981901273039798336) (lf 125906229436579) (lf 125906229436579)) (node (lf 44535120437257) (lf 882786895388737556) (lf 44535120437257) (lf 44535120437257)) (lf 13282160193960349040712)) (node (node (lf 109960827576452) (lf 954848888547180572) (lf 109960827576452) (lf 109960827576452)) (node (lf 11745452199) (lf 6051162634893771505672) (lf 11745452199) (lf 11745452199)) (node (lf 14966989007) (lf 6789149499130388987926) (lf 14966989007) (lf 14966989007)) (lf 7986798679)) (node (node (lf 10134659219) (lf 128656283091016) (lf 10134659219) (lf 10134659219)) (node (lf 105015642742935) (lf 6789167505832317108232) (lf 105015642742935) (lf 105015642742935)) (node (lf 103367511432038939215151174) (lf 909835981346619424) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 3277089)) (node (node (lf 85232590957989897477251082) (lf 9150539922645040398388) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 35737953509409) (lf 7010456379322219577356) (lf 35737953509409) (lf 35737953509409)) (node (lf 14967070935) (lf 7231979461982978293816) (lf 14967070935) (lf 14967070935)) (lf 3473749))) (node (node (node (lf 1204359) (lf 9060728896) (lf 1204359) (lf 1204359)) (node (lf 127005875298467) (lf 136347898544192) (lf 127005875298467) (lf 127005875298467)) (node (lf 119310502109321) (lf 8781397857995132813332) (lf 119310502109321) (lf 119310502109321)) (lf 69826572574827)) (node (node (lf 6346382602072256233604) (lf 954848891365916700) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 131953275027628) (lf 7305577260705321746440) (lf 131953275027628) (lf 131953275027628)) (node (lf 132505178595533) (lf 8191237156723686408214) (lf 132505178595533) (lf 132505178595533)) (lf 8523604031)) (node (node (lf 46732801187861) (lf 14630764634) (lf 46732801187861) (lf 46732801187861)) (node (lf 66524816023605) (lf 7231979435594699227144) (lf 66524816023605) (lf 66524816023605)) (node (lf 135804116066455) (lf 7969786163542802956324) (lf 135804116066455) (lf 135804116066455)) (lf 3260721)) (node (node (lf 15944730714125) (lf 918834384642506806) (lf 15944730714125) (lf 15944730714125)) (node (lf 46734412161093) (lf 7231862344203410636812) (lf 46734412161093) (lf 46734412161093)) (node (lf 7181475939) (lf 936849884542795832) (lf 7181475939) (lf 7181475939)) (lf 3424613))) (node (node (node (lf 2483134469) (lf 10469507100) (lf 2483134469) (lf 2483134469)) (node (lf 8633913991695749628042) (lf 954875279644983372) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 8634004080183119200394) (lf 7674701299961603538964) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 132507192058031)) (node (node (lf 1302667) (lf 12080627764) (lf 1302667) (lf 1302667)) (node (lf 12550824099) (lf 7453160220494521352200) (lf 12550824099) (lf 12550824099)) (node (lf 6107619411) (lf 7969732114849716273178) (lf 6107619411) (lf 6107619411)) (lf 3211529)) (node (node (lf 118209782210711) (lf 819749694476828716) (lf 118209782210711) (lf 118209782210711)) (node (lf 105015911276715) (lf 909801898499457032) (lf 105015911276715) (lf 105015911276715)) (node (lf 14564384981) (lf 7231952430489609371686) (lf 14564384981) (lf 14564384981)) (lf 3350935)) (node (node (lf 6375596059) (lf 900822184887844922) (lf 6375596059) (lf 6375596059)) (node (lf 8412634141899923931268) (lf 7674674273965792755724) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 125909316706469) (lf 8781623061066245931070) (lf 125909316706469) (lf 125909316706469)) (lf 3506547))) (node (node (node (lf 1105927) (lf 810733699129049116) (lf 1105927) (lf 1105927)) (node (lf 792728653582860428) (lf 8855491114249139077204) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 114362968260804) (lf 8781559987581718446100) (lf 114362968260804) (lf 114362968260804)) (lf 132507124760752)) (node (node (lf 3288473609) (lf 12483280954) (lf 3288473609) (lf 3288473609)) (node (lf 1499191) (lf 891787497707929608) (lf 1499191) (lf 1499191)) (node (lf 1531270608053633044) (lf 972868784883023904) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 3178773)) (node (node (lf 2214764553) (lf 1053936879261270060) (lf 2214764553) (lf 2214764553)) (node (lf 69823216705591) (lf 7010429357724455305228) (lf 69823216705591) (lf 69823216705591)) (node (lf 122610245066955) (lf 7969786166841337839658) (lf 122610245066955) (lf 122610245066955)) (lf 3260747)) (node (node (lf 2617548835) (lf 963872583295090746) (lf 2617548835) (lf 2617548835)) (node (lf 8486466154191170060422) (lf 7674521155976508391444) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 131407143297191) (lf 1071967769371410506) (lf 131407143297191) (lf 131407143297191)) (lf 1138752)))) (node (node (node (node (lf 155659) (lf 100064618348598) (lf 155659) (lf 155659)) (node (lf 810742502000967812) (lf 117656200593472) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 57730333810761) (lf 972858889278324756) (lf 57730333810761) (lf 57730333810761)) (lf 61030076604459)) (node (node (lf 614411) (lf 1053928081825726492) (lf 614411) (lf 614411)) (node (lf 16040452263) (lf 7231754255613330292744) (lf 16040452263) (lf 16040452263)) (node (lf 16040714443) (lf 6494019608349008805910) (lf 16040714443) (lf 16040714443)) (lf 16712130743)) (node (node (lf 10403111059) (lf 116561923440716) (lf 10403111059) (lf 10403111059)) (node (lf 7010591510958326464662) (lf 8781415865796572561416) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 119311441748119) (lf 972888576092618784) (lf 119311441748119) (lf 119311441748119)) (lf 3211559)) (node (node (lf 120409073885339) (lf 1035926878798266420) (lf 120409073885339) (lf 120409073885339)) (node (lf 5033746499) (lf 7674539165976971395084) (lf 5033746499) (lf 5033746499)) (node (lf 14967038111) (lf 8191210153817619808312) (lf 14967038111) (lf 14967038111)) (lf 3227993))) (node (node (node (lf 1335435) (lf 1035944471588290644) (lf 1335435) (lf 1335435)) (node (lf 1035927981061849222) (lf 9150539933640156676168) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 972891882211819656) (lf 765693307493105684) (lf 972891882211819656) (lf 972891882211819656)) (lf 69826438324327)) (node (node (lf 7527046286980775231620) (lf 1026906485403975708) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 131953275011216) (lf 8191020976244990836744) (lf 131953275011216) (lf 131953275011216)) (node (lf 14027432137) (lf 7969885235038023893014) (lf 14027432137) (lf 14027432137)) (lf 1040449)) (node (node (lf 117108525670533) (lf 15301853284) (lf 117108525670533) (lf 117108525670533)) (node (lf 12416630964) (lf 855758702970912776) (lf 12416630964) (lf 12416630964)) (node (lf 9076770979996205891734) (lf 7305766427282834440228) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3424565)) (node (node (lf 86322065875085) (lf 1035927976698970166) (lf 86322065875085) (lf 86322065875085)) (node (lf 97926090784102505085681668) (lf 738667311682322444) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 15369789635) (lf 7674728344649111994430) (lf 15369789635) (lf 15369789635)) (lf 3309929))) (node (node (node (lf 4630814725) (lf 117658213859356) (lf 4630814725) (lf 4630814725)) (node (lf 24741897609229) (lf 9150611993433217990732) (lf 24741897609229) (lf 24741897609229)) (node (lf 1679437) (lf 7305793440084505690132) (lf 1679437) (lf 1679437)) (lf 1080995317913600174)) (node (node (lf 1433735) (lf 116560447045686) (lf 1433735) (lf 1433735)) (node (lf 1387139475112869908) (lf 675614717875765256) (lf 1387139475112869908) (lf 1387139475112869908)) (node (lf 14295916691) (lf 7231952423892539605018) (lf 14295916691) (lf 14295916691)) (lf 3178765)) (node (node (lf 963870386419851398) (lf 918828887084367916) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 855786745484361882) (lf 8191327221019652587528) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 16711885015) (lf 7969822193439333613606) (lf 16711885015) (lf 16711885015)) (lf 3227973)) (node (node (lf 10671579287) (lf 1026922976333267002) (lf 10671579287) (lf 10671579287)) (node (lf 56630687899719) (lf 7969849200743446724620) (lf 56630687899719) (lf 56630687899719)) (node (lf 125909249589412) (lf 891820485338775620) (lf 125909249589412) (lf 125909249589412)) (lf 3219847))) (node (node (node (lf 581639) (lf 8633886960198017777692) (lf 581639) (lf 581639)) (node (lf 4228259887) (lf 8855473100950141190230) (lf 4228259887) (lf 4228259887)) (node (lf 5436465227) (lf 999880488116797460) (lf 5436465227) (lf 5436465227)) (lf 811059)) (node (node (lf 5436219409) (lf 14630469696) (lf 5436219409) (lf 5436219409)) (node (lf 34638307581975) (lf 999873890375434248) (lf 34638307581975) (lf 34638307581975)) (node (lf 117112149942421) (lf 882806686598234144) (lf 117112149942421) (lf 117112149942421)) (lf 3293463)) (node (node (lf 5972860937) (lf 9150422829054728552500) (lf 5972860937) (lf 5972860937)) (node (lf 105015911309487) (lf 7674512144379207122956) (lf 105015911309487) (lf 105015911309487)) (node (lf 122060489244826) (lf 8781505956480817807402) (lf 122060489244826) (lf 122060489244826)) (lf 3457357)) (node (node (lf 11476967587) (lf 1116994970625966138) (lf 11476967587) (lf 11476967587)) (node (lf 44535120453701) (lf 6789095454835348815892) (lf 44535120453701) (lf 44535120453701)) (lf 1071983720075411622) (lf 1106046)))) (node (node (node (node (lf 548883) (lf 109955995140107) (lf 548883) (lf 548883)) (node (lf 8412526040113556504708) (lf 1080989262411497536) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 99135754527527676485877828) (lf 7010501419716539875348) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (lf 131407411765419)) (node (node (lf 1663115) (lf 7896107269240841109532) (lf 1663115) (lf 1663115)) (node (lf 35737416622125) (lf 5534689829625983565832) (lf 35737416622125) (lf 35737416622125)) (node (lf 1712209) (lf 7969822184643240591382) (lf 1712209) (lf 1712209)) (lf 1117028512710705334)) (node (node (lf 14161240211) (lf 13691240524) (lf 14161240211) (lf 14161240211)) (node (lf 9076653869361651826838) (lf 792708308187611144) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 135804250415303) (lf 130849266532384) (lf 135804250415303) (lf 135804250415303)) (lf 3326247)) (node (node (lf 6862900449933387776138) (lf 7379535399074901999670) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 15235326147) (lf 828739301008474124) (lf 15235326147) (lf 15235326147)) (node (lf 14967054545) (lf 7674728341350577111096) (lf 14967054545) (lf 14967054545)) (lf 3539291))) (node (node (node (lf 1597603) (lf 126452293746699) (lf 1597603) (lf 1597603)) (node (lf 58827831877675) (lf 1026930674659786824) (lf 58827831877675) (lf 58827831877675)) (node (lf 99739700883462732043010058) (lf 7010591491709087449108) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 110621361578709332567834670)) (node (node (lf 647199) (lf 109962706092076) (lf 647199) (lf 647199)) (node (lf 3959873587) (lf 675614713043927048) (lf 3959873587) (lf 3959873587)) (node (lf 132505178579089) (lf 738675003700281370) (lf 132505178579089) (lf 132505178579089)) (lf 3162371)) (node (node (lf 954862087519248530) (lf 131957099724906) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 16644513972) (lf 7969876220142187741192) (lf 16644513972) (lf 16644513972)) (node (lf 48934106603593) (lf 855774096133701668) (lf 48934106603593) (lf 48934106603593)) (lf 3359031)) (node (node (lf 86321998758028) (lf 900819989488533558) (lf 86321998758028) (lf 86321998758028)) (node (lf 125908377182403) (lf 765688909446594572) (lf 125908377182403) (lf 125908377182403)) (node (lf 15504007331) (lf 7674737351848366751806) (lf 15504007331) (lf 15504007331)) (lf 3162479))) (node (node (node (lf 13221568645) (lf 131951865233436) (lf 13221568645) (lf 13221568645)) (node (lf 97318390292621) (lf 1117004866230616140) (lf 97318390292621) (lf 97318390292621)) (node (lf 44535388872717) (lf 7674737328758622568468) (lf 44535388872717) (lf 44535388872717)) (lf 62129856913489)) (node (node (lf 1695919) (lf 136351656640566) (lf 1695919) (lf 1695919)) (node (lf 101716973740197) (lf 7453178234893030866952) (lf 101716973740197) (lf 101716973740197)) (node (lf 14698569923) (lf 882790196339834906) (lf 14698569923) (lf 14698569923)) (lf 3293453)) (node (node (lf 3825393685) (lf 1116987273641459756) (lf 3825393685) (lf 3825393685)) (node (lf 1482925) (lf 5534689831825006821388) (lf 1482925) (lf 1482925)) (node (lf 16711885001) (lf 7231979452087373643814) (lf 16711885001) (lf 16711885001)) (lf 3227975)) (node (node (lf 14966579351) (lf 102263037624378) (lf 14966579351) (lf 14966579351)) (node (lf 98531217821735768226848774) (lf 5682272796012252938260) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 61029942616103) (lf 909835983359918150) (lf 61029942616103) (lf 61029942616103)) (lf 810733704162213916))) (node (node (node (lf 1630343) (lf 819740898383806492) (lf 1630343) (lf 1630343)) (node (lf 7449468971) (lf 1080989263351119972) (lf 7449468971) (lf 7449468971)) (node (lf 5302214727) (lf 855766396733489174) (lf 5302214727) (lf 5302214727)) (lf 2023635)) (node (node (lf 11879456905) (lf 16643981376) (lf 11879456905) (lf 11879456905)) (node (lf 105015777091751) (lf 738665112659066888) (lf 105015777091751) (lf 105015777091751)) (node (lf 972894631594852500) (lf 936853181466918944) (lf 972894631594852500) (lf 972894631594852500)) (lf 3244315)) (node (node (lf 5973155849) (lf 1053941275965259828) (lf 5973155849) (lf 5973155849)) (node (lf 105015844192414) (lf 8781316788803793485836) (lf 105015844192414) (lf 105015844192414)) (node (lf 1826911) (lf 7305739412282139934768) (lf 1826911) (lf 1826911)) (lf 3211601)) (node (node (lf 12013854883) (lf 1080973869248479296) (lf 12013854883) (lf 12013854883)) (node (lf 48933703852103) (lf 7674539170375017906196) (lf 48933703852103) (lf 48933703852103)) (lf 66527500755045) (lf 94567060209708)))) (node (node (node (node (lf 1138821) (lf 128651921014848) (lf 1138821) (lf 1138821)) (node (lf 10847144912192639614982) (lf 126452293746752) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 119311039013063) (lf 8191093040436098662420) (lf 119311039013063) (lf 119311039013063)) (lf 130857655943338)) (node (node (lf 81000833945388945089052676) (lf 8043735265026314502172) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 11216124835161333678096) (lf 6493920521460625080328) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 12396716465226540220432) (lf 7969849206241004863510) (lf 12396716465226540220432) (lf 12396716465226540220432)) (lf 16712122552)) (node (node (lf 5704425491) (lf 14362329174) (lf 5704425491) (lf 5704425491)) (node (lf 3825655861) (lf 7674674271766769500168) (lf 3825655861) (lf 3825655861)) (node (lf 118211661586583) (lf 7010528450110397169700) (lf 118211661586583) (lf 118211661586583)) (lf 3309867)) (node (node (lf 8043618172539877081226) (lf 8412553067204515938358) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 14161633475) (lf 909804095509102604) (lf 14161633475) (lf 14161633475)) (node (lf 14899937488) (lf 7969885253729721565240) (lf 14899937488) (lf 14899937488)) (lf 3318163))) (node (node (node (lf 1409359877) (lf 94568469331996) (lf 1409359877) (lf 1409359877)) (node (lf 6862972516324592599178) (lf 8855491107652069310536) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 120410416455883) (lf 828743702276407316) (lf 120410416455883) (lf 120410416455883)) (lf 110621361574202983892762670)) (node (node (lf 1187975) (lf 11543756844) (lf 1187975) (lf 1187975)) (node (lf 12148170899) (lf 6789077433839769534472) (lf 12148170899) (lf 12148170899)) (node (lf 8855378520966094717072) (lf 882790193923620890) (lf 8855378520966094717072) (lf 8855378520966094717072)) (lf 3293443)) (node (node (lf 5838725143) (lf 16644030584) (lf 5838725143) (lf 5838725143)) (node (lf 1414162721943142426) (lf 7969885227341442498568) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 5973385289) (lf 6789167522324991524902) (lf 5973385289) (lf 5973385289)) (lf 3211583)) (node (node (lf 4228128799) (lf 963870384271835190) (lf 4228128799) (lf 4228128799)) (node (lf 125907840311429) (lf 7010591487311040937996) (lf 125907840311429) (lf 125907840311429)) (node (lf 1876069) (lf 7969903271426765963326) (lf 1876069) (lf 1876069)) (lf 3309935))) (node (node (node (lf 11074183301) (lf 7527046286976412385308) (lf 11074183301) (lf 11074183301)) (node (lf 11879686309) (lf 981901275455766612) (lf 11879686309) (lf 11879686309)) (node (lf 114912724082885) (lf 8781541973183208931348) (lf 114912724082885) (lf 114912724082885)) (lf 62129454063665)) (node (node (lf 2214731789) (lf 116560715481146) (lf 2214731789) (lf 2214731789)) (node (lf 12416622741) (lf 792708304429383688) (lf 12416622741) (lf 12416622741)) (node (lf 48933972254741) (lf 882795691481792544) (lf 48933972254741) (lf 48933972254741)) (lf 3244303)) (node (node (lf 5972959255) (lf 9150539918246993887276) (lf 5972959255) (lf 5972959255)) (node (lf 35738356244535) (lf 6124985642184786214924) (lf 35738356244535) (lf 35738356244535)) (node (lf 1558297154224275530) (lf 7453376409769309945894) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3408201)) (node (node (lf 4362346525) (lf 918836587021303866) (lf 4362346525) (lf 4362346525)) (node (lf 127008023044291) (lf 6493929535256949604372) (lf 127008023044291) (lf 127008023044291)) (node (lf 131407143526567) (lf 8781587036667273412678) (lf 131407143526567) (lf 131407143526567)) (lf 1035913685262712860))) (node (node (node (lf 900799099506311300) (lf 9150422815860589019164) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 11879702699) (lf 5460866824533992112136) (lf 11879702699) (lf 11879702699)) (node (lf 7449731143) (lf 6272631657866327261206) (lf 7449731143) (lf 7449731143)) (lf 1728691)) (node (node (lf 1204243) (lf 117661166649416) (lf 1204243) (lf 1204243)) (node (lf 135802102669479) (lf 7969741112153366380552) (lf 135802102669479) (lf 135802102669479)) (node (lf 52232775721031) (lf 936856480001851424) (lf 52232775721031) (lf 52232775721031)) (lf 3440925)) (node (node (lf 50031738724379) (lf 918833288486420532) (lf 50031738724379) (lf 50031738724379)) (node (lf 35738356228145) (lf 6493929530858903093260) (lf 35738356228145) (lf 35738356228145)) (node (lf 12913148743045081579550) (lf 7674701315354766327856) (lf 12913148743045081579550) (lf 12913148743045081579550)) (lf 3342673)) (node (node (lf 1351717) (lf 1026932871938015296) (lf 1351717) (lf 1351717)) (node (lf 48933166964745) (lf 747678904554356756) (lf 48933166964745) (lf 48933166964745)) (lf 66528037642341) (lf 1035922481355735084))))) (node (node (node (node (node (lf 286725) (lf 954862086377865268) (lf 286725) (lf 286725)) (node (lf 125906229502117) (lf 1026937269984591936) (lf 125906229502117) (lf 125906229502117)) (node (lf 57730333745221) (lf 891794094777696276) (lf 57730333745221) (lf 57730333745221)) (lf 13282196226605860044872)) (node (node (lf 106507) (lf 963856087936139292) (lf 106507) (lf 106507)) (node (lf 12819226795) (lf 6272523563778688778248) (lf 12819226795) (lf 12819226795)) (node (lf 16040730831) (lf 7010510428015306260502) (lf 16040730831) (lf 16040730831)) (lf 7986667575)) (node (node (lf 10403094675) (lf 131954818023496) (lf 10403094675) (lf 10403094675)) (node (lf 135802505322663) (lf 7010528434717234380808) (lf 135802505322663) (lf 135802505322663)) (node (lf 103367511405016791359471638) (lf 936857579513495584) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (lf 3326241)) (node (node (lf 85232590957989897410068490) (lf 954862085505450036) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 1597507) (lf 7231817308207136849932) (lf 1597507) (lf 1597507)) (node (lf 14967070927) (lf 7305766438277950718008) (lf 14967070927) (lf 14967070927)) (lf 3490133))) (node (node (node (lf 1335431) (lf 9329164352) (lf 1335431) (lf 1335431)) (node (lf 127005875364007) (lf 918844283602698312) (lf 127005875364007) (lf 127005875364007)) (node (lf 119311039013001) (lf 6494019607249497178132) (lf 119311039013001) (lf 119311039013001)) (lf 69826572574823)) (node (node (lf 7526974222789667537028) (lf 963856090620674076) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 1080961229026328720) (lf 7453151213295266594824) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 14027448521) (lf 882787997316579350) (lf 14027448521) (lf 14027448521)) (lf 69826438225983)) (node (node (lf 83418980840616371454885892) (lf 126459138850916) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 8120639541) (lf 7305766411889671651336) (lf 8120639541) (lf 8120639541)) (node (lf 9076798002144061571270) (lf 792723701350400036) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 3309873)) (node (node (lf 18143888187405) (lf 954863182198341686) (lf 18143888187405) (lf 18143888187405)) (node (lf 55530505183301) (lf 7305649320498383061004) (lf 55530505183301) (lf 55530505183301)) (node (lf 7181492323) (lf 972878681561825336) (lf 7181492323) (lf 7181492323)) (lf 3457381))) (node (node (node (lf 4630618117) (lf 109961632350236) (lf 4630618117) (lf 4630618117)) (node (lf 1417261) (lf 8486466156383682871372) (lf 1417261) (lf 1417261)) (node (lf 8634058124478226456714) (lf 7969849205141493235732) (lf 8634058124478226456714) (lf 8634058124478226456714)) (lf 131407411994831)) (node (node (lf 1433739) (lf 102266795671606) (lf 1433739) (lf 1433739)) (node (lf 12550824083) (lf 7674521149379438624776) (lf 12550824083) (lf 12550824083)) (node (lf 14430150867) (lf 6789149501329412243482) (lf 14430150867) (lf 14430150867)) (lf 3227913)) (node (node (lf 819742003734659206) (lf 819749698637578284) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 105015911276699) (lf 7969930263337716285448) (lf 105015911276699) (lf 105015911276699)) (node (lf 119311441764553) (lf 7305739406784581795878) (lf 119311441764553) (lf 119311441764553)) (lf 3547567)) (node (node (lf 4228112407) (lf 918836583665762362) (lf 4228112407) (lf 4228112407)) (node (lf 8412670170696942895236) (lf 7969822179145682452492) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15369781444) (lf 1071961172301643838) (lf 15369781444) (lf 15369781444)) (lf 3252619))) (node (node (node (lf 73735) (lf 7379508363183486566428) (lf 73735) (lf 73735)) (node (lf 1433647) (lf 1117009264277127252) (lf 1433647) (lf 1433647)) (node (lf 114362968260748) (lf 936830093333495828) (lf 114362968260748) (lf 114362968260748)) (lf 132507124760752)) (node (node (lf 5435957257) (lf 13422362688) (lf 5435957257) (lf 5435957257)) (node (lf 34638441930791) (lf 909801896485847048) (lf 34638441930791) (lf 34638441930791)) (node (lf 1531272257522401300) (lf 91266444738592) (lf 1531272257522401300) (lf 1531272257522401300)) (lf 3211543)) (node (node (lf 3825475605) (lf 1116987274044571692) (lf 3825475605) (lf 3825475605)) (node (lf 96111964126363120197550110) (lf 7231790286609372577804) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 122610245066907) (lf 792726999885283370) (lf 122610245066907) (lf 122610245066907)) (lf 3342667)) (node (node (lf 2885984291) (lf 1026922978078392378) (lf 2885984291) (lf 2885984291)) (node (lf 8486466157489772093574) (lf 7969669061156398088212) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 135805189808295) (lf 972891875701358672) (lf 135805189808295) (lf 135805189808295)) (lf 14362402902)))) (node (node (node (node (lf 286731) (lf 102263641604154) (lf 286731) (lf 286731)) (node (lf 1026919682631049378) (lf 1117012562409111616) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 48933703852041) (lf 81370840039444) (lf 48933703852041) (lf 48933703852041)) (lf 1630363545429098570)) (node (node (lf 1155211) (lf 1116978477548437532) (lf 1155211) (lf 1155211)) (node (lf 16040583343) (lf 7453115184498247565320) (lf 16040583343) (lf 16040583343)) (node (lf 14966972615) (lf 7010555464011580047382) (lf 14966972615) (lf 14966972615)) (lf 16577781975)) (node (node (lf 12013723795) (lf 125358016593996) (lf 12013723795) (lf 12013723795)) (node (lf 9076653869361651925158) (lf 6789194527430081380360) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 122610110881991) (lf 114356189265952) (lf 122610110881991) (lf 122610110881991)) (lf 3227943)) (node (node (lf 120407194820755) (lf 1053941277307781172) (lf 120407194820755) (lf 120407194820755)) (node (lf 13356277955) (lf 7969687071156861091852) (lf 13356277955) (lf 13356277955)) (node (lf 122610245099727) (lf 855785091249979448) (lf 122610245099727) (lf 122610245099727)) (lf 3359067))) (node (node (node (lf 1597579) (lf 1026938371845161046) (lf 1597579) (lf 1597579)) (node (lf 1035927981531652230) (lf 954873080621727816) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 972891882211803272) (lf 7010555462912068419604) (lf 972891882211803272) (lf 972891882211803272)) (lf 61030076833839)) (node (node (lf 253969) (lf 1053928083168247836) (lf 253969) (lf 253969)) (node (lf 1466419) (lf 666607518621007880) (lf 1466419) (lf 1466419)) (node (lf 114912724066449) (lf 891795196571336726) (lf 114912724066449) (lf 114912724066449)) (lf 991345)) (node (node (lf 117110136283269) (lf 131956831289446) (lf 117110136283269) (lf 117110136283269)) (node (lf 136351858475188) (lf 8781505937789120135176) (lf 136351858475188) (lf 136351858475188)) (node (lf 9076798002144061472918) (lf 7674701308757696561188) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 3473717)) (node (node (lf 10537361557) (lf 1116992771199598646) (lf 10537361557) (lf 10537361557)) (node (lf 97926681079912863791333380) (lf 6789149493632830849036) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15369789603) (lf 7969876249829001691198) (lf 15369789603) (lf 15369789603)) (lf 3342697))) (node (node (node (lf 9463472261) (lf 119857237147676) (lf 9463472261) (lf 9463472261)) (node (lf 26941055082509) (lf 1026932873683042380) (lf 26941055082509) (lf 26941055082509)) (node (lf 44535388921925) (lf 7969876226739257507860) (lf 44535388921925) (lf 44535388921925)) (lf 1080995317645164718)) (node (node (lf 1695879) (lf 117659958689846) (lf 1695879) (lf 1695879)) (node (lf 11363446580124630417428) (lf 8781325793804024987656) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 14698602707) (lf 7305739400187512029210) (lf 14698602707) (lf 14698602707)) (lf 3195149)) (node (node (lf 7896026205551422750854) (lf 954857684640202796) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 1532085) (lf 972852293282758664) (lf 1532085) (lf 1532085)) (node (lf 136903762043081) (lf 8191183122324250886182) (lf 136903762043081) (lf 136903762043081)) (lf 3342661)) (node (node (lf 12819095707) (lf 1035930175722225722) (lf 12819095707) (lf 12819095707)) (node (lf 98530627489893313900199942) (lf 855760901994168332) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 15369535652) (lf 7969930296323065118788) (lf 15369535652) (lf 15369535652)) (lf 3416479))) (node (node (node (lf 1122439) (lf 9150395794262824747036) (lf 1122439) (lf 1122439)) (node (lf 7449485359) (lf 8855491115348650704982) (lf 7449485359) (lf 7449485359)) (node (lf 5436465223) (lf 7969687076654419230742) (lf 5436465223) (lf 5436465223)) (lf 679987)) (node (node (lf 9731940489) (lf 15301640256) (lf 9731940489) (lf 9731940489)) (node (lf 93696104730989123407855638) (lf 74773770272776) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 119311307415701) (lf 891813885987192864) (lf 119311307415701) (lf 119311307415701)) (lf 3326231)) (node (node (lf 3825475593) (lf 918833285130879028) (lf 3825475593) (lf 3825475593)) (node (lf 105015911309471) (lf 7969660049559096819724) (lf 105015911309471) (lf 105015911309471)) (node (lf 122060489179290) (lf 972870984980430890) (lf 122060489179290) (lf 122060489179290)) (lf 3490125)) (node (node (lf 12013838499) (lf 954873077803057216) (lf 12013838499) (lf 12013838499)) (node (lf 48933166964805) (lf 7010456383720266088468) (lf 48933166964805) (lf 48933166964805)) (lf 1108012517094375590) (lf 1032203)))) (node (node (node (node (lf 548899) (lf 117656804573248) (lf 548899) (lf 548899)) (node (lf 1026919682631049348) (lf 1117018059967332416) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 114912455614661) (lf 7231862348601457147924) (lf 114912455614661) (lf 114912455614661)) (lf 129207851638955)) (node (node (lf 1155085) (lf 8486403079600620503068) (lf 1155085) (lf 1155085)) (node (lf 62126769446957) (lf 5682263782215928414216) (lf 62126769446957) (lf 62126769446957)) (node (lf 62127843418185) (lf 7231979443291280621590) (lf 62127843418185) (lf 62127843418185)) (lf 2039929)) (node (node (lf 7748434236364146507923) (lf 125358553464916) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 9076653868811560468630) (lf 7010591485112017682440) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 119311441649815) (lf 6789149506826970382372) (lf 119311441649815) (lf 119311441649815)) (lf 3162411)) (node (node (lf 8043492070650799079562) (lf 7527109351664846848054) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 13624729795) (lf 855760899175350284) (lf 13624729795) (lf 13624729795)) (node (lf 14899937488) (lf 7969876246530466807864) (lf 14899937488) (lf 14899937488)) (lf 3162463))) (node (node (node (lf 7158066364012550996100) (lf 1080992562489983082) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 90067113590792198824411146) (lf 8634112164368642523208) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 99740291179273090748661770) (lf 7231952420594004721684) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 110620845065368920025317422)) (node (node (lf 647215) (lf 125355869110316) (lf 647215) (lf 647215)) (node (lf 12282405043) (lf 6051207670890045292552) (lf 12282405043) (lf 12282405043)) (node (lf 16174948553) (lf 747682203089240090) (lf 16174948553) (lf 16174948553)) (lf 3187075)) (node (node (lf 954862087049461892) (lf 15704506474) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 1531963) (lf 8191237149027105013768) (lf 1531963) (lf 1531963)) (node (lf 5973401685) (lf 8781505953182282924068) (lf 5973401685) (lf 5973401685)) (lf 3359035)) (node (node (lf 1302559) (lf 7896125297933001785398) (lf 1302559) (lf 1302559)) (node (lf 125908377215173) (lf 7010555458514021908492) (lf 125908377215173) (lf 125908377215173)) (node (lf 15772442819) (lf 7969885257028256448574) (lf 15772442819) (lf 15772442819)) (lf 3244399))) (node (node (node (lf 10000375941) (lf 136349911810076) (lf 10000375941) (lf 10000375941)) (node (lf 11611234469) (lf 9150548947436481200212) (lf 11611234469) (lf 11611234469)) (node (lf 1495239061920104516) (lf 7969885233938512265236) (lf 1495239061920104516) (lf 1495239061920104516)) (lf 62129856913457)) (node (node (lf 7600842271574581133446) (lf 12214845494) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 12148170917) (lf 7969687068957837836296) (lf 12148170917) (lf 12148170917)) (node (lf 14698569875) (lf 7969885237237047148570) (lf 14698569875) (lf 14698569875)) (lf 3326221)) (node (node (lf 5972877333) (lf 94566456229932) (lf 5972877333) (lf 5972877333)) (node (lf 1482909) (lf 5682263784414951669772) (lf 1482909) (lf 1482909)) (node (lf 1117012018962530504) (lf 7305766428382346068006) (lf 1117012018962530504) (lf 1117012018962530504)) (lf 3260743)) (node (node (lf 14966841503) (lf 7822320309438543102010) (lf 14966841503) (lf 14966841503)) (node (lf 98531217821735768159698950) (lf 675621310113693716) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 57731273252903) (lf 8781560015069509140550) (lf 57731273252903) (lf 57731273252903)) (lf 954848891969896476))) (node (node (node (lf 1122313) (lf 7822239228152575868956) (lf 1122313) (lf 1122313)) (node (lf 4228243495) (lf 1117018060370149476) (lf 4228243495) (lf 4228243495)) (node (lf 6375989323) (lf 891795194289324054) (lf 6375989323) (lf 6375989323)) (lf 2023603)) (node (node (lf 14026940553) (lf 1032256) (lf 14026940553) (lf 14026940553)) (node (lf 105015777091735) (lf 6789149491433807593480) (lf 105015777091735) (lf 105015777091735)) (node (lf 117112082825364) (lf 972881979022753824) (lf 117112082825364) (lf 117112082825364)) (lf 3277083)) (node (node (lf 1269787) (lf 1116991671687970868) (lf 1269787) (lf 1269787)) (node (lf 105015844126878) (lf 675616912067182604) (lf 105015844126878) (lf 105015844126878)) (node (lf 52232909938767) (lf 7969822198936891752496) (lf 52232909938767) (lf 52232909938767)) (lf 3244369)) (node (node (lf 15235080355) (lf 1117002666804314176) (lf 15235080355) (lf 15235080355)) (node (lf 57729796874311) (lf 7969687075554907602964) (lf 57729796874311) (lf 57729796874311)) (lf 57731273498697) (lf 954857688062918700)))) (node (node (node (node (lf 1204357) (lf 131950455947328) (lf 1204357) (lf 1204357)) (node (lf 10847144912193109417990) (lf 128651317035072) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 114912455614601) (lf 738671709728833556) (lf 114912455614601) (lf 114912455614601)) (lf 129207784521898)) (node (node (lf 81000834017446539126980612) (lf 8486457122796149047324) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 132503030849709) (lf 6789068426640514777096) (lf 132503030849709) (lf 132503030849709)) (node (lf 12396716465226540187664) (lf 855766399552307222) (lf 12396716465226540187664) (lf 12396716465226540187664)) (lf 136905708208312)) (node (node (lf 3557007381) (lf 126458467762266) (lf 3557007381) (lf 3557007381)) (node (lf 4362543159) (lf 7969822176946659196936) (lf 4362543159) (lf 4362543159)) (node (lf 135804653068487) (lf 7969759141945038684196) (lf 135804653068487) (lf 135804653068487)) (lf 3178801)) (node (node (lf 1286173) (lf 8486340043499488362550) (lf 1286173) (lf 1286173)) (node (lf 15235375299) (lf 936825693675978764) (lf 15235375299) (lf 15235375299)) (node (lf 1769680) (lf 891813888269008952) (lf 1769680) (lf 1769680)) (lf 3342687))) (node (node (node (lf 2483101701) (lf 98966515908636) (lf 2483101701) (lf 2483101701)) (node (lf 8633859947400709554314) (lf 1053952272424058952) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 129207314784459) (lf 7231979442191768993812) (lf 129207314784459) (lf 129207314784459)) (lf 132507192090855)) (node (node (lf 1302673) (lf 100067638165556) (lf 1302673) (lf 1302673)) (node (lf 12550856883) (lf 7010438362724686807048) (lf 12550856883) (lf 12550856883)) (node (lf 1728595) (lf 891797393312579610) (lf 1728595) (lf 1728595)) (lf 3318163)) (node (node (lf 5838921751) (lf 810742495222071340) (lf 5838921751) (lf 5838921751)) (node (lf 12819325099) (lf 8191246156226359771144) (lf 12819325099) (lf 12819325099)) (node (lf 8120901717) (lf 6789194543922755797030) (lf 8120901717) (lf 8120901717)) (lf 3244351)) (node (node (lf 6375612447) (lf 1026920779055136822) (lf 6375612447) (lf 6375612447)) (node (lf 125908377182341) (lf 7231952416195958210572) (lf 125908377182341) (lf 125908377182341)) (node (lf 57731139018789) (lf 7969930293024530235454) (lf 57731139018789) (lf 57731139018789)) (lf 3342703))) (node (node (node (lf 13221666949) (lf 7822194192156302082076) (lf 13221666949) (lf 13221666949)) (node (lf 97318390243469) (lf 1026937271729553492) (lf 97318390243469) (lf 97318390243469)) (node (lf 114912724082829) (lf 7674755343157132083220) (lf 114912724082829) (lf 114912724082829)) (lf 132507191877809)) (node (node (lf 3288473613) (lf 119859250413626) (lf 3288473613) (lf 3288473613)) (node (lf 101716973625493) (lf 828737101985218568) (lf 101716973625493) (lf 101716973625493)) (node (lf 1531272257522516036) (lf 891802890870751264) (lf 1531272257522516036) (lf 1531272257522516036)) (lf 3260687)) (node (node (lf 3825393673) (lf 954857687458938924) (lf 3825393673) (lf 3825393673)) (node (lf 69823350956091) (lf 6272559594774731063308) (lf 69823350956091) (lf 69823350956091)) (node (lf 1558297154224275482) (lf 909818391173873702) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3457353)) (node (node (lf 4362346513) (lf 9150539925943575281722) (lf 4362346513) (lf 4362346513)) (node (lf 127008023109831) (lf 6789077440436839301140) (lf 127008023109831) (lf 127008023109831)) (node (lf 127008828350631) (lf 972886378143219782) (lf 127008828350631) (lf 127008828350631)) (lf 1080949681536499740))) (node (node (node (lf 900799099506311300) (lf 837755301054070812) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 11879702695) (lf 5534653800828964536328) (lf 11879702695) (lf 11879702695)) (node (lf 7449862223) (lf 6493992586751244533782) (lf 7449862223) (lf 7449862223)) (lf 135255098540210)) (node (node (lf 1543675923) (lf 119860189937736) (lf 1543675923) (lf 1543675923)) (node (lf 135802102669463) (lf 747672311913824264) (lf 135802102669463) (lf 135802102669463)) (node (lf 52232775720983) (lf 972885277557686304) (lf 52232775720983) (lf 52232775720983)) (lf 3473693)) (node (node (lf 50031738740763) (lf 8043735278220454035508) (lf 50031738740763) (lf 50031738740763)) (node (lf 35738356228129) (lf 7969669056758351577100) (lf 35738356228129) (lf 35738356228129)) (node (lf 12913288357382577569822) (lf 7969849220534656024624) (lf 12913288357382577569822) (lf 12913288357382577569822)) (lf 3375445)) (node (node (lf 55528894341157) (lf 1117004865827602496) (lf 55528894341157) (lf 55528894341157)) (node (lf 57729259986953) (lf 792714901499150356) (lf 57729259986953) (lf 57729259986953)) (lf 62129454227529) (lf 1053936879865249836))))))
set_option maxRecDepth 524288 in
private def p26478 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x3b9271bc0931c6d38e60498e389c57024c7154df580ea37d2221c095088502b604780ac8153023c054422980e608a2222c0950889112604a8448846301cc118422d80e608b2115c073045508be039822e848b024c122423d812608f211fc093047d090604982409be3024c6f842438126090a1f1c07507c5051e0388146829b01c40a6414f80e2053a041c06f0105029e04780a6814b023c05240ab811e02aa0a5c07102950526038814880ff01bc03f41978122065a0cac0910329066e048819a87cb01d41f243e780ea0f9a1f0c07507c13c16344869a9c2b0e5c70a4e0580a638126f6c0731bd93aee1478ea09cd701c47354eb38b6e00da739c54f1cc31a2c34d472184da03a41c082988e331c8438c45778af215dc739836a87d301d41f447438f3a1d0a387c27700d6070c75d870f1cc11c4e75987128e7f09dc0e183391cc20dac387c70f0f8e1cfa3b3c7450ecd1bc63e586f09e07021c06f824f008a026a35ec0190d7a1c4a780c1eb04213a7674e823a9dff01bc029807e8dbf1eec3cd857e81731b7c05c4e6d809e01bc7364e2780a6389a77ec0f90906035a77dc0f91df3121406b407b804e008403d4ef78e16027a439c87306c221ea042c05501093bd632c849a9de713ec2c04ef1896e19a2777c08b1d053bb63a886c29dd71bcc3a94ee989f6164a773c38d1d813a0674080b89dcb09c47304ee38ea61d8e3e687629dc3024c13e80d6888f025422346d980ce02e436c87cb0d8601e400382169dbf0a8406b45838d4e160a76ec30506f5112e04a844a926b24bc49a862d12753b6e32c849e9db301cc13f80d69daf101424c4ed5896219a2767c1c301123b3a769c4850b253b4627d8e829d9f040c766c2ed1d053b2e240859a9d9316f41084ec588da019c1c68ec49d8f019c762c3f907a11b7605c86dd0d8e01e2371c6e301713b0e353836a9d83183421d46bb80ce1aea75fc6c107a93af636c80b8842f085c10d4e739ce602e2463c35f118d3aee19c83669d730e0414e4e819d02087a739c6df0e831eec3a046b9803202e473986b88e3b1e7438e4eb78506194275ac07103aa144c0a4474d8f8e1d323adc7450eb53ace3ce86f88e171c2c05c4eb183da083236dc6db017139d619c80b91cea06026ffc0b9093e37fc36c4eaf85061982756c0f10545395608280711ca908de19c82368f9f01cc3e74eab839e0a041bb4ea9811608da751c06f1d4539163be87450dad1b5638e879d0da9260e16f83348d7f1afc3be48a186be3912436c8a11306048443648a1823e048c45046bd8f3a1af272bc0bf01963a1a3e7c27f1cad1b8637080b88f031f3c3c04ea785660b32752c2b306753a8e07a8e869d43121c06b4e6580e2074c7324e9f85be0832722c2b31c893a7605c8e730e311c5e3e587169d3716542964e998f8e1c3a363c7c70d8d3a0e03480b91d060502722c2cb1c8a0cea39bc7d10e6d1b3e3e686ce9d2f397c14d4e958f9a1c62740ce810e1d3a360358e8c9cff06e40d180b9013a1c2e36c87cb0d991b063ad86bf81721b0437146b78e161c4c35b86bf0d861d6473f47558dba02e235dc0b90db21b7435b86bb0d861d5473fce7f00f13a4e3e387549d231c4c3ce87589d1f122c2c94e8d83d2086a745c38d0a060f5a744c6cf0e431f343904e8780a201ea742c0950902035a374c7c70dd13a0e3748e818f8e1b72393c6bf0e4d39fe00483d08def1eec37b4e7d882e0f12734ce690e1539ee3e5870a8de71f3437947518f961d4273cc773093139de05c8e758de639ce3e686da9ce31bdc3dd8764833302440cc4e6f817e0a8a736c0ef00f539ae08281468dd71bac3dd87109cd31f2c3614e13812a384a733c6bf0e25399617b8146842f1c4c05c86bf0dc1083e1078021042d398e2128080833b02440ce4e6183d208620cec10d0339397e05c871f0f961b6272ec6a91179396e05f80c106f53966039828b1caf07ac1144e5583a6051a040c06f0101394e039828b03d608aa728c023006a083203ec05500f9393e048819c86eb123c2cb437386ea03441b94e4d81a60dda722ce450e6d392e0fa81f70cfd39260be81a89c8f07c401b47358fa21cd2722c7d10e55390e26184e085df04fc1774e418dfa1e0e3e487829c7f12c4330478f8fa21e3a71ec77f0f171f443c54e3b8dfa1cb63e4872c9c730a1c11e4e37850a08fa71ac6731c67154c34d4e318a6a38be26084de9c5b007c01983c29c5707b412b823c9c53148428d81169c4f01bc07a807a8a5f0e5c2974e25812a12241cb844a9c4704140984b479c462d1c1fb8b3c9c4738745a483fb1675388614d8e1f8e161f2c38f473b8f961cea70ec40d07ea2d0270dc07507c61a3c1f04e198eae385e3dd86ea81930324067803683e307bc0f8867e9c2b01d424483e09c27122c2254e118cc219a41418e0f8926035a706c06f00f51e5e3e587969c1704140994e0992aa0d444e94e078aaa1a82702c06f01ea01fa701c4991c031d446ffc7cb0ee537f6141864e8a5f025424484428a5314bc33a85289bef02541c88df69bf7120c03a8417071e0f8a6fcc06f0906107c1f1407d80de03dc211807c9bef117424084429beb120c20f83e09be7082c10280369be307cc11e45638866158a253c4a70972035a6f7c6790cea17bc2f4828d0451132e26584cd006d37b60f982850461) (q (ReplayFast.packedGroup 6 0x32ee04a808f0962119a403c5491cc11f6604a809119751f563ea8121023e201a3eac7d502461f625eacbd516aa068c5eb42ef8d0e0bba806c4c10a6e1382805c4e120130b347c2c7330f1132ee2648570972f11d47c24b85970a402460181a5172d2e165c28cba904f1aa4413469f8d161a7a5c6c1a703422e325f7cbc7034633c25c2cbef034e2e12804c1a103462d92803c1a517411b0636083cea00b0a140f9822a922f102c2df8900921b09fc80048fb922e24341d388fa83f307e40fd867ea007022c13486e0a00307ac1154fb99f720d640534ee388ea0e341eb8ee30875006603581e500313ffe23c838d0bb20f5a7fec5d907a93fee7e2844a9ff3023423b87a09fef09dc0e587549feb0c040a34ff38a3a0e641f44ff1839e0d240ca4fef8ada37da53dc49107cd288e13e825103da08f2510ca2314f61aac3568a2094f729ec3598a2494471abc35486b114453fb62d285c29fd711442278b669fd32dbc0b08b549fcf1a2c2a6869a9fcb11bc1fc8eed07a93f8e2ad84349fc3092c04d86d51d513f7e2f282309fbb024c14380d69fb7186c71240ff81fe040c5ab4fd980c200da7ebc5b31fab1a4433f4fd381860304326471984d20a6438c8ea89fa309a40f3824904713f3e23e85d307a13a26744829a9f9b0354061822b004201fa7e5c65905393f260e6810d029d3ef628786ff891e0f9a22dc4891f7906ae04c845b0dfe06aa156c5450a960f0a054c0f101510a9615680c105493f1e346869c9f8b133c2b6413b820e065209ac13b003e04d27e1c58708893f0626484f09f7f0a247154fbd872e0f8a7ddc72d1d4d0f262d782030b910f061e0802307913ee607980a89f6f0e441e14fb58d363ece33985c89f6316142cc4faf899213ca7d6c4c909ed3eae34983109f5312dc2cf43938cf217242e3806107260f0a7d3c4c709e53e9615b82e28e731e0c39c4fa38b5618627d0c5af006d3e7e14383769f3b1d2c3ba4edf8b5e16b401b429f853e3b7a7cdc12503553e6639b86fa9f2f16ac2e4433d85660cf27cac1ed047d20d624284bb01ad206e40d86ad10691bfe3b686fe9f2701ac3ac8e931cce1d54007821a9f23023423c87a09f1f007c1064f8d871e10641f04f8b80b6029a7c4c33906d50b7e16f805d04253e1e36787529f0b0e341ff8f8387a23bb677680789f0301a428187c31c3205027bfc1a701353df602080e5081601e27bdc5b10c312e7613683810dc21d0c1b34a8f951e2b9c06d8b9c951f038c06e8a8e8b1f163c7bcc4cf0ad53dde0e6810d03293c5e06180c11e2e3dd62d8864c9ee719542e986369ee3044c15c81949edf07340a34f6d899e16142b54f6b871e14847924f6981c2011c22a809e9ecf06540cc81150ad53d9621380829d67145c20e814b1ebe3c822dcc5b91d653d8e2ed85e10cfd3d8632f82a69ebf0bcc17f8f5d87360e6433f4e75811609cc73a4f5b86ae04ca74ec08b04e60ce474e4e699cd2086a7acc39507853d5e24183e29eab0a041514e919d2208727a9c48f07d13d4623887a09e9f0e3c28b8f209e9b1b2c7a5c77d093d3d260ea81469e8f007c7064f458b56171a7a1c35306ed3c4613881e9011601ac7884f4185060a8a79fc5a30b853cf62ac81869e770a040eb8efa9c1f075c7074f398c9e19342d8861e9e6f0e241e74f358c82035a799c4fb02913aee0e980711d753cc61ca83c69e5f086c00b83d09e5b124c78b4f2b86120c0433f4f2984d6175432b86369c1f0a3c7074f278b56187a748ce9107a93c9624783e09e47115404e4f2189060f8278fc0c1017e0dda78ec38f07853c6e01a83c49c4309ac2ea86571c42086a78cc50302813c463708e670e3a3c4278bc28f0c9d3c5616e832c9e270e3c1f44f11843208ec787c2e51e1b0cdc1bd4f0b8d8e01e235ac6b50e553c262eb8efd87120f4277bc28f1dcf124406b4ed7883e3bfa767ce990eed3b1e14783789d8303cc23180a89d7b0a6c35982989c170414705854502910e561ca83930cfd3ae60e287a09d3f01447064e8b82920c56349830e861b0c3433b83149d0f3a441e84e81810e3bda10bc06b042d39fe0358e809c3b037473f46b780da1ada39fc06b0e7d08de04582368fa3039c76b47cd88e2127a3e5c26d1d711f260468ec08f8f0234773458388fe160a3e2c2771d9d1f0e23b8e8a8f8301d477e47bf88de3b1a3dec05d1d3d1eee2078e1c80f3019c03c41818112060210cc06b0431027e043809e8473022c11c41838112060a0c3c089030d0f4e03683d287a301b41e8409b810e026a21bc08d086d0f3e03683ce87af01b41eb43d580da0f520c2c08903090876035821c844301ac110421b80d6086a10fc06b043d05060348140886b023421a4439811a10e204ec0870139028604380a08477022c11d443b811a10ea3dac0711d0d1e963e487a48f571f1c3d5478d8f8e1e323d0c7cb1d7900663e580188ec31f2c3da47478f961d82399c7470e651c063a387008f0f1e843c3476f8f421dba3d9c7c10f651db63e0876c8ebf1f043af47a78f821e9a35ac7d10d691ec63e887b08e8b1d143df47af8e8a1eba3cfc7450f3d1df63a2877c8e9f1d143a7479d8f3a1ef23d6c79d0f591e6e3dd879a8e0b1eec382474b8f9a1d2a384c7cd0e1119c63e286708d6b1f0c33840198d6a0062783c339038609cc1b34ee580d6) (ReplayFast.packedGroup 6 0x20e64008cfd00ea01bc0388837954a2f8c0ac8c06903b1e2439982d08813207458d84091b2120761fe83ef163120461fd84071661200640081ae901f203c6e584131b99203e2048c6c90070fcc1ff83fd1ba520062ba85988fe7009400d83550fe50f2e0f48216835f2ccc0d783cb07fa0ffc0388d110fff056465947fd87fa0ffc1fc8de687972ccc0d7807500e20f2c65681591a111fd61388e8c8f7b09743de43cb835e104c03a8071046b342c0ac8cae835f2ccc03a806f035e2d1c5a0807500de2d1c5a7807500de2d1c1fa8b48835f2ccc83c8c59166601d4038806f046a06bc1e583fb1586057457247dd86a206521e5c1af00e201bc566815d15dd0b7e5a083ef167106be03a806f167a2cd403780bd07d6033c25e82df152200a400d83c5169e0b740378aeb00e62bf403a8b3d0196175c1e5835106b206bc56b81a30fba41947828691065d0f2e0378aeb019a02f41e582a30fe90f2e039806f15fa01d459e85d701ba021c0388ac903760334013829304d6198c1e5824b161208f411f834306a618fc56b81a30fb90f2e32980650ffa3a5c84883ca85bf02f400d8fb8846b2ccc11a807500de0b7c1ddcb3516790b7e03a806f05be2cc42038b4085bf01bc1f783fb16710aae012801b026108d662c823505ba009400d80270f7a0b7c1ac83bb027108d659984b1019a02f411a82ab0feb01d403787fe846b316416e802500361fd41498c5916662cdc22e846307d60b7425882351002420419a4801819606bc06782350b2613b42b847ff962a2c441fd8b128feb0d4c09847f386b204c211ac0cf019a01bc01480250036009c1e3813906b208f479c8f270fe608d45448af3049a2c0a3f9c0cd01960ddc03788010fe61ffc40187f506be18945974235819a032c1bb806f101e20dc4088839103e08d41af8b06901f01bc14b880f104a207411a862516192cde0378075167e2d341fd8b509667316403a806f19462ccc2ca8b3f16a20fc467e8b36966731646518de1166642541f6806f19fa2ce284acc5919463784599806f16910f2e1e587f8966701bc1fb83f119fa2cca6f0cca318b201d40378b3b1bc2100c67e8b309bc3328c03780751681328e65183f30816101403a90950b2a378284ac07500e232ac0ac8d069947328c62c4d018822373267ec4ef20e5328e012801b194632962778c00994701d40388ca307f2328684a8ca099473294651815919f932962ca8ca502b23402845cb2307e22c6259acb3507e22d3a636c40b1bbd31a6634840f0822377a634cdd90826376a62ccc6900ea316462a807500de2a942088c5a98b331a40378075154a316462d84130b2a315a634d08b07f20ffc1fe8c6918ce1654636508b80de2ab4037908b21370fec557508b80de2aac2ca908b155142661f88b32a12f16a42e44e1d8cf219cc29645f1811238722f6c5f10ce617b265fc3fd1b3d2e265c48cbf034a2e6a5c4c1a703422e2284ac15919f5424e03a807118ee054c60350918d1e4192847c38d086942361a98e4e952f2b4454c8a7d03462a5a568d08d15060694568508d834e0684540508b80ea01bc55783f715493e0e00b80071f05422603a807100de2b341fb8ac2a10f01d40378aef07ee2b92842c5a30b8141d6038806f20e9420e7c3809ca1031a2c83fc07500e2131c2964f758bde3dd42f85079a0f201c40378aeb20fb2ad40b18adea0f301c40379079163e057455e507980e201bc0b9815b159141d65ef907520f241ee54f815b152941e6038806f02ce41de0a88abca0eb01c45ef806f156a2a640aa8adea0e7009400d8c0182660d5c09b4bdf980205bc0ac816517bd30068398c0102be2f5a839c15302d631ca415c82b0d5a204a838c2210dd60502405c80b06ae1f72837cac720db05445544aed80e201bc5658aed02a22ab25f2c15902ca2f92835c3ff196141a60918ea70e621e1c80650679f0a3a9a832c07500e6418e2d485eea0c338340108228a0bf185430b85e8a0bb09ac10b46b78d6e086a82dc24506a208fa82cc1cd20af145c0a4505587120fbc1e7505383ca414613c821aa09f13c409b503d89323c2e7858776809f013c81e4e6380aa398a826c49107c53b761458edca097030c0608650a0930e442214fe1820206940c145678ace393a37cce4b0451060619c824b0df2060400280131fc11be637c86f70e3a1b4c11b80070135411e2ad81869d87072c13d8ec29fc309a47f050458382040c0a0504380d20724370504184e2088281fc1ad027510f621e858ea07b03bc03f48058646230a0d7c1af02751ece2468611073e11123c9c7b30f251f5e0a483168fa720143e981230fad2016090811f100940ee26390398d2619fa336c0510101170e346869a859f0ea427387850f121e9c39985c30cda0b3a81bc5a50b8140d6267856b08b614c27dfc5ab1e4e3efc30c50338b52171a3b7c76f0f513ede2e485c700c23eda818c3b1077200da817c05b015940b657b8d4507e6351a815c0db00763a02734ce6900f140a604a80930ce6187a813c12120191a7e2a7869e8adf0254048856ea04b1a2434e5023871a1ae2810c54d0d3d407e256859e8ce319c480ec78709bd2fb66008bed03462d8a80dc7a70e5d406615882cca02f15147d350159ac6093c5d8501388f2404631d879d0dc1403e1268249176d39865d1824b1a45))) (q (ReplayFast.packedGroup 6 0xf3462b4fbb86323eea7f0c4b10b353f7e14486649f9704942738e4103513ee640e84e69f3b1aa45044f898512198a7c1c1f3050a09127c0c41d0bd93dfe08381389ee70a243264f6f8d5225e2791c0e72079060613681809ceb070c73a4e9d83863a72551c0e715451f7624687dc9cc3403c7304edd81da3f2a763c06b1fed3aa623885809d1b039c7f24e8183923e02738c2731f112c1e23e8f729477125451d480f808a2c1a3dec3ff0f79200e401880e9c6f07148234805865220126f8c47d1ff937860708f22846f09cc11b47cd81d61f323e5c0e90f951f1e23a87c68b07072c2c147c380da1f0a59ec1f516791f9e23687e69b23074456a47f980861fe2680c1d31db933f6086905899670a347ef4cad83ae3b1a653c0f31f71328e0868f6e8acf07442b34a81850e2a02650c2851be131b61c884f698d3176435b4c598182030c11f803508892e3e247850f1f1906360c6883096a307ac1144b4d824640325a3c6750d352cfe13f822e967b0bc41164b3783d608b210ecf8304392cd633e831296670e241e940ab81e602aa589c2490e411ade7c186b6962307a48204afd80ba04e2576c3ab1fd92aa655490071985180e2ff860295971a4c34883e494770fe44004623946e28ec3118a3e946f189c3128a368ffb1ff45a347bb8ffa2d243dd8b4e8ffb1ff46344ac18d2614841894ab79202180e301892a95670eac1d488f88acf04542b34aa3881e127a549c1e504ee086253fc1ed042120c6264856c905f074409d482d8cfe0e54405c5b5006d20261c78f208fcf0e2c22784348fbb18547fd47db83e638da35fc04d080616fc1d7464b821a3992324c5ed0bd20c2c347814e8687074c1bc42ab8c92035432542a984fe08aa0d8c05b014906be200845501c211bc1c481af1c0641520d7c40108aa011c0708537075a3e7424c413d871211bc22a80471ed23a04368813d1d260f3a067c0830102030c05ec02307c101962ec9050803701c43ee8065003602f41fe83ff196502f6038806f15920fec566401b80ca1f74067801b07fe01c40b28c7a803706bc2ca807100de01943ee80cf156a2b2c35f801b06860aa453f401b88f601c403780bd003620bc7dc81b11582113422f8ab307122b1408081a10ab610d47388182855301c40378065035e1f742ca8acb0d7e2ad406780cb004a010c06e8acd07e22b04154824706b20d441aa8f7f0fa6065436684e915661bc47f78fe10ab62b12154c06f00ca01c40398ab90fba175c23d80cd017a0aac55b81e5161a085c55d82790552197c56742ab90122a4a0d7c07100de01940d79089158d06be3ee806500e20fe48354065819e054c03280cf0fba01bc0a887e680cb2bf41f58aa315261f74067811900e601bc588815316260aac0328adb15d2175c80b85951062140c576406582a60fac15585530052006c03283c50b5241942e4869105b60cc2032c3eb02a60aac2e88119202e0fac0a982ab0aa60464039806f00ca2b6c574882f08ba16542588a8315ce2bb43ed84750f86072456e875b035d0aae014801b078e202c2d4906505561a642ab480b80e601bc589880b0bae2b6a405c82d024604844054b1380de2bba588c151019d2bf6067815115f92c360f2905c95fb1f741fc908695eb094c1514ad58ad2065a540c33f1c551f8610685cc86870224043808b019a032c0378025004e1f845408a87068608f41ac81948fc3022404680bd00de006c0d88fb908be2b523efcea90e3a400a3edc0cd019602f4037802505520d641308351032a2b443f087db0fbe140c3018b5095630fcc6e844d989b219fa551c0cf02a62a8a554c1a703422e3a551c0cf02ae033c037815115d52a4e067811920e920be05e801b08c63ee2400cab1080a102c6ed47dd819e20bc08c9093100106c606580bd004a006c0d887dd014920be4008165019d202600d802705b60832400c07500de033c572806f00ea01c43fdc15115851fe60d380dd01391fde33a84f28fcf2b8c03783f115dd06be043826b01be1b8a067c7e7019e01d403781af21162c6a0d7c7e7100201d403781af16222a92155c07500e61a3c2f741af835e200406787e705551ef61fb9098855701c403787bd05562b323dec06f07e22c4455142ab8a06033403780270fee0b6c3fd8aaf15260aac83987bd0fe60d4c2a28b15047a1fe41258b0a8ff70b6c00d802704c608323fbc5030aea01bc5578b3915ea173c16e90730fe615143fb880903fe20ba3fbc7f915fa15142e687f707521fea3f3caa908161f9c400807500e22c34589815919252c4e03a8c5b16230b74839855306692c3603a8d0a96131a3c2984b07849e027a558cd011b912aa603a80cf0fce01c465047e787fe0fcc06787e707e6033c1ff81591a0520e60ac8ca68fcf01c465340cf900206bc1f580710052006c41c80cf078613bc3f383ff15522fa23f3c06f07d600a400d83c309de01c454a8503055a1f9a067c80119fa033a35fc07100de06fc0e48ab4819f06bc41c86bf1612033c1ff8aa982b2303a067c1c9089a11ec06780cd00e601bc0328aa915362c1c557845d08c612c42eb8aa714fa2a643e1838d01ba1d4c74987630eaa10dc13c860b0c9a2ac2584c06f00e22a541ff8be88d7f20e403783f907ee2aba24ec6bf09392c1e043808d14fa11845534afd80ea01c433c86730a61) (q (ReplayFast.packedGroup 6 0x2f460f48e9c9757135c2b64a598b1a051429848ad866a22b2190c805064e0c82501ca030a7a2eaa501ca590a7228ba4f7c9ef0a7a2f424f7ca030a7227ba5e8c53713e12eae29b8a329463123c2164a2d945a14f429b8a30974f12c42cf49598a7e15044ac4a578d1e17aa516ca570a7228b25d2cfe71441149e2968f490a4d2bb67e1857094ef1ab44c84a73818202fc1bc4907871e0f922fec6010bfa241a52fc13f192927d6196869c859f048c167496794821ab44fa495592aa1ab44b34a4394861ab44fb4a55865a4082528c68d0271292e2aa8fa894931d8c3ba4a458d1204e251ac555203d1e4e06185928967006c40944a38966128c06b45638f26158a513c60f0f261582509c65d1d2d281e347867f101716cc40549fd80c20f1401a82108cdf19bc2af4805915e20144bb49fb87b210a24f9ce450931263e3a386cc8fbf09a43ef498d81da19641378e968d6b130c35a44e59f0a139222cc1ff11790c76158831d08b11ad6091853d20151a1e05c879b0af90e7e0ff82b1098a1a1c35a839e93170ea4522497d8d1a229e195869c895f0c8c45344a1894212ba4bac7930c1d25ce03a8ee68f530eac3d4497180ae04da4b7c28d0df11dae091876a8d0b171c030820c8ce31a14260867092cb13446f949638222052a4b0c4d10cfd257e81885c688b3048c22c495383d617ba4a8c48b0889253e2d485ca929b008401a83c2928316a47ea4321864222fa49fc3e10bd922be193832311e922b60a4830c858b0b141638036914f0c7446443a1874200da44cc391088922362f785eb111712441f0488387221122223c4c7088d218602b80a48a9312048078444888f152481e40ad84fe198a014c0290159101e019802302610636206840707f63722056c4470b3500a6056818d099242247f0802890b71a3c33f40299d96111401a8029004631b2416c69110591f8615f868d0cfd1ec635889848f5340dc80e87a88f4707fc4594447890212c422347838186035415140ad9fc202b43f084468ee31694835476f828e14c23b5d00909cd1da63d687588d47048c84887a8877b173c2e483bd1f411696757866889bf3adc33444bf8d220c4a056cfe1015911668048b4c873f0ac418d82ca8273155434d40ad86a604e405688a50d5a2212056c351127e04e422c80ad073d085618c869c815b1ab41a98351129e1da44fd8a07088a02640ff803500460e7405682150ada2eac1a086a517450e7e09c8351073e11641a98a4514ce257c52f809903fe297c52290790ed2111401a8023073a0e44056821520822e945d58ba714b20e9c27e8a2f0aaa2ea222cc9870d5a25c21cfc6971f3904e61a98139073e22bc356888c873f0d4449f835106a604e41c1839f08b210c425f84df0d5a222c2d281ff07561da457684450f4600d401183910f62085469d86a30c1d137e25f9079116222b43b481ff07561114576803500460e741c887a9042a410469c8d3b0f0e229c26084fd09bd12fe44c86ad1105116643086ad10b50e7e1a98ff6870721c4356886482730d4449f835107060e7c092819f086204e425f80990ed61ab422c8a128ed729cc22cc3ab08b112fe4b286ad12a504e61a8894d149604e4528439f931e1ab44ba438386a224fc1a8839f097e1ab41c18431128204940cf877101321dbc22c83a5142e1dac4f947718d5a27f409cc1ff21120d443b48445006a008c1ce8139042a15b460e83410d4a305225fc38308620d441cf8941024a067c84484bf01321dbc22c8a77074a28d43b5c4b71fd912fe83c8a55149e07fc3b48445006a008c1ce8391208204e410a8a49182e306460e83a909fa289c2aa8c1a87070d441cf843112822534092819f07061ab44a883ab21120d443b4844500460e741c881390ada31441a086a5187d0e0e8448351129a04940cf907912ce258c1d589570ed21114011839d072204e42b69041189a31440bb834112c213f461f83831f95116609284590ed61dc43c1870109ca3e6c25f895b82ee15b24a6c95b0d5a25324a0c6b10d523974500809914321dbe0ff83ab0edd0e7e1a8839f127f1e9422287e18902123433047a5806a008c3f0476981aa030c84c439f86a2067c83c843120aa25cc2d2896f075624fc04c84590ed61da43d287b10b82183c3108661090202ac25b844507820e7c5e88bd31ffa174c351898c927f2504356893e92df25f4356896e92e725cc356898aa13f03e4151509d896e19827c4cf89047d42661518fee8fc30e7c1c887e0a12b0164053508ba1163fde3588ff6a12703cc05350918f0e139a3b7caed0ede11622ddc39f0b75422e45886ad111d27fe4ff86ad14a93fbe2408feea113135c0c9856ca10f120422250818d1e17a283cc39709121112835c48d0ca117ee2fd892698db025401b813118d941960698378a0b3416435686a9141d416650886b114e13e7682c86ad1f39416650586b114cd415682a86b11edd41564c886ad12ed41460e78376a08f00cc0118136895f12bc06b50418a9a40f63458526a01f0e7c1c885c6a01b07ec0f685c8a00f0734086819694cb16a47fe4a6194c229927fec6890bd129863138a60947318943168a3894c718943168a628ffb134c33f47bb8ffa1eea7fbc6a911213fbe24686649f1309f47c44a3d8d5a1ac44f64a37946e28f262ec3cd18b93fb62aa85969fcb) (ReplayFast.packedGroup 6 0x32d601d86091ac232563d786ca972733ac0ac8c9097230ffc40046b9972232d40d28bfa82f711d4811417982f205ec35c4af38bae2d0a544c1a517252a1e5c48c94950b2a1c5798a8504922a22579c24b049a2bca775c5950cd1357e5ad85bf16cd2c0e26385450a592bc674983d08fe31d6c6af47e58fe21ab43f247c38f863bac71b4a87950e2bc41278b02a21715c483d856a9e4f024c04a8f268b2f152c2c285969f1709ac10d47498ea21d22231c4631f154426451812310dd397e0768e5ea20f1a4418b4a278866289a882c50f1c290e761ce8565089520be2b8882f0ad53c6e0108f1aa0ef081c84b4fa7a0ee00da74ec50d0df1274619c84790c1a3a740ef89d09baf131c7d384f100be388a65cd0170a8a017c2784bb98b622ee25c1cdd71706069465c4ebd849e037c74c87231d79042e083810b0ad9379631f8f7a9baf069c5c14b81834e06845c04dd59b0e175c6a14c4d8cea31324e7ca1d139e0d944d64c6988fa31a26b0c0db00f1357e0de80eb0dc535761448244997b120c1f34b999732357c6ea85d91bc92e665cc8d5d0ba635825ccc5d70baa375a5c3cb87034a06845cc4b87970e069c65e4c95992a2da25f5cbeb16b9440e011807ea2032dbc5fb81a3181943fe5f881a31809325660381a317e52fae5f581a317f92e565b38b5d16d211f40f2838907de3a1a5c1cb9503422e0a26ec3ef09ba224a564c1e10e0a1c9255ecc95157a05740ad8b1e957b325455e8173159132560b8816f02b2325217ec22f04560bf472550fd805e0f1287dc1f9047943e60e783491ecd43de2459048a1eb057454a44cda02e16540ea84f3099a0522879c1f91c7143c60ac8be8a1df0f1401981309133120444c4be382b22f8a876c01f21d90cee15a833aa0f707440ca4bdd83aa053255dc16720f52a765ee8abb153941ee5ef907a9cbf09bc72f8edc8e33079c1248718a1db00cc1e24d5782a2056c5b142eb85d6351c1768d8685d70bac1748d56a1d7015403e807f084a167a874c4550ff21afc3a7c74f0dad3d9607b8f64a1cf07cc1428228a1cb041472b8146a1c72d4402980c11c19402e086900aa1c312241cb83e8a1bf175482987150f5e181286ecf9307a2436e00890d9802e085a86bc39112a1435623f863ca1a704140a550d1851a08ba867c1d3029940660929018a19b11b424d50cb844a0832864c5b10bd515ee2bd80b8a18f17642ea8d9e9deb03b477a46dd835a065a129c0670db900a630a802905121854129824080530d3c01450c5889e1afa77cc0f700de075c77c50c381260a1406b50c188ea0e341e74417882e3daa6c8c10d1b213c660e48f189ee718547b9445f81e6120422f80a70046110a5eec16502b22f723c0c5ab0c351d763c0875ca17f039403c50bd81b62e5a85dce3b035142e630a8444a16f130428250b582a6054457750b3851242c60fc905a9527179463646bd83ca1af45494edd84de3b72738c1c31ce1203e06f880e827b01a409e5013811a404a5cec1bd17393a1e2ec8e8700c942be258863f088942b602f8e2d026539060ee8e40a157014403f50a98b2a1a6a853c0831fa942960928ea6a147017c1e150a19c9238ec7534e41898604842708e411c91137e26f8660a133016c02f81b4a123024404a85708777200c1dd508988ee156c84750779a72397217cc2f90cfd41ae33a8677022d412e2d683b50b8d060606f81809f873f0c2e74abb82ca054455d50418cf619cc188503d8bc619fa81cc1d706ed163e2b585710b1e074406b4fef8d2217ba7e2c05f026d3e161618e4e9e933d2451249618d26258268fcd1f1279199632190370cc935962c28fc49ac72f7c56f9077153d34967c286a91a3f1ab447a4bb98c7e186a5d9c7830ccd1ff634787fc976339846b18bb1049e34725d5c0951fdd2ea65d48d65177209346924ba9975209241278bb297532ea41258d1e92870d841af8942876716b41d985c68317062c5d54a57899e40e249fca57127d1e963d28444a06f09f4141861aa03b0154040500b839a052215ec5ab057940266b88bbd049e34a215ec5c91fee0af2737c0d11cdd3d0678f8f549bc3412c7a04685808e37820f7c67b03de1a127c7c0311f1d3fde03085c69fdf0e4401b4fed87223fbc22146b585661ad27eacfd515573034555815917cd3f567e58ac902ca31e27e5c15102a62baa7e1c3c30b5a172211cc60d04713e861ce84429f370c4c18781d3029125967738e5d12c91e4e05f87929f0b24f4688c6b111ed2d3e14786508fff34443ff8b4e9e9327b41ae89c29dcf0adc81c4e8b9d160c32765c4d703162bb42b5856d088a062c0644ec1831215b24d7c6911a7219fa4d0c9a1135d26561af899499b7235c472835d11ed231e66d88c711913ade088867e9d5f0fdc2088b1a8a23142428881f09cbb1a4c3fe42bd8b56187c75885c885770aec15e80369a730b0469c4de980b63b026e4c5190a1a19fa402c3250d52201269dcdeb1b861a9c6f44d39858600da66dc36106ca2362636c28d0455274e6b78dc30672336a4d7c9d306ca26ba628c69309a60b0c33f4c4d8cfa0c3a192cc4d064a24f2626ca25064e25e2192c3251189266e1af83611335307619188c493932c5c61a816519d5269e4e48365134d26861b0835f134112be25788bf063e230260bc109021619fa5e9c2c3061d)))) (q (q (ReplayFast.packedGroup 6 0x11bc23e8b6d16ea383c3d984b51e2d273665189c196ae26fe0dc8b58935709ec23983e107c613ec29085d116e21a9c0e5863b1d521e6c3dc499f8fca195432b8b6d16c20a043e0499d8bb20e2423e83d68e431c841c081bd1591255e5c18bec91bb24641af88dc9297273c4f4835d138125264df8a1906ba279a4a3c94713560d944e6494786c20d7c4ce4945939e0d841af899e8a2b1454285867e9287250c4a2894906ca255a4a1c943128e0d744a54af58a36147c7254ae995d22bac678815f18f12ba683e816102ea31ca56cc9a11e912b460b0816d02e22f5a563c021157702fc7064a2b945609341248b7c94572de41258c7e94132824447812512ed2836292867e8abb13142ae4a0b9416317c2298b6c941711542278b6a93cb0ce411d49e193c2346c1368d1c93c309a41398d2293b3039c785889a93af11bc1fa849e937b008c1f149b7889e226c306889f8eea1d8c21b489b889e4332438c2790db121ae34488018c7e43223d1c89f024621aa107c123024221c20f7c1ef041d1ae649986ad11e1137608981948037006c8548234873f08ac18b42e981ee42aa00dc39f046a121400d86750cee19cc344868d0d1640a42888801097612c42ca88350d4207540eb81d10b12137430f834d21ee110c0198023194e0ba416e904e85d306d403f86b9150e2aa403f8a0313ae0ba4401909a89bb08d4339851109762bd426e46b9912a3f5226ec2350ce6144425886b90d1a1a246f69029003620d40e881d703aa165425d88010d160e7c33186150f4606d426e81fd1f2e26dc8538895937a226c29e8894937b14e429b8892936f2aa45438b85078226dc0b48121170e055c1f78c7b0b7e28aa4dbcbd517d6057428082ed18122d646028453136d13768148235003619cc288883503a21e8c25886b90b2a075425d868910021a2c1cf89bd09b9275e0b68ad089bb3e5c1e084dd1906306c0a88ce089bb13740ae816917b126f677f8fd51377280c35689ee8d73329c12d8021047a0d4c05544dd836a337466f8bfb0d7213724cac361132926ce4dd89e106ba282a485c9e5137a0d7450647a3846a1654350868d1e291cbe46087a311dd0e7e7198553046a40a400d86730a2220d42c484b10d121a2c346867509e237dc30f84f109e6017c35082dd073e0d6412b8f9721dd0e7e27884f305ba04646fb83a306320af41cf890b0e5e26c635688ee8e5f1cbc35688c08e5f0ac4166872f0f4e1ab447887a31e7d242e35688c8873f24cc47b88d7125a168c49288c5123a0e7c45e482b91ce1ab44854511a06e190c33142e995522e141748365136614dc4d842e993b214dc4eb4235846a242c356823511cd0a865ef8d6315762a640aa8ab4846b19a46578dd90cc219a431f8801046a20ac2a986610c7e200411a8ac705420fdc1ff866910562ba4174869902b62c72174c6610c7e200411a851105d2075c56382a107fe0fdc59486690b4a32bc59e8afb0bae0bb45748ad913821ab44d64ad98cd21694330863f167a229c18b82c31f8a41b2174cfe70b4a198432086690c7e200411a882b195e440400d82e8958f1444330863f100208d456c83ff07ee2b1a56cc5110cc218fc400823518ce0fe456645118cd2198431f8801046a20ac65791010c82169400d81d50a260ba665580d68543006c33086690c7e200411a882b195e440463383f915de0ba45968e0f054203c453985530d1a144434e42e98cc218fc400823518ce0fe465786691056169456c82ed05d22bfc83a8b2295b3198431f8801046a319c1fc8aef15b2056c5914ad98cd2198431f8801046a20ac34c801b0c821694657910118ce0fe457781bb01d611bc83a8aff19622b640e8855301ae0a7c07885118a22017c0a88aae996309dc04487c5079a39fa633c01b0cc219a431f8801046a20ac65791011692343c6338e1103aa05646584c678cd2198431f8801046a20ac7de8699195e343c15080f10aa6144402f816518cd32ae65587929f7b343c0b78da4995f198431f8801046a41cc3de8c5b1ba20fcc5a44c5b87f20fb459c482b8f7603d403f805510560fec1f883f71b9d20ae4158dd107de379a415c3ed07ea374a400cfbd0dfe147c34d42359056006c33086410b4a19a483987bb168220048808d0b046a0a7c62d816f1b3d316e2a9910101ae03c434c8511003e017c75a8c5b216a32ba288d10f1f2e44441e182db041a0af4288843f0f2544461ca82d51ca1443e1e083c70722119a880c01d005e3c9c2a983c6846b20ac8398b4103aa08d283acb3d09d20bf2839cac30cd120ae3348ac31055376607a80849a0f100c6ec4ac381ea020a415c6610c8219a43f287bb10562cec5728403166232ac7f385530b2607545618e6f06b20d540a88135154932ae33086410cd2006c2a98589053e38440788cab087e1ecc62a4cab88ce0f047cb8fbf069e0af262acfb7078120ae208882b1a0d2cf64868f97167a08c40108035078d2cf6346869d04562cf40108f309057154c7f38411100205bc6cd86991056229c0b2815918aa32ac02f8105026d20ae5ee81591955006e415801b06321a842a9907320e9216e263885a98030a8c33144e1898604842704aa9955244024bac5511f511f663ec802b003a30022aec43312ea1572886c0c701764432609c24d0496304a886c3550545408e33b867b0bd1) (q (ReplayFast.packedGroup 6 0x3b6210ec3ff0bae08723abc48b16e1112607a827f045638343488b5516b21c245b980230072014c02a8d5f21920bd45b290cd16ce2dcc5b6840316b203ac03480f501063afc2108b6908de0e2463f87530eae3a4c3a5879b19620ebc5af844d1416417c4a8844916e21564281857ca19b2d647b28deca1932d546ab8b5880f701f45ac80f904fe2dcc18282fb16ca2d8c1bf807b045643240298d5f129e23ba864c0f91c1942ae1148031029542a6237803f08223024365877d01ce196c24f50a78caa2dca84dd0c516e5423620f91031bf141f61768ee50e2a1d6c2808b32a0eb107c5b6507196b6357c86f4fd187d6102c1f1838f16cd3bde3f285d70baa2da477b8b7481ff174407f8b6d050a2d7c13f8b61051a2dd4034826720061e747e8863b2053195c5b94fd18d4e2dc42ca8ebf9bda2d6207fc28516be022c13f8b61051a2dd4034826701aa034407684730cb21b8c36d87450de618dc31d860d0d4e2dac5b885930ab215a45ab80ff1d2f0ce40c343dd96ea196423980ed0ba2099c06a84fb07b20f745aa8069038e26ac5ae82850bbe2d7c801879d0c6e18ec30686a716d62dc42c28fda9357071c03482ed001a1d547418e9900260882006c00d001e41c21eec3dd13553a3627d85d107d60f645b4806d1d7d31ce133827f05022d745b281e905da2a8e11086eb20891c260dd81bd0d8b2d541828b648403022c2f28b6900da2dcc06c80c3017e030405d820114fa03dc6878b6d16b22d84237865d04d2092474b829b037e1ca45b8877d18e6275c5b7420183ce07f42f28b6916e6174406c80c3007e0ffc03c8b970d861b143648b6b0e2e2a8c384872716c209a41248fd104020a6c3058d5f0cba0e445b6845d08892a8e07c8b6d154611bc2398b690bca2dd2551cb5901f22db406c80bf007e17440458aa316d23a3427d902904e609d45b28b750bba178c836907382b22d52836c305029e413e0878eb6a053019c0ac87a116aa06e40de8b5716ca0c147e44aa396b203e45b680d9018600fc033808b0bca2dd45b98275082205643d08c0916aa06fc76b85d103fa1b0c36486cb1cf61eb43be902916ba17945ba8b73082219543028aa31abe3e345b7502983ce09c410d4fd982b229f27e7c0f51f7b29f47a5c15916b13d261728a729e2f056478ac14716a93c2e145803102263c2c33f8e5d0d1e08c2785c031051617741154edd87fe2dca325cb730cba0a4c06c849507d603ec6fa842116aa2dbc325817316c5192e17b864b21ce05345ab8b5d011206e4035826b1bfe3b5e2908b709bff11c46ff4e8796da03dc20e8b3d96b229f40b88b6e894f129c59e847316d92cf613783eb094e2db432c849f167a18da734c5710b2537d65ac84211bdb05745b74dd98c1609126c8c5d516e5346e5618b609a1f01bc07a80d699bf0fe41fe8b6d0b2a2dba66ec1bd04da1e82658c08b04e61d52657cf5d1be932ae1cb8df499070e547ec4c7f87a23f3c2e885d716ea2d7403d8c6c98e706dc0dd81b916aa2d5c289810d0291319e1828b5c98bf07540a44bed87da2d9c02a8bec95eb175c5b948b783d62d6c0fa807a8b972d7c5ad8b6104ca092445b41f5804200d40fb81f518be07cc5af81fd018603dc07a8b6104ca092457a841b16e6172c6af88b695eb00d41f08af50b39317e210851507c2030c03f4bdf88f62f7c5b84c0981ce01e23b4c76907a12fee076865d093d2b26124829a8ed31da4302498d87d60fdc4c6439d89160e724c6ce1516d11ede1c6838b16d22d9c20d80848f5f01ac37182170ece005c21d43cb81160f2a1b1c0f706c60fac77f436396f22dcc32b827908fa17645fd87b70c6e182c31d872301ee01bc14990dd053a06dc1b18b65131a1ebc5b88e87090a0e347ee8ac916d52fee2ec847d1d263a641e8801700c92fb61f580809133117444c4ac996c22d7c13881e90bb2086c74c872316e6195c5648b650f962d62564c47d15922dc45ac8bd781d206fc1204ac997ae2b245ac4bdf88ea11bc5b58b6d012a3be25ebc5d7011611f45ea8b7981d22d622b3c56716be1fd438a87450c6e182c3068b6b0ad238922b3c2870692159c5ac81bb16aa14847bb8fc906120d6487d4635815e17543fa87150e8a18d4305860d16d62de4712498d88fe2ca412047af8cae17543f2826b00d6078c007800703d22d7c143823f048a091c1a4829b16ae1c8c363807914fa1ebc5b8847f038a2f523d7c2871df22db423989bf131918d632b85d504d63ca431a847f16e2075c3d781e916be0a1c5eb821f17b30b941bc47af8cae1754135821b0e2a3a643d787230c0e1ac414e4bd78e2a1ebc35486068483195c2ea826b17aa022c044800f16be2d5c710821b06920a1c123871504821d14305863697ab09ac10b8b0d03d22d6c5408b5e90e31754001887096f32d640dc81bf16f12e0e24480750cae17541358fdd16be07a43fa8e210e2a39ec12487450d862d6c31b860b20f211745b38f7d1dae29f25bec1cb03862de65b8856916ad2cf63ce877a965306fc5ac40038006003c7344aff811a11b436c4afb838e2d54290900a959306dc0dd81b916aa28665ab810d0ad242346c849e796e61eae4f38edd0cb203b41fb846f0f561ddc24f47ab8cb2174c1fb87ab0d62181a4f3c3f70cb203b42378f4b0e510fee0e9814d0a262dbc1fd8b72939f) (ReplayFast.packedGroup 6 0x2db43ee823f045e2d740db845d0db11f760758b58847f174438b8b69045e2d7406980d1195e29f46fc841b16e62d9c2ea8b75158e1c5c5b481f716da08bc5ae806b036e08fc87084fb0fba02e43d0879b0ee61264226852f0ab216442be8b708fbb1c5c5b48397045e2d7413b827116ca2d7c0e781d70fb908fe0fb8b6d045e2d7403581b701a22dac505838b09321ddc3ba87730e9a1d8c3d090c5086e09c41358b5b0c162d7c5b081ed04a208fa6fcc71716d2034c05f910307c532be2e8871716d206dc0698df9195e0f8c22d838f16d62d9c046804104a537e6117845d16b932be2e88f4f0e2e2da41178b5d036e034c068841916e62d9c4f2804116ea094c563c08b011a2d7c5b586150ca11c5e1178b5d0e2e2d540e98b6504ee07dc5b68b5901d632bc53e83f908de2b1c35b4caf995e1da26abc3ed1e6d32be0fb8b6d08de1c5c5aa81cd16ae02240db822f16ba01ac5ac80eb03a62d9413b87551d2607545b880d301a20fac6ff865317062dbc27e83d51be217443278b748e2f07dc5b6846f045e2d7403581b708462dbc5ac80eb0e2e140c5b881d703a22d945ab827701121d54749815914fa1da45c1c3eb084a2dcc7848b668e2f07dc5b68b5901d611bc1178b5d00d606dc05f815914fa1c5c5b281cf16ae02245638b830eaa3a4c1ea83eb01052e0e56381f716da2d6423780eb02b229f42118b6f045e2d74069827904e209ac5ba8b5f16c22e0c1f5842507aa2d9c74987770932127c50586531ee52e0e5ac8159158629f2563c22f15ea2d7238bc1f716da2d6423780eb045e2d7413b8af51355108e0ae8b5883ef2d645638b6f03ee05745aa41f78e2e2d840fb8a7d08462dcc1178b5d017e074c7138b6516b6383413b81e5004632bc10d4ac78e2e2d840fb8a7d084e2b0a211c7150eb62e0c5b981f714fa08bc5ae83eb084e107c2118b6f16d22d9c2eb8b3309fa14045638b708e2f2dcc0fb8a7d16b208bc5ae81b704d603a45c183eb084e107c2118b6f16d22d9c2eb838921ba1c5c23d871516e21d6c0ea83d30a022d52657c5d10bae37e45b44b8383ee1da453e4ac783aa2d523b4c0bf010507de5b981f7055b038c5ac41f7855a08bc5ae81b703ee2da42eb83ff21ba117613b876916c907de1178b5d10a22dc415681b708ba2dac0468ac703ee3d3c5ba876916ca3b1c74c8b8316aa145c5ac888b02de00cc7598b62970709dc1768e7f043217440098ed114f5117622e8ac7883a3d3a4f2c27910e111761cb822f16ba214406980d108b6385470d85d108ba2d9c020840b00f21b0c73d87f516be196c7128ffb099e06440fcc1f90489196e2d886150bd5117670a845b08ba41e480b85b118a90ab606980bf13ca2dd44288b7108f611dc5b48b6b072e0ab41f5840b08b62d9c22e90af09790ab64f28b75016221445b8847b16d2196c361847716d60e5c03c8f4f0072010420e8b671c2a117415649e588fe43dc5b881d51fd11c5e05b822f16ba175c23d821f16e207540eb8b5505da2d9232dce7b0de202dc1178b5d0cb617443fa821b16be078c009873b036e034c06881cd03aa2d5c5b8847716d60e5c30a824508960cdc79e465b8e2e1da45b2865b16e221460ea873a8ed3074c39dd07316b1196e05b822f16ba034c2ba847716d6116c1cb90e1083a3fa40e68b571ff61f743058b5f03d227921b4c26f170508be05f80d106d22d641178a7d10a2051417d8b631c1a008411585d1017e383402a8b6701060fac029817316de3d948308b6d16d22dcc23783891abe196c3b4422f86d22d6406881f71e9e05bc5ba8b6305f608bc85585e31d390da6887885121022dd405f8b7306d22da42e98ac722010da65b9885116b242045ba8b5500d2034445b822b08921a442ef8b610cae355c5ba826f16b203a417281b701a60bd41788b651eba19fc1c087cb0e3e1cec7c8836916d61a9c5b8851b0aca32bc1f0852f083611a2887d08116ea07dc53e508196aa02fc0689081045608a454985d116d23ef4880cb7316aa3834224808316b2014c02a8b6107d605745b38d5f16de3d941c48b6d0cba11bc3b45081817e00847068b5920e629f2830c0d3017e108405ec0bd00fd214605f80d120c1076e5b780bf01a23d3c53e8b591c1a05740b9802116aa2d8c0ed8b5d05f608a20edcb6f1e9e29f45ac815d16aa07345ab8089036a02fc706805316b601540db827703ca2dcc6af9081042e076c428894f10a542067a78a7d017e2dcc04185750bae2da420f859c9e9f2dbc7a5c17116b107de5b98b5902de05c45b18b6f21ee18840688f4f16ba3d2c5aa82fb045208bc85581f70a2e420287bc47d08fe11cc23c8b6916e22db45b5841d22093d3e13c81b71e962d545ac80e310e20fac1ff840b08222da45b38f4f16d93ca628183d49def00445af83d70ba240125c1c657053918d6172822881cb01d43f280d71fba099c145828116be2d745b0808b03d23bdc10d80e520ba1c5431a874508223ca45b6860d17062daa073c46b09062db420880e7093d3f3e0738252804f07cc5af84fb006a00b4013827516ea3f3c7078b710a062da42f290df89220fa27e7c2691f9e2d82866c1d3029d31fe3f28c7f16ca417c5af807b14fa439c864c30505ea2d540af8b6280f707cc873807b089131fe136827b18fd417e134827518ff2d845ba80f9090e))) (q (q (ReplayFast.packedGroup 6 0x2c60868b5703860c145ae80b7004a00ac01880b316ea0c2c06c87dd01ae2db4241848509022da45b88b6b0bb21a9c2ad80b10f721d9486a87c70943182c82d8b5e81631f745b6848516e212045b5855b01621b7a185cb75021a2d5c0e1830516ba01ac04480b706161c6c05c87550f363a4c3a184fb09422da44ce8df116ce0fac80e8edd14f9128627d810d16ae070c0198025005602cc2908b710d4e160c75485590ab62db45b58f57094214ba3a1c10d16ae022405b81c3060a2d74035871b0dc21e74733874316e23644353830516ba02dc01880b321aa182c82d8b5f16220b940a647438e3600cc7a98b6917ba0c145ae85d9021a2d5c04480b703860b9473f471b821e043423f847d08f22dc45b48b6b1c524382185c0b306161a3c348814c861717445ba810d16ae070c1828b5d00d6044408780b7006219fc2d8905b16be07a419c830b047618345b583cb06ff043c0868033004a00ac059846b08fe11cc23e844516e22db45b484a11c523c82185c089016e03f438d8e950dee1b6c0c3847d08f215645b48e2516d50c160868b570112044408780b710a20b94185830505f619fc5b28b63038627345b4806d1bf23a742d88b750fb63e0c23e8b5f0672238437087431e0e0dfc5ac48e19f062d7c012802b016603643ee80d716da12045b5860d11c12736428810f02220c2c33f80310bbe08aa2f3c5df0bce19fa323c43b066e3762138ce9d16ea11f42e8808916e60ffc4e686ba816f099c0188271016e08a2100cb6d01ee3ef205bcd0116ea32cc5b4820104e202dc07e802b01660b941618e190ba217743238e9d16e6397408884d716aa164c5b88f191d021bbc5b5875b0c2a3ca45af83f71bda2db270cc27104ce37e6018822a9a030804138826700621884784827104ce00c4114820104ea2d7c30b827b16ca1884659827104ce00c418385e9045532ce10082711a022dac6598b7504f638645b24cb3806600c465985e50c220b0c6fc4e1984ce09c40188229005634045b58489036e09c418282f505413406100827104ce00c42188d01058638645b283051da23c267bd822a9da300cc2f290df09a63c2c08b4e1985860804138803304f609cc5ba8b5f0bca184c6fcce5d21bd3406138826710a300c4114420184e208045ba827516be3e0c13d8df8840309c413380fd006208042438491092612345b68b6916e22dac680823105ca3acc4288b550a063c6470c90c090a300c413882671a0208c4088830b060a2d9485988509d670fe45f68a7c8fb70b0c08683050fb53406100849116d212345b5838d09262dc42438b6d04e202dc07e8033003e009401585d116e60fdc1e887530de6340419b82c51c6e3a7408a8b569a0308042e8848d16d6124c5b8849116d209c413380fd006202cc1228b5f04e62d941bd8d0105ca37fe7408b54840309c41338025005600c405980d71bfe09145af826904e62d845b28d0f14fa08ac1008b5b21921f3a6ffc02b04ce00941388033003e00c41628dff1d4308ac74ec5dd207937fe019833704e2099c07e80b30222135c08a84d316aa112c5ab8b6b0ca217442f28b690f86164c5b847db86a21f6c1a6427196ba09dc5b2826701660ddc1388b5f04ee37e619f8b649bdb417c1388b5c94173c3471b434385ee099c1a1498d891a18447fd489f8166052238bc473092a2dac50587170c1a0e2c44f4221837e37fa073c5d504f2086c38a877d01cd07ce01880b31e2a11cc3ee85b50ba2188401a806918ce08845ae827f03e6179c37c8b5f16e6022c13a86550dc21e843ce87730c6e182c3068b6b09123f6c22284cf089a263424d422198ce00b40598221011602345af8b6b04fa1224657cd0f1f79088613c806908e61f740f180b30eaa3a6411082ed16ca0a041bc4c6783762d62551c2790a0617645514b0d80d201ac6338b54958f11cc23e847916da2da45b580950f8121461398b5e8ed32da43b485d316e51da65b4838908de0fac1e88e930eee429c3e6442b96ce2da41c4846f00da02541f587dd0166122c3b48b7516b210ac03780f51a1e3b64770828116ba2d7c5b285d9037a2bc4658442b892a10aa3b4c48b092a02cc1418d0f08551d2e5fd8b728e2f1f7424a8b6b14161b66236849888bb124405982830fca343a211c26b01d206ec0f2821b0e1a1c44733874b0f36108c5b8847120860f2c0468b5f16d6185470a8e2509f615642be44238922143c8828b8f07c22dac5b38387213508fe147823981660de2117c2831d4107de13a823883b703dc04141b78166099c1378d0f16c102f67338b10816702f453e80b307d61da205ec0b303ee2db42088b72816707dc5b680b308e22dc405e885114f902f60fb8b6d016611b45b5847116e21c5c5b480bd16de108488240bd83ee2db4059847116e207542118b54816707dc5b687dd047e2d6422e8a7d017a2d940e98b55016607dc5b687dd0e2e2da41178b5d036e02fc0ae8b6f08423bfc5618b5b161a2d8205ec1f716da1f7411f845d14fa2d6438b8b6901a602fc36c8b5503b6108428b80bc83b707540ed8b708db308bc5ae81f716da1f7413b871716d226ac27d90611bd902ce0fb8b6d0fba1c5c5b4822f16ba034c046808901662dac5ab8397039a073c0e88b5516ca2dc44d584fb09fe0f842108b6e88bb2d6422e808916ae0734839445d83ee) (ReplayFast.packedGroup 6 0xd341388b6306fa2362138c10d16ae043c08880b700620bec138822c867f005c0608f46860b085c00b810d16ae022405b830516e211fc6c88b5900d62de4370872707962d7c143833f16c90dfe4f28b72860b2de405b8033003e00c4182847308fa11e438d8b6d16d22dac2e885211e42105c65583eb16ce29f45b986571efa41c436487270f5a0a6c30282471d910c160358b79042e04345ab8089016e1b84393830516ca2d6419fd0290f950c165bc824116e5085e08689c082ff02cc058c0e516e5005e5ac801716d210e45b5817f16ea00ac01280b3067e035c06c8033042e02c423f8473158e0dfc5b88b6d16c2182c29084a71e41085e0bf8b75060a36445ae40b1821a2d5c0dc830516ba05fc5ba8d91060a2d74035810d16ae022405b802b004a02cc19f80d701b21b843ce80b90dee005c5b4843916d605fc5ba80b116ca03f40198e7f05ca0dec19b81870ab2112c3058637133e2dca00bc43916d605fc5ba802b004a02cc19f80d701b202c45b2830516ba01ac0868b570112044405b80fd0066176423e8b59037202e437083fb1cfe3e4c10b86f70f3a2dc442882e5002e182c1eb863d0af23c340c3443982fe2dd423c802b004a02cc19f80d701b202c45b2830516ba01ac0868b570112043c05b80fd08722da429181431c520dec5b88337038a39dc71b452388722da40bf8b7508f210c4015802501660cfc06b80d901622d941828b5d021a2d5c08880b701fa00cc1f485d10a4a39a45b8443982fe2dd41828b5d0bb215ca0bfc02b004a02cc19f80d701b202c45b2830516ba01ac0868b570112044408780b70066191c305864d16d61b7c21c87430cfe184c1bc8b5f05ca050c0f48ee50e1a3a6474a87630eaa08ec0bf8522887302cc058843916c91b7e059810f022202c45b286470c9a2dac2e88f630ae62da2326c611087219fa323c02b004a02cc19f80d701b202c45b2830516ba0444087810d016e00cc5a7864d0ba23d8c3298b6916e615cc5b58851088a113425a8cad16da0b9423783f709363b3c10f457380560094059833f01ae03640588b65060a2d740868b57016e03f423a852516e226fc1fdc0891cfe437417283fa8a4b01ac04481c51cfe02e417286f71415148e30585b10876437c1c68b6888730c241bc43c58d5615fa19fc30516ba148c19f8b5f021a2d5c088843916d2123c244849116e215cc5b58b75038a156c30683c5124110e62928b6d060a2d74291833f16be11ac0588b6500d604345ab8089016e03f4059843916ea124c2468b7116d6071405c86e10dee399c71b8f0f1dc910e60f4846b021a2d5c05b801f00ca176438a83cb0eb6071421c8b71071a122c5b545258a460cfc5af846b018602c45b2830516ba04345ab80b70056120c75d848516d22dd45b885d9038a0f2a291c305021a04443ee830b16da1214240857316ae1f745b6848116d612145b8855b09062dd42f68b5d0fba2db42418b690bb2247a19fc10d16ae26fc23580b116ca0c145ae806b021a2d5c04480b701721b8437186f70f3a1d9c2508b750a4612242408b6916da0cfc3058b0716e50cfe018833f048910e623580c307a21efc21c4523821a2d5c04480b708d60c145ae806b01721bdc371876709422dd43aa8e93018603f400f803116d60f1412283371c6e2dc4247848516d22db42ec838d1d8a0f4421cca7d07d601fa1e2cb6b16ea11ac04480b700d61b8c3b387551d261b843ce860b1f460f142ad8b71091e12145b48b6d0bb20e3431b83d1092e10da1e2c46b0066007c21d8439071a0e2c2268b6916ce0f1420d84191679128623580fd00621244249848d16d22dc45b5855b1c6e0e3432340b1860a2d74035810d16ae022405b80fd0062070c058830b0dbe1bdc291846b0922124c24686e316d22dc45b587670ab638dc1c68339094210ea291c6df0dee02c4185810d16ae070c1828b5d0112044408780b7006202cc29285d11ec62da43dc8b5f20b6148c305861516e22dac23d855b0f5d1ee60e180b701fa00cc0f4833907961fd40c384750e1a15645b58e950896182c11d4523a0b6184c30a867f0ae2148a292c02b004a02cc06b86df0dee02c4185810d16ae070c1828b5d0222043c07e803300621d0c29287b916d61f6c82d8e1316be156474b47b9806602c4292872516d20c2c0868b57011202dc0e1830516ba01ac08781110056009405980d70e861b8c3b3838d0ca201ac059860b08761564291867f0c261ee2291c5230b251496058830b021a2d5c04480b703860c145ae806b0066043c088802b004a02cc06b87430dc61d9c36f86f701fa00c45b888e116d6156c71b833916be416c309860b0cfe10ec1c68b690a4a437a470cb570fb621462b6844a8fb701ac30586150f732f445af47438e862dc423d847716d22dac3b2d0df131a28323a1c72516d211bc5b684bb0c9d1c9629090de8dbf02c4185810d16ae070c1828b5d00d60224088810f016e00cc012802b016602e423580d70e862dc436f846f08da2da45b585211ec6438236fc033021e0444058810d16ae070c04480b7060a2d74035830b017200ac01280b308d6035c3a18b710e4a1c440188b6d1df62d645b08381053a194c36f8b6908ea2dac32785d10fea2d7c30a905a8e8711c423d8b690dbf3d8c743904c8617009401580b301b21f7406b848716d9)) (q (ReplayFast.packedGroup 6 0x1bbc3ad810d1d06022c046801116be2dac1eb83490ba23e0c1188617060e19fa086c031021908b60068b5d00622d94116823f16f22d8413f810d821a1744115423f96ca08fc1be8b6901fa005c5aa822d1e321bbc3ad86e9001a2d740e4850300ca2d5c0898069016e00c47418cb100222d7c1eb82850ba208041188b751f561a9c419423f86fa2da407e801716aa08b478c86ef0eb61ba40068b5d0392140c03480b7047e3a0c6588ef6847f01945ab811516f22d8413f82fd0ba20432116c00d16ba0c145b08b7905ca005c5aa81c906fa15d40328b57022a00c41168229161203fa006c01716aa0034176833f16c900361548b6106fa2da411f8b750bb20c2c00b8b550392140c05b80fd021a0034741433f85522d841be8b69047e2dd42ec830b01662f62185c37d16d2005c5aa80fd04fa0a045af8b6505da0cfc78c423f85522d84141823f040301945ab80330062022c0468b5f04022daa11fc2a916c20a0c185801716aa07241be8b690a0602dc07e8e8305ca0bb411f8b6489432dbc5c1808086f718546ae42a996f2005c5aa81c906fa2da428180b704e32bd405c4201891a18541228193089502e67c990db07ad01961be8b69002e2d5403480b70112070405c8b5d05522d841388b790ba201945b8850308f61b8c3ad90d907ad01961008b6500560aa401282710172005c0bb906b06fa2da4032847516d6273c2f7406584022d9401582a916c2019401280b316f2128406b801716aa0704044817700d202dc07e8033003e1b6c37984d305ca0dec19b82c5030e045c2ac852489a7022405c8b5d002e2d540e082a916c22de413885d1016e39fa100c2a916c202e45ae801716aa0bb410042a985522dd400b8b55005602cc141830b195e12861548b75002e2d540e0808906fa2da403480b708d6123424984870dc62dac5b88b6d0eb60e342818eb3079d09c600b8b5501722d7413882ed16ca0b945b08065047109c65b0806506fa2da400b8b5504022d941388bdf1f7909c65b0820116ca2de41548b75002e2d540e0808906fa2da405b80fd1d06140c2808b7116de3bac796420180ca2de41548b7501722d7400b8b55038202241be8b6900d202dc012802b006202cc10086db0f8a148c13886f30ec613ec2818b5f066e2dc4250824501ae182c30a8b6b071a10ec253c5590f2508061be8b69002e2d54012802b01660802032cb7905522dd405c8b5d002e05dc8358b5503820df45b480b701fa02cc06a828f05122d945af82ed06720194291818708f611bc2ac8b7116da164c2698e9a855302e45ae801716aa07041be8b69016e176423e82a90c262d845bc857305da129c5b2461385520df45b480b916ba176400b8b5504fa0a045af8b6503d231cc1768aa30a0215cc5b88b6f0c0b1f742ca8b6c85530df45b480b916ba176400b8b5501fa009401580b30552181406c87dd021a035c5b682ed090a12045b28b7116d63c343e14605802e2d5405c8b5d0ae60bb45b282a9047115ce1be8b6908fa005c5aa81c1016e022405c8b5d0bb239fa154c37d16d211f405c8b5d0bb2005c5aa81c1011202dc1728e7f021b0df45b4801716aa03f4012802b016603643ee80d716da12142408b711d022daa05cc031017204345bc82a916c104360bb80b90ae600c43028285051609fc5af8b6516c204342914605817237e22b9c37d16d2005c012802b006202cc235847d08f62dd45b8828d0462035c161811709ae1496269879284e3005c5aa808900d209c2291c01716aa0224034833904e32e745ac40b982ee0df45b4801716aa009401580b30a460a3405c820188d611bc10080d68173005c1be81770a460a3418585dd16aa07040448b6900d202dc07e8033003e00940158031016602e470b82711e3241145b884fb0926164c26b89af0451148e83590230bd219e408b44a785020a1c5b08b5f16f20f2a1bec01716aa007c1be8a7d087337d40404417802e2d54012802b01663cec07c8b651db20bb45ae43fb884216721bec0170e75001e85f8007043102c60588b74869b000c73f433f8dd62c42182c27f04e300c431a4217891e12245b8855b16d50446741810d85ca08b2032c6f51d3207a41768218802f02dc07e8033021a043c0888b570112005c10b806516ea0a0c1478289051a2d845b28b5f16ba2de419c806b04e20c145b4872516e21d945b58e3708ee39da182c01700ca2dd41468b5d060a0a245af81e9016e2bd410d4305802e01945ba828d16ba01ac0868b57051e2d941448b5f067207a41418b6116f2085c06a8089016e03f4019870d1d323a5437987550476061c23a860b060909c600b806516ea0a345ae828916be07a41418b6116f20a3c5b280d5021a2d5c088810f016e17447b18b690f721c4c10d4065802e09c45b0827d04fe2d7c5ae833f0e1a01942e887f480cb0cfc386801704e22d8413f8b5d04fa2d7c0f4834d00ca2da21a6c01704e22d8413f8b5d021a2d5c1408b6504fa2d7c19c810f069a035401983e91c522dc45b986a70baa27a219fc10d16ae005c1388b6105022d9413e8b5f067209fc5ae81e9042e035405b80fd00663a54379823b030e182c30683058ab2112c5b54271802e0354088810f006600c41828b5d04e22da42f383e9028608b2138c10d16ae005c1828b5d05162d941428b5f06722de419f8a7d021e) (ReplayFast.packedGroup 6 0x14c0f580370b6617a4324869116aa1f3c8738e5903762d845af8b6516f232c203dc62103be17b410f8b6908fa2dcc0db8b6d00fa2d9c1f8838907a23a4c07b806d16b201bc059894f03ee01ec87390c316c212a45bc86570fd61c24137875483ef2dcc0db8b6d00fa357c5ad821f03be2da423e8b6707e20e241e887531d2a03dc3f280b316be172c0f38ed904fe12042548b6b054e091c0fb421f836e076c5b641b783be2da45b987ab16c22b0c0db8b6f03be2da45b987ab16c20fdc32a87dd16b210945b381410ed23a4c5b88777085609020dbc23f1036077c5b48b7307ee19543ee847d00da1f944eb87770efa3a4c1e883d5071a13f42808b6b16e22d5410f848b036e1b8a11fc1df16d22dcc3d58b6101ea0fdc32a87dd08fa18843f280b30bda3b6411f828516ce10945b789d70eee3a4c1e883d5071a13f43ab8b6a850b077c5b486210bda08fc5b987e501661eac5b080f51db20fdc32a87dd16b205043b48e9316e21ddc245824191362daa11fcb730f56346a0efc1df091e120c2cd41df8fca02cc0ef8b5d047e2d8407a8ed8847f077c5ae88b716b208fc5b8824116ca06f41c082a916da11cc14242a981ee107c041428596e6195c149862116da199c3f587e91cbd09065b98657052618843f28b5905163be41148b6d0cce1c2417a8b0d08e6090211fcb730cae0a4c3f281b70c422d6403780b308fe06fc11f8b650516035c11480f705ea2c345b6866704832d8c3f583851cbd08fe23f86a70f9618ec3b0871e83bf2dcc3f281b716b2077c5b881bf04822d941428b6116f2195c11f87ca850b077c5b8824116ca1a9c5ac81bf08fe1f940db806f016603d47708b5f0fea0f2c38887150fba1e6c3a28b6d21aa18345b58ef31955090623f8b730fca2d640598bd716c20a0468741df96e61f940db8b590166077c05a81bd03722d945ab899f0acd077e5b987e5036e2d640ef8b6116f2195c11f87cb016e2d945aa824121ee3afa11fc06b0fca01bc00687230e3e3a647c8821b20a62dac0f18b5b072e014c01b41df8fca06dc03780b301ea3b846878b5f05021fd45b287110e821e6c0ef82ed00ca2d520efc7f50e221d04386876301ea0034059828503be1cfc11f836a83bf1fd43868e9503d22d641af823b0c62077c1e54285801a02cc3878367047f2d5c19b8e4f0ab215a45b584790f6e1f2205bcb7916b2003414e87cb070a02dc5b2423984d611bc1fb85d717f61ddc7498e991e5d08be24682831a1d08b6006889e843f2d6405981bf037228645b8420180a602020a0c46f07da3bf208ac46f17da1d2a088cb6916ba09ac3ee846b13ce2dd42498b711d662ca457a90dc821b07240e586c481ff3d3403c40fd801a02cc5ac8f17017b05bc5b182fb20e502e60de8b58816f39945b1400784d6003405986c71d32001c7f482e5028d02be1568a7c80cb00340598149028e13ec29082e516e21a9c76185830e7e0cdc2ac8e4f16ad00960df8ff8802f03e4117400d8066005c5aa837d16d201945ab800d08d611ec23a846f16e22dac5b6856908862d6425681db1fb100365ac80af004a2dd4100800d16e2043407f8b5d06fa2da400b8b5500d202dc00f81bb02b21d5453e815d1d261282012c37d16d203fc5ae85d9001a2dc4057810d004a005c5aa80b718ce02e2057c02501fe2d741be8b69002e2d5405b8111015e04545ba85d913562d94140828716c22d7c4f387f516da1c543ad8fff133a2dac6fb8b66815f035401280ff16ba00345b8837d16d2005c5aa80fd015e1f745bc8b6d16c2105c141827d02822dd45af86ed0bb202f208ac02501fe2d7400b8b55016e03f4147828916ca2d7c0e382ed1ddd044601280ff16ba00345b8806516ae005c5aa80b701fa15a45b5808d022204545ba828f16ca071c7664115822201945ab800d16e215a45b58559004a03fc5ae837d16d2005c5aa80b70bb226ac7718b650c1a0a1c5af411181aa00940068b71002e2d5407e80af0fba2de45b68b61082e0a0c13e814116ea2d7c3738763045900960068b7106fa2da400b8b550a022dbc302801716aa319c07f8b5d06fa2da40888b65004a0a04143828f16c22d7c5ba808b03d2176482e4025804a0b94088823916c900961be8b6909f603fc0128b5c82230df45b4801716aa13ec07f8b5d05da0096088802516ea080457a80b701fe39fc5ae4025822203fc5ae837d16d202dc2ec8e7f001a2dc40328b57004a00ac059808d16d6122c2b4879301ad04460068b7100ca2d5c05980d5022202345b585690b25044607f8b5d002e2d5403480b70eaa3a640888b7505123b945af411186fa2da405b85d9043d03fe5ac811502220a145af808b016e09fc5b08b79002e2d541458b65038e007c0ac80ff14fa3a340404111801a2dc408a828516be0a345ba808b016e09fc5b08b79002e2d54034828b16ca071c3718767045a035407e803101663ba4088422d80ca2d5c1be8b690ab215a43e38b6a822b08b400b8b55022a2dd411f8fbc822b01945ab8115022600c4750423f86fa2da400b803104522dcc22487ab16c108b60068b71002e2d54012802b01662db42428b5901ae03dc7ec410d804a00ac05980d90fba035c2428b6c801b00c40068b5d045a0a2c31a800d16ba08b4145801716aa07241be8b690a0601945ab8115022602dc07e80311e32))))) (q (q (q (ReplayFast.packedGroup 6 0x9e400b8ee101ae2d7c057828101161fd45b287111d321d043cd80e700ca2d547f481c705da43dc1a640e7804e29f4205841316ce2dbc5c790f71d8e2dc2064c0b7000a2dd43f2802714fa02cc76c846b01922da481180ff16da12042428c7f16d62dc408687cf16b60ab4073410d804e29f404683ff021a0ab435d40ff804e29f41ff87e5001a1f740738b5b0f9e07ac3488c8316ce0504020875b0d963022064c46b04fe1f9400680b30f820f6c5b680ff0072032411281f281ff009c53e827f0fca02cc3e08b6d082219543ee80fe816f009c53e80b7022b03f45ae41119c9608aa073c02714fa00fc5cb8b6b090242a45b640b7800a2dd43f2802714fa02cc13c80171dc2035c5af80af05021fd45b287111cf61d043cd86c3016e2da423e807a816f009c53e8fd1004e29f403c804100ca2d9c7f4838f08320f8a00bc2790fca009c53e80b301aa11ac00b807b16d21f04247848916da2dc45b5865508222bfc07381c5039607a45ab8b6516be0d2451181e516b501ee1ff86b6802f009c05740058fca009c53e80b3002e0a0c5b680d70fba11ac248848d16d22dac76287591cce00145cb803f16b6243403d8b5c800b02cc3f2801716da009c53e848d16d612445b48ec50eb61b2c3ac8e6709262dc423584110fba01ec5ae85e31812009c53e800d000a010401f8b6716b61f3c0f58c8305ca0c0c6ff407b804e29f400680b3043a0b9478b8b58804f077c2e8802700f607d45b0407b804e077c2e880b716d201ec5ba8b730fca01bc00680b302222db4243807d01ae2d9c1468289051e0fc41c48b5d16be2d947b287f516de1c5483e875b16aa3ccc1e94111804e077c2e880b716d201ec5ba8b730fca01bc059846f07ee1974088828d01ae123408a8b6b0eee0e34578402783be01ec5ba81f716ba178c2ee8b7301ea2d8407b8b6d0cba02dc5b483f708de17445ac80b3004e2d545fd87770ef63a4c39383d50f9613ec8368b64804f07dc5ae8b7301ea2d8407b8b6d0cba02dc5b483f708de03640ef85d100da2d64037800d03762fec3bb877b0ee63a4c39383d102820f543e58011071a2d9c5b287a116d601540138baa83ef02dc5b4821f16e5077e05b8b6916e6077c5ae81f7043f03d407b8b6104722db20fbc0b716d22dcc0ef8b5d0bae01ec5ba87e516b201bc05981f702222d8400b8283045e2db406b8b6b08de0fdc249838d16e20f4470087cc82232d7405b807b16ea1f9403780b3043e035c243811116d9087e5b980b716d2175c03d8b7516b20a241478b5f16ca1fd470f87ca83ef02dc5b48b7303be2d742eb807b16ea1f94037800d016607d45b0865d16da121c03e80d716ce0a2414783f116be2d947b287f516de1c5483e875b16aa3ccc59941f5816e2da403d8b7516e61f9403780b3002e08bc5b68b6b0fba11bc1fb838d07a23a4c3bb849921d63faa0efc07b16ea2d6414690d1200a31b4800870916be00845ad8e0d011602dc5b4806d16e6036407a80f716c22db4134824908de284a05bc07b16ea077c0fb80b716b6087c5ae81f518d9087e5b9807b16ea11745b081df01ee2db432e80b716b62d6410f877b0e4e1f2c5b287771d3209ac0f28f49043102de0fb8b7300f62dd422e8b6103be03dc5b6865d0182014c8008b5d04d6087c3bd8727016e10e45aa421f83ee2dcc03d8b7508ba2d840ef80f716da19745bc849116b2087c1f190df07d637d43e6821b9dae2d520fbcb7300f62dd422e8b6103be03dc5b6865d16f21f94037800d0ba217945ae826b03ee1c8c3948e990efa086c0f181e516b6014c01b821f871e0e5c5b38b6b0806226a0fbc1f716be01ec5ba845d16c22dcc2f28b5d04d617842e881df01ee2db432e8b790fca2d6400680b30f960a7405b829b16ca0e145aa82470c962d8c10f8b5b08463afa10fc06f00a607b4758803705aa3d720fbc07b16ea11745b08b730bca2d7413585d103be03dc5b6865d16f21fd474c8723159202dc5ad8b5500a610e20efc07b16ea11745b0849116e61f945ac806f0166035c133828d05120a3c5ae8b5f16ca07a40ef85d104363a643918b130f962d6c32e90751dfd077e5ac807b16ea0a3c5b281bd05122d7c045845d16c22dcc1468b5d00d6099c5bc81b716da19743e587230e3e3a643d08ee508da11c41768b6b16e22d541cb872480f72dcc3f2806f001a01ec2e885d50ba62d745b4900516be06dc5b687dd08e619540fb8b5b00a607ac800803701820e1c1c7839703be2d9c5b583eb136d07de5b9807b0ba62da42ea8b5d0ba207dc06081f5045507de5b9807b0ba2174c5b481b716da195423987dd0baa2d748028b5f04ea1f9405981df07d6106c5b3849f0e2e1dec24487271db22b245b041df80fe3f344de41b781ee423203dc1df036e2db403e8f6516de01ec0fb8b9516b507de0db8b6d03be2da423e8b7300fa2d9c1f8838907a21d64733821f00f62d7407b806f01660d8c5b081f70fea2d7a0fbcee104fa094425482a680f701ec40d821f03be2da423e8b73036e2db403e8b6707e20e241e8875b01ee01b43f28b59016640145af8275047e1c243718b7916c23b6413f890d095208ac0fb83c9054d08fe8028b5f167e2cdc5b0826516b6092445c407b83be2da423e8b73036e2db403e8b6707e20e241e88e9300da18843f28b5900de003405985ed00f6) (q (ReplayFast.packedGroup 6 0xdf609281a8846b08d426f436b94e205f4458436997262c5a1b3ce8b028d0d8e2c88ec0848b16c42da8244869b09941a88d5c8687150429d853f145109e613c8a2b16f50cfe7c78afc866f017c2778e2d026d0c2e188831305160442183cce3190a056457b430582fa07741ae8e491f320cea181c5530d410bd621985630c1d04562d18114855b0adc4b242a988de126a14ec047075a1d3c04e429b8a26402a148c12d09de0e82144c28f03ae3d0a142c15902ba2a42141c67b05860b044af427d823e048c442423b832a066c0e8856a845b08b411d890e84f3025c5158c7d049e3232138cf5d07c109060108031026508fe0188035129a0ef41e3423b91f608b41d28900845f017c798422d956623ea10fca450cd908763d18121023e260210dc1251f7108661ae836513f1085e074838106721c62108c481088507de23b8fe282f702340bd4197820e065a0fac0572125029e02b80a683e73d741f241e9933626a20efc1df0be617e448041df920617fc49341c78bee24a20e2c031003e08420c3cf9700c23d120bfc6431e6904561d585c0821b0d3c78f40ff88d2119c1c8844a81fb03f444e811f12fd03f6090812310d1005e00b8bbb175a09245da40e7895a11a2072c2bf1f0902e633a867d062102d62db8960816701cc00240b1957a2ba2057c12520ce139a03dc0f30149019609a8d62804f041c36e4017802e359c1268d26802f093c1258d20801b0a0c7b0400981d63d42003c27f0545000e0018064800b07ac6414003804e29f408a8003000a2d6407c8b6d045a13ec0138a7d02e22dbc28b851316d22dc423781bf000e05bc13b8b6306862d92002c22d000a2da428b8b6f004e3d2c53e4005804e29f45b0800516ba08b427d800916e2144c7a7400984d611ec5948007800603641384005804e29f400680b3002e051a001c00d016600245b48003000e123c5b881c916aa0524001800916d2001c2478b71039200145aa40078006001c6338b54800f001c116400f871e0f82003c00f16ca000c03d800916d201d40138a7d016600145aa81c103922d5c5b880911c1e02c2002c0b516da01ec0048b69015e2d74002802714fa145c5b7840f000e1ddc3a5400f800600245b481c70396086a001c0b516da01ec0048b6900ea00140578b5d04d6009c53e8b79001a02cc07e8b5f00062d9c02084050192094c361808d001e39ec5b5821909120b947ee80e6800703f45af8093016a2db403d800916d201d400280af16ba09ac0138a7d16f2019c059838f01721d540468b6b09123f7406b8b6505122dd407285d107ba000c1f58e1481cb02bc5ae8d91103502e607e8b5f012602d45b6800916d201d400280b301ca02e41f18fdd01ae0f845b2828907b902e60728e9900f600245b48005015e2d745bc848916d6023407f83e50ba202e45ea8b6481ff009c53e8067000a2de403d80af16ba09ac0048b6909122dac04686db0de6035407e8b5f016613ec07f8b6506f23e7c1728337069208645ab8013042e061a07fc005015e2d741358b79004e29f4033807b00122da42448b6b011a1b8c3cf848f16e212445ba86a70b0103f605a8b6d00f600245b48005015e2d74135802714fa2de403380b3011607a41e590030eaa174438e879d0d8e03245b3838f01ca116c82683e316d62dd406a860d0cb2397c11d863906be3c445b240e5804e29f400280af16ba02d45b686c701922d9c0048b6907d6106400340c98082101460440b580f600245b48075000a02bc5ae826b004e29f45bc80670166120c05a8b730fca035c1448b5f011603243aa83cb0d8e17447be8dfb16cd032605a800916d201d424180b30fca035c1478b650396070c5b88afb16ad02d605a8b72817301ec00280af16ba09ac5bc800d016639fc17280c8816b02d45b5808d16ea00245b4848300f600140578b5d04d6009c53e8b7900ce02cc32b85d501ca2d9405c90131f2239fc1b0871f06d102e605c8b64816b2dd403d800916d200140578b5d04d6009c53e8b79016a2d9407e90e108b60fac20e8b731fd221c429081cb16e103f605780b300122da403a8e85000a0a4c5ba80b505222d9403d8b5d004e29f45bc800d0ba203f41f58f8107b23fa40a7837f0d222df432d8e2481fb02bc0048b69000a2dd405a8b6500f62d74135802714fa2de470a84fb13562d5428b852116de2dc40e58b73082621c205ac00916d2120c03d802702fe29f203dc06500122da403a802714fa00140578b5d001a02cc0a3814905ca147428b852116de2dc4238847f08ee2db45ba8b6b16e61f941cb8e8508260a245af8ee51cf61b0c85f8f7d00722d9c69c882d1bf5002600680b300f602d4004407b804e29f40028b79015e2d741358af500f62dca004c0651e66019403880fd08ea11ec5b5800916e103f600280af16ba09ac5bc8270801303f45b6802714fa02cc7428cdf000a02bc5ae826b004e29f45bc8c6916ea2dcc14485d716be1fd438a8e7b0eb61b0c1e98009217d03f600280af16ba09ac0138a7d16f20fe42378af50d6d00165b0800516e5039e5b280c985da3c5205ec041080a276205bc3f9181100160138a7d000a0452057c02701fa29f2002c0050fca02cc2ea85d716ea2da41418972800b0014038806596aa009c7de4017817a2d62002c00516ea1f940138a7d016602dc0648b5d0bda) (ReplayFast.packedGroup 6 0x229429f88b0842f077410b853f14e20a144c84217930e085c52e420f841e229408f8986853f05e41ac83550b1d07667f381d885031ab40bc4233826a122409841d986a228f40bc417b8d2605ea0bcc17906423f9c457417986a20a0419081d9055e0d541ac8525009214cc7f39017023217042448247059a1cac39b81790466223c14f8a0e84670b3439587370f1e1aa44488a1102fa0cf42cc859f046615d46fb85610abe187c3358a1f0c1a289c51084b114010abe15782b1056640ec4c9429f944a05f475289a118a204c20eccfe703b20bb414080490a6619cc83f8fe7053e2882176c2811fce28840ec80490a6619cc83f90170912131c176429fa02e12241ac83551c4619cc02485330b82131c2958e1d0b1a162c6fd829f0cd10c861aa8fe71ede25da176c80b020a14ac70e858d0b16176c29d428ba12e16a41da8c1708550a06024853305021662142c17d214a38ec1be4281809214941ac835506a2091c2ba8281140a14fc7f38a0e85030a047f38f9c85030a042c1889085030a04142853f1fce3822142c4c302fa157c3c887950e5a1c047f386a90b2215cc0b98e488503130c10789d512f214fc0be8a250abe40847dd879084ef01d421684b2842f05f42d941d9904e208a0e0c6b1107505ee29680b90516105a0bcce090d52275208dc6ad06d5042643980fd8ace22441b2887480930d641aa83270092122480b85c10262041408380fd18de167c03e8ad702b2330a07ec359048e0d5429283270706012480b87f3202e12240988109020a00ac2e084c70b32167c2c68df700fa118c07e851f1bf6305c2d483d7089a128c133811b18f234345758ba100d207042db902a8237068c1428b7e81fb17042cf8463202e12240988105098e09dc581869306420cc45f7404987060c9c292835906aa0d4412381350a9616342c58199042e01c4290804917ee315c044806d0b3e2aa4606845f04b6098c1308463037231846158c1b1862313c23a838d04d2079c02680e902f21f7a024c35106b206641aa85cb01fa05f466b806d06a20d541ac85cb01fa05f43ea8199026a167c554845f04b6098c13080f301ae099c6618cd91996332466280e90092079c0ec811b02f5085e1a8852506b2152c2c6819906aa04d41c1832709f6085c1b9837705020b94133828f0b3e2aa422f82ed0b96178c0be80fc85db30345fb8be7186231ac63080890372040c07484791d05085e2a5858d0b160e0c193859f06a214941ac819906aa04d4554808f08be096c131826108c603cc2ee80d7042e0a3430e82ed181a2fdc6238be718d6306c6308c2b00d2079c4e842ed8bc6068467b8ce90672172a10bc21705da178e661815118dd0bb604481a1020231e467b8d0d19c233fc67280690716012417686bc842f30345fb8c47183630ac10b8c308bbb04d403787d31555172e08f812112d5170626384f08b6f11d423c8d091a263d8c6fd45b383521bf437d872d0f1e19bc166454b864e16621c1c35906aa0e0c1a8852506b20d542a585838d521ab47f3888e8a9722ac43f88910646152c45288072115152e1078582864f152c356854b0a8a1534292835506a20c9c2d985b70d6227b47208a708b6f0c8c0ee811f0d62277c8508a5a8b671ec42d986b112d916ce3588e4113110c9e2a5854d06b20d5419386b110dd0c9e1aa854d06b20c9c2a585450a4a0d442d986b1114516ce2d986b1115116ce2d986b110f916ce2c1858f8d6216422c1d0671c85152e2a2854b0a9a14941ac835506a2160c2c78889064e221443d88650d6a22022c7c54d20aa15142a68f9d0a9a4164092854d1c861e2439989d5064a3a9a2c1c35906aa091c8458f9d20aa4164354812509863824721817d0efe1e3c39b855f0d4a3a92292c35906aa0d4412385250b0a16cc2cc908b0a9614cc40285831aca16145108f9d20aa163c4ea89f9015e0e947f08a008b1f41547ce85331eee1aa470489f70b1e02bc34983a3075240d48198a168b6714941aa88050d620d442c18d6502ee0d6429283550b22415484586ad13da3a9c0ee90ba8b234424090811f1309163e09a8373066226847bb85228b0715147d8457394123a9c4bb456786be0d7443c452586b20d4434584cf1aca16142a685248ac7303c85a8c7a8aa319ec1854327864e21bc1948864864f0c9c191888e8a833d94234453b853e198a292cf770a55148e61a8ceb02a2324213bc68b1bae14b2139c27704e634f2283c947129107e633b867d03f1141608790cc8a0313142bc8504838f17e40e344fd88f63ca2273c3f718b5134e2398ef488d700c423544ad8aa2407a0c0c1c3030112a623a908e8847104421144a188de355a006c0f90019124601d8d608913131c65c419d839a0672231c0f308c504f61f6813c88ef133c2c7446b803e3b2a22ec1571f95112e3498a5886870d0c51644498c0217ea21cce151012119a217c48908b6385428585e7127d10ae02e8e46850f04c409a805f1f8102d623b844f0fce29243e8409380e2024c0f6810500ba00dc1438e3903a63e541a28e6b016a0522211c03f1811107e06f8e890135105e33a8b3487bb072c353901087b719cc33d81f287af0e3c73e434186823aaa177c31f06ba0bba1e9c68914ca418c84b828d16a10f2e2178f1308590bbe15a82ee875b154c2cc43a19c7a141a1bfc2e10269))) (q (q (ReplayFast.packedGroup 6 0xecc26583bc8c6315a40e88e8e8a631324576883085d30ba41f98b228a370484091886688eb19cc29844498d1e146a19ec44908e903b6076833c8ae715347d845018d06140211fc02d047d14162388572898f03ac26343bd87660ef20ccc1cf033111ae019846a870702241c144eb86021412148c4eb052110be1cb842e8c3b09ac75e413d81c204f211fc021047d16060748cdc801306fc0044573837e160229dc0e90e4109fe13f82fc898f06fc0f0448b9b32367c1f68da4891336e459683f31b6104ee2b9844501a604ec2454377898e405c244812b0a75097e06383768153097c0544617806a0e6425946139b6e2cac6e28d31179a36f401f85d32179183e6488161162d18161b088be8c0725144a5460197d62e045448cb68bff01f42e7447f94020d744ee418b86c6133c0c5876e87bb11fc1ee45fd80ba00da2fdc6450bd917d64a984b28bcb15cc7d745e397221ef45988403167517767578b1d07fe366a2eccd9d07fe2c7a2e5c0f3212917063568a328b731ab450a45b7820a317a072d00b01ca0c5a2d9cc1702650efe2d49063071e22321dac3b5077d12e62cf84b91d3d0efe2d483bf06dd16461798f58836f0f242e78f97036d163e71f8ed50962163c2c8848d09be09747cb459189620984233458f896207622c6c641209102b61158c6d0159162e274867e896b080480e85ce894b12d425280d68b0738fc25887710515122e418848b0ae50d8e26783628947110c01a823c889311242518449120115ce264882e8acf18fc330436f898a14921b6c36d06de035a2b0c6a91a2104be09785608a3719e428d85e88a6319e42ef85308907120c138456583ae035a2b0c12b006d157e1128fee8a97041418944d189a214ea10cc219148515162a285c084331aa435889f88237046c4d1811b0432271208dc11b06ba26544da42d585aa14a21b5c36b0a9611442278bbe8a97364c22a8bc286d72f146d184531b2901be037836a842701bc109434d80de0d32215c06f08550abe03782ae852301bc148428380de0a0a11fc06f047d14fe037880a8a7701bc503417f80de05fa295c06f1d0914a60378c828a4b01bc4d7451f80de3b7a23bc06f08ed0ab603782ac857701bc15d44e780de34e2162c06f05890ef603783bc89c301bc41a44d580de3842265c06f1be5035e03780d6806f01bc01b44c580de132a259c06f1bdd0cee18f88ca86472d34191881c82fb05f427087390675128e2fa890288fb19ec15f8cad0c350de61c9856a85d70bac33f42c7858e0ae409842eb80de16e20ccc3490331079e022824d03ce026c36a823685cf03e476c4277820a05220c1d04f0291055e3448e32820714dc71740cd9c66154c3fb4075820601d2065c46f079d01d62ac818280e719f427b406f80de1fb2038cab502ae2a62037c6ad00de1aa4412406f80de0334065807500e601c441082770966204c810881708fa1a243468379103220341e682eb19320b9c644447d80de1a7441042779042381c037c8250d56207c18c847d096612dc037855504ed11f6354882088f319fc1a590fa88eb242449585f7126107ae0f58b491562376a236c67b0cee19f42f7896f204507ae51d84e7168106962d781eb0b9106860d081a50346302a0d0c00303422e7a232cd0319aa068462941818346060222fc45f0bfa2adc494445f9272180c4844459a12e0f1a20bc3f11a0d0f5e6e98ddf07da379a002c00504010f5622a804707da0e240a08749075d0bd617a81408707021c0468b8a86fb15942458fa086ef03141a7837686eb11f41ea409f88da114424c8e45013d0a5e14b883c86d7132c27b434d92c23e9a193c28d0451070e0e18e7106721cf437981848427135c26a8036800b014c70680c1200200148198326800b014c70680c1200200142d48326800b109487180531c1a030403781eb0fca084c8008691000a314433f84d700fa014c70687930b39084e16182b72062084a1a3c93911760a5c47a433d88e63b6a198c1051cae0522193cf0103d60d5410943259a2a342c2ec8ce6864301e4248803d00050c6e24690b885f3128417acf871ed10bb60448eb8804b11b407580251cf104260e7834709b903f608480fd10fd0b3622c88c48563304c00142af9a720be214fc08b04d21d5206dc0e301b62e6a145c4b10cd2119c078828188ce06c42324217898a05f417a41d9a12e097433441c18a6a38c43ae841482f70d648454179891a412208dc99513b5007600e90fc80930d641aa817902f601243588119202e41543568a67024a22c2024c04902f207641ae82b502f614941ac8355038229dc18d82cd0e561cdc08d833a83831ac40bc41b788c60d32024c179009205ec35686b1138505ee024835514a901261408ba502f60bb425b84b1009214cc782869302f20d641aa81b7098e122480b85c120fe43bc0e0828a836f05ec02485331e0a0a7c0db80490a6616620dbc0490a6605ec78281d902f214941ac8355042d05ee0bd8281009214cc1aa8359028608cc80b859903b205e429281b71fce085a0dbc35506b2050c1199017055d05ee0248533036e14a42c6835102f60d54158417b8d2614b405c817b06ed06de0db82ed809214cc2cf42af9fce0a7a0dbc04906aa06dc15782b19fce0cd2157c53301610a16241837484cb08ac802827f04c9085e2ba8325042e) (ReplayFast.packedGroup 6 0x103c36e80fc83e705b403882430d4a0b741a783330d320dcc0e382d303e605bc1dd80fd02ea141c65183a908c9077e37988ee838f071c0ef892e84870ccc2a9807182da0b74199824307ea0d5410081c5029601c21facb4709e9090e27c834f050a090c1f7c08301ee167a121c2df13760dcc08d8dc31b5e34c448b8b2a82db0d5c199816d0e42090c16e855305b60d54483901d07463e5c2e4834f0e46160c33c85a108c62264716814b04760fbc29a83ba87df0dcc155c11b04932e1442341179ece045a121c33305b63ed20b6c35706aa05b416d8f9682db1c840b6833305ba154c16d82ab120e40741a7823f06e6090c1248477082e03f4301817503d2048462e424986e60a9415585e3023622d469b8d6d0492360a0b6c2db1f2e0d5416d83330e420b7406682a50556241c80e834f06e605b41f78463113208fc12183f51752250c30943f586e60aac50183f5118e105a23bc6fb12690fbe1b983ef08ee03f4301817503d204847f243ef85560fbc1fac3f5140505b61b982ab0bc6046c6e28c4b02da2cba391c6611bc219a2390c2db0b9d01c67ea89ef15a222540ee80708e37232409f88ea842f236c47c88fd120a211c10b88fe8a6b1af44258843109a214c42082b50a69068654b81a107f22a1a31dc3e707ca030c8814409881218ea38ccbc115160fcc5df471780ce01b458d471598722a7c1f98c368a97101c09884e70a95158e07185628e27351c23d8d4e84a740b457b8d4304e6094a0a1c71300ba08140a182ac8e270adc17182050416050c1a64711997a0f9c53d8bb28aa319cc2a846dd8dba2a1c1f681a1834233040d08b8d17e9050e33c85ad0d26139c0a180368b2739bc3c185928e1f1aac496470d8d2240cc84b83bf00c2432a252c4a508d10ca61948d1e842b0ca410a8d1e8ddb1a4437647098d222ee465088008dfb24ec35688f28df71aac35988f68d471a8c84246f5983a23da379c8e90752239a10ac68d04290ac600182b1049e309a1b1c50d1e5504b609683628a6b14d4338407b9daa0f040f5405980b201ea1d3c3a713151bbe7ad8fa48ddb12fc0828f9a8d5303dc234457981a2034c328455d8af21572194c6a906510d8e02a8fac8647048c1914291805e0d8a094c12905210f7613d83dc844303ac110447d868a11f213fc27f062d0e9e1d583a7145d1bae3f883ce8b2f12dc2cb414382860c2a070cc5f0b31027e070809e82a7054c63b4531832614c22c6c5ab0c3e16343c045e581aa39322a8c6790aa104ee2f28faf1f820e4409d46e98ae2435c2b644e597a6317c1864125824a139480c46e792ae422a36fc8dd11d10ca619488f68d4b1a9447345419cc639b42a0409990ae244c04c88ba8153016405446af8d5e2442245ca21094a199a174cd9f1b320ba424543cb94620f2a147c28f0d6916ee2dd867e8dbb2e1c87f80028dab2f9483746c580062a0c0a98b768d7b2a1c1ff8a96816f2a745ff8add02a631c201fc03f016d1aee1588c1089b30e5426c46b5a0a240e42b641a983ba06a2309c6131b851ac6277856e8cb7312464f815119f109e613c81531509192661f8b2502ca33ca1ddc3bb0cb62aba311cb2d19f20594624448994f632f4330416f8c4612220b5c16b154205bc601416b82d6059c57045239dfe381429146238c462c941ff8daa8c47102c1f88b2682c705cc0b1456f8c461922291c4bb0cd10556291815502ce056c5f041559806055463a416382c631d2142c28507cd01ce03982e286cb15bc1b28361138d15be4cb835f1349084e2b782130ad9110656f844119d909366b58d2b049a2f22313c3c105bd189606a9064882f371c6dd83ff165d103e20786b11b56100c6da440f9b721ad46e04401979e370422a8db087fb0304061864e83d3242c0f483651336272a1fac62514c214d4535862714dd0fbe1f783f5081e2d0a1f7cb4b07fa37721ebca1b0d5a29e20c6c3d7031a0fbc6e883f51b990f5e1eb84171b9e0fdc6e543ef88020fbc6ed460f965a37041fc8db88b731aac2dc41759366269c1af83611331057e0af81750c1d1ade0ae8c908d6b0fb46d846b187ee0fc46d646a58d661ab4520415f993a2cac0af8d8a82eb058c0ba8abe88ef36fc59583f91b6d11061f98cee86d30da4220816f02b62afa220cc7502be2b821b1c363088211da306cde30c1a35ba345c4ef2159158e0d181e68777158c0b290f085bf0eec401881105bd104e5438a9707e62e1c001841303462fc2268c7fd09a200da209cc0507e6301a00bc01708262a12341c9590a7a2572337c033078d19ae68188391671196e85a8acc8c87190c6d344418882035a326c64d15ed18d644586668bc7178c31a46578cae35340b08c848caf05d40af8c8a8bab175457c85d3160119366a383f91a95192e02f85b28c93017c1e345d58baa2bca323cd17175e093469e46419aea35cc1f98b0e8c1b18346f546238066008c09945e38c4619020f5c5e303d519165a28b0b0c1a2d4a16fc80305bd190e65f8b228beb19e433a85f4891f123c2cd46378c6e190c20884031631190e59184051b3117762ee8b231b4a0fe46cf46258c4a298c316853514d918ee31d8d968c8328e4520463d9b42354c2eb8da88c772c7c1f98d9c8c73177424546379b4a2c742058d948c6b28dc51f4531899214c41c885708a7f3f5c29f8524877b)) (q (ReplayFast.packedGroup 6 0x59c0678421003237046d68db51afa15842df8ea3188a054464d82fb1ab2175c495894f1261006621083eb1cc601ac7b281671cda03ac00c804d1d462edc6bc8d7b008a16fc22a838907aa0ebc2e885d70e9a350436882fb200a04b47b4404d80d6033c19a85611cc6173c1ab854102b605ca00ccdb11b7236045e78401009a0e2475180871892196c0d387f905f60a743668d5b023a00620adc0cf03ca173c0ad41e5819e30fc0d3885682e7033c7368bc90b7e24aa0b3c06b019e0cca0adc5bf08aa293209ecd7f02ba323a096ce61202a04f2035c0cf065239b45de80dd00d63d947318d891b0a011c22a812d02aa30d43fc86d10dae3a4c3a6877d02b6020c0408201017e03d400f900902e5056e1f584211b1e361c1c48370825b3d946c48e6d177a398c6c284550cda01441f584211c1a363c6c380c101ea11bc1c48d710cba06343bb8e930e9a0f4435f85d11baa4004694406b9cda362c0b4815d186a324433680511cae041473583310f6a0fac27d86930182030c07a80f71ae23624035812d1b0e11bc6c78bfb0ac208e43bb8d430f1a00142a184db02231bbc7e2406b87d60f642908ff31b1e044403540cf819e056c0b380bf045607946c58169186a19b434f83308457033c0ad816701ee3624736822b01ea40245de8d291cc636147b484550da21d3411f866d0842363c6c383890d7d08fe06781551f8e051a0b9c14920ae13ec17c8d8682cf033c736815b177a08ac69480831c1a01540288d85186a05a46c58f65084236246c78d87071243a20adc0cf042a05cc0b3815b1c1a01440aa8147188d056e10a80cf017e056c0a381550aaa19b2115c0cf1c0e0802035cd71177a350c6c6865d010e01aa0f2c15b0d6e362a0adc21502b605cc0b38c9d1cd6311a096cd8b177a36246c281af1b0d033e09681e5019d087e6e189fb02d205746248331193d07965228200819f39b40f2822b1eca398c10f80cf04862b0c3368081003e00e411f8d2f1746348c69582a5010e197420182fb1d6a3464699806b80d609ac110423f8b7e35e461f8dad179208fc127865d034e0bec20f826b1aa9090e522812c819f04b4522812d0456398c4a78f65019d087e09681e50456398c4a78f65028e087c152823f0b7e2914067cfe7019e103c480423f992e054461f421f843e04b2115cf050259079609685d11cda2f3c69a822b1b02093c0f28d5b047e090c6dc8421019e19b428b865a847f370c11f815d05f6327a121ce6d179e3d947318dc105ea36c2115c12d01ea291404141e583ca18747c5412d8486398c7b282491cda0e74561866d0106020410081b508d2030405f80d90042007c115835906a619a425a823d1c9e04b41fe8fe70292196c152824503ca08b4169439d8aaa090a1b8c141075e17cc0c642459846054464342438b86092473682450972090a169cd791aaa36cc1268e208487090c65181b4849339b416986991eca398c2aa854d0cda020c040863b018202fc010801f081e08ac0a48371062e0afc26e824886e301c419642d38d363f9c346824502da12e412142a99a6205a460a42a5982a0544640413d9a5e34746968ba3190234ac4f08e6102790a5e6e181691891051e0b6854f0106020405f801f028d091604180810cda02fc00f81470487090c0a8815d188d090e5f08169193908fe6e1817102d205745968c4921ca327a114c517029507ce1958fa483d307b41a7823d14463f7a0b0c15d02c22bba0e0c1c107e2102c57241c783fe3cfa0d0c4551c06050206fc0df053d06361f682a882db052c0a6801f157502de7ea8ad1016e11740b48ab4816f2b4487a8a9880e30d5c038407b918e336a038c2db03e60d3c199818d00e21a2403d8083019e02045618f650182030c2368021045207a42f685410cd209143d98f3880f70b4c199807105ba06341b88243069e1a241aa807b047e0f041558f310296016c21c84b30cfe16c40d0816d113208ec15283bb016e1af414b884482db0dcc0b6859a83433f84258837302db41ec0d080fd02da183a03dc2dd066601c40c6837104860d3c344807b073a071c0a6896301a2034c37c8f74838f1a241ce834f06e2071a14bc29710a90e761388483091d01ee1aa837300f607ac0b781c701fa328c20984b1015501ee1388f5d09061e0c03d41c786e605bc0e380fc86e31a242e783bf047e08a414680d51f1a2992121c2d305ba0d3c19980710d120d5412183c105563cc402d86a502360dcc76a8e6f032a0922121c6a505ba0d3c08d837306e212c4121437185ba0d541a7811b06e619a42d2910d1cde3ab42528243845a19220f4c67f0c2e22320e3c37302de141c0ba88c7075223dc33581dd038333ec1ff8ae280f718d403d418d86663c14038c2db00e105b60b686d519e905b620883f7164d01c60f98357105601c40b6808301ee033c80e81c7031905b61aa834f10560ccc038816d04861a641698711038212c414581eb047e166c00d839d0b7507061e08371092a0dcc0b7860302ea07a428383cd075217dc0e0437183d60a1637f859a848720ac038816d050a090c25887ba84870a1431341c795863d94334407186ae05b435281c700e2407416e82430556052c1dd42ab803e19ba121c0cd066507ce19982dd019901c603882dd069e07cc7b28e6d0106033c04080c1017e007c1b881950556) (ReplayFast.packedGroup 6 0x3b469e8387089a0c6c6a9401181e234fc03c8d4b08e203cc008809e819303cc03c8d4b01e234fc0768d5308e2036424f865301de2bdc3df85d107f9004667180ef00da01e46a5847101e603643bb87731d26032400482ed00220c1c66383cf020f13ec80540c981e234fc13782691aa634f430a80c904b63162064c0ef15ee01e40648d4a812701e46a58d4f08e2041c0498d49072e042c5d780ef01e22bdc69f826f04d201a46a98d3d0eee0c6c36380c988c203246a2410b9a9e01e46a5847102161b5c3be80691a7e03d4671824315ed042e6a78107012635241cb80bb048a2bdc07a8d3f19c609bc1348d531a7a0c6c30a844d1c4a203c3fc8d171842042c0f685fc848b338c121c19902ca30820fdc1711a9907260d18cc68333338c03b80bf0331024e03c8d4b08e202fc0e487770eea1b1c3b186cf012634fc07880f5175e338c57b84510ff230840ccc171060e353428b8276812703cc03c8d4b04da09bc1348d431aa634f40498baf08a2203c68b81ed03323514030849115ee07ec11a8ce283331f9c34285590ab6067c0cc8cc683f7030c05d838f083600dc1f18e1b0bb6305a049cd3d00f2352c0778af719c635442118165060e345c61082590125072607980791a96036424c8451175e03c404f8d3e820f01e46a58d4f08e203cc0058baf01de03c469f809f15ee019c67180791a9611c406c877305da05c41838cc719fa3532034c0f300f2027c6a5400b80f2352c6a7847101e6036406180870016321403481c90f421b8c3b9879f0932113422a84511a8a352429785590afa13ec27f8f8d1a99002e0058ce281f31df404fcbfb1aa1002e04380791a96353c23880f3018203e427d81070e8e0024033800100162bdc07a8d3f03f63524228809f086e091c127824b0c16345c7ca8d3c83f7019c57b807907f63852083c0f300f2352c06c80c30ee6126422a84511a8a35247c68e151a9a106c0b88af681f3353c0df808700f2352c23880f301b203e43d086870ee6156424c844d08a2041a07cc0f300f2019c57b83fb1052145c2ce40f380f2352c0798d4d081a354206fcc2101be3522079c3eb00f2352c06180bb01e63544208840315ee351407a80ef00aa0e3c7c68b8f1a7e2ebc67183e309f6145c2858d4f0cba06fc642806903f609b413782691a86354c69e85db1ec60d1429280f883f701e46a58471010e036424e8687089a11442ac81078a5e352207cc26d1cb6350a079c3eb00f2352c3268d4707da40746a240df833e068c663810715a901e607b8af700ce03cc5d7803b010e338c07c8d3f017e02ec0b8830702ca08ac6a68c2104ee041427d85170a26351c3898d4f037e090c03c86c30d8e1d442c080df1e6e0f3c6a18d3d1a8a0e1c1b181fb00be00da121c0f715ee338c0b88d4d060e02fc0b28c2104ee145c082902d00be329203cc0d900f108fe18381650a2616dc610423984ee308200cc08715ee019c3d0871f0db61b3c69f80191a2d08d63fc8c208457338c57b830702ca39ac61041a5834a0c9a10fc6890d1e155a101c4e7062907c60f88867024225ea0f8c51b023e224a0f2c38b08a607dc4c7809c83c712142b241dd89de3f120c8c279031f0ac435d41898c5e10da0c0c655093505ce195807082cf17044f841418d1225f40a0415b8d22229a0a0c0710d3904f62dc8a74825b35dc6c58d69178e33c40c08cd0823b0cb4346833481d319cc33d827f208101ae0358661091a1ecc2e3904901d203ae2b4859a81d301ac33087b3091a171c82486690b9202a41c884450ace03a47db859721c2389c2168555121a0974030859b06fa162419480eb041a0d5c17082db0dcd03ae01881f1040a22b434a40e992ea1984246859b046a3492035c095090215242d58f451f2e01ac824839100c212dc25d8c550a2220c429581890322063c265803704060d6a067c8c3127a23d445088e280d702542d5806b0a221382035c4811e8a1624824405391ea238c1af893c809b0a3417e8e9d05e211b200cc0e9049e3c0c0ee8298800b001400c806b1eca37042b08053009a36b4067898301d634ba029ce6d1eca2f2c0678c4502a2069c64d8857036a0a6c2cd4019809a033c00c80f71c1a3a7c029811c8033001402681411b7e19b40ae8429193600641984005809a00140b3806b019e1254096813d052e370c3368e9f02ba10a410f80c3193e3d7c00c83e8827b39b40268495019e00140968401052604f433485410d5d04f62a08912825b1254149865d0ac219a449c404d80fa398c2cf400582ce0b940358005009a015480e807d083638341f580bb01ea04f46bf8d7d1b0235ec17982ff05f605a423783951a8230bc2eb8105066200dc27d81e31d21013600280cf009a3a8c713811d8552047409641419b7e05a4622411d823a0a5a096cdaf02d230fa08ec56101d716fc2e7892a809b00147368bb71af204f46bf8169185e3a7c19880f71afa06bc6bd80198a421672002ce6d1eca398c02683eb0842006471380051afa2edc6bc8d811af63504075846f0bae068200cc04d0842398c0358f6502ce39b400c8d351a5e2e8c6918d2d1a563a8c22a82a5182a1fe417d86d11a323a4c2eb8140809b398c7b28e6d158619b404180811afa2edc6bc8c2f017e007c22a81510ff2323c368814920ae3a4c27d84a11af50066731806b1eca)))) (q (q (ReplayFast.packedGroup 6 0x44c0ca82bf00a22ebc077822a80a30044005819f022602fc0ca834b1a7a022c0848d4304e6011c6a781cb00d22bdc67181a700a23082034c0791a96011c6a7847101e600ec7e7400b99c601d45d780791a96011c6a78471002203cc06c80bf0016350c0348c8500da35140a88c21060e05740768d4c80db11544f986848017011c6a780791a9601d45d78011017e002c26383811a7e03d457b830702e2043c0a48d4d0a2e02346a3400b808e353c0df80791a96021c23880f301b21c0c38387970efa15fc3e684990d4e194c2288d531fa6352430a827300161e840368d4680eb01e46a580471a9e11c400880d9017e03bc0788af71a7e338c03381bf00aa01a46a1838104da131c381879705da15f40838cc680d3043c7fa405581de0c1a023c09f00d2338c00880bf01de2ebc02381a3034e331c61084dd00a30144163404780aa351403c8d4b01de2ebc0348011008e338c06486850d9a1bc404984eb02121e4c6428075198d024e07a8d3f00d200440238ce30cf619dc05f8d430702221c0c184e5190a04fc43a406980aa3514008804719c6032407980791a9603640cf809f01ea03bc69f8baf08aa1a1436986d70e0a1df42698d530512350c1c081e080ab00440238ce3019203cc03c8d4b01b2028c57b80f501de015469f8baf010e02f46a68b8f084a351c036846f0196037c0768c21036a010c049809b0d9a01a43d08d4304de0a246a940ed884a19b206fcce301462bdc02a80ef175e02f46a680cb084a03cc42340cb802202fc0cf81a3034e331c6108f7109de3dfa064c1bd0376350c2758c84817b338c02380110cf619dc05f815d03063212051c077013f011c008867b0cee02fc0c183068127004433d86770cfa0304123824b0195011e0518ce3008e351c28785211a9a05746424047812635140778baf008e01e46a5845509f612843a987630d9e027a051c0931a8a01e46a58af70146351c18385131a9a06bc05e8bae8147143c2908656812701e46a5809308de351c5c7852101920c340518d43071e004407980bb00aa106c162811a819711e469e40c980f2352c049846f1a8e14845c78d4d0192028e32b8af68127028c6a68e6315ee024c67140a38146032457b817119c5032629980110cee19f405d8055019214b41c782c509ce396a064c0110cee19f4180810f0a42149a051cce31a86028c57b80550192398c6a640c981462bdc07a8d3f04da02f45d7808709f6004407980791a9602fc05d816902ba308464285211cd6351c273806d070e1baa05ec0ef15ee338c051c09303f5004603c80110b3d027e0778baf19c61fe461080d9017e0274051819f03461564012c197198d004600880791a9603640128d47013e2ebc05e80f51a7e338c0648d4508aa011c6a8865d031a1ddc3ba8e930ec61b3c25080a309f6129a064ce63017b00fc00840a381b202fc3fc809d0952037a04fc01101de00fa049c51302b23212034c381102a160201fcce3047e2bda012c01101e601e46a58b8f0a1e35146a88025175e03bc0788af71a7e3df432e86c9017a1eb46a490e10ba215843034025818600446a88b8f1a8a143c07980791a96036422a80251a7e03d457b80690126354c01f90e11a92226c3298dfc812711cc0c0403f9a8a01e46a58455012e004407980d91ec600fc36c8d4880d3338c3ba86cf033208d201fc46906f9009600880791a96025c0618d510a1e03cc149865d004a108407d40258dfe09c44b385e10ccd00466a780931a8e00445d78ce3010e01b403c8d4b08e203cc06c81bf004a08843aa803f15ee03d404f8d3e804b009403c8d4b08e203cc0468af701ea34fc13682691a8634f403487770eea3a4c3b186cf014635241c68451218207dc21a8503198e156464283490339028e03c8d4b01b2030430a80a3101e345c0f68f9506f6091c1a481c90141028e226845506360e446a2408d837e01e46a5847101e60364061803f0eee1e6424c849f089a114422a8d491a8a41242ac83c4807f01dc07980791a9602fc05d8e9302e20c1c0b2822b1a9a3084082827709f61a4c28684a1019635141c3805f09de10ac088402580da01e46a5847101e603646a9803f1a7e03d46718af7011a35241c68451093200943bb877501461d8c0c4408d9aa600fc69f80f515ee338c03680f300f2352c05f808d01921f343bb877301461e5c3198505060e059427d8238819300fc69f8ce3037e03d457b80791a9611c407980d9018618a431581a11a8a028c3bb8799093215fc22685592091028e07980bf1d260dd427e84fb190a059411c408d99c6354c04380791a9603cc11086551aa100fe043806d00f2352c079826f0cb2088467140118126351c0368d4f01e601e46a580f11a7e338c0088d49011a00fc6a9826f0cb2088201fcd4919c603c469f80ef15ee01b403c8d4b1a9e11c407980d90192351401f844d01461264012877504da09a43b18d431a7a422487c8cc6819311c4020844f1e4500fe6a4808d19c603c469f806d00f2352c079803f1a7a09a4110809f8cba354201fc05b1a9203bc57b80791a96030404f803f04b240bc7ca8a7f06ae0af201fcaf7007e345a04fc0791a9611c407980d90d861b2c3a8877d1d8a127c2e8865307f9004667181bf01e234fc03680791a9611c407980d900221b0c36586c70ea21df414f80c90932) (q (ReplayFast.packedGroup 6 0xb34496403f844602b201dc67909a100e6145843f0b0500960128fe7065100a65f485d717b5009e090811f12d10096012821506320ca470386a106061a7434485330cea1a04014831f108a23ac47888e90e36009c81383cd09820e82014c2150052233c42088d3119a235c4649027079a04843bf87890f161c0485b8501035215d44ad88d0805308544654027842a0cec473402586ae0854257401b86a60dca00cc5a90b8e3e341e940158cf2131410285c880270c643508328802340cc84b83d300c23c72005c32f07ae2b6400540018002431c31e400b9baa363a004c6610036124c81284de8003338c000800915ee002c64281511d3e3082005c00915ee00040058c2102d235347a38eb50022109c2cd40118002020a005c00915ee00043da400980ee05940b8830718423534082803f1a9e002400585170452052480586ed01a6331c78990e107ce35146a4841d0ab602d46a5400b801201dc0b88d4d007e353c0df816518420c1c08280e31a8e1c4c0128cc7001603440e980110026136c27788311a8a40b40208389002a04c42038057175e068c0f2829d08aa352422682111a9500560e98d4301a206fc071807700020b841aa886105462ebc69f826d0031004e6638089020a04cc09a82410072017c1a78355047a094a008c35703a60d4c0cf80d301a203146638d4f037e0414071807703ba351481680410026052c1728c4d061e3b043468011208e25c42ab8baf01ce07942218d488023351c1c48041033e074c6a180d301a2331c3898d4f037e038c03384db03662ebc00a81e5053a0d640088d49089a128a009c077205a35146a18cc70e26351c082806709f6143428c8015175e015c00982eb2161002e03b81711a9a00fc3898d4702ca3084183810501c6052427d800b06ae07746a2902d00823bb479b400b82ca308403b830702e2353401f8009004a08ac0058baf00ae382a005c10502920d9c66387131a8e353c0df80e30346002c1ab8026801700ec082814909f60224033800103ba00a46a28f3703ca1d4c749800b1a91009e04b850d0d26041401380450266017402490f30c8e20f2022c4ef0a89009e082834f0465009603b81711a9a00fc38980091a9e06fc0b28c21060e04140718067000202440e68ca320160d9c27d8027175e021c012819f200e06547f8855906da34f4343857d04ea1e6c6a987791d7612346a5864d1a92114424c4027812240fc0d6802706da10f40534025a01613ec0e68d47020a00ec0128d49008a07740148d452182114c8414025839a0414012804586ae0d3c0ca4025810e402c27d81cd020a019c00081dd0052351479b87531d26002e36787550d0a099c2958d4a801301dc0b88d4d007e353c0df816518420c1c08280e300ce000433e86770cf600245d780870076002c1728301057e0b0415b8d4303ba351401480451a8e1c4c0288025198e02440ce8f77039a402c7bc819f052214ac27d80470856352c32382f8804b00ec6a781bf01c6068c0f280251a910146068826703061d5427d8e931e6d009604a81771a8600ec6a78067004a011c008cd3d04e60042023c087047a0dec1238d53013609ec3854045820a145c0a4900b018a331c0d181e51a920e5c870842b0bd6345c1bd81e71a7900a608281dd1a8a00ec03b83eb205a101428b8e151a963c848058d49080e331c0cf81e4801700245d7867700ee05c46a6803f1a9e06fc0b28c21060e0414071822b1caa328c8698229018a03446a18cc709f6351c38981a30016062c012864d205a37dc02f84ef1a9204dc2ad82b911a2237c1ae88ec804b331c6a18d4f002a351402f84ef026e0b6415c82bb1a2e0e1c1c881e7079e352469e87530ab607e43b1860b087500566638d430076021c6a780670002079479b8d490ea63a4c3678cb10eaa026c69e826d04f6091c69f8d5300520a9a005cd4700ee002c6a2902d07120f3c3ad86cb0921002e33d867709de192a004c67b0cee01dc0b88d4d007e353c0df816518420c1c08280e300ce015c004800b21a608a40d985b309de151c223902d0431004e6a380891a7a09cc73a8cb10dc200540098e930e3a08dc1e782470c9a37a4816400b839a331c04481d31a86034402b808f1a9e06fc08282e5057e0b0415b84e7028a04c409b8387033e084c277800b1a7a09cc19c801113c6156c6a483971a8e1c4c81686c080230ce40448577067202240c281c30dee15ea005cd43047a091c12a853b1a7d002602b808f0cf619dc01f8307020a08ac0c18301057e0b0415b820309f6145c6a1903f026204dc1c38d470e26331c2778129011240b41e78e9319621d5469e827b06f6354a000c0bb017e004433b8ce300022ebc0778af70012067c0b2822b18420adc02b854a801300045d780f11a7e011c6a780791a9611c4079800901f21c1a004c001175e01540788d3f01de011c6a78ce300f2352c00880bf098e0e046a18301045500060238d4f19c601e46a5847101e60364043805109321dd43b987790d9e1c1400584c7013a0004022803b0012345c57b8e271a7e0a54050400b80d23084671800b017e067c0d1802480a301e46a5845500a23512034c0791a96011c6a78ce308e203cc06c8043034e01b46a2805113e60272028c00b00f2352c061844d08a241246a4400b808e004433e85590ada002c0cf8011017e) (ReplayFast.packedGroup 6 0x198426f9097206606940fe8b8f20c617d43448571100a05dc067402980060d5c00a800906b212dc2558d250f4a00642b58595065a1a8200cc4c90725002e004801512a2421c2cd40038032002c69280690006017400883ad1a4a000c0348019001225340568077002a220c02e806b00da019c7f38055001601d403c8029010e0ffc4814087955a140c54a40298bae00a45fe8159153501e60b383ff154e2a6c2eb808880ef002400c8d2500d2000c02e894d002202b400c8d2500d2000c02e80551fce00240358087002201b4033816707fe253403c85d70ba601dc0a88ada810f019c04383cd00f300646928069000601740088119001225342e48fe700aa0a840b980790439021e00c8d2500d2000c02e8119001225342e48fe700aa0a840b981f100f30d64106406d8006017400480691a4a015400c8075019a0eec035ce2d1fce052c7e3868d0b2100467f38009204a3c143448553077e3d64178801080cf000c02e8d25001201a47f380190fca019c8128f050d12154c1df8393002238b4178853e80cf002c2cc8003001200646928fe7091201d4066839300ce01a4716807902e6253402e85c9001600542cd8ca700d61f841068359041e066c10e886d0c5a2e242d3806c80d700646928fe7091201d403380790d3201aa03cc055004a33bc0b28b1a80eb000c2e480690032002c00482e1066e1662033c0551a4a3f9c00c8489000600240348025019a2a946038c39072638b4033814b17c5019e603868d0cfe0bcc5f140038012005403488831a4a3f9c34b80550032168433d86730b5a16bc2d485c51c6a0f6c7ac869d214638b402d817300ce05248058e650296034484c905b05f615e403a8a8700f2000c5528c1917e6310461480db03cd01e610e886d041e18b4036407580ea01e410e886d064a0594322407980062abc6078c1f17f231242b18c2c80eb01d42eb821d000601e454b885280eb180403a821d112e0ffc54d40758ba6175461283ff03e1019e03380691a4a38d4004867b003219cc7ac805b0b5a428c2d48fe707b616bc34b8055001600541dd8075000620dc03c8aad152a140c04485d7010d02265358a690866291a043c0ad153501e62de865307fe32d203ac0551a4a3f9c2d4801907b601d403c87fb15c901e60b2815280eb16f4004801900aa349434b80691c6a16b4851867b0ce63d6402d83bb0ca601d40b283ff196a1b1203ac0090032015469285af0b5201a471a85ad21460eec03a85d70ba601dc0a880ad15b501de5678c6d157101d66928fe7003219cc34e817300d238d4004867b1eb238b42d4800b002a08741a9859b06b2426472784bb01a215e460040679a4a3f9c00c86730d3a05cc0348e35001219ec7ac805b1c5a16b485185a907b60054441869700aa002c2de865300ce01d41dd406780b62a3c7f38149201639940a5909907060bec2bc8b99043a318c5538c4318ca019c1ee4075951e194c03a807707fe0c8464a860880ef34140ac8ca880eb2b9c5538151158901b64268859109e1574424406b82e627d2034cd250b9e40cc2e386730d3a3f9c00c817300d212ec03586630c4212ac71a85af0b4212240fe805500120054036835906a2098c05689f5026a2d3c2bc80e5042e05bc20986df109a2114191883e80db34942e785c70ce61a747f3801902e63e3c69285cf2066171c339869d1fce00640b98069097601ac33184ab0b5e19ec7f38015015a27d45a785790fad01ae33986791fce09747c78e6f1eaa27d40a480e880d3002c2cd405d9fee172202ac0190016148c2e7807d0b35006600584b70b35002e02887e500aa01ac00a80d300ba002c0ec84de8017075c00c84b70ac2002a02ec06b001200540eb835903a20f2400c80510fca3bc433186690af216540db85cb0b5241dc1a8820904ae201419a812d06860174825836e803301ac02887e5002a015406980190af201a433140198012425c8198f050d122914812801904120efc2a982f11eb101ae0288d2500d63c142c98eea80d701443f280150b2601542bc866280ab1e4c76984d480170754737825d06aa0d4413085c90792425c02a88050cf203a4132800a80d33f9c33085951da63ed412e8e6e80132e9c7f084b1197600546928fe7146a19840048ed5076616940b984930d320f843289063212e40cc00c82f104ba3e3c059405d86aa15840bd88d511c623d44618923023e0c1202acf571bf6015202bc5dd148501561cd85cc808f15241bc4015808e16ac00a84b10cca01541308eac80ab011c00a84b10b56199402a82a30b1e005202ac0150962119c21f8fe10f2601467f38d24808f3b5400ac5ab002a3fdc7cb4045808a2a1a00ac5ab1f2e005430f8fbf201a095c1a7820c802b00543318f270cd212ec0bf85ab0a22171c778806b18aa3fb40f181cf106100562d58f27008e0054028909d12ea3e5c2e384b707620ee40358179015203ac2cd8a4b04ba0ca41be8cad05120abc19f86e680a3061c02385ab206e3c9c7cb85c700d6403c62a8e0515021e042c683410cbe132441886b508fa32b4144859f0cfe0abc184868b0541005602385ab206e01ac00a84b70b360d3c81c40159f2e081c023806b0416403c2d585c7206e3c9c62a8783213e00542218661069e0a3a023c5ab0c3e3e8c32f8f9704a207a415e404587ae246c1e689088083))) (q (q (ReplayFast.packedGroup 6 0x74258845f009500767e38015042a001c31c83551f4a0d5c0fa856101321c6200bc5cf002b00540ad8d24802b00544be8a20802b00ac1ab901d000e005400182b70d621eec2588047003a3c6c34980168057000c80e8015000e0adc01582ff005e0aac1e0835706aa12c401c802d0f76372426c402f802a00ac17f897d000e0adc80b8357203a00bc3dd84cd0b3100be80584e90cfe0d540168561205e011442b402d851638fc30885828057407400382151f4a0d542ee84b113f9005e1ca812f045d005680e802d002a0adc0178691072a0eec80e805f08b213bc033401586aa0d5c3f2801500be00bc01682b7212e15bc09584ed0a7d005600a832b0ac21f94003802f00aa00b480e834f212e117c3848f89006a00ac3dd8463213e005a015c2b7212e0d3c348901d005600dc2748557078214247f0402b862e3c7c7a081b1005500de74e86630cc21e0c73782e6806b089c2fd402f802a0cac80e800f05ba0eea016c2db002b0adc00a8691097e0c44112825f005e3f1c016402f872a0b8c1ab805f025e16cc01b85a9055500b61128691042a407400382b7016600b4155803d0686155c2ec8da6805b0ed40364015a03a001c15b8215005e0c4405c8fab061a1a34802834f006a018480085dd018e030406880d5051a0d5478080150f0222641ab80b1005a165408b4035a03a0b8c0168fb3067a190a017cfc70aa2407400382b7042a00bc17185c906ae0cf43588642805f0adc72983130d26407405882a1005b13bc2ab4015877a0052007c56101160f5a003c035005a00bc80e834f071e2b2c15b8007001e097c294803700b6017c0f983551c723d04015c561002f064445d400f805e0e3c15b8acb069e00b401a800f00920f8c003901d062e0c4404485df1526089c2f3832b14ae216c22480170fca0b5200bc38f07c6116402d835703360d5402e823d0782186c7ed80ff213e198c00b845f00f1003e1c78f251e42166a003c38f069e2b2c15b802b003e010c00789071116035406180d30bca0c5c18885df06560dbc1e383c320ee001c2454043869e0e3c56582b70086012606a85e507be0e7a021c38f18a200ac15b83e30b520ddc1554035805e0e3c56582b7006a3adc021851d1dcd00d633c802f069e0e3c56582b7006a003c483888b008617942f385a917a643b41958e3f144100d628b802f1ed61662016c02f071e00840168031006a16d428f83e508b60f8c7ab8f1b06ae030c0248280806b00c480e838f15960adc01a80430a3a19fa021c00f01a6052201ac031005a00841c78acb056e00d42c583c709961bbc19585150aad00d605882dd016d00be021803500660adc0178399004614fc1cd834d197a0a12045c5f900ea0cf2044c2b70a2e14542ef910680f3183469d89d313d5010e03c832b1a49005e00b804280f32b2c0448f211eae01e4086808b15963d5c790807904be0adc2ef82270a2a078c2cc408b9eae3c8415b84bf1582145c2cc40899596022404180c307c60f840868079856e3eac03c830e8113085431b40878a7a1daa03fce33023a0c0a03cc51d0bcd01de3f186ad0fdd01d600186fc80db0d540e2406b837206fc66940678ffe0584033406997ba1662033cacd02e231ea013c02710ee048c431403f807e409202bc6b30df900260e08008807b050c2d482ac802300f400840558b6a157a025c3eb05d1011e08280e080870fac341403f865629147f3807080530eec17b86228033013c041901d0d51005600184bc8023010c0258a8c801709f443240099a16340c1f98aee8007000c0048ef1096e3ea403390970b5240cc0ec8419001619d433e84d70bde02cc05d80068017000c0048a4b096e019c81983b1005225d484b837f1de2389c03085a9001642442b8852519460ccc15040098006002400c800b0052004401980232096442c7e1834f06a23942008c00300163db400480190ad600fc0088595097601542b88fc90052005402340559dfe17fa023c0b701620b7409a40158012004401480030032002c2b585950ae2005409d84f3069e064c14340118006002400c800b0ad6161c7b683e1007e16248488561002a169433484df1a1e425c81980610022009419980568017403c005403f8006002400c8029002a00fc1a8804700ce12ec2a4856b0ae2442c41785951eee007c03f80b6808f000c1a880290012005481981d912821ba42a482c3047500fe0048003003200fc84b894105ae07ba01fc009000600640148561002a019c24a85490ad615c42ca8177007e19cc34685c900ba171c1d1804702323ebc1e18e2d1ca20d3c885404792aa27fc0d5908a807f000c00480192122005403385490ad61624270803f0b2a3db40148055008e04ec278834f0a620afc19a8f9a80cf000c00a859b0b0e137a023c055001200a400a80030032424425584bb0a92011c7b685710b12138401f8067069e3dc48858f770616007c16d8fc280cf0d6c1b68193115901560018009002a019a014c003001200541ac8357005201546928fe70d1a1c34033c69b1c661c8c2ca804680ab019c02a8029002a0d6484e8ef1050625046f0406780aa00a40018357002a0024235835906a619d433c867d099e006409c85c90b8e3bc40598f411cde22b202ac0030122023c3ec81b480530024001835906ae0054014859b0b0e1e942cf83530ac2) (ReplayFast.packedGroup 6 0x2c5a00dc06d0056001400d8023041e017c0348027192605446774027843a012c0234023800a01b4015801b026a01a4011800500da00ac00d804880170014036802b003604d402f80690016009402c400b841e009c1b0800b024223a200dc05f00da01a4012801b1eca013c0418e630cda166c0da846914e60d4c318836b008200d2017c06b162d006e00d8353005d01060208365137100b60168d2480e7051c6924071819a3492037c1391a4901a62aa8d2480c31a34692405d8d123492008c0111181015e5288d2480a7349473983ca809b2914692403f8d5a002201ece731a4900ee30288c0806f1bec37e402b8aa63492014cfc71a4900767828d24801b00a4002400991ee007400280091232016c014805714963492004cd2500e20074003806f125a003448a84db075600ac0048537006d00ae692806f125a01c4006801d000e246448a83ab0012291449985a311ae00ac47282b50ce200de739891c80570d3c00e4009869e002402a83c100f636ba00ecd2500e22454037892d001a1bd4462803706b222f400e802b123200ec01e402b80e22314006802a803b3494037892d00e22454462803706b222f447b86f5148a24cc00e803b80de24b40388915075600ea015c05b123a014c03f8068803b24644ba8056801b349403889150a6615342aa8553123a246401f81030f0a1e9c3af876d00e6003449680030b561bf400e8457005610c449986190d1240cc1df90250726017478e804c801b349447b80611266003402b40739a4a153448e8553123213042aa853300e2245449b806f125a1ea402189330d12050403c88c480df01bc47b407191ee01bc03888c500e624b2038cd2511ee021404089191a4a001c1a7807b000a05cc2a6800905ba01c2040cd25000a016c256817280e3015462383570242216201ecf05126500de69282c9089a01c448c83ab006e170c01e40739a4a020442c8a3500e22464012801700aa01ca040cd2500e22464091802506a623947538731010e1e1c00b805509c61304040854d1239021e69288f7010b292c02b40819a4a0d4c1ac8fe71a4a239415982c9004a23dc16682cb0e561cd448e82ef0b86235a034c91d004a01a446b832d14bd01fe692868d00f22464038c2c900e101e669282c9006e1a6a039c2c9015e086c4728351059901c603f8d2480df000c02b40159a4a153400a4023a03a3d940418081186e30ec061802300de0f8c61c40638d3a3492030c0430229017e8108d248073017c58d805f1b3e01846cd4021920e32f46c280631b1100668128d24800b0014009c007069e01ea002c007000a00261a78372800b0014003c97d1a4900166929021000a05540b6816b1391001686980070aaa00141b44007800e057c0b18034800f004c6c540058012020400f834f06ae020c05f819501820084014805b158640743368201009e001c1b98355003208f401c8b851762217442f8005007e33ca01cc17501fa250c090818e8013013c003834f06e60804336808101064074561835706aa0b8c010801f018202fc00c80730cf608f40ca8009007203f40128956807308b41268039116501b63508d2480cb38cc6924015802a1662015c04b005601c202fc06500be01b458e406580ca2c8a035cd8500d6361a02dc8071a4900ee091803a80b330f402c8c37120e30e402f806d153e30ec07b808480b3016c02c8c3b197a30e203bcd2502ae003a023c6ad11d5003e02383b7096e003c387813c801f1bf435985f3001d00ee01d901b038d011e02386b900561bf2023c0030d72010c023406580ca369203ac557043e1a72038c415105501be1f6882a80db0fdc415406b87e620aa032c3f91055018e202882a80c31044415405f87fe20aa02dc403105501661f8882a80ab14f441540538a7220aa025c3cd105500562c28014809300940324047936224b201ec91911ae00f44624045896e076a021c5f710550106172836508fd00fe1d2882a807b0b2437a8859024a130c26080150ae6247201bc6fb00ea155437d8553006e24b40128555105614cc04382cf056623941a88040806f20ac01b83a514a6000c527403b83fe0b4201ccd851af20e146794037874e20aa01ac00519d500be03d8368802b0054476402d8d1200fc4fa402b8bf220aa014c00700e1007624b882a802f0ea441540158d5a2492008d06911d1003e3558a1c801b16c46f28bb90c7e3c14812886b1ffa159c87382f1083a10ba004c201203a1732003c00712fa0862003c01105ba004416d80070d220022003c007001300441958561001e0d3c00e80530051001e00a801d00560044195835706aa00bc05580630ac2005c2ca8007056e002484b8055005a121c0068037097600d43f2806f01ae155c01d844a806f0d1c22f8c3302ca2c52017c011065600ac2588a20805b17b42f482fb0cf211d427b85568057007400a800703d50076008832b002a001c027808303b60d5c040866d017e0d3c00f81950ac21b7442b401787de005400382de8023005c1708015042a001c00e8639002e0b2438a834f06ae0d5402c8719002211041508f770056102431c87170b2a01ac0b28b1916362c8423d802d04ce38ac84f8b0504d21902016c077020203740d387a10be21b941d281268057333c66683f315a5007610080179f4a19b47d28015000e085431c80171f8e)) (q (ReplayFast.packedGroup 4 0xc02a8005000200341a78007108a232446c817d00290016009800180360002001c01911d1000601f8003003223a4000801f009a00f402b88eb063a26b2001c01911de23a400b8011000a0024001802d06a2002a002c01900a20d4c002800e8023006402a88e88013006400f88e90e5e09f4008400391e200060048001006e000c4d840018032000447486ad0002006448c4001803e00040378043002e0154351401f807e230200dc003006d006600c802b003613c403e806500c2016c03890d300ee019a00dc67500c90066015859e800304740004011804a3ee2007c32d0001002e01280071182211446c81df015d0016012800711b200444754001805201b4034805f00020014005814b0032433c869806d00e6009400f801b00b2002400788c700760d4c08f884106c22112007c0190006363c017800f0555007e012806d0016006400f801b8a2e006a00fc00b00da01cc01c400180be002c0a58033003e00c40a680d3017e034486790d30042018c02e82310c9e0fa4000835106a602940114001804a000430189c88047002c0a680d3029600cc031805d07d2034432780310462434c7e4802512ae00044294021801601cc036401b87ca0f9c01980d3029d002e036806900be00ac03a80250016017c0368069003618ec1f386250042) (ReplayFast.packedGroup 1 0x1b8003000201a4022859e800700dc00080690002007425b80530b39000601f800106ae))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26478 : (runProg 6 (evenMask 217) (s26478,get4 s26478 0) p26478).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H3_R1_H2_R1_H3_R1.H1 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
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
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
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
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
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
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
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
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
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
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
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
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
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
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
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
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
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
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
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
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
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
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2847 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2895 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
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
  have Z3018 := (m.sepC 58 (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3179 := (m.upC 61 0 [60, 63] (by decide))
  have Z3184 := (m.upC 61 0 [63, 57] (by decide))
  have Z3185 := (m.upC 61 0 [63, 53] (by decide))
  have Z3186 := (m.upC 61 0 [63, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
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
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3666 := (m.bitC 36 3 (by decide))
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
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4177 := (m.poolC true [19, 55] [2] 0 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4198 := (m.poolC true [21, 28] [2] 1 0 (by decide))
  have Z4202 := (m.poolC true [21, 31] [2] 1 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4234 := (m.poolC true [21, 50] [2] 1 0 (by decide))
  have Z4238 := (m.poolC true [21, 52] [2] 1 0 (by decide))
  have Z4242 := (m.poolC true [21, 55] [2] 1 0 (by decide))
  have Z4250 := (m.poolC true [21, 62] [2] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4410 := (m.poolC true [28, 55] [2] 1 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4477 := (m.poolC true [35, 42] [2] 0 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4710 := (m.poolC true [52, 55] [2] 1 0 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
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
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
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
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h12 h20 h64 h76 h80 h84 h94 h96 h112 h116 h127
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u30 := (R u94 Z1500 94)
  have u48 := (R u112 Z2454 112)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u64 (R u62 Z3179 62) 64)
  have u58 := (R u64 (R u62 Z3184 62) 64)
  have u54 := (R u64 (R u62 Z3185 62) 64)
  have u46 := (R u64 (R u62 Z3186 62) 64)
  have u125 := (R u126 (R u94 Z3199 94) 126)
  have u128 := (R u126 (R u94 Z3203 94) 126)
  have u122 := (R u126 (R u94 Z3206 94) 126)
  have u118 := (R u126 (R u94 Z3208 94) 126)
  have u110 := (R u126 (R u94 Z3209 94) 126)
  have good : Claims4 f s26478 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4242,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z887 u20 20),(R (R Z5607 u96 96) u127 127),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1829,(R Z7072 u80 80),Z1829,Z1829⟩,Z2680⟩,⟨⟨(R (R Z191 u76 76) u84 84),(R Z4979 u96 96),(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨(R u71 Z1163 71),Z6715,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u71 Z2007 71),Z7206,(R u71 Z2007 71),(R u71 Z2007 71)⟩,Z3018⟩,⟨⟨(R u1 Z392 1),(R (R Z5132 u20 20) u84 84),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1379,Z6817,Z1379,Z1379⟩,⟨Z2198,(R Z7465 u80 80),Z2198,Z2198⟩,Z3458⟩,⟨⟨Z620,Z5377,Z620,Z620⟩,⟨Z1614,Z6919,Z1614,Z1614⟩,⟨(R Z2426 u48 48),(R Z7703 u116 116),(R Z2426 u48 48),(R Z2426 u48 48)⟩,Z3708⟩⟩,⟨⟨⟨(R u65 Z22 65),(R Z4462 u96 96),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z943,(R Z5650 u96 96),Z943,Z943⟩,⟨Z1853,Z7097,Z1853,Z1853⟩,Z2825⟩,⟨⟨Z271,Z5017,Z271,Z271⟩,⟨Z1224,Z6739,Z1224,Z1224⟩,⟨Z2057,Z7265,Z2057,Z2057⟩,(R (R (R Z3123 u116 116) u122 122) u128 128)⟩,⟨⟨(R u12 Z453 12),(R (R Z5168 u20 20) u84 84),(R u12 Z453 12),(R u12 Z453 12)⟩,⟨(R u12 Z1404 12),Z6845,(R u12 Z1404 12),(R u12 Z1404 12)⟩,⟨Z2233,(R Z7510 u116 116),Z2233,Z2233⟩,Z3546⟩,⟨⟨Z653,Z5429,Z653,Z653⟩,⟨Z1706,(R Z6942 u80 80),Z1706,Z1706⟩,⟨Z2507,Z7753,Z2507,Z2507⟩,Z3763⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4906 u20 20) u84 84),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1073,(R Z5706 u127 127),Z1073,Z1073⟩,⟨Z1908,Z7138,Z1908,Z1908⟩,Z2854⟩,⟨⟨(R u71 Z321 71),(R (R (R Z5075 u20 20) u84 84) u96 96),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u121 Z1276 121),Z6756,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u57 Z2086 57),(R Z7302 u80 80),(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3328⟩,⟨⟨Z519,(R Z5207 u127 127),Z519,Z519⟩,⟨(R u94 Z1476 94),(R Z6867 u116 116),(R u94 Z1476 94),(R u94 Z1476 94)⟩,⟨(R u12 Z2262 12),Z7579,(R u12 Z2262 12),(R u12 Z2262 12)⟩,Z3610⟩,⟨⟨(R u7 Z716 7),(R Z5502 u127 127),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1759,Z6994,Z1759,Z1759⟩,⟨(R (R Z2581 u54 54) u58 58),(R Z7789 u116 116),(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,Z3830⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4936 u127 127),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u94 Z1116 94),Z5779,(R u94 Z1116 94),(R u94 Z1116 94)⟩,⟨Z1957,Z7159,Z1957,Z1957⟩,(R (R (R Z2925 u116 116) u118 118) u128 128)⟩,⟨⟨(R u7 Z338 7),(R (R Z5111 u20 20) u84 84),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u94 Z1331 94),(R Z6784 u80 80),(R u94 Z1331 94),(R u94 Z1331 94)⟩,⟨(R (R Z2159 u46 46) u58 58),(R Z7407 u80 80),(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,Z3388⟩,⟨⟨(R u12 Z555 12),(R Z5284 u127 127),(R u12 Z555 12),(R u12 Z555 12)⟩,⟨Z1560,Z6890,Z1560,Z1560⟩,⟨(R (R Z2319 u46 46) u61 61),Z7622,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,Z3661⟩,⟨⟨(R Z782 u48 48),(R Z5550 u127 127),(R Z782 u48 48),(R Z782 u48 48)⟩,⟨Z1813,Z7044,Z1813,Z1813⟩,⟨Z2656,(R Z7830 u116 116),Z2656,Z2656⟩,Z4114⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z4278,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z909,(R Z5615 u96 96),Z909,Z909⟩,⟨Z1833,(R Z7076 u80 80),Z1833,Z1833⟩,(R Z2692 u20 20)⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4983 u96 96),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u71 Z1171 71),Z6720,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u71 Z2016 71),Z7220,(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R u121 Z3046 121)⟩,⟨⟨(R u65 Z421 65),(R (R Z5136 u20 20) u84 84),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1386,Z6825,Z1386,Z1386⟩,⟨Z2216,(R Z7470 u80 80),Z2216,Z2216⟩,Z3489⟩,⟨⟨Z629,Z5395,Z629,Z629⟩,⟨(R u1 Z1663 1),Z6925,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u112 Z2431 112),Z7736,(R u112 Z2431 112),(R u112 Z2431 112)⟩,Z3715⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4477,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z964 u84 84),Z5663,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R Z1865 u116 116),Z7111,(R Z1865 u116 116),(R Z1865 u116 116)⟩,Z2832⟩,⟨⟨Z296,Z5034,Z296,Z296⟩,⟨(R Z1232 u96 96),Z6743,(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨Z2062,Z7272,Z2062,Z2062⟩,(R u64 (R u62 Z3265 62) 64)⟩,⟨⟨Z473,(R (R Z5180 u20 20) u84 84),Z473,Z473⟩,⟨(R u12 Z1413 12),Z6851,(R u12 Z1413 12),(R u12 Z1413 12)⟩,⟨Z2237,Z7522,Z2237,Z2237⟩,Z3551⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R Z5434 u96 96),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨Z1726,Z6955,Z1726,Z1726⟩,⟨(R u121 Z2535 121),(R Z7768 u116 116),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3782⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4910 u20 20) u84 84),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1077,(R Z5724 u127 127),Z1077,Z1077⟩,⟨Z1922,(R Z7143 u116 116),Z1922,Z1922⟩,(R Z2872 u127 127)⟩,⟨⟨(R u71 Z326 71),(R (R (R Z5089 u20 20) u84 84) u96 96),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1288,Z6760,Z1288,Z1288⟩,⟨(R u121 Z2115 121),Z7339,(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z3357⟩,⟨⟨(R Z541 u76 76),(R Z5222 u96 96),(R Z541 u76 76),(R Z541 u76 76)⟩,⟨Z1487,(R Z6876 u116 116),Z1487,Z1487⟩,⟨Z2271,Z7591,Z2271,Z2271⟩,Z3632⟩,⟨⟨(R u7 Z723 7),(R Z5511 u96 96),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1764,Z7001,Z1764,Z1764⟩,⟨(R (R (R Z2608 u116 116) u118 118) u122 122),Z7798,(R (R (R Z2608 u116 116) u118 118) u122 122),(R (R (R Z2608 u116 116) u118 118) u122 122)⟩,Z3861⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4944,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u7 Z1132 7),Z5791,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R (R Z1976 u110 110) u118 118),(R Z7168 u116 116),(R (R Z1976 u110 110) u118 118),(R (R Z1976 u110 110) u118 118)⟩,(R (R (R Z2930 u116 116) u118 118) u128 128)⟩,⟨⟨(R u7 Z342 7),(R (R (R Z5117 u20 20) u84 84) u96 96),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1347,(R Z6788 u80 80),Z1347,Z1347⟩,⟨Z2164,(R Z7430 u80 80),Z2164,Z2164⟩,Z3425⟩,⟨⟨(R u12 Z559 12),Z5317,(R u12 Z559 12),(R u12 Z559 12)⟩,⟨Z1578,Z6894,Z1578,Z1578⟩,⟨Z2336,Z7648,Z2336,Z2336⟩,Z3671⟩,⟨⟨(R u1 Z823 1),(R Z5580 u127 127),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1817,(R Z7051 u116 116),Z1817,Z1817⟩,⟨(R Z2660 u116 116),(R Z7849 u116 116),(R Z2660 u116 116),(R Z2660 u116 116)⟩,(R (R Z4177 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4410,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R Z913 u84 84),(R (R Z5631 u96 96) u127 127),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1837,Z7083,Z1837,Z1837⟩,Z2757⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4990 u96 96) u127 127),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1177,Z6727,Z1177,Z1177⟩,⟨(R u71 Z2022 71),Z7248,(R u71 Z2022 71),(R u71 Z2022 71)⟩,(R u121 Z3059 121)⟩,⟨⟨(R u65 Z428 65),(R (R Z5145 u20 20) u84 84),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1390,Z6832,Z1390,Z1390⟩,⟨Z2221,(R (R Z7484 u80 80) u116 116),Z2221,Z2221⟩,Z3503⟩,⟨⟨Z641,(R Z5417 u127 127),Z641,Z641⟩,⟨(R u65 Z1692 65),(R Z6932 u80 80),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2440,Z7741,Z2440,Z2440⟩,Z3737⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4602,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z969,Z5678,Z969,Z969⟩,⟨Z1871,Z7124,Z1871,Z1871⟩,Z2839⟩,⟨⟨(R u7 Z306 7),(R Z5056 u127 127),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u57 Z1239 57),Z6747,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u112 Z2070 112),(R Z7285 u116 116),(R u112 Z2070 112),(R u112 Z2070 112)⟩,(R u64 (R u62 Z3277 62) 64)⟩,⟨⟨(R Z487 u76 76),(R (R Z5185 u20 20) u84 84),(R Z487 u76 76),(R Z487 u76 76)⟩,⟨(R (R Z1443 u76 76) u96 96),Z6856,(R (R Z1443 u76 76) u96 96),(R (R Z1443 u76 76) u96 96)⟩,⟨Z2241,Z7535,Z2241,Z2241⟩,Z3569⟩,⟨⟨(R u94 Z686 94),Z5444,(R u94 Z686 94),(R u94 Z686 94)⟩,⟨Z1741,Z6973,Z1741,Z1741⟩,⟨(R u121 Z2544 121),(R Z7774 u116 116),(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3801⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4915 u20 20) u84 84),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1103,(R Z5749 u127 127),Z1103,Z1103⟩,⟨Z1928,Z7149,Z1928,Z1928⟩,(R Z2877 u127 127)⟩,⟨⟨(R u71 Z330 71),(R (R Z5094 u20 20) u84 84),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R (R Z1314 u30 30) u58 58),(R Z6764 u80 80),(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,⟨(R u121 Z2123 121),Z7358,(R u121 Z2123 121),(R u121 Z2123 121)⟩,Z3375⟩,⟨⟨(R u12 Z547 12),(R Z5241 u96 96),(R u12 Z547 12),(R u12 Z547 12)⟩,⟨(R u126 (R u94 Z1535 94) 126),(R Z6881 u116 116),(R u126 (R u94 Z1535 94) 126),(R u126 (R u94 Z1535 94) 126)⟩,⟨(R u112 Z2279 112),(R Z7595 u116 116),(R u112 Z2279 112),(R u112 Z2279 112)⟩,Z3642⟩,⟨⟨(R u71 Z746 71),(R Z5517 u96 96),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1788,Z7009,Z1788,Z1788⟩,⟨Z2613,(R Z7810 u116 116),Z2613,Z2613⟩,Z3881⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4951 u127 127),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u7 Z1141 7),(R Z5837 u127 127),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u7 Z1986 7),(R Z7191 u80 80),(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,⟨⟨(R u71 Z363 71),(R (R (R Z5122 u20 20) u84 84) u96 96),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1369,Z6794,Z1369,Z1369⟩,⟨(R (R Z2183 u110 110) u122 122),(R Z7449 u80 80),(R (R Z2183 u110 110) u122 122),(R (R Z2183 u110 110) u122 122)⟩,Z3441⟩,⟨⟨(R u12 Z564 12),(R Z5342 u96 96),(R u12 Z564 12),(R u12 Z564 12)⟩,⟨(R Z1600 u96 96),Z6898,(R Z1600 u96 96),(R Z1600 u96 96)⟩,⟨(R (R Z2346 u110 110) u125 125),Z7688,(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,Z3679⟩,⟨⟨(R u65 Z847 65),(R Z5589 u96 96),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1821,Z7060,Z1821,Z1821⟩,(R Z2664 u116 116),(R (R (R Z4188 u20 20) u84 84) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4450 u96 96),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z938 u20 20),(R (R Z5642 u96 96) u127 127),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1846,Z7088,Z1846,Z1846⟩,(R (R Z2766 u118 118) u125 125)⟩,⟨⟨Z267,(R Z5011 u127 127),Z267,Z267⟩,⟨(R Z1203 u20 20),(R Z6733 u80 80),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R Z2052 u48 48),Z7258,(R Z2052 u48 48),(R Z2052 u48 48)⟩,Z3107⟩,⟨⟨Z440,(R (R (R Z5156 u20 20) u84 84) u127 127),Z440,Z440⟩,⟨Z1394,Z6840,Z1394,Z1394⟩,⟨Z2225,Z7492,Z2225,Z2225⟩,Z3519⟩,⟨⟨Z649,Z5421,Z649,Z649⟩,⟨(R u65 Z1700 65),(R Z6938 u80 80),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R u112 (R (R Z2503 u80 80) u110 110) 112) u128 128),(R Z7746 u116 116),(R (R u112 (R (R Z2503 u80 80) u110 110) 112) u128 128),(R (R u112 (R (R Z2503 u80 80) u110 110) 112) u128 128)⟩,Z3753⟩⟩,⟨⟨⟨Z35,(R Z4726 u127 127),Z35,Z35⟩,⟨Z1046,Z5699,Z1046,Z1046⟩,⟨Z1895,Z7130,Z1895,Z1895⟩,Z2849⟩,⟨⟨(R u7 Z317 7),(R (R Z5068 u20 20) u84 84),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u121 Z1268 121),Z6751,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u112 Z2074 112),(R Z7297 u80 80),(R u112 Z2074 112),(R u112 Z2074 112)⟩,Z3319⟩,⟨⟨Z491,(R (R Z5190 u20 20) u84 84),Z491,Z491⟩,⟨Z1461,(R Z6861 u116 116),Z1461,Z1461⟩,⟨(R u12 Z2251 12),Z7539,(R u12 Z2251 12),(R u12 Z2251 12)⟩,Z3593⟩,⟨⟨(R u7 Z707 7),(R Z5463 u127 127),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1754,Z6988,Z1754,Z1754⟩,⟨(R u121 Z2551 121),(R Z7780 u116 116),(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3822⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R (R Z4920 u20 20) u84 84) u127 127),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1108,(R Z5760 u127 127),Z1108,Z1108⟩,⟨(R (R Z1949 u46 46) u54 54),Z7155,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,Z2888⟩,⟨⟨Z334,(R (R (R Z5102 u20 20) u84 84) u96 96),Z334,Z334⟩,⟨Z1322,(R Z6777 u116 116),Z1322,Z1322⟩,⟨Z2131,Z7384,Z2131,Z2131⟩,Z3382⟩,⟨⟨(R u12 Z551 12),Z5248,(R u12 Z551 12),(R u12 Z551 12)⟩,⟨(R u126 (R u94 Z1546 94) 126),(R Z6886 u80 80),(R u126 (R u94 Z1546 94) 126),(R u126 (R u94 Z1546 94) 126)⟩,⟨Z2295,Z7600,Z2295,Z2295⟩,Z3649⟩,⟨⟨(R u12 Z759 12),Z5523,(R u12 Z759 12),(R u12 Z759 12)⟩,⟨Z1799,Z7039,Z1799,Z1799⟩,⟨Z2632,Z7823,Z2632,Z2632⟩,Z4084⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z4965 u127 127),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u7 Z1148 7),(R Z5868 u127 127),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u7 Z1993 7),(R Z7198 u80 80),(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R u121 Z2961 121)⟩,⟨⟨(R u71 Z370 71),(R (R Z5127 u20 20) u84 84),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1374,Z6811,Z1374,Z1374⟩,⟨(R (R Z2188 u110 110) u122 122),(R (R Z7459 u80 80) u116 116),(R (R Z2188 u110 110) u122 122),(R (R Z2188 u110 110) u122 122)⟩,Z3447⟩,⟨⟨Z602,(R (R Z5351 u96 96) u127 127),Z602,Z602⟩,⟨(R (R Z1604 u96 96) u127 127),Z6903,(R (R Z1604 u96 96) u127 127),(R (R Z1604 u96 96) u127 127)⟩,⟨Z2413,Z7697,Z2413,Z2413⟩,Z3692⟩,⟨⟨(R u65 Z854 65),(R (R Z5597 u96 96) u127 127),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1825,(R Z7066 u116 116),Z1825,Z1825⟩,Z2672,Z4218⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4250 u127 127),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z897,(R Z5608 u96 96),Z897,Z897⟩,⟨Z1830,(R Z7073 u80 80),Z1830,Z1830⟩,Z2683⟩,⟨⟨(R (R Z192 u76 76) u84 84),(R Z4980 u96 96),(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨(R u71 Z1165 71),(R Z6716 u80 80),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u71 Z2010 71),Z7211,(R u71 Z2010 71),(R u71 Z2010 71)⟩,(R u57 Z3030 57)⟩,⟨⟨(R u1 Z398 1),(R (R Z5133 u20 20) u84 84),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1381,Z6818,Z1381,Z1381⟩,⟨Z2207,(R (R Z7466 u80 80) u116 116),Z2207,Z2207⟩,Z3469⟩,⟨⟨Z621,Z5378,Z621,Z621⟩,⟨(R u64 Z1616 64),Z6922,(R u64 Z1616 64),(R u64 Z1616 64)⟩,⟨Z2427,Z7704,Z2427,Z2427⟩,Z3710⟩⟩,⟨⟨⟨(R u65 Z23 65),(R Z4464 u96 96),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z954,(R (R Z5651 u96 96) u127 127),Z954,Z954⟩,⟨Z1857,Z7098,Z1857,Z1857⟩,Z2826⟩,⟨⟨Z288,Z5019,Z288,Z288⟩,⟨(R (R Z1229 u84 84) u96 96),Z6740,(R (R Z1229 u84 84) u96 96),(R (R Z1229 u84 84) u96 96)⟩,⟨(R u112 Z2058 112),Z7267,(R u112 Z2058 112),(R u112 Z2058 112)⟩,(R u64 Z3219 64)⟩,⟨⟨(R u12 Z456 12),(R (R Z5170 u20 20) u84 84),(R u12 Z456 12),(R u12 Z456 12)⟩,⟨(R u12 Z1406 12),(R Z6846 u116 116),(R u12 Z1406 12),(R u12 Z1406 12)⟩,⟨Z2234,Z7513,Z2234,Z2234⟩,Z3547⟩,⟨⟨Z654,(R Z5431 u96 96),Z654,Z654⟩,⟨Z1712,Z6950,Z1712,Z1712⟩,⟨(R u57 Z2509 57),Z7754,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3775⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4907 u20 20) u84 84),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1074,(R Z5707 u127 127),Z1074,Z1074⟩,⟨Z1919,Z7139,Z1919,Z1919⟩,Z2855⟩,⟨⟨(R u71 Z322 71),(R (R Z5086 u20 20) u84 84),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u121 Z1277 121),Z6757,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u57 Z2089 57),(R Z7303 u80 80),(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3351⟩,⟨⟨Z535,Z5208,Z535,Z535⟩,⟨(R u94 Z1481 94),Z6868,(R u94 Z1481 94),(R u94 Z1481 94)⟩,⟨(R Z2263 u48 48),Z7588,(R Z2263 u48 48),(R Z2263 u48 48)⟩,Z3611⟩,⟨⟨(R u7 Z719 7),(R Z5508 u127 127),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1760,Z6995,Z1760,Z1760⟩,⟨(R (R Z2585 u54 54) u58 58),(R Z7792 u116 116),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,Z3833⟩⟩,⟨⟨⟨Z87,Z4937,Z87,Z87⟩,⟨(R u94 Z1119 94),Z5780,(R u94 Z1119 94),(R u94 Z1119 94)⟩,⟨Z1963,Z7160,Z1963,Z1963⟩,(R (R (R Z2926 u116 116) u118 118) u128 128)⟩,⟨⟨(R u7 Z339 7),(R (R Z5113 u20 20) u84 84),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R Z1338 u122 122),(R Z6785 u80 80),(R Z1338 u122 122),(R Z1338 u122 122)⟩,⟨(R Z2160 u58 58),(R Z7413 u80 80),(R Z2160 u58 58),(R Z2160 u58 58)⟩,Z3390⟩,⟨⟨(R u12 Z556 12),(R Z5302 u127 127),(R u12 Z556 12),(R u12 Z556 12)⟩,⟨Z1563,Z6891,Z1563,Z1563⟩,⟨(R (R Z2320 u46 46) u61 61),Z7634,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3663⟩,⟨⟨Z811,Z5551,Z811,Z811⟩,⟨Z1814,Z7046,Z1814,Z1814⟩,⟨Z2657,(R Z7838 u116 116),Z2657,Z2657⟩,(R (R (R Z4139 u20 20) u84 84) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z4294,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z910,(R (R Z5616 u96 96) u127 127),Z910,Z910⟩,⟨Z1834,(R Z7077 u80 80),Z1834,Z1834⟩,Z2719⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4985 u96 96),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u71 Z1172 71),Z6721,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u71 Z2018 71),Z7223,(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R u121 Z3047 121)⟩,⟨⟨(R u65 Z422 65),(R (R (R Z5137 u20 20) u84 84) u127 127),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1387,(R Z6827 u116 116),Z1387,Z1387⟩,⟨Z2217,(R (R Z7472 u80 80) u116 116),Z2217,Z2217⟩,Z3498⟩,⟨⟨Z632,(R Z5407 u127 127),Z632,Z632⟩,⟨(R u1 Z1666 1),Z6926,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u112 Z2432 112),Z7737,(R u112 Z2432 112),(R u112 Z2432 112)⟩,Z3716⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4510 u127 127),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z966 u84 84),Z5666,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R Z1867 u116 116),Z7114,(R Z1867 u116 116),(R Z1867 u116 116)⟩,Z2834⟩,⟨⟨Z297,(R Z5035 u127 127),Z297,Z297⟩,⟨(R (R Z1233 u84 84) u96 96),Z6744,(R (R Z1233 u84 84) u96 96),(R (R Z1233 u84 84) u96 96)⟩,⟨(R u112 Z2064 112),Z7273,(R u112 Z2064 112),(R u112 Z2064 112)⟩,(R u64 (R u62 Z3266 62) 64)⟩,⟨⟨Z476,(R (R Z5181 u20 20) u84 84),Z476,Z476⟩,⟨Z1424,Z6852,Z1424,Z1424⟩,⟨Z2238,Z7531,Z2238,Z2238⟩,Z3563⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z5437 u96 96),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1729,Z6956,Z1729,Z1729⟩,⟨(R u121 Z2538 121),Z7769,(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3795⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4911 u20 20) u84 84),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1079,Z5739,Z1079,Z1079⟩,⟨Z1923,Z7144,Z1923,Z1923⟩,(R Z2873 u127 127)⟩,⟨⟨(R u71 Z327 71),(R (R Z5090 u20 20) u84 84),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R (R Z1310 u30 30) u58 58),Z6761,(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,⟨(R u121 Z2117 121),Z7349,(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3359⟩,⟨⟨(R Z543 u76 76),(R Z5234 u127 127),(R Z543 u76 76),(R Z543 u76 76)⟩,⟨Z1490,Z6877,Z1490,Z1490⟩,⟨(R u112 Z2273 112),Z7592,(R u112 Z2273 112),(R u112 Z2273 112)⟩,Z3633⟩,⟨⟨(R u7 Z725 7),(R Z5512 u96 96),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1770,Z7004,Z1770,Z1770⟩,⟨(R (R Z2610 u116 116) u122 122),Z7799,(R (R Z2610 u116 116) u122 122),(R (R Z2610 u116 116) u122 122)⟩,Z3866⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4947,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u7 Z1135 7),Z5807,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z1977,Z7169,Z1977,Z1977⟩,(R u57 Z2945 57)⟩,⟨⟨(R u7 Z343 7),(R (R (R Z5118 u20 20) u84 84) u96 96),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1349,(R Z6789 u80 80),Z1349,Z1349⟩,⟨Z2166,(R Z7444 u80 80),Z2166,Z2166⟩,Z3427⟩,⟨⟨(R u12 Z560 12),Z5330,(R u12 Z560 12),(R u12 Z560 12)⟩,⟨Z1579,Z6895,Z1579,Z1579⟩,⟨(R (R Z2342 u110 110) u125 125),Z7652,(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,Z3674⟩,⟨⟨(R u65 Z840 65),(R Z5583 u127 127),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1818,Z7055,Z1818,Z1818⟩,⟨(R Z2661 u116 116),(R Z7851 u116 116),(R Z2661 u116 116),(R Z2661 u116 116)⟩,(R (R Z4179 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4422 u96 96),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z914 u84 84),(R Z5639 u96 96),(R Z914 u84 84),(R Z914 u84 84)⟩,⟨Z1838,Z7084,Z1838,Z1838⟩,Z2758⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4992,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1182,(R Z6729 u116 116),Z1182,Z1182⟩,⟨(R u71 Z2023 71),Z7250,(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R u121 Z3060 121)⟩,⟨⟨(R u65 Z430 65),(R (R Z5146 u20 20) u84 84),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1391,Z6835,Z1391,Z1391⟩,⟨Z2222,(R Z7485 u80 80),Z2222,Z2222⟩,Z3505⟩,⟨⟨Z644,(R Z5418 u96 96),Z644,Z644⟩,⟨(R u65 Z1694 65),(R Z6933 u80 80),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2453 u127 127),Z7742,(R Z2453 u127 127),(R Z2453 u127 127)⟩,Z3738⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4619 u127 127),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1023,(R Z5679 u127 127),Z1023,Z1023⟩,⟨Z1879,(R Z7126 u116 116),Z1879,Z1879⟩,Z2843⟩,⟨⟨(R u7 Z309 7),(R (R (R Z5060 u20 20) u84 84) u96 96),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u57 Z1242 57),Z6748,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u112 Z2071 112),(R Z7288 u116 116),(R u112 Z2071 112),(R u112 Z2071 112)⟩,(R u64 (R u62 Z3279 62) 64)⟩,⟨⟨(R Z488 u76 76),(R (R (R Z5186 u20 20) u84 84) u127 127),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R (R (R Z1445 u76 76) u84 84) u96 96),Z6858,(R (R (R Z1445 u76 76) u84 84) u96 96),(R (R (R Z1445 u76 76) u84 84) u96 96)⟩,⟨Z2242,Z7536,Z2242,Z2242⟩,Z3570⟩,⟨⟨(R u94 Z695 94),Z5445,(R u94 Z695 94),(R u94 Z695 94)⟩,⟨Z1744,Z6978,Z1744,Z1744⟩,⟨(R u121 Z2547 121),Z7775,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3806⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4916 u20 20) u84 84),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u94 Z1104 94),(R Z5751 u127 127),(R u94 Z1104 94),(R u94 Z1104 94)⟩,⟨Z1931,(R Z7150 u116 116),Z1931,Z1931⟩,Z2878⟩,⟨⟨(R u71 Z331 71),(R (R Z5097 u20 20) u84 84),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u94 Z1315 94),Z6769,(R u94 Z1315 94),(R u94 Z1315 94)⟩,⟨(R u121 Z2125 121),Z7359,(R u121 Z2125 121),(R u121 Z2125 121)⟩,Z3376⟩,⟨⟨(R u12 Z548 12),(R Z5243 u96 96),(R u12 Z548 12),(R u12 Z548 12)⟩,⟨(R u126 (R u94 Z1536 94) 126),(R Z6883 u116 116),(R u126 (R u94 Z1536 94) 126),(R u126 (R u94 Z1536 94) 126)⟩,⟨(R u112 Z2280 112),Z7596,(R u112 Z2280 112),(R u112 Z2280 112)⟩,Z3644⟩,⟨⟨(R u71 Z748 71),(R Z5519 u96 96),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1789,Z7013,Z1789,Z1789⟩,⟨Z2619,(R Z7813 u116 116),Z2619,Z2619⟩,Z4058⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4952,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u7 Z1143 7),(R Z5859 u127 127),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u7 Z1987 7),(R Z7192 u80 80),(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R u121 Z2955 121)⟩,⟨⟨(R u71 Z364 71),(R (R (R Z5124 u20 20) u84 84) u96 96),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1370,Z6795,Z1370,Z1370⟩,⟨(R (R Z2185 u110 110) u122 122),(R Z7453 u80 80),(R (R Z2185 u110 110) u122 122),(R (R Z2185 u110 110) u122 122)⟩,Z3443⟩,⟨⟨(R u12 Z565 12),(R Z5346 u96 96),(R u12 Z565 12),(R u12 Z565 12)⟩,⟨(R (R Z1601 u96 96) u127 127),(R Z6899 u116 116),(R (R Z1601 u96 96) u127 127),(R (R Z1601 u96 96) u127 127)⟩,⟨(R Z2347 u125 125),Z7689,(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3689⟩,⟨⟨(R u65 Z849 65),(R Z5592 u96 96),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1822,Z7061,Z1822,Z1822⟩,Z2667,Z4198⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4451 u96 96),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z940 u20 20),(R Z5645 u96 96),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1848,Z7091,Z1848,Z1848⟩,(R (R Z2767 u118 118) u125 125)⟩,⟨⟨Z268,Z5012,Z268,Z268⟩,⟨(R Z1205 u20 20),Z6735,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2053,Z7260,Z2053,Z2053⟩,(R (R (R Z3118 u116 116) u122 122) u128 128)⟩,⟨⟨(R u12 Z441 12),(R (R Z5163 u20 20) u84 84),(R u12 Z441 12),(R u12 Z441 12)⟩,⟨Z1395,Z6841,Z1395,Z1395⟩,⟨Z2226,Z7501,Z2226,Z2226⟩,Z3522⟩,⟨⟨Z650,Z5422,Z650,Z650⟩,⟨(R u65 Z1701 65),(R Z6939 u80 80),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R (R u112 (R (R Z2504 u80 80) u110 110) 112) u128 128),Z7749,(R (R u112 (R (R Z2504 u80 80) u110 110) 112) u128 128),(R (R u112 (R (R Z2504 u80 80) u110 110) 112) u128 128)⟩,Z3754⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4732 u127 127),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1049,(R Z5701 u127 127),Z1049,Z1049⟩,⟨Z1897,Z7132,Z1897,Z1897⟩,Z2850⟩,⟨⟨(R u71 Z318 71),(R (R Z5071 u20 20) u84 84),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u121 Z1270 121),Z6753,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u112 Z2076 112),(R Z7298 u80 80),(R u112 Z2076 112),(R u112 Z2076 112)⟩,Z3322⟩,⟨⟨(R Z492 u76 76),(R (R (R Z5191 u20 20) u84 84) u127 127),(R Z492 u76 76),(R Z492 u76 76)⟩,⟨(R (R Z1470 u30 30) u61 61),Z6864,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R u12 Z2252 12),Z7543,(R u12 Z2252 12),(R u12 Z2252 12)⟩,Z3606⟩,⟨⟨(R u7 Z710 7),(R Z5472 u127 127),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1755,(R Z6990 u116 116),Z1755,Z1755⟩,⟨Z2556,Z7781,Z2556,Z2556⟩,Z3823⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4924 u96 96),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u94 Z1110 94),Z5766,(R u94 Z1110 94),(R u94 Z1110 94)⟩,⟨(R (R Z1950 u46 46) u54 54),(R Z7156 u116 116),(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,(R u64 Z2895 64)⟩,⟨⟨(R u7 Z335 7),(R (R Z5103 u20 20) u84 84),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u94 Z1325 94),(R Z6780 u80 80),(R u94 Z1325 94),(R u94 Z1325 94)⟩,⟨Z2136,(R Z7393 u116 116),Z2136,Z2136⟩,Z3384⟩,⟨⟨(R u12 Z552 12),(R Z5267 u127 127),(R u12 Z552 12),(R u12 Z552 12)⟩,⟨(R (R u94 Z1547 94) u96 96),Z6887,(R (R u94 Z1547 94) u96 96),(R (R u94 Z1547 94) u96 96)⟩,⟨Z2310,(R Z7603 u116 116),Z2310,Z2310⟩,Z3651⟩,⟨⟨(R u12 Z769 12),(R Z5531 u127 127),(R u12 Z769 12),(R u12 Z769 12)⟩,⟨Z1803,Z7040,Z1803,Z1803⟩,⟨Z2651,(R Z7825 u116 116),Z2651,Z2651⟩,Z4086⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R Z4966 u96 96),(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨(R u7 Z1149 7),(R Z5872 u127 127),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u7 Z1995 7),(R (R Z7200 u80 80) u116 116),(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R u121 Z2962 121)⟩,⟨⟨(R Z386 u80 80),(R (R Z5128 u20 20) u84 84),(R Z386 u80 80),(R Z386 u80 80)⟩,⟨Z1375,Z6813,Z1375,Z1375⟩,⟨Z2189,(R Z7461 u80 80),Z2189,Z2189⟩,Z3451⟩,⟨⟨Z605,Z5353,Z605,Z605⟩,⟨(R Z1605 u127 127),Z6905,(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨Z2418,Z7698,Z2418,Z2418⟩,Z3694⟩,⟨⟨(R u65 Z856 65),(R Z5598 u96 96),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1826,(R Z7068 u80 80),Z1826,Z1826⟩,Z2674,Z4230⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4274,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z899,(R Z5609 u96 96),Z899,Z899⟩,⟨Z1831,(R Z7074 u80 80),Z1831,Z1831⟩,(R Z2689 u20 20)⟩,⟨⟨(R (R Z193 u76 76) u84 84),(R Z4981 u96 96),(R (R Z193 u76 76) u84 84),(R (R Z193 u76 76) u84 84)⟩,⟨(R u71 Z1167 71),Z6717,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u71 Z2012 71),Z7217,(R u71 Z2012 71),(R u71 Z2012 71)⟩,(R u57 Z3032 57)⟩,⟨⟨(R u65 Z415 65),(R (R Z5134 u20 20) u84 84),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1384,Z6819,Z1384,Z1384⟩,⟨Z2210,(R Z7468 u80 80),Z2210,Z2210⟩,Z3472⟩,⟨⟨Z623,Z5380,Z623,Z623⟩,⟨Z1623,Z6923,Z1623,Z1623⟩,⟨(R u112 Z2428 112),Z7733,(R u112 Z2428 112),(R u112 Z2428 112)⟩,Z3712⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R Z4466 u96 96) u127 127),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z958,(R (R Z5652 u96 96) u127 127),Z958,Z958⟩,⟨Z1859,Z7106,Z1859,Z1859⟩,Z2827⟩,⟨⟨Z294,(R Z5020 u127 127),Z294,Z294⟩,⟨(R (R Z1230 u84 84) u96 96),Z6741,(R (R Z1230 u84 84) u96 96),(R (R Z1230 u84 84) u96 96)⟩,⟨Z2059,Z7269,Z2059,Z2059⟩,(R u64 Z3221 64)⟩,⟨⟨Z459,(R (R (R Z5171 u20 20) u84 84) u127 127),Z459,Z459⟩,⟨Z1407,Z6848,Z1407,Z1407⟩,⟨Z2235,Z7518,Z2235,Z2235⟩,Z3548⟩,⟨⟨Z657,(R Z5432 u96 96),Z657,Z657⟩,⟨Z1723,Z6951,Z1723,Z1723⟩,⟨(R u57 Z2512 57),(R Z7761 u116 116),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3778⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R (R Z4908 u20 20) u84 84) u96 96),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1075,(R Z5716 u127 127),Z1075,Z1075⟩,⟨Z1920,Z7140,Z1920,Z1920⟩,Z2858⟩,⟨⟨(R u71 Z324 71),(R (R (R Z5087 u20 20) u84 84) u127 127),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u121 Z1279 121),Z6758,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u57 Z2095 57),Z7316,(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3352⟩,⟨⟨Z538,(R Z5209 u96 96),Z538,Z538⟩,⟨Z1484,(R Z6872 u116 116),Z1484,Z1484⟩,⟨(R u112 Z2269 112),Z7589,(R u112 Z2269 112),(R u112 Z2269 112)⟩,Z3613⟩,⟨⟨(R u7 Z720 7),(R Z5509 u96 96),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1761,Z6996,Z1761,Z1761⟩,⟨Z2596,Z7793,Z2596,Z2596⟩,Z3840⟩⟩,⟨⟨⟨Z88,(R Z4939 u96 96),Z88,Z88⟩,⟨(R Z1125 u118 118),Z5783,(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R (R Z1971 u110 110) u118 118),Z7162,(R (R Z1971 u110 110) u118 118),(R (R Z1971 u110 110) u118 118)⟩,(R (R Z2928 u118 118) u128 128)⟩,⟨⟨(R u7 Z340 7),(R (R (R Z5114 u20 20) u84 84) u127 127),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1341,(R Z6786 u80 80),Z1341,Z1341⟩,⟨(R (R Z2161 u46 46) u58 58),(R Z7419 u80 80),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,Z3412⟩,⟨⟨(R u12 Z557 12),(R Z5309 u127 127),(R u12 Z557 12),(R u12 Z557 12)⟩,⟨Z1566,Z6892,Z1566,Z1566⟩,⟨Z2332,Z7639,Z2332,Z2332⟩,Z3666⟩,⟨⟨(R u1 Z814 1),(R Z5558 u127 127),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1815,Z7048,Z1815,Z1815⟩,⟨Z2658,(R Z7842 u116 116),Z2658,Z2658⟩,(R (R (R Z4140 u20 20) u84 84) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4318 u96 96),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z911 u84 84),(R (R Z5624 u96 96) u127 127),(R Z911 u84 84),(R Z911 u84 84)⟩,⟨Z1835,(R Z7078 u80 80),Z1835,Z1835⟩,Z2735⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4987 u96 96),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u71 Z1174 71),Z6723,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u71 Z2019 71),Z7227,(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R u121 Z3048 121)⟩,⟨⟨(R u65 Z424 65),(R (R Z5138 u20 20) u84 84),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1388,Z6828,Z1388,Z1388⟩,⟨Z2219,(R Z7475 u80 80),Z2219,Z2219⟩,Z3500⟩,⟨⟨Z635,(R Z5411 u127 127),Z635,Z635⟩,⟨(R u1 Z1672 1),Z6927,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u112 Z2434 112),Z7738,(R u112 Z2434 112),(R u112 Z2434 112)⟩,Z3727⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4570,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z967 u84 84),Z5670,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R Z1869 u116 116),(R Z7116 u116 116),(R Z1869 u116 116),(R Z1869 u116 116)⟩,Z2836⟩,⟨⟨Z298,(R Z5046 u127 127),Z298,Z298⟩,⟨(R (R Z1234 u84 84) u96 96),Z6745,(R (R Z1234 u84 84) u96 96),(R (R Z1234 u84 84) u96 96)⟩,⟨(R u112 Z2067 112),Z7274,(R u112 Z2067 112),(R u112 Z2067 112)⟩,(R u64 (R u62 Z3268 62) 64)⟩,⟨⟨Z484,(R (R (R Z5182 u20 20) u84 84) u127 127),Z484,Z484⟩,⟨(R (R (R Z1441 u76 76) u84 84) u96 96),(R Z6854 u116 116),(R (R (R Z1441 u76 76) u84 84) u96 96),(R (R (R Z1441 u76 76) u84 84) u96 96)⟩,⟨Z2239,Z7532,Z2239,Z2239⟩,Z3566⟩,⟨⟨Z683,(R Z5438 u96 96),Z683,Z683⟩,⟨Z1734,(R Z6957 u116 116),Z1734,Z1734⟩,⟨(R u121 Z2541 121),Z7771,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3799⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4912 u20 20) u84 84),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1082,Z5741,Z1082,Z1082⟩,⟨Z1924,Z7145,Z1924,Z1924⟩,(R Z2875 u127 127)⟩,⟨⟨(R u71 Z328 71),(R (R Z5092 u20 20) u84 84),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R (R Z1311 u30 30) u58 58),(R Z6762 u116 116),(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,⟨(R u121 Z2119 121),Z7354,(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3372⟩,⟨⟨(R Z544 u76 76),(R Z5236 u96 96),(R Z544 u76 76),(R Z544 u76 76)⟩,⟨(R Z1499 u125 125),Z6878,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R u112 Z2274 112),Z7593,(R u112 Z2274 112),(R u112 Z2274 112)⟩,Z3635⟩,⟨⟨(R u71 Z742 71),(R Z5515 u96 96),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1773,Z7005,Z1773,Z1773⟩,⟨(R (R Z2611 u118 118) u122 122),(R Z7801 u116 116),(R (R Z2611 u118 118) u122 122),(R (R Z2611 u118 118) u122 122)⟩,Z3868⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4948,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u7 Z1137 7),Z5808,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u7 Z1981 7),(R Z7170 u116 116),(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R u57 Z2946 57)⟩,⟨⟨(R u7 Z344 7),(R (R (R Z5119 u20 20) u84 84) u96 96),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1358,(R Z6790 u80 80),Z1358,Z1358⟩,⟨Z2171,(R Z7445 u80 80),Z2171,Z2171⟩,Z3428⟩,⟨⟨(R u12 Z561 12),Z5338,(R u12 Z561 12),(R u12 Z561 12)⟩,⟨Z1590,Z6896,Z1590,Z1590⟩,⟨(R (R Z2344 u110 110) u125 125),Z7659,(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,Z3675⟩,⟨⟨(R u65 Z843 65),(R Z5586 u127 127),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1819,Z7058,Z1819,Z1819⟩,(R Z2662 u116 116),(R (R (R Z4186 u20 20) u84 84) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4423 u96 96),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z915,(R Z5640 u96 96),Z915,Z915⟩,⟨Z1839,Z7086,Z1839,Z1839⟩,Z2761⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4993,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1184,Z6731,Z1184,Z1184⟩,⟨Z2030,Z7253,Z2030,Z2030⟩,(R Z3069 u127 127)⟩,⟨⟨(R u65 Z431 65),(R (R (R Z5147 u20 20) u84 84) u127 127),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1392,(R Z6837 u116 116),Z1392,Z1392⟩,⟨Z2223,(R (R Z7488 u80 80) u116 116),Z2223,Z2223⟩,Z3506⟩,⟨⟨Z646,Z5419,Z646,Z646⟩,⟨(R u65 Z1695 65),(R Z6936 u80 80),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u112 Z2485 112),Z7743,(R u112 Z2485 112),(R u112 Z2485 112)⟩,Z3741⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4707 u127 127),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1032,(R Z5697 u127 127),Z1032,Z1032⟩,⟨Z1893,Z7128,Z1893,Z1893⟩,Z2847⟩,⟨⟨(R u7 Z315 7),(R (R Z5061 u20 20) u84 84),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u57 Z1248 57),(R Z6749 u80 80),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2072,(R Z7293 u80 80),Z2072,Z2072⟩,Z3317⟩,⟨⟨(R Z489 u76 76),(R (R Z5187 u20 20) u84 84),(R Z489 u76 76),(R Z489 u76 76)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u96 96),Z6859,(R (R (R Z1446 u76 76) u84 84) u96 96),(R (R (R Z1446 u76 76) u84 84) u96 96)⟩,⟨Z2244,(R Z7537 u116 116),Z2244,Z2244⟩,Z3572⟩,⟨⟨(R (R Z700 u80 80) u110 110),(R Z5453 u127 127),(R (R Z700 u80 80) u110 110),(R (R Z700 u80 80) u110 110)⟩,⟨Z1746,(R Z6980 u116 116),Z1746,Z1746⟩,⟨(R u121 Z2548 121),Z7777,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3818⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4918 u20 20) u84 84),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1105,(R Z5752 u127 127),Z1105,Z1105⟩,⟨Z1937,Z7153,Z1937,Z1937⟩,Z2884⟩,⟨⟨(R u71 Z332 71),(R (R Z5100 u20 20) u84 84),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1316,Z6773,Z1316,Z1316⟩,⟨(R u121 Z2126 121),(R Z7375 u116 116),(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3378⟩,⟨⟨(R u12 Z549 12),(R Z5245 u96 96),(R u12 Z549 12),(R u12 Z549 12)⟩,⟨(R u126 (R u94 Z1544 94) 126),Z6884,(R u126 (R u94 Z1544 94) 126),(R u126 (R u94 Z1544 94) 126)⟩,⟨(R u112 Z2285 112),Z7597,(R u112 Z2285 112),(R u112 Z2285 112)⟩,Z3645⟩,⟨⟨(R u71 Z749 71),(R (R Z5520 u96 96) u127 127),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1790,Z7037,Z1790,Z1790⟩,⟨Z2620,(R Z7821 u116 116),Z2620,Z2620⟩,Z4060⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4953 u96 96),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u7 Z1145 7),(R Z5861 u127 127),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u7 Z1990 7),(R Z7193 u80 80),(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R u121 Z2956 121)⟩,⟨⟨(R u71 Z366 71),(R (R (R Z5125 u20 20) u84 84) u96 96),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1372,(R Z6804 u116 116),Z1372,Z1372⟩,⟨(R Z2186 u122 122),(R Z7456 u80 80),(R Z2186 u122 122),(R Z2186 u122 122)⟩,Z3445⟩,⟨⟨(R u12 Z566 12),(R Z5348 u96 96),(R u12 Z566 12),(R u12 Z566 12)⟩,⟨(R (R Z1602 u96 96) u127 127),Z6900,(R (R Z1602 u96 96) u127 127),(R (R Z1602 u96 96) u127 127)⟩,⟨Z2401,Z7690,Z2401,Z2401⟩,Z3690⟩,⟨⟨(R u65 Z851 65),(R Z5595 u96 96),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1823,Z7063,Z1823,Z1823⟩,Z2668,(R Z4202 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4454 u96 96),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z941 u20 20),(R (R Z5646 u96 96) u127 127),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1849,Z7092,Z1849,Z1849⟩,(R (R Z2769 u118 118) u125 125)⟩,⟨⟨Z269,Z5013,Z269,Z269⟩,⟨(R Z1207 u20 20),Z6737,(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R Z2054 u48 48),Z7261,(R Z2054 u48 48),(R Z2054 u48 48)⟩,(R (R (R Z3119 u116 116) u122 122) u128 128)⟩,⟨⟨(R u12 Z444 12),(R (R (R Z5164 u20 20) u84 84) u127 127),(R u12 Z444 12),(R u12 Z444 12)⟩,⟨(R u12 Z1397 12),Z6843,(R u12 Z1397 12),(R u12 Z1397 12)⟩,⟨Z2230,Z7503,Z2230,Z2230⟩,Z3524⟩,⟨⟨Z651,Z5425,Z651,Z651⟩,⟨(R u65 Z1703 65),(R Z6940 u80 80),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R (R u112 (R Z2505 u80 80) 112) u128 128),Z7750,(R (R u112 (R Z2505 u80 80) 112) u128 128),(R (R u112 (R Z2505 u80 80) 112) u128 128)⟩,Z3756⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4904 u20 20) u84 84),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1070,Z5702,Z1070,Z1070⟩,⟨Z1899,(R Z7135 u116 116),Z1899,Z1899⟩,Z2851⟩,⟨⟨(R u71 Z319 71),(R (R (R Z5072 u20 20) u84 84) u127 127),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u121 Z1271 121),Z6754,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2079,(R Z7299 u80 80),Z2079,Z2079⟩,Z3325⟩,⟨⟨(R u12 Z500 12),(R (R (R Z5192 u20 20) u84 84) u127 127),(R u12 Z500 12),(R u12 Z500 12)⟩,⟨(R (R Z1472 u30 30) u61 61),Z6865,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u12 Z2257 12),Z7568,(R u12 Z2257 12),(R u12 Z2257 12)⟩,Z3608⟩,⟨⟨(R u7 Z713 7),(R Z5480 u127 127),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1757,Z6992,Z1757,Z1757⟩,⟨Z2560,Z7783,Z2560,Z2560⟩,Z3824⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4926,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u94 Z1113 94),(R Z5767 u127 127),(R u94 Z1113 94),(R u94 Z1113 94)⟩,⟨Z1951,Z7157,Z1951,Z1951⟩,Z2897⟩,⟨⟨(R u7 Z336 7),(R (R Z5105 u20 20) u84 84),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u94 Z1326 94),(R Z6782 u80 80),(R u94 Z1326 94),(R u94 Z1326 94)⟩,⟨Z2151,(R Z7403 u80 80),Z2151,Z2151⟩,Z3385⟩,⟨⟨(R u12 Z553 12),Z5275,(R u12 Z553 12),(R u12 Z553 12)⟩,⟨Z1554,Z6888,Z1554,Z1554⟩,⟨(R (R Z2316 u46 46) u61 61),Z7612,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3653⟩,⟨⟨(R u12 Z770 12),(R Z5541 u127 127),(R u12 Z770 12),(R u12 Z770 12)⟩,⟨Z1805,Z7042,Z1805,Z1805⟩,⟨Z2652,Z7826,Z2652,Z2652⟩,Z4102⟩⟩,⟨⟨⟨(R Z189 u76 76),Z4977,(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R u71 Z1158 71),Z6713,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u7 Z1996 7),Z7203,(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R u121 Z2963 121)⟩,⟨⟨Z387,(R (R Z5129 u20 20) u84 84),Z387,Z387⟩,⟨Z1376,Z6814,Z1376,Z1376⟩,⟨Z2194,(R Z7463 u80 80),Z2194,Z2194⟩,Z3454⟩,⟨⟨Z609,(R Z5372 u127 127),Z609,Z609⟩,⟨Z1611,Z6906,Z1611,Z1611⟩,⟨(R Z2423 u48 48),Z7700,(R Z2423 u48 48),(R Z2423 u48 48)⟩,Z3696⟩,⟨⟨Z864,(R Z5602 u96 96),Z864,Z864⟩,⟨Z1827,(R Z7069 u80 80),Z1827,Z1827⟩,Z2677,Z4234⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4276,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z908,(R Z5611 u96 96),Z908,Z908⟩,⟨Z1832,(R Z7075 u80 80),Z1832,Z1832⟩,(R Z2691 u20 20)⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4982 u96 96),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u71 Z1169 71),Z6719,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u71 Z2013 71),Z7218,(R u71 Z2013 71),(R u71 Z2013 71)⟩,(R u57 Z3034 57)⟩,⟨⟨(R u65 Z418 65),(R (R Z5135 u20 20) u84 84),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1385,Z6820,Z1385,Z1385⟩,⟨Z2213,(R Z7469 u80 80),Z2213,Z2213⟩,Z3475⟩,⟨⟨Z625,(R Z5381 u127 127),Z625,Z625⟩,⟨Z1659,Z6924,Z1659,Z1659⟩,⟨(R u112 Z2429 112),Z7734,(R u112 Z2429 112),(R u112 Z2429 112)⟩,Z3713⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z4468 u96 96) u127 127),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z961,(R Z5662 u127 127),Z961,Z961⟩,⟨Z1862,Z7107,Z1862,Z1862⟩,Z2830⟩,⟨⟨Z295,(R Z5028 u127 127),Z295,Z295⟩,⟨(R Z1231 u84 84),Z6742,(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨(R u112 Z2061 112),(R Z7270 u116 116),(R u112 Z2061 112),(R u112 Z2061 112)⟩,Z3231⟩,⟨⟨Z465,(R (R Z5178 u20 20) u84 84),Z465,Z465⟩,⟨(R u12 Z1410 12),Z6849,(R u12 Z1410 12),(R u12 Z1410 12)⟩,⟨Z2236,(R Z7520 u116 116),Z2236,Z2236⟩,Z3550⟩,⟨⟨Z663,(R Z5433 u96 96),Z663,Z663⟩,⟨Z1724,Z6952,Z1724,Z1724⟩,⟨(R u57 Z2518 57),(R Z7764 u116 116),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3780⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4909 u20 20) u84 84),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1076,Z5720,Z1076,Z1076⟩,⟨Z1921,Z7141,Z1921,Z1921⟩,Z2863⟩,⟨⟨(R u71 Z325 71),(R (R Z5088 u20 20) u84 84),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u121 Z1280 121),Z6759,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u121 Z2112 121),Z7322,(R u121 Z2112 121),(R u121 Z2112 121)⟩,Z3353⟩,⟨⟨(R Z540 u76 76),(R Z5221 u127 127),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨Z1485,Z6874,Z1485,Z1485⟩,⟨Z2270,Z7590,Z2270,Z2270⟩,Z3620⟩,⟨⟨(R u7 Z722 7),(R Z5510 u96 96),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1762,Z6997,Z1762,Z1762⟩,⟨(R (R (R Z2607 u116 116) u118 118) u122 122),(R Z7796 u116 116),(R (R (R Z2607 u116 116) u118 118) u122 122),(R (R (R Z2607 u116 116) u118 118) u122 122)⟩,Z3854⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4940,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1129,(R Z5788 u127 127),Z1129,Z1129⟩,⟨(R (R Z1974 u110 110) u118 118),(R Z7165 u116 116),(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,(R (R Z2929 u116 116) u128 128)⟩,⟨⟨(R u7 Z341 7),(R (R (R Z5115 u20 20) u84 84) u96 96),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1346,(R Z6787 u80 80),Z1346,Z1346⟩,⟨(R (R Z2162 u46 46) u58 58),(R (R Z7421 u80 80) u116 116),(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,Z3424⟩,⟨⟨(R u12 Z558 12),(R Z5312 u127 127),(R u12 Z558 12),(R u12 Z558 12)⟩,⟨Z1574,Z6893,Z1574,Z1574⟩,⟨Z2334,(R Z7641 u116 116),Z2334,Z2334⟩,Z3670⟩,⟨⟨(R u1 Z817 1),(R Z5576 u127 127),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1816,Z7049,Z1816,Z1816⟩,⟨Z2659,(R Z7844 u116 116),Z2659,Z2659⟩,(R (R Z4154 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4370 u96 96),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R Z912 u84 84),(R Z5630 u96 96),(R Z912 u84 84),(R Z912 u84 84)⟩,⟨Z1836,(R (R Z7080 u80 80) u116 116),Z1836,Z1836⟩,(R (R Z2740 u54 54) u61 61)⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4989 u96 96),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u71 Z1175 71),Z6725,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u71 Z2021 71),Z7239,(R u71 Z2021 71),(R u71 Z2021 71)⟩,(R u121 Z3058 121)⟩,⟨⟨(R u65 Z427 65),(R (R Z5142 u20 20) u84 84),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1389,Z6829,Z1389,Z1389⟩,⟨Z2220,(R (R Z7481 u80 80) u116 116),Z2220,Z2220⟩,Z3501⟩,⟨⟨Z638,(R Z5414 u127 127),Z638,Z638⟩,⟨(R u65 Z1689 65),Z6928,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2438,(R Z7739 u116 116),Z2438,Z2438⟩,Z3733⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4598,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z968 u84 84),(R Z5671 u127 127),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R Z1870 u116 116),Z7119,(R Z1870 u116 116),(R Z1870 u116 116)⟩,Z2838⟩,⟨⟨(R u7 Z304 7),(R Z5053 u127 127),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1235,(R Z6746 u116 116),Z1235,Z1235⟩,⟨Z2069,(R Z7276 u116 116),Z2069,Z2069⟩,(R u64 (R u62 Z3275 62) 64)⟩,⟨⟨Z486,(R (R Z5184 u20 20) u84 84),Z486,Z486⟩,⟨(R (R Z1442 u84 84) u96 96),Z6855,(R (R Z1442 u84 84) u96 96),(R (R Z1442 u84 84) u96 96)⟩,⟨Z2240,Z7534,Z2240,Z2240⟩,Z3568⟩,⟨⟨(R u94 Z684 94),(R Z5441 u96 96),(R u94 Z684 94),(R u94 Z684 94)⟩,⟨Z1735,Z6961,Z1735,Z1735⟩,⟨(R u121 Z2542 121),Z7772,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3800⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4913 u20 20) u84 84),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1088,(R Z5742 u127 127),Z1088,Z1088⟩,⟨Z1925,Z7148,Z1925,Z1925⟩,(R Z2876 u127 127)⟩,⟨⟨(R u71 Z329 71),(R (R Z5093 u20 20) u84 84),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R Z1312 u58 58),Z6763,(R Z1312 u58 58),(R Z1312 u58 58)⟩,⟨(R u121 Z2121 121),Z7355,(R u121 Z2121 121),(R u121 Z2121 121)⟩,Z3373⟩,⟨⟨Z545,(R Z5237 u96 96),Z545,Z545⟩,⟨(R u126 (R u94 Z1533 94) 126),(R Z6879 u116 116),(R u126 (R u94 Z1533 94) 126),(R u126 (R u94 Z1533 94) 126)⟩,⟨Z2276,Z7594,Z2276,Z2276⟩,Z3641⟩,⟨⟨(R u71 Z745 71),(R Z5516 u96 96),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1787,(R Z7007 u116 116),Z1787,Z1787⟩,⟨(R (R (R Z2612 u116 116) u118 118) u122 122),Z7808,(R (R (R Z2612 u116 116) u118 118) u122 122),(R (R (R Z2612 u116 116) u118 118) u122 122)⟩,Z3875⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4950,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u7 Z1139 7),Z5811,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u7 Z1984 7),Z7184,(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R u57 Z2947 57)⟩,⟨⟨(R u71 Z361 71),(R (R (R Z5121 u20 20) u84 84) u96 96),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1364,(R (R Z6791 u80 80) u116 116),Z1364,Z1364⟩,⟨Z2177,(R Z7446 u80 80),Z2177,Z2177⟩,Z3430⟩,⟨⟨(R u12 Z563 12),(R Z5341 u96 96),(R u12 Z563 12),(R u12 Z563 12)⟩,⟨Z1591,Z6897,Z1591,Z1591⟩,⟨(R (R Z2345 u110 110) u125 125),(R Z7683 u116 116),(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,Z3677⟩,⟨⟨(R u65 Z845 65),(R Z5588 u96 96),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1820,Z7059,Z1820,Z1820⟩,(R Z2663 u116 116),(R (R (R Z4187 u20 20) u84 84) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4434 u96 96),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z916 u84 84),(R Z5641 u96 96),(R Z916 u84 84),(R Z916 u84 84)⟩,⟨Z1845,Z7087,Z1845,Z1845⟩,Z2764⟩,⟨⟨Z247,Z4997,Z247,Z247⟩,⟨Z1197,Z6732,Z1197,Z1197⟩,⟨Z2042,Z7257,Z2042,Z2042⟩,Z3071⟩,⟨⟨Z436,(R (R Z5151 u20 20) u84 84),Z436,Z436⟩,⟨Z1393,Z6839,Z1393,Z1393⟩,⟨Z2224,Z7491,Z2224,Z2224⟩,Z3517⟩,⟨⟨Z647,Z5420,Z647,Z647⟩,⟨(R u65 Z1698 65),(R Z6937 u80 80),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R u112 (R Z2501 u110 110) 112) u128 128),Z7744,(R (R u112 (R Z2501 u110 110) 112) u128 128),(R (R u112 (R Z2501 u110 110) 112) u128 128)⟩,Z3750⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4710,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1044,Z5698,Z1044,Z1044⟩,⟨Z1894,Z7129,Z1894,Z1894⟩,Z2848⟩,⟨⟨(R u7 Z316 7),(R (R Z5067 u20 20) u84 84),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u121 Z1265 121),Z6750,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u112 Z2073 112),(R Z7294 u80 80),(R u112 Z2073 112),(R u112 Z2073 112)⟩,Z3318⟩,⟨⟨(R Z490 u76 76),(R (R (R Z5189 u20 20) u84 84) u127 127),(R Z490 u76 76),(R Z490 u76 76)⟩,⟨Z1447,Z6860,Z1447,Z1447⟩,⟨(R u12 Z2246 12),Z7538,(R u12 Z2246 12),(R u12 Z2246 12)⟩,Z3589⟩,⟨⟨Z705,Z5455,Z705,Z705⟩,⟨Z1752,Z6983,Z1752,Z1752⟩,⟨(R u121 Z2550 121),Z7778,(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3821⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4919 u20 20) u84 84),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u94 Z1107 94),Z5759,(R u94 Z1107 94),(R u94 Z1107 94)⟩,⟨(R (R Z1945 u46 46) u54 54),Z7154,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,Z2885⟩,⟨⟨(R u71 Z333 71),(R (R (R Z5101 u20 20) u84 84) u127 127),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u94 Z1319 94),Z6775,(R u94 Z1319 94),(R u94 Z1319 94)⟩,⟨(R u121 Z2128 121),Z7379,(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3380⟩,⟨⟨(R u12 Z550 12),(R (R Z5246 u96 96) u127 127),(R u12 Z550 12),(R u12 Z550 12)⟩,⟨(R u126 (R u94 Z1545 94) 126),Z6885,(R u126 (R u94 Z1545 94) 126),(R u126 (R u94 Z1545 94) 126)⟩,⟨(R Z2292 u76 76),Z7598,(R Z2292 u76 76),(R Z2292 u76 76)⟩,Z3647⟩,⟨⟨(R u71 Z751 71),Z5522,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1791,(R Z7038 u80 80),Z1791,Z1791⟩,⟨Z2623,Z7822,Z2623,Z2623⟩,Z4082⟩⟩,⟨⟨⟨Z141,Z4956,Z141,Z141⟩,⟨(R u7 Z1146 7),(R Z5862 u127 127),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u7 Z1992 7),(R Z7195 u80 80),(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R u121 Z2957 121)⟩,⟨⟨(R u71 Z367 71),(R (R (R (R Z5126 u20 20) u84 84) u96 96) u127 127),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1373,Z6808,Z1373,Z1373⟩,⟨(R (R Z2187 u110 110) u122 122),(R Z7457 u80 80),(R (R Z2187 u110 110) u122 122),(R (R Z2187 u110 110) u122 122)⟩,Z3446⟩,⟨⟨Z599,(R Z5350 u96 96),Z599,Z599⟩,⟨(R (R Z1603 u96 96) u127 127),(R Z6902 u80 80),(R (R Z1603 u96 96) u127 127),(R (R Z1603 u96 96) u127 127)⟩,⟨Z2412,Z7693,Z2412,Z2412⟩,Z3691⟩,⟨⟨(R u65 Z853 65),(R Z5596 u96 96),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1824,Z7064,Z1824,Z1824⟩,Z2669,Z4214⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4458 u96 96),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z942 u20 20),(R (R Z5649 u96 96) u127 127),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1851,(R Z7093 u116 116),Z1851,Z1851⟩,(R (R Z2770 u118 118) u125 125)⟩,⟨⟨Z270,Z5016,Z270,Z270⟩,⟨Z1212,Z6738,Z1212,Z1212⟩,⟨(R Z2055 u48 48),(R Z7263 u116 116),(R Z2055 u48 48),(R Z2055 u48 48)⟩,(R (R Z3120 u122 122) u128 128)⟩,⟨⟨(R u12 Z452 12),(R (R Z5167 u20 20) u84 84),(R u12 Z452 12),(R u12 Z452 12)⟩,⟨(R u12 Z1400 12),Z6844,(R u12 Z1400 12),(R u12 Z1400 12)⟩,⟨Z2232,Z7508,Z2232,Z2232⟩,Z3545⟩,⟨⟨Z652,Z5426,Z652,Z652⟩,⟨(R u65 Z1704 65),(R Z6941 u80 80),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R (R u112 (R (R Z2506 u80 80) u110 110) 112) u128 128),(R Z7752 u116 116),(R (R u112 (R (R Z2506 u80 80) u110 110) 112) u128 128),(R (R u112 (R (R Z2506 u80 80) u110 110) 112) u128 128)⟩,Z3757⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4905 u20 20) u84 84),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1072,(R Z5704 u127 127),Z1072,Z1072⟩,⟨Z1905,Z7137,Z1905,Z1905⟩,Z2852⟩,⟨⟨(R u71 Z320 71),(R (R Z5073 u20 20) u84 84),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u121 Z1274 121),Z6755,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2083,(R Z7300 u80 80),Z2083,Z2083⟩,Z3326⟩,⟨⟨(R u12 Z503 12),(R Z5195 u96 96),(R u12 Z503 12),(R u12 Z503 12)⟩,⟨(R u94 Z1475 94),Z6866,(R u94 Z1475 94),(R u94 Z1475 94)⟩,⟨(R u12 Z2258 12),Z7578,(R u12 Z2258 12),(R u12 Z2258 12)⟩,Z3609⟩,⟨⟨(R u7 Z714 7),(R Z5498 u127 127),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1758,Z6993,Z1758,Z1758⟩,⟨Z2576,Z7787,Z2576,Z2576⟩,Z3825⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4927,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1114,(R Z5778 u127 127),Z1114,Z1114⟩,⟨Z1954,Z7158,Z1954,Z1954⟩,Z2914⟩,⟨⟨(R u7 Z337 7),(R (R Z5107 u20 20) u84 84),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1328,(R Z6783 u80 80),Z1328,Z1328⟩,⟨(R (R Z2157 u46 46) u58 58),(R Z7404 u80 80),(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,Z3386⟩,⟨⟨(R u12 Z554 12),(R Z5276 u127 127),(R u12 Z554 12),(R u12 Z554 12)⟩,⟨Z1557,Z6889,Z1557,Z1557⟩,⟨(R (R Z2318 u46 46) u61 61),(R Z7621 u116 116),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3656⟩,⟨⟨(R u12 Z775 12),Z5549,(R u12 Z775 12),(R u12 Z775 12)⟩,⟨Z1808,Z7043,Z1808,Z1808⟩,⟨Z2655,(R Z7828 u116 116),Z2655,Z2655⟩,Z4110⟩⟩,⟨⟨⟨(R Z190 u84 84),(R Z4978 u127 127),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R u71 Z1161 71),Z6714,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u7 Z1997 7),Z7204,(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R (R (R u121 Z2964 121) u122 122) u125 125)⟩,⟨⟨(R u1 Z389 1),(R (R Z5130 u20 20) u84 84),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1377,(R Z6816 u116 116),Z1377,Z1377⟩,⟨Z2196,(R Z7464 u80 80),Z2196,Z2196⟩,Z3455⟩,⟨⟨Z615,Z5374,Z615,Z615⟩,⟨Z1612,Z6913,Z1612,Z1612⟩,⟨(R Z2425 u48 48),Z7701,(R Z2425 u48 48),(R Z2425 u48 48)⟩,Z3707⟩,⟨⟨Z882,(R Z5606 u96 96),Z882,Z882⟩,⟨Z1828,(R Z7071 u80 80),Z1828,Z1828⟩,Z2678,Z4238⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26478 ok26478)
