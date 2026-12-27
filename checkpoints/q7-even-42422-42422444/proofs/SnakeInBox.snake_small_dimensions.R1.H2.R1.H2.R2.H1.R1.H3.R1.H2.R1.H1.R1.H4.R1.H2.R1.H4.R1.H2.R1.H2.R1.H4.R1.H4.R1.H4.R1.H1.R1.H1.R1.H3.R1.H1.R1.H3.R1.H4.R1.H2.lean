import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H4_R1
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
private def s38828 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3473723) (lf 5903633724897170210836) (lf 57349)) (node (lf 15100813471) (lf 136347495383051) (lf 15100813471) (lf 15100813471)) (node (lf 15503843527) (lf 1144037459110920236) (lf 15503843527) (lf 15503843527)) (node (lf 13208400242012121219110) (lf 8486529204579442917448) (lf 13208400242012121219110) (lf 13208400242012121219110))) (node (node (lf 9740205143287027277830) (lf 3473761) (lf 792716003695263766) (lf 9740205143287027277830)) (node (lf 1400875) (lf 1080983766396960858) (lf 1400875) (lf 1400875)) (node (lf 5436465223) (lf 1026940568519524404) (lf 5436465223) (lf 5436465223)) (node (lf 61030076833839) (lf 8855464099248444571744) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 10805715085) (lf 136348502523915) (lf 7305793446681575456800) (lf 10805715085)) (node (lf 100067571941522) (lf 1143997876691959832) (lf 100067571941522) (lf 100067571941522)) (node (lf 1728659) (lf 8412724203990356328502) (lf 1728659) (lf 1728659)) (node (lf 8523800679) (lf 6051207670890045292552) (lf 8523800679) (lf 8523800679))) (node (node (lf 88520954929301) (lf 123154362794036) (lf 104465953390654) (lf 88520954929301)) (node (lf 1441187619047604256) (lf 109955995041836) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 12913288357932669026382) (lf 954873077803057216) (lf 12913288357932669026382) (lf 12913288357932669026382)) (node (lf 3260687) (lf 6124985642184786214924) (lf 3260687) (lf 3260687)))) (node (node (node (lf 1138821) (lf 3227973) (lf 828753600833699860) (lf 1138821)) (node (lf 15235063971) (lf 123154362794048) (lf 15235063971) (lf 15235063971)) (node (lf 13490512069) (lf 1053942375476805684) (lf 13490512069) (lf 13490512069)) (node (lf 131407143297191) (lf 9150539935839179931724) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 9887652990688889487364) (lf 3441003) (lf 7453205266386399789082) (lf 9887652990688889487364)) (node (lf 24741897609229) (lf 1117015861950873696) (lf 24741897609229) (lf 24741897609229)) (node (lf 14966972615) (lf 1080990361923141684) (lf 14966972615) (lf 14966972615)) (node (lf 131407411994831) (lf 9371999958209550696550) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 10134659219) (lf 981868290710913048) (lf 936849888569327652) (lf 10134659219)) (node (lf 105015777091735) (lf 1008889885857628184) (lf 105015777091735) (lf 105015777091735)) (node (lf 14967005383) (lf 9150666024534118629430) (lf 14967005383) (lf 14967005383)) (node (lf 206716307144792) (lf 7674566185375712411656) (lf 206716307144792) (lf 206716307144792))) (node (node (lf 50031738740763) (lf 139646432870407) (lf 891817185730150462) (lf 50031738740763)) (node (lf 14161633475) (lf 1026920777309929516) (lf 14161633475) (lf 14161633475)) (node (lf 17114587343) (lf 1117009263874179136) (lf 17114587343) (lf 17114587343)) (node (lf 3244315) (lf 6125012663782550487052) (lf 3244315) (lf 3244315)))) (node (node (node (lf 1409359877) (lf 3342667) (lf 101165002588180) (lf 1409359877)) (node (lf 15369281669) (lf 954873077803057159) (lf 15369281669) (lf 15369281669)) (node (lf 99740291233317385855918090) (lf 123151745286196) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 2040037) (lf 8634085149367948017748) (lf 2040037) (lf 2040037))) (node (node (lf 385031) (lf 3424627) (lf 8781415875692177211418) (lf 385031)) (node (lf 7449600047) (lf 1080992560946429963) (lf 7449600047) (lf 7449600047)) (node (lf 101553901283135817486237712) (lf 900819985864589366) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 1657386792661942320) (lf 91267317563430) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 10268876947) (lf 9060220972) (lf 999900283486847014) (lf 10268876947)) (node (lf 34638576050203) (lf 8633977029991542095896) (lf 34638576050203) (lf 34638576050203)) (node (lf 66526426865737) (lf 1053952271081603130) (lf 66526426865737) (lf 66526426865737)) (node (lf 140203706269886) (lf 765686709349597192) (lf 140203706269886) (lf 140203706269886))) (node (node (lf 1319053) (lf 1008906378532012043) (lf 1319053) (lf 1319053)) (node (lf 117111478853827) (lf 131948912050220) (lf 117111478853827) (lf 117111478853827)) (node (lf 123709957996704) (lf 1117021358502264896) (lf 123709957996704) (lf 123709957996704)) (node (lf 3309863) (lf 738667310608580620) (lf 3309863) (lf 3309863)))) (node (node (node (lf 13221666949) (lf 3178841) (lf 6272586621870053474326) (lf 13221666949)) (node (lf 1368229) (lf 1144026463994478603) (lf 1368229) (lf 1368229)) (node (lf 42336231399437) (lf 1144024264971190324) (lf 42336231399437) (lf 42336231399437)) (node (lf 129207851638955) (lf 9372062998708729348180) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 1433759) (lf 3473789) (lf 8191291202118238208026) (lf 1433759)) (node (lf 62125695672337) (lf 1035911484024389656) (lf 62125695672337) (lf 62125695672337)) (node (lf 8265082710607389065360) (lf 7822338321638029361206) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 13651122103079349665842) (lf 630578720528236552) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 10671562903) (lf 136347495268359) (lf 7305766430581369323562) (lf 10671562903)) (node (lf 69823216705591) (lf 8855419023669752184856) (lf 69823216705591) (lf 69823216705591)) (node (lf 1558297154224209946) (lf 1144034160575987770) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3383707) (lf 7305793433487435923464) (lf 3383707) (lf 3383707))) (node (node (lf 12819112095) (lf 9328656442) (lf 12819112095) (lf 12819112095)) (node (lf 7822338331541218279556) (lf 1144026463994478636) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 15772442819) (lf 8855392028460266979400) (lf 15772442819) (lf 15772442819)) (node (lf 3260721) (lf 936849886958714892) (lf 3260721) (lf 3260721))))) (node (node (node (node (lf 548869) (lf 3277119) (lf 675621313871790100) (lf 548869)) (node (lf 123705863905425) (lf 139647305891898) (lf 123705863905425) (lf 123705863905425)) (node (lf 48933166964805) (lf 1144040757645852716) (lf 48933166964805) (lf 48933166964805)) (node (lf 15504007367) (lf 9371972920119112007752) (lf 15504007367) (lf 15504007367))) (node (node (lf 13490135177) (lf 3375461) (lf 101165136805910) (lf 13490135177)) (node (lf 58827831894059) (lf 1144034161180262490) (lf 58827831894059) (lf 58827831894059)) (node (lf 6375989323) (lf 1144034160575987764) (lf 6375989323) (lf 6375989323)) (node (lf 110620845065368920025317422) (lf 9371981940512506298464) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 11879456905) (lf 83571943833624) (lf 7674737335355692335136) (lf 11879456905)) (node (lf 11363716796102272647188) (lf 7822239225953552613400) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 48933972254741) (lf 9150593966940080570422) (lf 48933972254741) (lf 48933972254741)) (node (lf 2040055) (lf 7305586267904576503816) (lf 2040055) (lf 2040055))) (node (node (lf 101715631349911) (lf 125353654517812) (lf 107764488273988) (lf 101715631349911)) (node (lf 5033730115) (lf 123151745187884) (lf 5033730115) (lf 5033730115)) (node (lf 12913288357932668928030) (lf 1035937872303685696) (lf 12913288357932668928030) (lf 12913288357932668928030)) (node (lf 3195157) (lf 7010429357724455305228) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1204359) (lf 3211591) (lf 6494019607249497178132) (lf 1204359)) (node (lf 12013887651) (lf 126452897726528) (lf 12013887651) (lf 12013887651)) (node (lf 13490512009) (lf 4295442484) (lf 13490512009) (lf 13490512009)) (node (lf 15504023753) (lf 9150611993433217990732) (lf 15504023753) (lf 15504023753))) (node (node (lf 9887797121270128132100) (lf 3260783) (lf 6272640667264605274138) (lf 9887797121270128132100)) (node (lf 1351104630041640972) (lf 1053967664244621323) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 62127843434573) (lf 1117021358502264884) (lf 62127843434573) (lf 62127843434573)) (node (lf 140203773452495) (lf 9150666053121420951658) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 10403111059) (lf 1026904284635267083) (lf 936838888352776228) (lf 10403111059)) (node (lf 100617327796375) (lf 1143997876692008984) (lf 100617327796375) (lf 100617327796375)) (node (lf 14966907031) (lf 116553870213178) (lf 14966907031) (lf 14966907031)) (node (lf 69826438225983) (lf 828752500516749320) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 85232590957989897410068490) (lf 100059450884107) (lf 891820484265033796) (lf 85232590957989897410068490)) (node (lf 46734143692867) (lf 1144014369366392876) (lf 46734143692867) (lf 46734143692867)) (node (lf 53332690018385) (lf 1035947767908483136) (lf 53332690018385) (lf 53332690018385)) (node (lf 3178785) (lf 7305604284502109274124) (lf 3178785) (lf 3178785)))) (node (node (node (lf 2483134469) (lf 3178833) (lf 7453367392674450538516) (lf 2483134469)) (node (lf 56628540203047) (lf 1008916276754251848) (lf 56628540203047) (lf 56628540203047)) (node (lf 129206375243971) (lf 131948912050228) (lf 129206375243971) (lf 129206375243971)) (node (lf 1974473) (lf 8486529211176512684116) (lf 1974473) (lf 1974473))) (node (node (lf 81605370723245044590002182) (lf 3408249) (lf 855785094605422618) (lf 81605370723245044590002182)) (node (lf 16040468655) (lf 1117024658043895920) (lf 16040468655) (lf 16040468655)) (node (lf 123709085573325) (lf 1008906378532094006) (lf 123709085573325) (lf 123709085573325)) (node (lf 132507191877809) (lf 909831586185822270) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 14295441557) (lf 112155286667275) (lf 882796792335859750) (lf 14295441557)) (node (lf 1414164371814563866) (lf 7822338305145354944536) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 53332287234073) (lf 1008918473160097850) (lf 53332287234073) (lf 53332287234073)) (node (lf 3195139) (lf 792708307113869320) (lf 3195139) (lf 3195139))) (node (node (lf 2214846491) (lf 1035927979182309430) (lf 2214846491) (lf 2214846491)) (node (lf 125908377182403) (lf 981894675969933356) (lf 125908377182403) (lf 125908377182403)) (node (lf 6913040483) (lf 8043699260418551283784) (lf 6913040483) (lf 6913040483)) (node (lf 3244331) (lf 828755799320117260) (lf 3244331) (lf 3244331)))) (node (node (node (lf 188423) (lf 3391835) (lf 828750302432985110) (lf 188423)) (node (lf 1368201) (lf 1026937269984591883) (lf 1368201) (lf 1368201)) (node (lf 1495237412451287052) (lf 1053954470104891444) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 129207784521898) (lf 9150593986731289870426) (lf 129207784521898) (lf 129207784521898))) (node (node (lf 1187857) (lf 3383707) (lf 738678305724858400) (lf 1187857)) (node (lf 11216124835161333678096) (lf 83566776451096) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 8855446076609772716176) (lf 8412670160794827784246) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 1859795) (lf 6051198663690790535176) (lf 1859795) (lf 1859795))) (node (node (lf 6715326495144419672198) (lf 139646432804875) (lf 882806693846089776) (lf 6715326495144419672198)) (node (lf 140200551833775) (lf 8486511163792654336024) (lf 140200551833775) (lf 140200551833775)) (node (lf 122610245001371) (lf 1080987063388209210) (lf 122610245001371) (lf 122610245001371)) (node (lf 3260681) (lf 8781532959386884407304) (lf 3260681) (lf 3260681))) (node (node (lf 14966579355) (lf 116553870163979) (lf 14966579355) (lf 14966579355)) (node (lf 8412670172896167501956) (lf 1035944469373550636) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 1603345245797105700) (lf 8412697192288196706376) (lf 1603345245797105700) (lf 1603345245797105700)) (node (lf 3424565) (lf 7674701295563557027852) (lf 3424565) (lf 3424565))))) (node (node (node (node (lf 155659) (lf 3408193) (lf 6272613642368306118676) (lf 155659)) (node (lf 2885984291) (lf 116553870213127) (lf 2885984291) (lf 2885984291)) (node (lf 48933166964745) (lf 100059450884148) (lf 48933166964745) (lf 48933166964745)) (node (lf 16040911015) (lf 9371981927318366765128) (lf 16040911015) (lf 16040911015))) (node (node (lf 221195) (lf 3506533) (lf 882787996242837526) (lf 221195)) (node (lf 90068884532267570048622602) (lf 1026943869403299936) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 7449862223) (lf 1080987063388209204) (lf 7449862223) (lf 7449862223)) (node (lf 132507192090855) (lf 9150621013826612281444) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 14027202705) (lf 83566776221707) (lf 828753601907441700) (lf 14027202705)) (node (lf 30239992635415) (lf 8486322012608304431128) (lf 30239992635415) (lf 30239992635415)) (node (lf 12544308434414017740820) (lf 8855464076158700388406) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 17114783927) (lf 828747002958528520) (lf 17114783927) (lf 17114783927))) (node (node (lf 101715631349897) (lf 128652189450292) (lf 111063023157322) (lf 101715631349897)) (node (lf 6644359235) (lf 136347495333932) (lf 6644359235) (lf 6644359235)) (node (lf 140202833862875) (lf 954875276826345536) (lf 140202833862875) (lf 140202833862875)) (node (lf 3162391) (lf 7674512144379207122956) (lf 3162391) (lf 3162391)))) (node (node (node (lf 1335435) (lf 3342663) (lf 7231916391796985692180) (lf 1335435)) (node (lf 55528357404707) (lf 131948912050187) (lf 55528357404707) (lf 55528357404707)) (node (lf 14027399305) (lf 123151745237044) (lf 14027399305) (lf 14027399305)) (node (lf 1974503) (lf 9372062994310682837068) (lf 1974503) (lf 1974503))) (node (node (lf 139275) (lf 3375473) (lf 828755800259641370) (lf 139275)) (node (lf 3288719399) (lf 1117018061242564708) (lf 3288719399) (lf 3288719399)) (node (lf 62127843418185) (lf 1144050653250650164) (lf 62127843418185) (lf 62127843418185)) (node (lf 8855513644349823500462) (lf 693631316280950796) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 14161240211) (lf 1116976279532273688) (lf 7305703377987562766374) (lf 14161240211)) (node (lf 9076626847213796245654) (lf 1035911484024553496) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 122059885166742) (lf 126450682822714) (lf 122059885166742) (lf 122059885166742)) (node (lf 1720444884026638398) (lf 828753600028393480) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 10805797013) (lf 100064886784054) (lf 1071964470836396100) (lf 10805797013)) (node (lf 55530505183301) (lf 123151745237036) (lf 55530505183301) (lf 55530505183301)) (node (lf 1585320401457315920) (lf 1117015860944044096) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3326241) (lf 8191048000041778364428) (lf 3326241) (lf 3326241)))) (node (node (node (lf 4630814725) (lf 3293521) (lf 891794095985967124) (lf 4630814725)) (node (lf 88859811120685952352403462) (lf 1035937874518523976) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 8043708269824413548682) (lf 954873077803057204) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 61030076604459) (lf 8634112170965712289876) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 1433745) (lf 3506553) (lf 7453340374375221149722) (lf 1433745)) (node (lf 12819226791) (lf 1144050653854679160) (lf 12819226791) (lf 12819226791)) (node (lf 114912724066449) (lf 1144014369366474806) (lf 114912724066449) (lf 114912724066449)) (node (lf 958563) (lf 5903588682303826657288) (lf 958563) (lf 958563))) (node (node (lf 1237015) (lf 119852807585803) (lf 8781541983078813581350) (lf 1237015)) (node (lf 35738356244527) (lf 8412670144302153367576) (lf 35738356244527) (lf 35738356244527)) (node (lf 12691900403601361141784) (lf 1026937269984591930) (lf 12691900403601361141784) (lf 12691900403601361141784)) (node (lf 3318163) (lf 909828288926007304) (lf 3318163) (lf 3318163))) (node (node (lf 2080595991) (lf 1116992771199516679) (lf 2080595991) (lf 2080595991)) (node (lf 125908377215173) (lf 1080973869248479276) (lf 125908377215173) (lf 125908377215173)) (node (lf 6913024035) (lf 8633995070778330677320) (lf 6913024035) (lf 6913024035)) (node (lf 3375405) (lf 8781415867995595816972) (lf 3375405) (lf 3375405)))) (node (node (node (lf 1237127) (lf 3162463) (lf 7305649325995941199894) (lf 1237127)) (node (lf 12416491657) (lf 1080980466318344203) (lf 12416491657) (lf 12416491657)) (node (lf 112713566560397) (lf 1008922871206674484) (lf 112713566560397) (lf 112713566560397)) (node (lf 69826572574827) (lf 9150612001129799385178) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 5435957261) (lf 3506559) (lf 747685504979615776) (lf 5435957261)) (node (lf 1466419) (lf 954846689523826712) (lf 1466419) (lf 1466419)) (node (lf 5704933395) (lf 9150539923744552026166) (lf 5704933395) (lf 5704933395)) (node (lf 991349) (lf 7231790284410349322248) (lf 991349) (lf 991349))) (node (node (lf 48929945346069) (lf 9060220980) (lf 7305793455477668479024) (lf 48929945346069)) (node (lf 139650796011678) (lf 8855464059666025971736) (lf 139650796011678) (lf 139650796011678)) (node (lf 122060489179290) (lf 1117018059967332410) (lf 122060489179290) (lf 122060489179290)) (node (lf 3195149) (lf 909801897425715208) (lf 3195149) (lf 3195149))) (node (node (lf 1318945) (lf 125351036928011) (lf 1318945) (lf 1318945)) (node (lf 98531217785703672605851654) (lf 1008926169741606956) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15369543845) (lf 9150566955237920948296) (lf 15369543845) (lf 15369543845)) (node (lf 3359031) (lf 7674737324360576057356) (lf 3359031) (lf 3359031))))) (node (node (node (node (lf 548883) (lf 3522881) (lf 8781370836397368541204) (lf 548883)) (node (lf 6644097059) (lf 119852807749639) (lf 6644097059) (lf 6644097059)) (node (lf 48933703852041) (lf 954863182198259764) (lf 48933703852041) (lf 48933703852041)) (node (lf 131407143526567) (lf 9150666034429723279432) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 1269899) (lf 3424615) (lf 936831191771381782) (lf 1269899)) (node (lf 128654538793098) (lf 1080987063388209159) (lf 128654538793098) (lf 128654538793098)) (node (lf 16040730831) (lf 1080989262411497524) (lf 16040730831) (lf 16040730831)) (node (lf 140203907735783) (lf 9372026978707803340900) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 1812111379) (lf 900803497418096664) (lf 7305676355290286866468) (lf 1812111379)) (node (lf 11437512784544503578646) (lf 9371765728147973521432) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 14295908500) (lf 9150620988537844842550) (lf 14295908500) (lf 14295908500)) (node (lf 2039929) (lf 828750301493461000) (lf 2039929) (lf 2039929))) (node (node (lf 828746454143238280) (lf 136347495333895) (lf 130854232637528) (lf 828746454143238280)) (node (lf 15235326147) (lf 900819985864507436) (lf 15235326147) (lf 15235326147)) (node (lf 140202833862863) (lf 1008922871206674496) (lf 140202833862863) (lf 140202833862863)) (node (lf 3293463) (lf 6272568601973985820684) (lf 3293463) (lf 3293463)))) (node (node (node (lf 1597603) (lf 3162443) (lf 882806691967041556) (lf 1597603)) (node (lf 55528357404677) (lf 139646432968715) (lf 55528357404677) (lf 55528357404677)) (node (lf 58829979623499) (lf 139646432919604) (lf 58829979623499) (lf 58829979623499)) (node (lf 16712081637) (lf 9150566961834990714964) (lf 16712081637) (lf 16712081637))) (node (node (lf 647185) (lf 3482023) (lf 7453250302382673575962) (lf 647185)) (node (lf 4228243499) (lf 1117019160485757030) (lf 4228243499) (lf 4228243499)) (node (lf 53331750363153) (lf 1008906378532044854) (lf 53331750363153) (lf 53331750363153)) (node (lf 1974385) (lf 936833392740794394) (lf 1974385) (lf 1974385))) (node (node (lf 46732801155093) (lf 100064618266668) (lf 891813892429758502) (lf 46732801155093)) (node (lf 16711622839) (lf 7527172385566955733016) (lf 16711622839) (lf 16711622839)) (node (lf 1108007568218308758) (lf 981894675969933370) (lf 1108007568218308758) (lf 1108007568218308758)) (node (lf 140203773386943) (lf 6494019600652427411464) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 1269909) (lf 954863185621057590) (lf 999913472794493008) (lf 1269909)) (node (lf 55531042021381) (lf 112155286831148) (lf 55531042021381) (lf 55531042021381)) (node (lf 1585320401054597152) (lf 1117018059967332416) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3162407) (lf 7453205258689818394636) (lf 3162407) (lf 3162407)))) (node (node (node (lf 13221568645) (lf 3424597) (lf 8781559987581718446100) (lf 13221568645)) (node (lf 15503646887) (lf 1144024264971190283) (lf 15503646887) (lf 15503646887)) (node (lf 8634058124478159274122) (lf 1035937872303685684) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1630361895557480490) (lf 9150639019429028773972) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 1695883) (lf 3375485) (lf 891797394520850458) (lf 1695883)) (node (lf 35737416622125) (lf 954846689523761176) (lf 35737416622125) (lf 35737416622125)) (node (lf 132506252353737) (lf 8633977046484216512566) (lf 132506252353737) (lf 132506252353737)) (node (lf 974899) (lf 828739306377019400) (lf 974899) (lf 974899))) (node (node (lf 10256632912558071889926) (lf 128651921014828) (lf 1071947978161979430) (lf 10256632912558071889926)) (node (lf 35738356211743) (lf 9150539907251877609496) (lf 35738356211743) (lf 35738356211743)) (node (lf 52232909840411) (lf 1026940568519524410) (lf 52232909840411) (lf 52232909840411)) (node (lf 3449251) (lf 7231979435594699227144) (lf 3449251) (lf 3449251))) (node (node (lf 6375596055) (lf 1144014369366392843) (lf 6375596055) (lf 6375596055)) (node (lf 117111747289221) (lf 981896874993221676) (lf 117111747289221) (lf 117111747289221)) (node (lf 15369789603) (lf 8265096218100487585864) (lf 15369789603) (lf 15369789603)) (node (lf 3522861) (lf 792710506137124876) (lf 3522861) (lf 3522861)))) (node (node (node (lf 9739988966106397196292) (lf 3318163) (lf 747680007421476886) (lf 9739988966106397196292)) (node (lf 1515697) (lf 1008926169741606919) (lf 1515697) (lf 1515697)) (node (lf 112713499443340) (lf 1080980466318344244) (lf 112713499443340) (lf 112713499443340)) (node (lf 62129856897103) (lf 9150666044325327929434) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 3288604689) (lf 100064618266635) (lf 855785095008075808) (lf 3288604689)) (node (lf 3959840803) (lf 1035911484024455192) (lf 3959840803) (lf 3959840803)) (node (lf 14295916739) (lf 8486484158687564480566) (lf 14295916739) (lf 14295916739)) (node (lf 2023543) (lf 666607517547266056) (lf 2023543) (lf 2023543))) (node (node (lf 18143619751945) (lf 112155286732811) (lf 891809489148756016) (lf 18143619751945)) (node (lf 35738356162593) (lf 9150638986443679940632) (lf 35738356162593) (lf 35738356162593)) (node (lf 53332690034767) (lf 1117021358502264890) (lf 53332690034767) (lf 53332690034767)) (node (lf 3326221) (lf 5534689831825006821388) (lf 3326221) (lf 3326221))) (node (node (lf 10625612834976808763408) (lf 131948912001035) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 13490512067) (lf 1117012562409111596) (lf 13490512067) (lf 13490512067)) (node (lf 61029808365607) (lf 8634085142770878251080) (lf 61029808365607) (lf 61029808365607)) (node (lf 3522871) (lf 8191291194421656813580) (lf 3522871) (lf 3522871)))))) (node (node (node (node (node (lf 90117) (lf 3506491) (lf 6272568606372032331796) (lf 90117)) (node (lf 10805780625) (lf 136348770959418) (lf 10805780625) (lf 10805780625)) (node (lf 8486430125394151096454) (lf 1035953265466703916) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 13208364209366475784230) (lf 8634103157169387765832) (lf 13208364209366475784230) (lf 13208364209366475784230))) (node (node (lf 10268778629) (lf 3490145) (lf 855785094336987158) (lf 10268778629)) (node (lf 25841543503907) (lf 1080983764853276683) (lf 25841543503907) (lf 25841543503907)) (node (lf 6376005711) (lf 1035947767908483124) (lf 6376005711) (lf 6376005711)) (node (lf 69826438324303) (lf 9150612004428334268512) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 11879456909) (lf 83571943768088) (lf 7674728328156437577760) (lf 11879456909)) (node (lf 29140480991253) (lf 819738698957897752) (lf 29140480991253) (lf 29140480991253)) (node (lf 1744981) (lf 8486511180285328752694) (lf 1744981) (lf 1744981)) (node (lf 8523800631) (lf 6493929528659879837704) (lf 8523800631) (lf 8523800631))) (node (node (lf 84122774184073) (lf 123151745187851) (lf 1071961177267748926) (lf 84122774184073)) (node (lf 175926222913568) (lf 112155286732844) (lf 175926222913568) (lf 175926222913568)) (node (lf 12913153249393756454942) (lf 981894675969933376) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3293455) (lf 6272559594774731063308) (lf 3293455) (lf 3293455)))) (node (node (node (lf 1204357) (lf 3260741) (lf 7231871355800711905300) (lf 1204357)) (node (lf 11476983971) (lf 123151745286155) (lf 11476983971) (lf 11476983971)) (node (lf 110514274869385) (lf 1080963973643681844) (lf 110514274869385) (lf 110514274869385)) (node (lf 9076870067985174806694) (lf 9150566957436944203852) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 9887797105876965343236) (lf 3457387) (lf 7674566195271317061658) (lf 9887797105876965343236)) (node (lf 26941055082509) (lf 1144037459715145824) (lf 26941055082509) (lf 26941055082509)) (node (lf 16040714439) (lf 1117019159478976564) (lf 16040714439) (lf 16040714439)) (node (lf 131407411994799) (lf 9150666050922397696102) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 10403094675) (lf 1008889888475185176) (lf 101166076330020) (lf 10403094675)) (node (lf 101717107859607) (lf 1026904284635545624) (lf 101717107859607) (lf 101717107859607)) (node (lf 14967005335) (lf 9372062982216054931510) (lf 14967005335) (lf 14967005335)) (node (lf 16712122552) (lf 720650713075810312) (lf 16712122552) (lf 16712122552))) (node (node (lf 50031738707987) (lf 139647037456436) (lf 936853182003937342) (lf 50031738707987)) (node (lf 15235375299) (lf 1035927976698888236) (lf 15235375299) (lf 15235375299)) (node (lf 17114587295) (lf 1144030862041055296) (lf 17114587295) (lf 17114587295)) (node (lf 3277083) (lf 6272586616372495335436) (lf 3277083) (lf 3277083)))) (node (node (node (lf 2483101701) (lf 3391821) (lf 1071957876316946452) (lf 2483101701)) (node (lf 125355399856260) (lf 954873081225707592) (lf 125355399856260) (lf 125355399856260)) (node (lf 99740291233317385788735498) (lf 125351036977204) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1876169) (lf 8855446078252865290324) (lf 1876169) (lf 1876169))) (node (node (lf 385055) (lf 3473779) (lf 828759098794573850) (lf 385055)) (node (lf 11879702699) (lf 1080992562758418538) (lf 11879702699) (lf 11879702699)) (node (lf 101553901350691461298487312) (lf 918834384642506806) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 202317723467824) (lf 909820591069544490) (lf 202317723467824) (lf 202317723467824))) (node (node (lf 117108257235091) (lf 4295327755) (lf 1071957877524906022) (lf 117108257235091)) (node (lf 32439015923739) (lf 8855337958876459368472) (lf 32439015923739) (lf 32439015923739)) (node (lf 48933972287513) (lf 1080973869248479290) (lf 48933972287513) (lf 48933972287513)) (node (lf 1148553160883421374) (lf 8781415865796572561416) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 1220749) (lf 1008906381418037302) (lf 1220749) (lf 1220749)) (node (lf 125907571876035) (lf 136347495432236) (lf 125907571876035) (lf 125907571876035)) (node (lf 123709957996704) (lf 1117024657037197376) (lf 123709957996704) (lf 123709957996704)) (node (lf 3326247) (lf 828753600296828940) (lf 3326247) (lf 3326247)))) (node (node (node (lf 13221798021) (lf 3277145) (lf 7305604289999667413014) (lf 13221798021)) (node (lf 12416589991) (lf 1008922871206674439) (lf 12416589991) (lf 12416589991)) (node (lf 44535388872717) (lf 954875276826345524) (lf 44535388872717) (lf 44535388872717)) (node (lf 130857656139978) (lf 8412724223781565628506) (lf 130857656139978) (lf 130857656139978))) (node (node (lf 1695903) (lf 3506557) (lf 8781650062872800903194) (lf 1695903)) (node (lf 62126769446929) (lf 1080947480969183256) (lf 62126769446929) (lf 62126769446929)) (node (lf 8855378520966094717072) (lf 9150503894947532996662) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 2023651) (lf 5534689829625983565832) (lf 2023651) (lf 2023651))) (node (node (lf 12282175639) (lf 136348502523948) (lf 7674737340853250474026) (lf 12282175639)) (node (lf 69823216672815) (lf 9150566928849641881624) (lf 69823216672815) (lf 69823216672815)) (node (lf 1558295504352788506) (lf 1026943867054456890) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3178761) (lf 7453367386077380771848) (lf 3178761) (lf 3178761))) (node (node (lf 14966595743) (lf 109955995090955) (lf 14966595743) (lf 14966595743)) (node (lf 8412634141899923931268) (lf 981901273039798316) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15772442787) (lf 9150539933640156676168) (lf 15772442787) (lf 15772442787)) (node (lf 3309873) (lf 101164465717260) (lf 3309873) (lf 3309873))))) (node (node (node (node (lf 155655) (lf 3309887) (lf 8781325800401094754324) (lf 155655)) (node (lf 1008894837821472912) (lf 109955995140103) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 40136939708425) (lf 1117021358502264876) (lf 40136939708425) (lf 40136939708425)) (node (lf 15504007335) (lf 8634112164368642523208) (lf 15504007335) (lf 15504007335))) (node (node (lf 7379382255801213173892) (lf 3391845) (lf 7305766419586253045782) (lf 7379382255801213173892)) (node (lf 58827831861283) (lf 1144034160575987723) (lf 58827831861283) (lf 58827831861283)) (node (lf 7449731147) (lf 1026943867054456884) (lf 7449731147) (lf 7449731147)) (node (lf 110621361578709332567638062) (lf 9150639026026098540640) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 14026940553) (lf 83572212269080) (lf 891800693055733792) (lf 14026940553)) (node (lf 1387172460461588500) (lf 8043600154838469885976) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 12544308436063486623812) (lf 9371954895824997842998) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 16712130743) (lf 7674521149379438624776) (lf 16712130743) (lf 16712130743))) (node (node (lf 101715094462601) (lf 126452897726516) (lf 936857586492899398) (lf 101715094462601)) (node (lf 5570601027) (lf 125351036878892) (lf 5570601027) (lf 5570601027)) (node (lf 12913288357382577569822) (lf 1080973869248479296) (lf 12913288357382577569822) (lf 12913288357382577569822)) (node (lf 3227925) (lf 7231790286609372577804) (lf 3227925) (lf 3227925)))) (node (node (node (lf 1335431) (lf 3227975) (lf 828755799856988180) (lf 1335431)) (node (lf 15235113123) (lf 128651921014848) (lf 15235113123) (lf 15235113123)) (node (lf 14027399365) (lf 109955995090996) (lf 14027399365) (lf 14027399365)) (node (lf 1892581) (lf 9371981929517390020684) (lf 1892581) (lf 1892581))) (node (node (lf 13758505101) (lf 3285391) (lf 828753601236353050) (lf 13758505101)) (node (lf 1351106279510409228) (lf 1080989262411497483) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 53331750412361) (lf 1144042956669141044) (lf 53331750412361) (lf 53331750412361)) (node (lf 140203773452463) (lf 9372063010803357253738) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 12013723795) (lf 1035911486239457304) (lf 999889283538681892) (lf 12013723795)) (node (lf 135802505322647) (lf 900803493190172696) (lf 135802505322647) (lf 135802505322647)) (node (lf 16577716375) (lf 119852807749690) (lf 16577716375) (lf 16577716375)) (node (lf 1720444884563640414) (lf 7231862342004387381256) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 14698143899) (lf 100064886734902) (lf 8191246189211708604484) (lf 14698143899)) (node (lf 55530505150531) (lf 109955995090988) (lf 55530505150531) (lf 55530505150531)) (node (lf 53332690018337) (lf 1080983764853276736) (lf 53332690018337) (lf 53332690018337)) (node (lf 3211553) (lf 7453178237092054122508) (lf 3211553) (lf 3211553)))) (node (node (node (lf 4630618117) (lf 3211601) (lf 882786896731209748) (lf 4630618117)) (node (lf 10846928735012479320070) (lf 1008916274136809483) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 129207314784459) (lf 136347495432244) (lf 129207314784459) (lf 129207314784459)) (node (lf 2040009) (lf 8855464092651374805076) (lf 2040009) (lf 2040009))) (node (node (lf 1187979) (lf 3424633) (lf 909828290133966874) (lf 1187979)) (node (lf 11745452199) (lf 1117024658312331376) (lf 11745452199) (lf 11745452199)) (node (lf 132505178595533) (lf 1026920777310011446) (lf 132505178595533) (lf 132505178595533)) (node (lf 16174948529) (lf 5460866824533992112136) (lf 16174948529) (lf 16174948529))) (node (node (lf 117108257235077) (lf 116553870049287) (lf 7453376409769309945894) (lf 117108257235077)) (node (lf 1414162721943142426) (lf 9150503878454858579992) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 66526963769369) (lf 1080976068271767610) (lf 66526963769369) (lf 66526963769369)) (node (lf 3227907) (lf 855785093397463048) (lf 3227907) (lf 3227907))) (node (node (lf 2214846487) (lf 1053942377423388726) (lf 2214846487) (lf 2214846487)) (node (lf 117111747322053) (lf 1008916274136809516) (lf 117111747322053) (lf 117111747322053)) (node (lf 7181475939) (lf 8265060189303468556360) (lf 7181475939) (lf 7181475939)) (node (lf 3260715) (lf 7010528436916257636364) (lf 3260715) (lf 3260715)))) (node (node (node (lf 319495) (lf 3440987) (lf 7305631311597431685142) (lf 319495)) (node (lf 12416589989) (lf 1026937272601968724) (lf 12416589989) (lf 12416589989)) (node (lf 1495239061920055308) (lf 1080976068271767604) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 1071985919098699946) (lf 9371954915616207143002) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 1140957193) (lf 3408255) (lf 828753601639006240) (lf 1140957193)) (node (lf 16174686383) (lf 83567179104280) (lf 16174686383) (lf 16174686383)) (node (lf 1728595) (lf 8486457137089800208438) (lf 1728595) (lf 1728595)) (node (lf 1859763) (lf 6124985639985762959368) (lf 1859763) (lf 1859763))) (node (node (lf 1253401) (lf 100064618266676) (lf 936849889374634032) (lf 1253401)) (node (lf 140200551833759) (lf 8855446045267516456984) (lf 140200551833759) (lf 140200551833759)) (node (lf 120410684874907) (lf 1117015860944044090) (lf 120410684874907) (lf 120410684874907)) (node (lf 3293449) (lf 7453376393276635529224) (lf 3293449) (lf 3293449))) (node (node (lf 12819095703) (lf 116557561364538) (lf 12819095703) (lf 12819095703)) (node (lf 1630279) (lf 1080980466318344236) (lf 1630279) (lf 1630279)) (node (lf 13134604253569890156580) (lf 8486484168583169130568) (lf 13134604253569890156580) (lf 13134604253569890156580)) (node (lf 3473717) (lf 855760900920426508) (lf 3473717) (lf 3473717))))) (node (node (node (node (lf 286731) (lf 3440961) (lf 7305631310497920057364) (lf 286731)) (node (lf 3422855203) (lf 116557292929088) (lf 3422855203) (lf 3422855203)) (node (lf 48933703852101) (lf 100059853537332) (lf 48933703852101) (lf 48933703852101)) (node (lf 16577781959) (lf 8855491107652069310536) (lf 16577781959) (lf 16577781959))) (node (node (lf 352267) (lf 3539301) (lf 7674737329858134196246) (lf 352267)) (node (lf 90068884532267569981440010) (lf 1026943867054456843) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 14027448523) (lf 1117015860944044084) (lf 14027448523) (lf 14027448523)) (node (lf 140203907735787) (lf 9371981942711529554020) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 7674638256168252833928) (lf 83567178874887) (lf 7305658340891777351716) (lf 7674638256168252833928)) (node (lf 34638307581975) (lf 8633895965198249279512) (lf 34638307581975) (lf 34638307581975)) (node (lf 12544308436063486509076) (lf 9150611981338590085174) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 2023655) (lf 7305604282303086018568) (lf 2023655) (lf 2023655))) (node (node (lf 6789122479188201341064) (lf 131950455947316) (lf 114361558040656) (lf 6789122479188201341064)) (node (lf 13356277955) (lf 139646432870444) (lf 13356277955) (lf 13356277955)) (node (lf 15101321423) (lf 1117004865827602496) (lf 15101321423) (lf 15101321423)) (node (lf 3211543) (lf 666609716570521612) (lf 3211543) (lf 3211543)))) (node (node (node (lf 1597579) (lf 3408201) (lf 7453277320681902964756) (lf 1597579)) (node (lf 55528894275619) (lf 136348502523968) (lf 55528894275619) (lf 55528894275619)) (node (lf 936859236700815496) (lf 125351036928052) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 16711999689) (lf 8412697198885266473044) (lf 16711999689) (lf 16711999689))) (node (node (lf 139271) (lf 3408241) (lf 7010528444612839030810) (lf 139271)) (node (lf 4228259887) (lf 1144039658134208523) (lf 4228259887) (lf 4228259887)) (node (lf 62128917192781) (lf 900819985864540214) (lf 62128917192781) (lf 62128917192781)) (node (lf 9372026984762365821102) (lf 765688910319009804) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 7748434236364146507923) (lf 1143997877296545816) (lf 792724799788285990) (lf 7748434236364146507923)) (node (lf 9076653869361651826838) (lf 1080947480969347096) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 135254830104726) (lf 136347495432250) (lf 135254830104726) (lf 135254830104726)) (node (lf 140204310388959) (lf 7231871349203642138632) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 10805797005) (lf 900819990092513334) (lf 936857580050448454) (lf 10805797005)) (node (lf 55531042054213) (lf 136347495383084) (lf 55531042054213) (lf 55531042054213)) (node (lf 1585320401457315872) (lf 1144037459110920256) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3178789) (lf 8781343810401557757964) (lf 3178789) (lf 3178789)))) (node (node (node (lf 9463472261) (lf 3342673) (lf 8191246162823429537812) (lf 9463472261)) (node (lf 11745419427) (lf 1117002667811340360) (lf 11745419427) (lf 11745419427)) (node (lf 8634004080183119200394) (lf 981894675969933364) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 1630363545429098570) (lf 8855473099850629562452) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 1695889) (lf 3539321) (lf 7305793443383040573466) (lf 1695889)) (node (lf 16040452263) (lf 83566373732376) (lf 16040452263) (lf 16040452263)) (node (lf 132506252353741) (lf 7822320307239519846454) (lf 132506252353741) (lf 132506252353741)) (node (lf 958515) (lf 6051162634893771505672) (lf 958515) (lf 958515))) (node (node (lf 30238650343447) (lf 123154362794028) (lf 909818390100131878) (lf 30238650343447)) (node (lf 35738356244511) (lf 8486457120597125791768) (lf 35738356244511) (lf 35738356244511)) (node (lf 12691900407449987383320) (lf 1080980466318344250) (lf 12691900407449987383320) (lf 12691900407449987383320)) (node (lf 3326211) (lf 936849886690279432) (lf 3326211) (lf 3326211))) (node (node (lf 4228112411) (lf 1116992772206690358) (lf 4228112411) (lf 4228112411)) (node (lf 117111478853765) (lf 1117002666804314156) (lf 117111478853765) (lf 117111478853765)) (node (lf 15504023779) (lf 8855355999663247949896) (lf 15504023779) (lf 15504023779)) (node (lf 3391789) (lf 828759097855049740) (lf 3391789) (lf 3391789)))) (node (node (node (lf 1368199) (lf 3211615) (lf 738672808166719510) (lf 1368199)) (node (lf 1515685) (lf 1117009264881107028) (lf 1515685) (lf 1515685)) (node (lf 114912724033677) (lf 1026937269984591924) (lf 114912724033677) (lf 114912724033677)) (node (lf 62129856929871) (lf 9371972930014716657754) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 2214731785) (lf 3539327) (lf 7305676353091263610912) (lf 2214731785)) (node (lf 3691421747) (lf 981868287690702872) (lf 3691421747) (lf 3691421747)) (node (lf 6107586627) (lf 9371900852629469298742) (lf 6107586627) (lf 6107586627)) (node (lf 958565) (lf 7305577260705321746440) (lf 958565) (lf 958565))) (node (node (lf 18143619768329) (lf 4295393291) (lf 882802289893998640) (lf 18143619768329)) (node (lf 139650795946142) (lf 9150611964845915668504) (lf 139650795946142) (lf 139650795946142)) (node (lf 120410617757850) (lf 1144039658134208570) (lf 120410617757850) (lf 120410617757850)) (node (lf 3244301) (lf 936823495189987336) (lf 3244301) (lf 3244301))) (node (node (lf 53330676293663) (lf 126452897726522) (lf 53330676293663) (lf 53330676293663)) (node (lf 12027736542807803314182) (lf 1026940568519524396) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 125909249589412) (lf 9371927884122838220872) (lf 125909249589412) (lf 125909249589412)) (node (lf 3408183) (lf 891789697939456012) (lf 3408183) (lf 3408183))))) (node (node (node (node (lf 548899) (lf 3547567) (lf 828752501322055700) (lf 548899)) (node (lf 11208532131) (lf 119855827861568) (lf 11208532131) (lf 11208532131)) (node (lf 12101460473106039095364) (lf 981884780365135924) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 127008828350631) (lf 9372026963314640552008) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 1400971) (lf 3457383) (lf 999881586957287446) (lf 1400971)) (node (lf 128654337392778) (lf 1080987064931844192) (lf 128654337392778) (lf 128654337392778)) (node (lf 13893198023) (lf 1117018059967332404) (lf 13893198023) (lf 13893198023)) (node (lf 140203907735759) (lf 9372063007504822370404) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 5570207763) (lf 900803497686532120) (lf 7305703376888051138596) (lf 5570207763)) (node (lf 11437512780695877238806) (lf 83567179153432) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 117112082825364) (lf 9371981917422762115126) (lf 117112082825364) (lf 117112082825364)) (node (lf 1693419988264583256) (lf 7231844327605877866504) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 828750302635278472) (lf 136348502523956) (lf 7305793463174249873470) (lf 828750302635278472)) (node (lf 13624729795) (lf 918834384642424876) (lf 13624729795) (lf 13624729795)) (node (lf 140202833862815) (lf 1026937269984591936) (lf 140202833862815) (lf 140202833862815)) (node (lf 3326231) (lf 7305586270103599759372) (lf 3326231) (lf 3326231)))) (node (node (node (lf 7158066364012550996100) (lf 3195211) (lf 891813891221798932) (lf 7158066364012550996100)) (node (lf 10773348923200854310916) (lf 139647305891904) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 58829979639883) (lf 109955995140148) (lf 58829979639883) (lf 58829979639883)) (node (lf 16175112393) (lf 9371927890719907987540) (lf 16175112393) (lf 16175112393))) (node (node (lf 253963) (lf 3539313) (lf 7674611231267590848538) (lf 253963)) (node (lf 7449468971) (lf 1144040757645852679) (lf 7449468971) (lf 7449468971)) (node (lf 62127843385361) (lf 1026920777309962294) (lf 62127843385361) (lf 62127843385361)) (node (lf 62129856716849) (lf 999883787524096026) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 46732801122309) (lf 100059182366731) (lf 909828290939273254) (lf 46732801122309)) (node (lf 136901614297241) (lf 7822320290746845429784) (lf 136901614297241) (lf 136901614297241)) (node (lf 53332287332425) (lf 1008916274136809530) (lf 53332287332425) (lf 53332287332425)) (node (lf 140204243271902) (lf 828755799051681800) (lf 140204243271902) (lf 140204243271902))) (node (node (lf 1269901) (lf 954863182198259723) (lf 1071971067906162768) (lf 1269901)) (node (lf 97926090784102505085681668) (lf 116553870213164) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 123710025113761) (lf 1144039658134208576) (lf 123710025113761) (lf 123710025113761)) (node (lf 3211559) (lf 720652912099065868) (lf 3211559) (lf 3211559)))) (node (node (node (lf 11074117765) (lf 3473749) (lf 936830092259754004) (lf 11074117765)) (node (lf 127005875298467) (lf 1008918473160097799) (lf 127005875298467) (lf 127005875298467)) (node (lf 1679437) (lf 1053952271081603124) (lf 1679437) (lf 1679437)) (node (lf 131407411962059) (lf 9371999948313946046548) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 1302663) (lf 3391869) (lf 909811793030365210) (lf 1302663)) (node (lf 62126769446959) (lf 981868287690637336) (lf 62126769446959) (lf 62126769446959)) (node (lf 123709085524113) (lf 8855337975369133785142) (lf 123709085524113) (lf 123709085524113)) (node (lf 811091) (lf 7231754255613330292744) (lf 811091) (lf 811091))) (node (node (lf 10256632915856673923078) (lf 128649974349835) (lf 828759099868315690) (lf 10256632915856673923078)) (node (lf 69823350956087) (lf 9371900836136794882072) (lf 69823350956087) (lf 69823350956087)) (node (lf 50033349713947) (lf 1035947767908483130) (lf 50033349713947) (lf 50033349713947)) (node (lf 3482023) (lf 7305766411889671651336) (lf 3482023) (lf 3482023))) (node (node (lf 6375858207) (lf 1144014370239397942) (lf 6375858207) (lf 6375858207)) (node (lf 125907840311429) (lf 1008918473160097836) (lf 125907840311429) (lf 125907840311429)) (node (lf 15772475619) (lf 8412670170690432434248) (lf 15772475619) (lf 15772475619)) (node (lf 3178801) (lf 8191147079233580695564) (lf 3178801) (lf 3178801)))) (node (node (node (lf 79791760533807327459983364) (lf 3342687) (lf 7305676347593705472022) (lf 79791760533807327459983364)) (node (lf 1450121) (lf 1026940571136852058) (lf 1450121) (lf 1450121)) (node (lf 114362968211596) (lf 1117009263874179124) (lf 114362968211596) (lf 114362968211596)) (node (lf 62129856897071) (lf 9372026973210245202010) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 5436088337) (lf 109960223064075) (lf 891813892027105312) (lf 5436088337)) (node (lf 3959840787) (lf 1053925882802372632) (lf 3959840787) (lf 3959840787)) (node (lf 14295916691) (lf 8855419040162426601526) (lf 14295916691) (lf 14295916691)) (node (lf 8523817079) (lf 8191020976244990836744) (lf 8523817079) (lf 8523817079))) (node (node (lf 48930482233365) (lf 116557292929076) (lf 936845485422542896) (lf 48930482233365)) (node (lf 175926223028272) (lf 9150666008041444212760) (lf 175926223028272) (lf 175926223028272)) (node (lf 69825498701915) (lf 1117024657037197370) (lf 69825498701915) (lf 69825498701915)) (node (lf 3162383) (lf 5682263784414951669772) (lf 3162383) (lf 3162383))) (node (node (lf 10625756950164884619280) (lf 131950724382778) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 15503794375) (lf 1144034160575987756) (lf 15503794375) (lf 15503794375)) (node (lf 65428391780423) (lf 8855446071655795523656) (lf 65428391780423) (lf 65428391780423)) (node (lf 3359035) (lf 999876089399148556) (lf 3359035) (lf 3359035)))))) (node (node (node (node (node (lf 155653) (lf 3522875) (lf 828744804740546580) (lf 155653)) (node (lf 15100813465) (lf 139647037456442) (lf 15100813465) (lf 15100813465)) (node (lf 1646665) (lf 1117018059967332396) (lf 1646665) (lf 1646665)) (node (lf 13208400238163494748198) (lf 8855464086054305038408) (lf 13208400238163494748198) (lf 13208400238163494748198))) (node (node (lf 110511187435657) (lf 3514795) (lf 891813891356016662) (lf 110511187435657)) (node (lf 58826892337187) (lf 1117012563415990362) (lf 58826892337187) (lf 58826892337187)) (node (lf 7449747535) (lf 1080983764853276724) (lf 7449747535) (lf 7449747535)) (node (lf 69826438291535) (lf 9371972933313251541088) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 14026940557) (lf 83565836697611) (lf 882793493800976416) (lf 14026940557)) (node (lf 1387172460461703204) (lf 819738699360550936) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 48933972369477) (lf 8634085132875273601078) (lf 48933972369477) (lf 48933972369477)) (node (lf 7986798647) (lf 828744803935240200) (lf 7986798647) (lf 7986798647))) (node (node (lf 101715094462613) (lf 123154631229492) (lf 891820490707484740) (lf 101715094462613)) (node (lf 1597507) (lf 116553870114860) (lf 1597507) (lf 1597507)) (node (lf 12913288357932669026334) (lf 1008916274136809536) (lf 12913288357932669026334) (lf 12913288357932669026334)) (node (lf 3326223) (lf 6493920523659648335884) (lf 3326223) (lf 3326223)))) (node (node (node (lf 1335429) (lf 3342661) (lf 7453232284685629177876) (lf 1335429)) (node (lf 12013854883) (lf 123154631229504) (lf 12013854883) (lf 12013854883)) (node (lf 14027399367) (lf 1116992771199516724) (lf 14027399367) (lf 14027399367)) (node (lf 16175128805) (lf 9371927886321861476428) (lf 16175128805) (lf 16175128805))) (node (node (lf 81000834017446539126980612) (lf 3506539) (lf 7305649328194964455450) (lf 81000834017446539126980612)) (node (lf 1351106279510458404) (lf 1144037459110920203) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 16040845519) (lf 1144040757645852724) (lf 16040845519) (lf 16040845519)) (node (lf 140203773485263) (lf 9372026979807314968678) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 12013707411) (lf 1008889888743620632) (lf 7674737337554715590692) (lf 12013707411)) (node (lf 135802102669463) (lf 1035911484024504344) (lf 135802102669463) (lf 135802102669463)) (node (lf 14161600663) (lf 109955995140154) (lf 14161600663) (lf 14161600663)) (node (lf 3113076) (lf 6272631650169745866760) (lf 3113076) (lf 3113076))) (node (node (lf 10404224882845061103626) (lf 139646432870411) (lf 1071961172301512766) (lf 10404224882845061103626)) (node (lf 8338874188302428700867) (lf 1080963973643681836) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 9371954918371161129118) (lf 1008926169741606976) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 3293467) (lf 6493947545257412608012) (lf 3293467) (lf 3293467)))) (node (node (node (lf 4630585349) (lf 3457357) (lf 855765298966937620) (lf 4630585349)) (node (lf 1368103) (lf 954873077803057163) (lf 1368103) (lf 1368103)) (node (lf 120410416455883) (lf 126450682822708) (lf 120410416455883) (lf 120410416455883)) (node (lf 16712081609) (lf 9150593983432754987092) (lf 16712081609) (lf 16712081609))) (node (node (lf 647199) (lf 3252619) (lf 7453277323980437848090) (lf 647199)) (node (lf 11879702695) (lf 1117021359777448042) (lf 11879702695) (lf 11879702695)) (node (lf 101553901350691461298454544) (lf 954863182198341686) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 16175194321) (lf 936842188833816618) (lf 16175194321) (lf 16175194321))) (node (node (lf 14295408787) (lf 109955994976263) (lf 855775194571587622) (lf 14295408787)) (node (lf 1414164371814629418) (lf 9150485864056349065240) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 66526426865689) (lf 1117002666804314170) (lf 66526426865689) (lf 66526426865689)) (node (lf 3162371) (lf 7231916385199915925512) (lf 3162371) (lf 3162371))) (node (node (lf 87971266199692) (lf 1026920777309929483) (lf 87971266199692) (lf 87971266199692)) (node (lf 117111747289283) (lf 918844280247222316) (lf 117111747289283) (lf 117111747289283)) (node (lf 15101198496) (lf 1144050653250650176) (lf 15101198496) (lf 15101198496)) (node (lf 3162411) (lf 7305658327697637818380) (lf 3162411) (lf 3162411)))) (node (node (node (lf 1105927) (lf 3342681) (lf 7453178242589612261398) (lf 1105927)) (node (lf 1450151) (lf 1008922873824018516) (lf 1450151) (lf 1450151)) (node (lf 1495239061920104516) (lf 981896874993221684) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 130857656139946) (lf 8486511200076538052698) (lf 130857656139946) (lf 130857656139946))) (node (node (lf 1695919) (lf 3539325) (lf 828752502127362080) (lf 1695919)) (node (lf 11215908654132681342992) (lf 1116976278525018136) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 8855446076609906966672) (lf 8043735279319965663286) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 2023635) (lf 5682263782215928414216) (lf 2023635) (lf 2023635))) (node (node (lf 12282159251) (lf 136348770959404) (lf 891806190613872682) (lf 12282159251)) (node (lf 96114251527134608856825886) (lf 9371927857734559154200) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 122610245066955) (lf 1035951066443415610) (lf 122610245066955) (lf 122610245066955)) (node (lf 3211529) (lf 7674728314962298044424) (lf 3211529) (lf 3211529))) (node (node (lf 10671579287) (lf 109960491499578) (lf 10671579287) (lf 10671579287)) (node (lf 8412670170696942895236) (lf 1008922871206674476) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1876069) (lf 9371900862525073948744) (lf 1876069) (lf 1876069)) (node (lf 3375413) (lf 7305766414088694906892) (lf 3375413) (lf 3375413))))) (node (node (node (node (lf 286727) (lf 3350935) (lf 6272586620770541846548) (lf 286727)) (node (lf 1335331) (lf 109960223064128) (lf 1335331) (lf 1335331)) (node (lf 48933703852103) (lf 1117024657037197356) (lf 48933703852103) (lf 48933703852103)) (node (lf 16577847527) (lf 8855473093253559795784) (lf 16577847527) (lf 16577847527))) (node (node (lf 1138699) (lf 3424613) (lf 855766398478565398) (lf 1138699)) (node (lf 90067113590792198824411146) (lf 1144034161448697946) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 6375989319) (lf 1035951066443415604) (lf 6375989319) (lf 6375989319)) (node (lf 110621361578709332299202606) (lf 9150666047623862812768) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 11879587985) (lf 819738704125280280) (lf 909815091565248544) (lf 11879587985)) (node (lf 1499191) (lf 8264961083723387158552) (lf 1499191) (lf 1499191)) (node (lf 12544308436063486623764) (lf 8486529194683838267446) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 17114783975) (lf 675614716802023432) (lf 17114783975) (lf 17114783975))) (node (node (lf 88520954912905) (lf 126450682724363) (lf 108863999901766) (lf 88520954912905)) (node (lf 5033746499) (lf 126450682724396) (lf 5033746499) (lf 5033746499)) (node (lf 15101321435) (lf 1117002666804314176) (lf 15101321435) (lf 15101321435)) (node (lf 3277077) (lf 7305577262904345001996) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1597575) (lf 3260743) (lf 7231889370199221420052) (lf 1597575)) (node (lf 1351717) (lf 128649974513675) (lf 1351717) (lf 1351717)) (node (lf 114912455598217) (lf 112155286782004) (lf 114912455598217) (lf 114912455598217)) (node (lf 16712081639) (lf 9150639015030982262860) (lf 16712081639) (lf 16712081639))) (node (node (lf 13758472325) (lf 3309935) (lf 7453232287984164061210) (lf 13758472325)) (node (lf 1433647) (lf 1117018059967332359) (lf 1433647) (lf 1433647)) (node (lf 62127843434569) (lf 1117024657037197364) (lf 62127843434569) (lf 62127843434569)) (node (lf 9372026984762366017742) (lf 9372063014101892137072) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 14161207443) (lf 1080947482513244184) (lf 828755801064947750) (lf 14161207443)) (node (lf 7010591510958326464662) (lf 954846689523925016) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 16577519767) (lf 123151745286202) (lf 16577519767) (lf 16577519767)) (node (lf 1720444884563640382) (lf 7305649318299359805448) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 14698111123) (lf 100064618348598) (lf 936856480538820676) (lf 14698111123)) (node (lf 55531042021443) (lf 112155286781996) (lf 55531042021443) (lf 55531042021443)) (node (lf 53332689952801) (lf 1117012562409111616) (lf 53332689952801) (lf 53332689952801)) (node (lf 3244321) (lf 7674539165976971395084) (lf 3244321) (lf 3244321)))) (node (node (node (lf 2483200005) (lf 3244369) (lf 8781532965983954173972) (lf 2483200005)) (node (lf 10847144907794593103878) (lf 1008916277022687304) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 129207314800843) (lf 139646432968756) (lf 129207314800843) (lf 129207314800843)) (node (lf 1117024664420122824) (lf 9150611997831264501844) (lf 1117024664420122824) (lf 1117024664420122824))) (node (node (lf 1187975) (lf 3449251) (lf 936849887898239002) (lf 1187975)) (node (lf 12819226795) (lf 1144046255808168048) (lf 12819226795) (lf 12819226795)) (node (lf 123709085573321) (lf 1035927976698970166) (lf 123709085573321) (lf 123709085573321)) (node (lf 132507124760752) (lf 5534653800828964536328) (lf 132507124760752) (lf 132507124760752))) (node (node (lf 14295408773) (lf 116557292929068) (lf 7674737338654227218470) (lf 14295408773)) (node (lf 1564735) (lf 8043735262827291246616) (lf 1564735) (lf 1564735)) (node (lf 66526426767385) (lf 1117004865827602490) (lf 66526426767385) (lf 66526426767385)) (node (lf 3252619) (lf 882806691161735176) (lf 3252619) (lf 3252619))) (node (node (lf 4228128799) (lf 1053942377691824182) (lf 4228128799) (lf 4228128799)) (node (lf 125907840344261) (lf 1026930672914726956) (lf 125907840344261) (lf 125907840344261)) (node (lf 7181492323) (lf 8412634141893413404744) (lf 7181492323) (lf 7181492323)) (node (lf 3309867) (lf 7453250294686092181516) (lf 3309867) (lf 3309867)))) (node (node (node (lf 581639) (lf 3473755) (lf 720658409657204758) (lf 581639)) (node (lf 11879620745) (lf 1035944471588290644) (lf 11879620745) (lf 11879620745)) (node (lf 114912724082885) (lf 1117004865827602484) (lf 114912724082885) (lf 114912724082885)) (node (lf 1957999) (lf 8486529214475047567450) (lf 1957999) (lf 1957999))) (node (node (lf 2214731789) (lf 3441023) (lf 7305658338692754096160) (lf 2214731789)) (node (lf 16174686353) (lf 900803493190074392) (lf 16174686353) (lf 16174686353)) (node (lf 6107603027) (lf 8634031089679745056822) (lf 6107603027) (lf 6107603027)) (node (lf 1728691) (lf 6493920521460625080328) (lf 1728691) (lf 1728691))) (node (node (lf 18143619768341) (lf 100059182432267) (lf 101166881636400) (lf 18143619768341)) (node (lf 105015575691422) (lf 9150593950447406153752) (lf 105015575691422) (lf 105015575691422)) (node (lf 122060489244874) (lf 1144037459110920250) (lf 122060489244874) (lf 122060489244874)) (node (lf 3326217) (lf 7674737322161552801800) (lf 3326217) (lf 3326217))) (node (node (lf 14966579351) (lf 119852807700491) (lf 14966579351) (lf 14966579351)) (node (lf 56630151028807) (lf 1117009263874179116) (lf 56630151028807) (lf 56630151028807)) (node (lf 1603345245796859940) (lf 8634058121173113978952) (lf 1603345245796859940) (lf 1603345245796859940)) (node (lf 3506485) (lf 8191210129628363997196) (lf 3506485) (lf 3506485))))) (node (node (node (node (lf 548875) (lf 3473729) (lf 7453205263087864905748) (lf 548875)) (node (lf 2886000675) (lf 116553870213131) (lf 2886000675) (lf 2886000675)) (node (lf 44535120437257) (lf 900819985864507444) (lf 44535120437257) (lf 44535120437257)) (node (lf 15503777959) (lf 9150639012831959007304) (lf 15503777959) (lf 15503777959))) (node (node (lf 614411) (lf 3359079) (lf 891795195497594902) (lf 614411)) (node (lf 95668988559498) (lf 1035951068658057312) (lf 95668988559498) (lf 95668988559498)) (node (lf 14027448519) (lf 1144037459110920244) (lf 14027448519) (lf 14027448519)) (node (lf 132507192090831) (lf 9150639028225121796196) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 1204243) (lf 83571943931928) (lf 747687704002871332) (lf 1204243)) (node (lf 65425170161703) (lf 8855256894083166552088) (lf 65425170161703) (lf 65425170161703)) (node (lf 117112149942421) (lf 9371972910223507357750) (lf 117112149942421) (lf 117112149942421)) (node (lf 16577781943) (lf 7453178234893030866952) (lf 16577781943) (lf 16577781943))) (node (node (lf 720660063086346376) (lf 131948911951883) (lf 999913478834339920) (lf 720660063086346376)) (node (lf 13624713411) (lf 100059450884140) (lf 13624713411) (lf 13624713411)) (node (lf 17114603743) (lf 1144026463994478656) (lf 17114603743) (lf 17114603743)) (node (lf 3227927) (lf 8191020978444014092300) (lf 3227927) (lf 3227927)))) (node (node (node (lf 1335443) (lf 3457353) (lf 792714904183635988) (lf 1335443)) (node (lf 29140078338053) (lf 136348770959424) (lf 29140078338053) (lf 29140078338053)) (node (lf 1663051) (lf 131948912001076) (lf 1663051) (lf 1663051)) (node (lf 2040039) (lf 8486484175180238897236) (lf 2040039) (lf 2040039))) (node (node (lf 253969) (lf 3441009) (lf 7231889373497756303386) (lf 253969)) (node (lf 7449485359) (lf 1080990363466727526) (lf 7449485359) (lf 7449485359)) (node (lf 62127843418129) (lf 918834384642457654) (lf 62127843418129) (lf 62127843418129)) (node (lf 9372026984762097385646) (lf 891794097932124180) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 1220629) (lf 3490021387) (lf 855785095410728998) (lf 1220629)) (node (lf 9076653868811560468630) (lf 1116976278525181976) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 135254024700054) (lf 918844280247222330) (lf 135254024700054) (lf 135254024700054)) (node (lf 140204310388927) (lf 7305658325498614562824) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 1319067) (lf 900819985864507403) (lf 999907975236354118) (lf 1319067)) (node (lf 55531042086981) (lf 139646432919596) (lf 55531042086981) (lf 55531042086981)) (node (lf 1585320401457250336) (lf 1035953265466703936) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3195173) (lf 6272613637970259607564) (lf 3195173) (lf 3195173)))) (node (node (node (lf 10000343173) (lf 3375445) (lf 7674755343157132083220) (lf 10000343173)) (node (lf 12282290339) (lf 1117002668079775816) (lf 12282290339) (lf 12282290339)) (node (lf 8634058124478226456714) (lf 1008916274136809524) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 1630363545429098538) (lf 9371981933915436531796) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 1302667) (lf 3187075) (lf 7453376403172240179226) (lf 1302667)) (node (lf 16040583343) (lf 83566776385560) (lf 16040583343) (lf 16040583343)) (node (lf 123709085556881) (lf 8265042165009354391606) (lf 123709085556881) (lf 123709085556881)) (node (lf 974947) (lf 6272523563778688778248) (lf 974947) (lf 974947))) (node (node (lf 84022336846697872777953286) (lf 123151745122315) (lf 936839987864404006) (lf 84022336846697872777953286)) (node (lf 69823350956091) (lf 8634031073187070640152) (lf 69823350956091) (lf 69823350956091)) (node (lf 1794139) (lf 1117009263874179130) (lf 1794139) (lf 1794139)) (node (lf 3350935) (lf 101164197281800) (lf 3350935) (lf 3350935))) (node (node (lf 6375596059) (lf 1116992772475125814) (lf 6375596059) (lf 6375596059)) (node (lf 125907571875973) (lf 1144024264971190316) (lf 125907571875973) (lf 125907571875973)) (node (lf 15772459235) (lf 9150503904843137646664) (lf 15772459235) (lf 15772459235)) (node (lf 3440941) (lf 7305703363693911605260) (lf 3440941) (lf 3440941)))) (node (node (node (lf 1630343) (lf 3244383) (lf 828753600967917590) (lf 1630343)) (node (lf 1351817) (lf 1144030862645379156) (lf 1351817) (lf 1351817)) (node (lf 114362968260804) (lf 1035944469373550644) (lf 114362968260804) (lf 114362968260804)) (node (lf 62129856929839) (lf 8855473103149164445786) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 3288473609) (lf 83571943604235) (lf 7305703374689027883040) (lf 3288473609)) (node (lf 3959857203) (lf 1008889885857579032) (lf 3959857203) (lf 3959857203)) (node (lf 1745107) (lf 8265123229802647207990) (lf 1745107) (lf 1745107)) (node (lf 958549) (lf 7453151213295266594824) (lf 958549) (lf 958549))) (node (node (lf 48930482233367) (lf 109960223064116) (lf 7453376415266868084784) (lf 48930482233367)) (node (lf 1144019320927797406) (lf 9371972893730832941080) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 999919527894007962) (lf 1080990361923141690) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3260685) (lf 999873890375893000) (lf 3260685) (lf 3260685))) (node (node (lf 53330676293657) (lf 126450682773515) (lf 53330676293657) (lf 53330676293657)) (node (lf 12027736546106405347334) (lf 1035947767908483116) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 1892455) (lf 8412724213885960978504) (lf 1892455) (lf 1892455)) (node (lf 3424567) (lf 8191246158425383026700) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3178821) (lf 6272640663966070390804) (lf 77978150488493595035746308)) (node (lf 11476967587) (lf 119852807749643) (lf 11476967587) (lf 11476967587)) (node (lf 12101460473106039078920) (lf 1008906378532012084) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 135805726941383) (lf 9372062992111659581512) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 1663115) (lf 3359083) (lf 1071939182068957206) (lf 1663115)) (node (lf 26941055131685) (lf 1080987063388209163) (lf 26941055131685) (lf 26941055131685)) (node (lf 14966972619) (lf 1144039658134208564) (lf 14966972619) (lf 14966972619)) (node (lf 140203907735727) (lf 8855491124144743727206) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 1812127763) (lf 918817895927611416) (lf 792723700276658212) (lf 1812127763)) (node (lf 101717107957911) (lf 900803493190123544) (lf 101717107957911) (lf 101717107957911)) (node (lf 117112082825364) (lf 9150639002936354357302) (lf 117112082825364) (lf 117112082825364)) (node (lf 206716307161204) (lf 7305631303900850290696) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 828750302635262088) (lf 136347495333899) (lf 882809986475393086) (lf 828750302635262088)) (node (lf 14161600707) (lf 954863182198259756) (lf 14161600707) (lf 14161600707)) (node (lf 14967070927) (lf 1035944469373550656) (lf 14967070927) (lf 14967070927)) (node (lf 3162395) (lf 675616915825278988) (lf 3162395) (lf 3162395)))) (node (node (node (lf 1089541) (lf 3244363) (lf 909828289731313684) (lf 1089541)) (node (lf 10773348927598900822020) (lf 918844280247222279) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 99739700883462732043010058) (lf 116553870213172) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1974501) (lf 8412724220483030745172) (lf 1974501) (lf 1974501))) (node (node (lf 385035) (lf 3359091) (lf 765696604954247194) (lf 385035)) (node (lf 4228243495) (lf 1144040758250029158) (lf 4228243495) (lf 4228243495)) (node (lf 62128917192721) (lf 1080963973643714614) (lf 62128917192721) (lf 62128917192721)) (node (lf 202317723713616) (lf 891802894025146404) (lf 202317723713616) (lf 202317723713616))) (node (node (lf 10182836929063844724740) (lf 9060171820) (lf 936849888703545382) (lf 10182836929063844724740)) (node (lf 16711622809) (lf 8265042148516679974936) (lf 16711622809) (lf 16711622809)) (node (lf 66526963769429) (lf 1026930672914726970) (lf 66526963769429) (lf 66526963769429)) (node (lf 140204243271870) (lf 7010528434717234380808) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 10805747853) (lf 954863185889493046) (lf 10805747853) (lf 10805747853)) (node (lf 97926681079912863791333380) (lf 119852807749676) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15101313232) (lf 1117019159478976576) (lf 15101313232) (lf 15101313232)) (node (lf 3227943) (lf 8781370831999322030092) (lf 3227943) (lf 3227943)))) (node (node (node (lf 13221601413) (lf 3490133) (lf 999880487445659668) (lf 13221601413)) (node (lf 8486322024707295297670) (lf 1080976069815566412) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 44535388921925) (lf 1080973869248479284) (lf 44535388921925) (lf 44535388921925)) (node (lf 131407411962027) (lf 9150666041026793046100) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 1433735) (lf 3416479) (lf 8191264180520473935898) (lf 1433735)) (node (lf 35737416605713) (lf 1008889885857513496) (lf 35737416605713) (lf 35737416605713)) (node (lf 132506252353681) (lf 9150485880549023481910) (lf 132506252353681) (lf 132506252353681)) (node (lf 811059) (lf 7305541231908302716936) (lf 811059) (lf 811059))) (node (node (lf 10256632915856606773254) (lf 131950455947308) (lf 855785095679164458) (lf 10256632915856606773254)) (node (lf 69823350956079) (lf 8265123213309972791320) (lf 69823350956079) (lf 69823350956079)) (node (lf 1558297154224275530) (lf 1080983764853276730) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3514795) (lf 855758701897170952) (lf 3514795) (lf 3514795))) (node (node (lf 10805829787) (lf 9060220986) (lf 10805829787) (lf 10805829787)) (node (lf 125908377182341) (lf 1035940071326973996) (lf 125908377182341) (lf 125908377182341)) (node (lf 15504007363) (lf 8486457146985404858440) (lf 15504007363) (lf 15504007363)) (node (lf 3211569) (lf 855785093665898508) (lf 3211569) (lf 3211569)))) (node (node (node (lf 9740205138888510980100) (lf 3408225) (lf 765694405930991638) (lf 9740205138888510980100)) (node (lf 1515657) (lf 1035947770123173978) (lf 1515657) (lf 1515657)) (node (lf 1695823) (lf 1144030862041055284) (lf 1695823) (lf 1695823)) (node (lf 69826572574767) (lf 9372063002007264231514) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 5436219409) (lf 112159246352395) (lf 936849888300892192) (lf 5436219409)) (node (lf 12282388643) (lf 1080947480969248792) (lf 12282388643) (lf 12282388643)) (node (lf 1794259) (lf 9150566945342316298294) (lf 1794259) (lf 1794259)) (node (lf 8121147495) (lf 8781316786604770230280) (lf 8121147495) (lf 8121147495))) (node (node (lf 48929945329673) (lf 116553870114827) (lf 999895880608448560) (lf 48929945329673)) (node (lf 175926223028256) (lf 9372026936926361485336) (lf 175926223028256) (lf 175926223028256)) (node (lf 53332690034719) (lf 1144050653250650170) (lf 53332690034719) (lf 53332690034719)) (node (lf 3211535) (lf 5903624713299868942348) (lf 3211535) (lf 3211535))) (node (node (lf 10625756967207516225552) (lf 136347495383047) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 13893165251) (lf 1035951066443415596) (lf 13893165251) (lf 13893165251)) (node (lf 61029808136231) (lf 9150593976835685220424) (lf 61029808136231) (lf 61029808136231)) (node (lf 3391803) (lf 1071933684510818316) (lf 3391803) (lf 3391803)))))) (node (node (node (node (node (lf 286725) (lf 3162431) (lf 7453160227091591118868) (lf 286725)) (node (lf 15100813457) (lf 139646432919563) (lf 15100813457) (lf 15100813457)) (node (lf 44535120453701) (lf 1117019159478976556) (lf 44535120453701) (lf 44535120453701)) (node (lf 16040911075) (lf 9150611991234194735176) (lf 16040911075) (lf 16040911075))) (node (node (lf 13490069641) (lf 3539297) (lf 936849887629803542) (lf 13490069641)) (node (lf 58827831877675) (lf 1117012563684425818) (lf 58827831877675) (lf 58827831877675)) (node (lf 5302214727) (lf 1117012562409111604) (lf 5302214727) (lf 5302214727)) (node (lf 69826438291503) (lf 9150621011627589025888) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 10805715081) (lf 83566373568519) (lf 7453376406470775062560) (lf 10805715081)) (node (lf 1387172460461703188) (lf 7379517368183718068248) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 46734814781461) (lf 8855446061760190873654) (lf 46734814781461) (lf 46734814781461)) (node (lf 17114800375) (lf 7231799291609604079624) (lf 17114800375) (lf 17114800375))) (node (node (lf 88520954929289) (lf 125351036878855) (lf 936856486981271620) (lf 88520954929289)) (node (lf 4765294659) (lf 119852807651372) (lf 4765294659) (lf 4765294659)) (node (lf 105785658228184424664121374) (lf 1026930672914726976) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3178773) (lf 828743704692031500) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1597573) (lf 3162439) (lf 8781397857995132813332) (lf 1597573)) (node (lf 15235080355) (lf 125351036977163) (lf 15235080355) (lf 15235080355)) (node (lf 114912455614601) (lf 1144014369366392884) (lf 114912455614601) (lf 114912455614601)) (node (lf 16711999717) (lf 9150593979034708475980) (lf 16711999717) (lf 16711999717))) (node (node (lf 9887797121270329483274) (lf 3162479) (lf 7453223280784909303834) (lf 9887797121270329483274)) (node (lf 1351106279510458380) (lf 1035953265466703879) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 1712209) (lf 1080992560946430004) (lf 1712209) (lf 1712209)) (node (lf 140203773485231) (lf 9372063008604333998182) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 14161191059) (lf 1026904286984699928) (lf 891802892078989348) (lf 14161191059)) (node (lf 105015642841239) (lf 1116976278525132824) (lf 105015642841239) (lf 105015642841239)) (node (lf 16577716423) (lf 112155286831162) (lf 16577716423) (lf 16577716423)) (node (lf 2089087) (lf 6493992579054663139336) (lf 2089087) (lf 2089087))) (node (node (lf 10404368998033136959498) (lf 100064618299446) (lf 7674737355146901635140) (lf 10404368998033136959498)) (node (lf 1613893) (lf 1116992771199516716) (lf 1613893) (lf 1613893)) (node (lf 1843297) (lf 1026940568519524416) (lf 1843297) (lf 1843297)) (node (lf 3326235) (lf 7010456379322219577356) (lf 3326235) (lf 3326235)))) (node (node (node (lf 1409392645) (lf 3490125) (lf 7305793440084505690132) (lf 1409392645)) (node (lf 30239724199971) (lf 1008916274136809479) (lf 30239724199971) (lf 30239724199971)) (node (lf 129206509478091) (lf 128649974513716) (lf 129206509478091) (lf 129206509478091)) (node (lf 2040049) (lf 9371954912317672259668) (lf 2040049) (lf 2040049))) (node (node (lf 647215) (lf 3375481) (lf 8191147086930162090010) (lf 647215)) (node (lf 12819243183) (lf 1144042956669141003) (lf 12819243183) (lf 12819243183)) (node (lf 114912858317001) (lf 981884780365217846) (lf 114912858317001) (lf 114912858317001)) (node (lf 16175194289) (lf 101166881873968) (lf 16175194289) (lf 16175194289))) (node (node (lf 10268876933) (lf 109955994976267) (lf 7305793449980110340134) (lf 10268876933)) (node (lf 1414164371814629402) (lf 9371846792941266337816) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 66526963769417) (lf 1144024264971190330) (lf 66526963769417) (lf 66526963769417)) (node (lf 3187075) (lf 7305703361494888349704) (lf 3187075) (lf 3187075))) (node (node (lf 1302559) (lf 1035927978913873974) (lf 1302559) (lf 1302559)) (node (lf 125907840311491) (lf 954873077803057196) (lf 125907840311491) (lf 125907840311491)) (node (lf 1859683) (lf 7822338331533634011208) (lf 1859683) (lf 1859683)) (node (lf 3195179) (lf 8191102043237306908684) (lf 3195179) (lf 3195179)))) (node (node (node (lf 73735) (lf 3359067) (lf 693636811892932630) (lf 73735)) (node (lf 1515687) (lf 1008922871206674443) (lf 1515687) (lf 1515687)) (node (lf 1495239061920104460) (lf 1008918473160097844) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 130857655943338) (lf 8855446081551400173658) (lf 130857655943338) (lf 130857655943338))) (node (node (lf 7600842271574581133446) (lf 3359103) (lf 7305649331493499338784) (lf 7600842271574581133446)) (node (lf 11216124826914795126800) (lf 819738698689445912) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 8855446076609906933904) (lf 8265096208204882935862) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 2023603) (lf 5903624711100845686792) (lf 2023603) (lf 2023603))) (node (node (lf 12282224791) (lf 139647037456428) (lf 855785096081817648) (lf 12282224791)) (node (lf 96114251522628260181950494) (lf 8412724187497681911832) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 122610245066907) (lf 1053965465221333050) (lf 122610245066907) (lf 122610245066907)) (node (lf 3227913) (lf 882780299661443080) (lf 3227913) (lf 3227913))) (node (node (lf 12819095707) (lf 116557292929082) (lf 12819095707) (lf 12819095707)) (node (lf 8412670172895966150788) (lf 1026937269984591916) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1603345245797105732) (lf 8265123239698251857992) (lf 1603345245797105732) (lf 1603345245797105732)) (node (lf 3391797) (lf 7453340366678639755276) (lf 3391797) (lf 3391797))))) (node (node (node (node (lf 548871) (lf 3375425) (lf 7453178241490100633620) (lf 548871)) (node (lf 2617548835) (lf 112155286831115) (lf 2617548835) (lf 2617548835)) (node (lf 44535120453641) (lf 1144050653250650156) (lf 44535120453641) (lf 44535120453641)) (node (lf 16040911047) (lf 9150620998433449492552) (lf 16040911047) (lf 16040911047))) (node (node (lf 106507) (lf 3457381) (lf 7305793441184017317910) (lf 106507)) (node (lf 90068884478223274941366282) (lf 1026943867054456839) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 7449731143) (lf 1053965465221333044) (lf 7449731143) (lf 7449731143)) (node (lf 110621361574202983892762670) (lf 9372063005305799114848) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 14027071633) (lf 819738704393715736) (lf 936836689329520672) (lf 14027071633)) (node (lf 34638307680295) (lf 8412535036313332006936) (lf 34638307680295) (lf 34638307680295)) (node (lf 102762974708232082422267924) (lf 8634103147273783115830) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 2089207) (lf 6272586614173472079880) (lf 2089207) (lf 2089207))) (node (node (lf 101715631349909) (lf 128651921014836) (lf 936859785516154954) (lf 101715631349909)) (node (lf 5570617411) (lf 128649974415404) (lf 5570617411) (lf 5570617411)) (node (lf 123710025195727) (lf 1144024264971190336) (lf 123710025195727) (lf 123710025195727)) (node (lf 3326229) (lf 7453151215494289850380) (lf 3326229) (lf 3326229)))) (node (node (node (lf 1204363) (lf 3293511) (lf 765693306419363860) (lf 1204363)) (node (lf 29140078338083) (lf 131950455947328) (lf 29140078338083) (lf 29140078338083)) (node (lf 13490495625) (lf 119852807700532) (lf 13490495625) (lf 13490495625)) (node (lf 16175128777) (lf 9150666036628746534988) (lf 16175128777) (lf 16175128777))) (node (node (lf 918813498284261508) (lf 3342703) (lf 6494019610548032061466) (lf 918813498284261508)) (node (lf 3288719403) (lf 1117018060974129252) (lf 3288719403) (lf 3288719403)) (node (lf 53331750395977) (lf 1144046255204073524) (lf 53331750395977) (lf 53331750395977)) (node (lf 9372026984762366017710) (lf 666609718516678668) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 12013756563) (lf 1080947480969019403) (lf 828759099599880230) (lf 12013756563)) (node (lf 9076653869361651925158) (lf 1026904284635594776) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 135254830104774) (lf 125351036977210) (lf 135254830104774) (lf 135254830104774)) (node (lf 1720444884563509310) (lf 738665111585325064) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 981871590588432522) (lf 100059853537291) (lf 999906875724726340) (lf 981871590588432522)) (node (lf 46734412161093) (lf 119852807700524) (lf 46734412161093) (lf 46734412161093)) (node (lf 53332287299617) (lf 1026943867054456896) (lf 53332287299617) (lf 53332287299617)) (node (lf 3277089) (lf 693631314334793740) (lf 3277089) (lf 3277089)))) (node (node (node (lf 4630683653) (lf 3260753) (lf 7674737328758622568468) (lf 4630683653)) (node (lf 10847144912193109417990) (lf 1026930675263766600) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 129207314768067) (lf 918844280247222324) (lf 129207314768067) (lf 129207314768067)) (node (lf 1925227) (lf 9371972926716181774420) (lf 1925227) (lf 1925227))) (node (node (lf 1302673) (lf 3473785) (lf 101165405241370) (lf 1302673)) (node (lf 16040452267) (lf 1144046255204073483) (lf 16040452267) (lf 16040452267)) (node (lf 123709085556937) (lf 1116992771199598646) (lf 123709085556937) (lf 123709085556937)) (node (lf 974965) (lf 5682227753418909384712) (lf 974965) (lf 974965))) (node (node (lf 954846693886673028) (lf 116553870049291) (lf 891803991590617126) (lf 954846693886673028)) (node (lf 35738356244535) (lf 8265096191712208519192) (lf 35738356244535) (lf 35738356244535)) (node (lf 12691792317210304249880) (lf 1008922871206674490) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 3260675) (lf 891813890416492552) (lf 3260675) (lf 3260675))) (node (node (lf 6375612447) (lf 1080963975187660854) (lf 6375612447) (lf 6375612447)) (node (lf 112713432342661) (lf 1035937872303685676) (lf 112713432342661) (lf 112713432342661)) (node (lf 6913024067) (lf 8486421118188385828936) (lf 6913024067) (lf 6913024067)) (node (lf 3326251) (lf 8191120057635816423436) (lf 3326251) (lf 3326251)))) (node (node (node (lf 1122439) (lf 3490139) (lf 828752501456273430) (lf 1122439)) (node (lf 1450149) (lf 1080980467862077524) (lf 1450149) (lf 1450149)) (node (lf 114912724082829) (lf 981901273039798324) (lf 114912724082829) (lf 114912724082829)) (node (lf 62129856929895) (lf 8855464095949909688410) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 3288473613) (lf 3473791) (lf 7674593220167616217120) (lf 3288473613)) (node (lf 131953275027600) (lf 918817891967991832) (lf 131953275027600) (lf 131953275027600)) (node (lf 5704933443) (lf 8855392018564662329398) (lf 5704933443) (lf 5704933443)) (node (lf 135255098540210) (lf 828743704423596040) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 13745439023113) (lf 9328607284) (lf 855780692129726512) (lf 13745439023113)) (node (lf 139650796011694) (lf 8486529178191163850776) (lf 139650796011694) (lf 139650796011694)) (node (lf 122060489244826) (lf 1080989262411497530) (lf 122060489244826) (lf 122060489244826)) (node (lf 3178765) (lf 891787498916200456) (lf 3178765) (lf 3178765))) (node (node (lf 14966841503) (lf 123154631229498) (lf 14966841503) (lf 14966841503)) (node (lf 12027628456416746422278) (lf 1144030862041055276) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 15369789637) (lf 8855419050058031251528) (lf 15369789637) (lf 15369789637)) (node (lf 3522869) (lf 7305793435686459179020) (lf 3522869) (lf 3522869))))) (node (node (node (node (lf 286739) (lf 3506497) (lf 720657310145576980) (lf 286739)) (node (lf 3422871587) (lf 116557561364544) (lf 3422871587) (lf 3422871587)) (node (lf 48933166948361) (lf 918834384642424884) (lf 48933166948361) (lf 48933166948361)) (node (lf 131407143526599) (lf 9371999941716876279880) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 1155211) (lf 3408231) (lf 8191246163922941165590) (lf 1155211)) (node (lf 1053937981793255562) (lf 1053965465221333003) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 14966989007) (lf 1053967664244621364) (lf 14966989007) (lf 14966989007)) (node (lf 132507192090799) (lf 9150666049822886068324) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 1543675923) (lf 83567178874891) (lf 828755800930730020) (lf 1543675923)) (node (lf 11437512784544503578662) (lf 9150404799263056248856) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 14295908548) (lf 8634112154473037873206) (lf 14295908548) (lf 14295908548)) (node (lf 2023607) (lf 693629115311538184) (lf 2023607) (lf 2023607))) (node (node (lf 828750302635278484) (lf 131950724382772) (lf 122058139484248) (lf 828750302635278484)) (node (lf 14161584323) (lf 100059853537324) (lf 14161584323) (lf 14161584323)) (node (lf 15101321375) (lf 981901273039798336) (lf 15101321375) (lf 15101321375)) (node (lf 3277079) (lf 8781316788803793485836) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1597587) (lf 3490121) (lf 8781442893991406600212) (lf 1597587)) (node (lf 55528894341157) (lf 139647037456448) (lf 55528894341157) (lf 55528894341157)) (node (lf 58829174317131) (lf 136347495383092) (lf 58829174317131) (lf 58829174317131)) (node (lf 1892553) (lf 8855419056655101018196) (lf 1892553) (lf 1892553))) (node (node (lf 385041) (lf 3457393) (lf 7305676349792728727578) (lf 385041)) (node (lf 3154468903) (lf 1080990363735162982) (lf 3154468903) (lf 3154468903)) (node (lf 62128917192777) (lf 954863182198292534) (lf 62128917192777) (lf 62128917192777)) (node (lf 9372022478413690945710) (lf 765696606900404250) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 46732801122323) (lf 9328558124) (lf 882806693175001126) (lf 46732801122323)) (node (lf 12416639129) (lf 1143997876692058136) (lf 12416639129) (lf 12416639129)) (node (lf 135254830006422) (lf 954873077803057210) (lf 135254830006422) (lf 135254830006422)) (node (lf 140204310257855) (lf 747672310840082440) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 10403094669) (lf 954863182198259719) (lf 999910174259609674) (lf 10403094669)) (node (lf 55530505150469) (lf 109955995140140) (lf 55530505150469) (lf 55530505150469)) (node (lf 12986944728738332016672) (lf 1080989262411497536) (lf 12986944728738332016672) (lf 12986944728738332016672)) (node (lf 3227941) (lf 7305631306099873546252) (lf 3227941) (lf 3227941)))) (node (node (node (lf 11074084997) (lf 3391829) (lf 909808494495481876) (lf 11074084997)) (node (lf 12282355879) (lf 1144024265575612488) (lf 12282355879) (lf 12282355879)) (node (lf 8634058123378647646346) (lf 1026930672914726964) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 1630363545428901930) (lf 8855491114249139077204) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 1433739) (lf 3219847) (lf 7674737332057157451802) (lf 1433739)) (node (lf 1450033) (lf 900803493190008856) (lf 1450033) (lf 1450033)) (node (lf 132505178579089) (lf 8486403093894271664182) (lf 132505178579089) (lf 132505178579089)) (node (lf 974931) (lf 6493884492663606050824) (lf 974931) (lf 974931))) (node (node (lf 10256524826167014998022) (lf 126453166161964) (lf 999890383050309670) (lf 10256524826167014998022)) (node (lf 35738356211759) (lf 8855392002071987912728) (lf 35738356211759) (lf 35738356211759)) (node (lf 52232909905947) (lf 1144030862041055290) (lf 52232909905947) (lf 52232909905947)) (node (lf 3416479) (lf 1071957875511640072) (lf 3416479) (lf 3416479))) (node (node (lf 4228112407) (lf 1144014369970962486) (lf 4228112407) (lf 4228112407)) (node (lf 125908377247941) (lf 954875276826345516) (lf 125908377247941) (lf 125908377247941)) (node (lf 15369789635) (lf 8043735289215570313288) (lf 15369789635) (lf 15369789635)) (node (lf 3457325) (lf 7674638245168773726220) (lf 3457325) (lf 3457325)))) (node (node (node (lf 40133852274697) (lf 3277151) (lf 7305658333195195957270) (lf 40133852274697)) (node (lf 12416589961) (lf 1144030862041055243) (lf 12416589961) (lf 12416589961)) (node (lf 114362968260748) (lf 1053958868151468084) (lf 114362968260748) (lf 114362968260748)) (node (lf 69826572574823) (lf 9371981937213971415130) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 5435957257) (lf 9060057099) (lf 792721501253402656) (lf 5435957257)) (node (lf 3959873587) (lf 1026904284635496472) (lf 3959873587) (lf 3959873587)) (node (lf 14698586323) (lf 8412697182392592056374) (lf 14698586323) (lf 14698586323)) (node (lf 958517) (lf 7674512142180183867400) (lf 958517) (lf 958517))) (node (node (lf 48929945346057) (lf 109955995041803) (lf 7674737344151785357360) (lf 48929945346057)) (node (lf 1144019320927797406) (lf 9371981900930087698456) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 1826911) (lf 1117019159478976570) (lf 1826911) (lf 1826911)) (node (lf 3293453) (lf 1071931485487562760) (lf 3293453) (lf 3293453))) (node (node (lf 53330676293649) (lf 131950455947322) (lf 53330676293649) (lf 53330676293649)) (node (lf 12027736546106338197510) (lf 1080983764853276716) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 61029808365639) (lf 8486511190180933402696) (lf 61029808365639) (lf 61029808365639)) (node (lf 3473719) (lf 909804096448970764) (lf 3473719) (lf 3473719))))) (node (node (node (node (lf 1106053) (lf 3195205) (lf 6494001592850987663380) (lf 1106053)) (node (lf 12013838499) (lf 123151745286151) (lf 12013838499) (lf 12013838499)) (node (lf 114912455614661) (lf 1026920777309929524) (lf 114912455614661) (lf 114912455614661)) (node (lf 135805726941351) (lf 8855392030659290234956) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 1155085) (lf 3391851) (lf 6272613645666841002010) (lf 1155085)) (node (lf 26941055131661) (lf 1117015860944044039) (lf 26941055131661) (lf 26941055131661)) (node (lf 16040714443) (lf 1053968763756265524) (lf 16040714443) (lf 16040714443)) (node (lf 140203773485287) (lf 9150639029324633423974) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 5570224147) (lf 954846692946640920) (lf 855785095276511268) (lf 5570224147)) (node (lf 105015777091751) (lf 954846689523875864) (lf 105015777091751) (lf 105015777091751)) (node (lf 14295793812) (lf 9371999931821271629878) (lf 14295793812) (lf 14295793812)) (node (lf 1693419988264583256) (lf 7453205256490795139080) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 1269787) (lf 136348770959412) (lf 7674737351848366751806) (lf 1269787)) (node (lf 15235342531) (lf 1008906378532012076) (lf 15235342531) (lf 15235342531)) (node (lf 17114587355) (lf 1080980466318344256) (lf 17114587355) (lf 17114587355)) (node (lf 3195163) (lf 5903651734897633214476) (lf 3195163) (lf 3195163)))) (node (node (node (lf 872488965) (lf 3293515) (lf 936849887495585812) (lf 872488965)) (node (lf 15369281699) (lf 918844280247222283) (lf 15369281699) (lf 15369281699)) (node (lf 99740291179273090748661770) (lf 119852807749684) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16711983305) (lf 8486511196778003169364) (lf 16711983305) (lf 16711983305))) (node (node (lf 647179) (lf 3391859) (lf 8191120065332397817882) (lf 647179)) (node (lf 7449468967) (lf 1080992562489983082) (lf 7449468967) (lf 7449468967)) (node (lf 101553310987325458780586000) (lf 1116992771199549494) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 202317723713584) (lf 101166210785318) (lf 202317723713584) (lf 202317723713584))) (node (node (lf 10182981044251920580612) (lf 3892674571) (lf 101166210547750) (lf 10182981044251920580612)) (node (lf 136351858475160) (lf 8412616101106624823320) (lf 136351858475160) (lf 136351858475160)) (node (lf 53332287332377) (lf 1035937872303685690) (lf 53332287332377) (lf 53332287332377)) (node (lf 140204243140798) (lf 7305676339897124077576) (lf 140204243140798) (lf 140204243140798))) (node (node (lf 1319061) (lf 1008906381149601846) (lf 1319061) (lf 1319061)) (node (lf 97926681115941660810297348) (lf 123151745286188) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15101313184) (lf 1144040757645852736) (lf 15101313184) (lf 15101313184)) (node (lf 3260711) (lf 7305649320498383061004) (lf 3260711) (lf 3260711)))) (node (node (node (lf 11074183301) (lf 3539285) (lf 1071938082557329428) (lf 11074183301)) (node (lf 12416508069) (lf 1117004865827602439) (lf 12416508069) (lf 12416508069)) (node (lf 44535388921869) (lf 1117002666804314164) (lf 44535388921869) (lf 44535388921869)) (node (lf 131407411765419) (lf 9372026969911710318676) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 1695879) (lf 3441021) (lf 936833390794637338) (lf 1695879)) (node (lf 62126769446957) (lf 1026904284635430936) (lf 62126769446957) (lf 62126769446957)) (node (lf 8855446076609906966728) (lf 9371846809433940754486) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 679987) (lf 7453115184498247565320) (lf 679987) (lf 679987))) (node (node (lf 100615582834835) (lf 131950724382764) (lf 101166478983210) (lf 100615582834835)) (node (lf 69823350956063) (lf 8412697165899917639704) (lf 69823350956063) (lf 69823350956063)) (node (lf 1558297154224275482) (lf 1117012562409111610) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3547567) (lf 8781505937789120135176) (lf 3547567) (lf 3547567))) (node (node (lf 10805829783) (lf 4295442443) (lf 10805829783) (lf 10805829783)) (node (lf 8412670172896167502018) (lf 1117004865827602476) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 15504007331) (lf 8634031099575349706824) (lf 15504007331) (lf 15504007331)) (node (lf 3244337) (lf 909828289194442764) (lf 3244337) (lf 3244337)))) (node (node (node (lf 9740205143286557491204) (lf 3440993) (lf 7305703369191469744150) (lf 9740205143286557491204)) (node (lf 828759099600830600) (lf 1035947770391609434) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 5436465227) (lf 1008926169741606964) (lf 5436465227) (lf 5436465227)) (node (lf 69826438324327) (lf 8486529217773582450784) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 9731940489) (lf 123154362793995) (lf 101165807894560) (lf 9731940489)) (node (lf 12282388627) (lf 1116976278525083672) (lf 12282388627) (lf 12282388627)) (node (lf 1728707) (lf 9371927874227233570870) (lf 1728707) (lf 1728707)) (node (lf 8121147447) (lf 5903633718300100444168) (lf 8121147447) (lf 8121147447))) (node (node (lf 48930482233353) (lf 123151745187847) (lf 936853188446388286) (lf 48930482233353)) (node (lf 1441187619047604256) (lf 9372062965723380514840) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 69825498701903) (lf 918844280247222336) (lf 69825498701903) (lf 69825498701903)) (node (lf 3244303) (lf 6051198665889813790732) (lf 3244303) (lf 3244303))) (node (node (lf 87046201075363972919787536) (lf 136348502523962) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 15503777987) (lf 1117015860944044076) (lf 15503777987) (lf 15503777987)) (node (lf 13208400242012121219142) (lf 9371954905720602493000) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3440955) (lf 8781650055176219508748) (lf 3440955) (lf 3440955)))))))
set_option maxRecDepth 524288 in
private def p38828 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1dec064527fa4fe0ba2944d289049922fe46e88bf0dc14c1e05087c1a60e1f02994c06726514cb6079932b80ce0202994c04300f14c9e0b980f305624a72992c06725754b361bc82e8a58716b4262529d80ce4b0c43c87c10496005c003929ca587019c3b587992599093e961824ea647019c0b9815a901322ac40452a581924a940ff5321a58e1e82955c01d01924aac3a447cd90f21f32410c8c510414c7e09092f29063203441852dda5ba03223bec77d01914ab61a080c9255a06928fbc0c9098a47dc3bd531da5de07e298dc06701d6028403d93198ece1dca98bc11d02a90a361a0828ca62b024c146531386aa0dea988c8eb0ffb23743fe530fa58e1eb2986c8ab0f954c2e429880d0ef14c263e6930790f21dda982c8cb10251d463a888528e3b1c7446dc7251192237446d475d8eba2172274c4e90b6521a646e88689197233446547838f06032242bc8dd10ad4c0e37b816d060d496617a83068ff70dec92c87faa603134c36652ff85ea0c1637b8304a5fb079c1bb52fb8de21bec38e51c7a38e1c9297cc2f706c20d1a473c8e911ce49923c4c78911ae1d9297bc6f105ea0d1c3fd88e9118e1c7297ac49901cd4bce03881eb064205a2978c0c925561f1a3e2c8d50f891ef646287bca5df1eb43b3c8c50ecd4bae03592ea8e9b01a43a6479591d21fea3a6c0c90efe1d343ca815ca5db1f1c3ee82e6831b01540c652eb808201e23b8c8d70ee14a0694082e6a3c71b8439291e311794ba6930872ea4db1bc493652e7a3962222972d2090bd14b8e46b87c6a5874b0c3de52e180d64b4a96fc1c90192028c96ec77b11aa1dba95fc0ef05460b9a3aac8310ea303243aa87848e8f1ee43e087470ea21d8c41792bea5b71dfc06452bfa57e01f296cc0c907e21dfc96bc8c510554b563e08879105d4b4e10a824ca5a310c404552cf871a0fda966c079000a0552965c0a105ca1dc43eec8d70fb94b2604e849301cd4b1696280c8a5834b0406452c7918a1e52962c795258723143bf52c18f0248440aa47e38ea21f8a95fc00907e11e4646a8790a54701a495152bd80d2010c0798173257701e493ec0c924fa1d8a95cc8ab0f454ade20f83e2a5334a643dc52b583a20552959c8d50f711e7e46b879e904f235441352b181921dfc3a6882b07dd4abe06492ad8f3e4aae46b877ca5531ea40fd52a781f24a9a949d2930f054a9e0fc80c9254b49f43d452a3823a4a86064877f0e9a1e540ab529f824205a23cbc79711561efa94ec15500f24a6e3c8929991aa1d8a94bc7ab252b235c3c4528781364a1a902c09d24094a4e12592918ea21f02947c5cb251b194c92fd25f11394a2e475889f91ba227a944c7c101921d443c15287859a0a620d7c099035d4a1610a824a835f04a40d7528385ca4a06064927f8fb649f646a877aa4f7033c0688376916f1afc3adc75b116d49e637d87610e5949de930872ca4eb129c23a5273813206ba8e6c6fb23990dc6475872c86df0dc4070836ea48b1a6439e47f98796145a3afc75f0ff1089e92287fa844b089411386eea4e349742d8526f896e16c23aec75d11a11d864738761118e1c6a936d26124c949ae0b18330a4d302ac23d52678dfa1c6a932c6fb0e5d47a646487578eae236c8f45231a4621fea931c8c90fcf23743f3475991961d64409837a91bf237c8f4524d8e4a16d492688daa4c3239c92fc76111b32364392525da47a21f292dc221007549663b0880e902f220c3ae881706f9495e381872ea4ab07d41be525386fa0c64928c80f0fe323a43f8485990b21d64927c8df0e49493646e887ca49713d4924c1490a311fa63f4837d0eb2204a923c8e7248b23a43f25243860e481e39292070fd149061be923f902248f63ab88db0e490e961ff83a4a4771bc438e48c191821b8291cc8cd10b148de383873ca46b21bc442880290cf23a4433523390ce48c647488c6a45f23343f4522d84560b3c14b522b859a0a52914c44b08e9489e39586bd11ce23a445852258b6213a646588cd10fd137e26f80d309d1488e381835b062d4886011803707c1487e10e8294a43b14a429081328a6f0e6c29b521b813a126c1cd8458a4331ee446a87da900f2354403520fa41e14d290bc0750e26100a0c6c06f020e06340455215801200140008481081a0fbc0ab9213905a484645587968c13100c30486130ddd483e0f1870f0b49483606c80df0075482e37985ed24131c944469207919a237a110c21f04421bba902c49d08b1480e25280e6a40311fc261487191aa21c28ffc7070e4547f62dd91fb892e139a8fcc4bf104e47de46a88488a6f027424d84508a6314dc3728530a3eb14cc298871323e547b604e839523d947ce24a8075083e0e4c20151f183c616ec24b85a4a3df01bc085842d011547b6236849308a147ae392837b11b6237440851c791be1d643f488db0eae23248e351e98de21c928f3c43923cb1574392886723c723a446c51e1859e0a628efc2230529477621c8656a3b71bc438e85e923b32324445c8dd1115475e15291d58e4a1f5c45c88e0a3a71bb4372833704b20cc28e8c4390ac5473e26684db01cd473638e872d118e472e47488e68e3f1bc437f871ea39313e427d803aa38f1c7c36c8304a38b0b7c36151c385ee0d3c1a251c184460b2c12e51bf85be0a9238dc6f10e3546f625884b71c4d) (ReplayFast.packedGroup 6 0x4f8e24a84e0a7c3200c437855ca7bf0bdc9eec34727b71e5446c5391a7224caa9ecc03907c54f5e20c932aa7ab00241f7530f8b5607ec9878156a7a72214954533f910a4cfa9e8c2d50d694f3e284813ea643055c99081a6a6774cec3c353b3a7660db29e6d20706094f2e33485d50bc6090a9e4c215278f4acc9e2c24b27870c341b65341853e00fc9a05345a68a4caa9e0c22104854efe3b3807ca77b128c9ddc39308054d5607a841926a94ee63a987e4a76f1ce41b953b586de0db438793b385aa1cea9d8c38707e14ebe387873aa75b07ac9d5c12102d14ea60e8811d02ad4bb615792ed051d4e9e1c9842107c94e9642484bea74748440ab53a18e720b541ba539fa41217aa9cec5f107c94e6e433855ca7331d9c03c539787260f8a9cac10508e602ba9c9c39307c94e463b1879111814d06147934100f14e3e0248211270f0284984828ea6f34b1c0ab537590320df29b5c399072e1bba9abc1d511094d5635d848509814d3e38793498b2a1cea9a2c76326771e440ab53378fe21f9299ac7b70f914cbe44185b0a59703bc02482a325954c9e42388c2a63f4b1c0ae531d8f7e48440ae531b82e64ad2199c717065d0cb619686e706654b5696a83f0a60f04740ae408180ce0202965c08f25954bde0479306a5bb023c96e528980d64a22127c06b049d4b7e37f92f6a59f03b496f460980ea18223a3c06d0e8d4af60e592bc851b024c14652cd81ee4d3a961c483258523a615992cc91cb025499a48e3812a4d5a470c4912675237615e934891af122496748d5811e4c6a466c1cb26f1231603a936a9183072c99b48b983964c9a457c08f268901f6033807c80f3019c03c407f80ce01fa03dc06700f517ae37985ea834b02440d2424b80d6092a052c08f014902a604780a8851f024c14741a78122069a0d4c09103510fce03683f287e301b41f840a1811e028221fc095087d0fbe03683ee87ef01b41fb43f580da0fd2128c06b04a10576034815c82af01a40ab415980d205620adc06902b505560348154887b025421e4441812a1102051c08f0145029e04780a6915b12cc23243098dee0c22183c6f7060d0c2e37b830a8a1f1bd428745138dea144a288c6f50a21143637a850c8527024c1494443812a110a390c6f10e41142e37a850a8523024c14845ed8de617b22f3c6f30bcd17a637985e8915706249ba48a7919a230244cc8cd11311fd646687f4911b2334446484391ba210a3e9c8dd0fa51d2e462874a8f6f23143db478b918a1e2a442c8d5265d1d1646a874490732354453481b91aa20e240cc81b1031201640d88048fdf206c3f747d990361f62441c885110521be442886e90bb221442e4847910a211a41bc885106d228e45c88a2913722e444d48459172211241ac8b91069223e45c888e8ea723a43a9489d91d2227244ac8e91129203640688ae90f7203443d4865901a2192429c80d10a52096406882490f321e44564877915621da431c8ab10c51ebe45587ae8e93235c3a4481f91ae207a3dac8d70f691c9647287249187238c39248bd91c21c92370c8c30dc11d4e45e86e0803b1d4c00e474f8e9e00723a5c74b00391d263a4801c8e8b1d1400e52eb81e6019c98e52d380d64d5295ac11d00d24ad2942c1c9270d496637b9258a45b1c24391522b813648b290fc09b245547f604d921ea3bf043c8fe4451813a1142057c097015d114e04e845288af027422b425d80e6097214ac09b05290a5e04d82968533026c14c51c18136477a14dc09b0535100e03a840282d301c40b4408b80de022a3dcc185263d1e7603991c08b9f0b5497a44f381f2072410a8091056201ac08c817900824bac3b188d50e8a1e743dc801d270e069c96992850b9e13cc1a1938d8e0a478a9c5c17f03f54e2603881df031205a298ed31d00f14a7e0ef807103024a7a9c3c09102320692040c5af083202029c2c5e100754e0e23984e2a7031fac3ebc8b90fad4dfe07a92eaa62f01c40ef818702d11f7615980f906f20b923e3c7dd0f8d4c360e9806b06264c5a3d1d30d0f45202e43c880a90832034420537d91aa1e72983c2b101de4a1414f9306a6f7023c07782a3009202829bcc11702da05529bbc09903d24da29bac07303be0c8c0b4537383be039a9b8c03907cd4bc61fd8534a4ff4bc414951e1813647828f7c05923dd032606486bb24fd4dbe2ad91e2849b01ac12652d180de4b423c0c78101914db60358313049d4dae088849501cd4da60889367892e039a96ed2dd01490bae17580e68f1b22ac3c653658d7613029b1c37903f14d86049874ca6bf209c3b1535d9176206c40c8382a6b704740e8874ca6b34c3c0ff5357871a4cd2127c24f01914d5615b9284a6a720a441dc8d7107520ae04d82c301cd115604e84548ef7019c064877b11aa1d8c03e800725111dfe064877b0efe23544628763105601ec00483eea69b03243bd877f11aa23143b1882b269a0fba22cc09d08b14d4603982c501cd4d3e20a84be8103020497781fea693074c0489348a69b002403e534b86264a729a4c11d268f0c4c3a6533da67a11629a2c03f01494d0e2d38588a6831d9c3e4533f9092130299ec02d01cd4a4e94980c88f0b1e14064533b8e52162a99cc0c90ef623543b1807ca66f019c0b98156a66b194422151f78b5a47da999c76710994cc61a191e2a65f)) (q (ReplayFast.packedGroup 6 0x5a492589eb0dea26ac04b8099038a4e2410289ef245a280c29e9552a97352e4927485990b2142aac6c6c12b1748f445955898b2a16faac3c6930d9956163789478ab07234c91d455b8ab6171c8f15581a45a280a504c9ef285e2822abfc05d015d55f637b923caaf70a1c46c8795068955e6114822b0ddd55de04982af0f0555d6243838d07ee4d4c2214397872e13d41f3862907c11d16035820f0e8950de1c99436aae7122c1c685fd07ed55c62fe83f4aadf527c22c556d812a12244424ed181de03e4768556b8b521622ab4c7010e59559e086956583c2039aab1c10d2ac3078c073555f858647f2aaec0570115239e47388c6aab717b48ecd1d9247554fe038953eaab3172c2f5555788be11747c55349a6920cfaaaac6f12aa7236c38f555185be47aaaa7c6bf2a9b1d6c467554ba9361c7a9a4c7092691552638092e8aa8f0e3424384112a8b45cc1f7505fa05e194482f55439f2605dc7bc554182de05f4840553f80ea14c2a9ec4a30e7554ee08781011f2154e63289448aa6f00fc22f80a2a62b156421e5309853e02849849314aa6b188412e534983c20db49a480d1041554ce328843e801f122c32882bb01e2117c051876f0f8a206c21f8441001e006ca3481a1052554c627691e6aa5f4e643b9552da63202828acd13322b203d424592a0a79f013c9e7552b81360b3407355298cca486aa93c4172a4b14242a74789882e14243c4807aaa4704bc939859f06dd548608b811d1ef51e263c4813eaa3f04bc93952a180d24a82a8ec06300754d261b6836f05aa4d22a8dc59506dd1f1e1c4838722e90b9615782e50f8e4c52a8cc2af04220a7414755178d760ba2a81c49b2a054b160e592c502b554560f382cd06d9544e43788f110da228c33886530daa1caaa88c103015d543e9178812aa1b17242f4550b8dee2362a84c3550e4a20141a4550789ee145aa3ec8a328f9541608284e4aa070e6c20155018dea22f2a7fc5e7111a2282a7ec8590a250fa637b88bc87bf0f7c01383e8a9f722f43ad86c2a9f31f4c45954f7820a02baa7ac05d08e20e541f054f385e653c63f78304a9df13dc28c54ed8896513aa75c757119252d2a74c6dd0bcd539e42b888b0bce1b6c28554e586aa0d22a71c08f0126525aa70c3d70a39537e46c889d0cad53760b194db8e2e14e2a6cc4f50a35535e1e8851ea9ab13642e254d385e60d6c18c54d1917a228c32c54cf89ea1462a66c3d70be5532e3ff922f24b1532637d94c78de21c72a62c6710cad530e2ea8662a983112c2b654bf90fa16c2a5ec3a70a2d52ee38b81630a6551ce2bd856090ff51cc43f486b81220254a3784ed10d652e691c850ca96f1b7c1a554b58df61c6aa59c2cd06e552c6464871aa95f21f443f88571196143436b871aa95b07d42dc54ab8daa179aa51d4a3060d52a61d385e6a94f053428e54a58bb2175c01d54a38db21c6aa50c4f70ad9527e27e856e89bb1a7434d80e7293213742e0549d8d3a039aa4dd30506f95266103820101cd525e16f82a6a92b1f5c400549385aa1ac2a48c70f0e7d523e24c85bca91b0e9c23a548b894e16f24fac34d06f926364fa948b0dee2632a45c091012623643ca834b05ea2632a44c6f711b20bd43ca834aa90f0bd41a554858de62362a41c21d052d520604a808f28ed51fe04a809328e151f637988bca8f71c6c46588a0a8f3236c38d54778966119aa3ac86b28e7232c38d54718b961962a37c4ed0ac54bf616692fca8db1c3c3a1546b80d620bc96b929125b6004c1265469812a122c4425467812e0404073546586820d9aa31c771105151861f8935f00f94d9e0f1810f26cd235e03488d724260572a2fc7910edd51762ed8662a2e74d7c03d4fb99e3e45e420b91709e3f102c20891729dbf3b7c78f80eb1f713b7e07980ed1dbd4c5e09493168b3b1674a2dc4fd0ad95166387873ca8af1b1c1775405814250140fd5455830a05a2975c379039a4baaa29c1d7062605529a0c0f5056e08549a054518be214641f3544f89fa16342b6544d833a05a2a25c0f10096118c0525449853a08449765293812201ac15e81d32525511e0ef820aa88b078410553858bc64e1230ec6170c3a1bbaa21c7110e750e7e2ca85bc873b0e7c1ce86eea88320c41f752ad81260ae4956527f81260ae41a0927ea87f1254201543d89ea145aa1dc69b0e7550e6276855ca533083c9949299049550de2108402a86b120c442543380e207ac07354318b76082aa17c70f0b2a1cfaa16c03f082a118ca15c07b28534c64051542783da05a2a12c6a50e754aa63c892a8a8471a4c33353c5856e0854049806b25b61ef49e2537380e24dcaa10c5c90bd5507e075803f00f1507615d92daa8370394270541983de0db2a0bc34103a60692a0ac2c703de4da2a09c1ef24054cd6108828f266a08eaa08c6b50d66503e2ed86688ff313d43fc540d8b5e12faa05c38707dd1a5634a80e68b9f07ac03885cea81317d4201540783f6028ca02c7710f55500e9b583e4a7ef12949fb540186560c9c377520385aa480a9ffc5d50cd14ff63c58772a7f710642d7932b27f34bbc0fd53f78e724f429fad37d034d4e3e150938ea70f03e40239386a7e70bd41a253f188c6028a9c3c29f270d4fbe23b83e0a7db1d8c9f5c79127514fa618287e710220dea9f3c5af03f54f960ab92110e9d) (q (ReplayFast.packedGroup 6 0x565432587092ce14fa617993e8acff1c24b3a567d80ea01cc037840d08323cd2b3cd22d067a59e2b3dd4f12a1946ee03a806f1eee17f47b751a381b601d4038909923660c4c2fe91a3274246eab3cc709245a037c06d80cd00ea01cc038806f0416192c13c82730c6a191c27396711ee642648aa91b32252443c8bd81732cbe0ac447a892b07da4af2b38d6792cea59c2b3cc923123259d429d891eacdb037c06d807500e259b42d2567780e601c40378f3720f205cc878567580ea01c4b39c4f50a6959c6b3885430a7e2922b38ca650a92290ab37c81f0775489e3808677244d59b627e8534acd359a4038806f2cd73d540ba8f04acd301bc78c56678052007c0a7531da63a0942997c0db019a082a478d32f11e159961ad92572cc70decb30c81911e5597e524891903ea2832b2ec07500e201bc8428f4f02e643eab2dc64107c95966b0b94beabd7037c06695eaacaf1da4416840f07de002403d5655856251aab29c2b125111d1e3a3824caca30e1c20483eeac9f083cb26c2bf0499592e28b814eac9312fc9dfd3bf1099591e02980ff011559169068402ac87128c201564188e258fe1ca8450abcf033c068859f06ed56d608c81a6a6131c4439e483f856a03bc96d45678ace49ca3d2c43f0d1221e441f428d86820a7c14681a5000a005c984428d8f4a4ae43e68775051a001c05053dd8ab206a2984c2af26114c1e0e89306a51b01a40ec8782a39f13fc1d186ee9d3b15a429b4d75856e09426a9c1d702b91116222859c9a97074408e816d264132f6ada8688958707d44fdd49b0e41257e37e86ff0df21bc4a17934f0b2a0b544af95e31aea27ec4fb8cbd1aa61aa41b580e714ba350c2a08ac31a961354b1c4ac38dae579a55bd63b0ddd29762de953f239d257ea17934f05aa165437e895f15862adc55a8e9d0d4a2972561c95f285e4d3c16a86a90d3e2afc561859514bb52642df495fa85e4d3c16a859512be0db40f085be92bf4d3c2ca948f285e1b64378834d2af6257ca178595269e0b549ee836b2c7a16f4a17934f05aa1bc43368a5d01ce1654540c10f0b7d297652e928d150158f62de84d52a7e039a9eed42f069a165436c86f1293e067c9ee563b893e196c1d18452abc716549a7942f299e5624af185bd253e0c9c27a852f0a2e47cc30b86eea7c3176c36c86d727c158e6a4c85c0a51b1b5421c928ca7c35174332843505024f841a2486d914621b2b1bc4350ca558d6016801f0b8a535426983e2ac67232444585e6ac631a64b17c70d0e7558b627a962b8e2e1bbab14c70b06721c8ab13c6dd061158962e585e6ac471c5c29955a18dae1b64ad0562189fa15b4a818538ac3f0ec42f3561dac3a223c2f486d50dba48ec9318308ac3b1fac46783092c371b6491d561983c254aaa89c57b2a261b6c36b865325161caaa89c57b2a26583ab0bc53b0766539a283c6db0a0e17aab0ac44b08f1584e45e884508d5584638b852ea9d348bc44694e9060d53fe2e594ff0ca5583e2bd855ca64f4c9c456560d8cde1734329560b86b60df2b04c09d0136503aad7c6f72b5d581e896913b0ca2450ab02c88d1169580e2e585e929e353c444956018dfe1c72affc5770b6957f6378854728f157ee38285cd23c549163869244abf30d3439e55f785463f22afac1350a1957ce1a6957aabe30ed490555ef89621af2af6c5c90de6478aaf5c6c509cd57a62599270abcf0ebc42c55e5a4ba16caaf1c4f50b2a1c3c29955e1899e1712aefc089033557768e5872cab83027404d93ff012e00cc01095c0abb70ed42f355d990ba142aaebc66d0e59575629e95d38de2574691e95cf91921c82ae6c71b2b9755f446455c98de214f4a3c55c791921f9c92c55c58a8a04e4adf55c3869a50baae0c47908ee133c1f255bf860e1fbc469871aab7b52bc2d955bb8bd256e644787eaab6f0bcc18352f18e264bc2adac8790f0556ce3788724ab6348bc97f49c98dfe1bf44e455afa40e4bfaad6c8c90fce4bfaad5c09d013216442b855a98a7e569e276850cab37027404c959aab4b172c14384390cb1568e276853f02725686286959f860e56763f7885eab3713dc2b9559982a20c62acbc6070ddd565619e922cab27129cac8c8bd2b1f1d6c35e5583850e0d2c32a9581914620029e5c8bd24a7223c2f3515f8de222de45b88bca19f228c32a4ac58dfe531a51dd25f0ca9270e18c89c32475289604e809b284528262e585e893ab1bfc4ea49eb93860c624edc7ef2b05275618c871b13871d7c46949b189ce11da4b7c2f5248524de01f807b263222ba06ac96f005e03540b4815113d6275449b80d501ae0db249bcac5249626c449b8a170a7a2894102942f0b7e28ec2bb836124d924de37f82f7012e026c04c834f141245747ee831903e21fcc3fa81c50fce204c09a837b060e0a7c49b49b1a49626c44de853d13860814a1785bf13b615dc1aa926c958b026c04c90cf22be0d048c04a098dfe0bdc1a7925293ab00bc06a816913d625bc06b836d13a927ae04b8099031206140e249d5813a025c010809b245a275451a8965069e45747ee828705422b149e5911e93c30d3c92049ab8cda199a4b7c02f01aa05a4ac781852b0200bc06a81692b1e25bc4d586ff05e604d492589eb02a2035c183836d13c21f943f787f111a60c6438f835b0a7a2822ac7c02f01aa) (ReplayFast.packedGroup 6 0x3b96037840500ca00b400f858d299e20dc8f6916507c23b9c77a8ee908b611ccb4b8095090e3b2c80c8ee49ddb01bc77c421980de01cc77582b104f23bb210bc219042e1d4a41bc5bb083b3be42068ef6862301bc2d38311106e107477c5011905a4b5c90892db0022055a20ec8370b4e0c4403a806f083a3dba41bc5a72cbe151c29d854914e6492c498441dacbe4044b2f84ab0622101406f80cd00e601bc20e8f531e62139caf588371ead107620e831100de09cc797501980924b3a75ac6e90dc614d220ec0df019a1014188901909c212acb2f8eb52cce50f41d383d7083a5a2a75ac0df019a1014188901909ce57ac255965f02923ad42a3853b14e53ad6039806f1eee3cdc41bc5fd0c623ad220ec5470e42107441b88d0a03312acb2f806f1ee640462a3853b0a9229cc0a489308bef024496743118956404420892250bed08f610782b1008603cc0b988b900f20c443b18765060e4acc3da823d2d020932760c2bd269523c613c917a907f093418691a28bef4044208902b09561014b2f80df019a01cc2fb953f09ce455413991290086083c13c917b01ea0ac441f893100f24a6419b876323464acc126483f80e2426406d80cd02d605cc105910e8bef4044208840b107e40ac25584052cbe00b400f8631157217dc480863d07ca5a44b3a8ad10df223c43954901a35a57ac8d845f7891e19b4b2f89010822102c20280df019a01cc2fe85f70bf645548a484e10d9611b48999153056a266c7608931265e59da760c073226603d403890791d8201940b5818f21e2072c962915905e6047c9dc8306a023597c80885470a7629ccb3a899b0e2e405637b89d3240e56da808d02b09561014b2f80df019a01d48d984e7244a09cc31e968b224d402e31884e6a00f29cc76fc7132ce93ad69128ab8907f12acb2f883f1d6a151c29d94cf14e53ad603a8eb524e120fe2558411080a102c82d87a581be033427084e72bd620fc0399023209a17f415f848f08b61ae406e802b1dbe41241c687a50c9e194414b902c9dbf01cc81186cb206203d482682bf08b60374015846f1f160a54816829f25c21f04457483f88b61b2c35c846d08e63b7c82b80dd00560a5441f932f02d640d47c9905f268240ba801cf7d03963de276fc073203e3e040399027204a037401582950cce407414f865112b120fe0388065107e402c81b901920b23e5c07a82b102e6072c04a8487007e4aea41fc07100de019424790031dbe405480390331f1e05cc0e5808f007e20fa801c5fd057e123c06e807100ca00ac04a838d0f4a193c328829720063e0c8149011007e03ac0b981cb107f01e43b3883ea05712ac20280df01ba033403a80730056466481f903b2042139c270840b0d72116c81c846d2bd640f48218487071a0afc2fe87a50c9e194414b902aa33306fc03891990a924e76844817321fd466625584052cbe037c066807500e601c4037819b1262151c8c69089227e464c87f840b0396139c27080f323121b14365846d233245b48c8848f0bfa0e34b2a83f6a44b4894390520f8816461a8b2c02d003e4e72255c07500de5a3c2558f4f08324632809d52f014524b60e0892ca01318f41f144abad3a1064255816b265e5a0a7bac173201123e603a807120d605bc80944b9ac661c82255d69d082a1064b4784af0972101403a802d003e23e42558f7522ca0f948d44f7581be01d4038806f09ea3dd40ca94ef241d45968b28415083201d48d45165883217c403a807100de42548288195224e010408b93290ec61d943c8877102ae074486c81b3125b028c7f944ab882a1064b4784ab097212dcb2f807512621c8446488c711a2222c8e588830b6624b449391652351538627a94e0925b24b4b40892b2d4219b434c89332d471bec39556a180ea01cc38986230b8e179ab4fc44b0cc523e6b4e841508325a3c25584b9080a597cb4f89310e42232446388d110ae472c44185b3026a144c48f807500e601c484a914f2d2259d449986f90e2e23e4397569f80ea00b400f818f2352442c8b2969f07c945960388075212a072c039914f005617c489393290ec61e44460815b00220c4c95e91a1056e487c8b2569f80ea01cc8a78071212a037406d96912cea1c5c47c837523415a76b47965f00ea01bcb4e85470a7615242d78a7312623c740c794cead3b5a3c03780751edd1d563aa83f6ad1f12dcb47840d2cbe2b24390969d1191594e1079652ad3b1d5c56444e989d21c82b4dc35524c95a3e203840f081a01bcb478f66ad330e3421e52a383a24a8ab4bc0db005249cab4ac02d003e5a52b47c02d003e1014b4796958c7a0f92b49c0dd01b60dd2b47c40f081a01bc7ba8f552d1e5a463879674ad1f597c06f80db2cda169438b968d29dd23e60328313057a23e4962568d82920cfab45c963133608dc557568991921f9c1825687846e17b29fec0a327fa04fab42d6791e9d518600d800728c10ef61de881f0ec95a062e485e6acf3103c20a9184ace31d8c41383eea8c7518c051565fab2a59c4b3c96812cbd3dd603a806f1eea103c8da568181b60334105864b00ea01bc016801f0c8e1904b4096831ede101c7b3967f07c95a0e03a8071081e42540b9910aad03248c25b892cacbf192caca967101b60334038806f0052007c48c820b2cbe41b4791816f0e12405cb3a814eace3)))) (q (q (ReplayFast.packedGroup 6 0x44fc878967704e6072c88a8959808625069fc807891ef1d5411e89f708da1e942698219038623dc4a08405005a007c4ac83e492e308dc1858967ab7217b24a0c755047a104410c80df01ba036c038806f005617bc1eb966703360a54334862b0c820cdc3588ed506da25044e78ab5062617f48d2494185be25c44ee8a292b8e499a47bc40501be0334016801f11ee3b44158841108b611b44a08fe31f763fdc1398487257a3f024a0c2b101ea10440388065007e02943b987670f7a01e49ce817304e643a4107894102a6092a11ec2190f4a08f449e494d856e4b8211ec75500e201d44a690950f4a086455f85bb221605cc0798311047a46a4022807900e201d484a85bb2216072c0b980f327f125763d781fa847b01c403a894d212a1e9410c8755157e16ec8858073229e463425383a704e6106c893883311161f9c13c823d22f125363d282190eaa2afc2dd840500ea01c40378417129a46140cd966712ce134c4ae4ed1a012138a4a6c755082e1e9410c8abf0b76253476b8ed10b76037406d807500e601c4880908f228e22e4189830d06da466a76bc6cb00ea3ee4768c63d2c6925363aa84170f4a086455f85bb00ea25348808ed104f23ee2768c07500e2423c039914711720c34189919b14df037406d836c929b033420280df09c6116c3d282190eaa2afc2dd827308e63b444a6895d2ccd2536202802d003e05241f28a6f129a0cf42a0896294df29bc2a086411da929be50982df14dd3b5656482df14653b4e07a807500e6444c7e28043054654bc4574ed180ea01c413c907f21ea3f5488d817701e600fca149328959b1dc40514abf837e16fa548d19704f245f23aac7a504321d5449ec1bf0b8924e603a806f1e9e3d542068f528eab1e94a9f807500e601c403785bb0eaa3d3c7988f55033659a42ca922d126624c437d92fb0a82231c48f91cb1dbe1cac2fe892a8eab1e94a9f831112721d54202807500de2a444b3893d1dba102476d4a918eaa033420280df09c601d4039806f005a007c5488f35081240247994a918eaa033420280df09c627dc5484967819a259a54dc2a325012a462dd807500de1b2c3628a9b15223d842fe8f68952301d4037840915223d1a54dc5bb00ea01bc36586c515363d142048f469537027c047807500e201bc03282b11da22a447b08f071e363da40ba81cb091e4a84808801907ed2a46037809f1da201d4038840900963c2478e81750396501415182731e591d56066840501be138c2dd807500e601c403780651ede3c3479b8f23039624f4770808f01da27dc7b383870d961b147a491bb1eee0ac4247875493ef0334202896781be138c016801f201124f600f94f692731e9410c953f0b7601d4039807100de019422d893d04e624e47b78f0d1e6e3c8c7978f670396014413c8f4901f225040e18ee092830ac410782a325ba02941f687730f7a093249cc31104321e94a9f893d04e616ec03a807100de24e47848f1d1e5a3d840ba805100de01d413c8f4701f201c478481cb03863b744fb9404927316ec038806f08123c1c78d8f2b02ea09e47a2806f12720a8c0e18eda927301bc4818595066e5a4c4b3894112720d6c7ac49f781ba01bc015829513ee3b4c14e8ed494571bfc4edc9db2b6d24f620287a52a7e11b413c827308e6134c2ca893c93ef0a7c1518f24927b24f44aec3d712b33b7cb3f864c927b037c06e806f005a007c01583e5052a50449ff893d13ee3b5c79382a11e7124f606e80db06e601bc4ae893d12b2259c4a083550ce23d7a4fbc0dd01b60dcc0378a2b157e27dc5668a2f050e0d5479e4a2b80de0b7c4ee8a3714560a1c3388f4291ff43f420790fa906f440420791028f4b3ba441b83112cbe2a8420280df019a01cc0378a650a8223fc79b87a51ece101c1d98f7315362a423d2c3112cbe2a845328541074e1e9254dc4e72bd618948dd8a9491ff0c44b2f8aa114ca150441b840b14ca1e963d28720906f0c44b2f8aa1080a037c066807500de20dc47f8a650a823dbc8d48415076646cc7768a9091ff50f441bc311043220dc77484a72cbe2a8447f840500ea01c4037802d003e29941f28541106a3dbc8c6909504e6107431e8279153645e425682b1257a442c0c79666906f0c44202802d003e3ba41f280df019a1014b2f88371ddb18f42734eeb8db20c1a774c3112cbe2a84b48967513022a8c38b92fb137e23243f395b6906f2a8406e80db00ea01cc038914d212646cc2a08a652d2259d438b89bf06ea0c4c8cf483580ea01cc8a7967d2299107689384192249086610c807500de3bcc20e904f083241423d2c8c910ae144a20ec06f00ea08647799053080a1e948288417208e16ec016801f299e163420e47a586220864253840501be0334b2f8aa109ce18f43188a91152a1e942a094cf14c91e96b2f8aa10dfa1c6c467883508360e9c1d994d914c9086610c84110816101441b87a50822103c82d4837880a08642058411081e20da772c62b07c920de82e94cf0b1a416c016801f0b76412c20ec3e108e65a5c0e2421980de3bbc77d841d2cbe3be4206840904323bdc7728ef0883b0c440378efb1dd220dc2028eeb083920de038806f106e0652775c06f00e63bac03a80712bd63bf42fe8a950e26188c37485349dd301bc7778eed081a102477b8ef104323b94491854d1541) (q (ReplayFast.packedGroup 6 0x1bc032819311ea288487f9089227e23e446681cb022e4644243838d0751288610c80710ec61e440d2840f21fa421c4c0c1cb1283045c0ab43a987521d22496c1d902ad0ea61238884847b069420584112311069676e821900e201d41d481a500de04d411e88fd83321076279932e87533b7410c840501be033403a8071005a007c13c83a9083a55048bc841922ee3b4403a88371faa03ac020845b11fa1d9403c48fd81d60104566441d8752069410c8edd0382107247cc02d003e20d623691ed0f6b53bc1f0441d91f205bc07a8041080a01d447e883526fe1d943b887b504e610744968ff108323fca496c20f005a007c05182a308b608ec2f283e291fb037c066802d003e3b4422d811702de03d4020807501ba036c03c87630eca1e443b882731da60ac4a2980a31fca3efc9e1929891f303d40208075080a01c484a841902fa424c03c87650ed61dc43f188371f3623e422d80a5054609cc83848f980e201d403990770562037c066802d003e138c1f186b90be20b9c1519070906f007c9ca44ab841e0ac425587730f7a092c186833e89570a8c05043a99dba01d410c81a509560ea23e3c2df070513ce2dd953e895709e40208075080a01cc0388fb901ea13cc84a914f02de045c9bf87630eca1e443b887c70b7606d48da84ab21b11f1e03a80df019a138422d892c89e703d40208075080a037c066807300e205f420b908f228e045c9bf87630eca1e443b884f309c2116c05181c11fdd13ce03a8071211e16ec0da91ab21a612ae0ea815687530ea420c8417234d0ea68d484152365069603a81a521f60ea413c90f48753086403a81a521f63b7403a807120d6045c09a88f900e643b49bf87630eca1ed494a877101ea0104202813f0a0612ac88484f322020ebc1d480a31f6e09cc8738745012a23f4237910689e701d4016801f07c2116c23980a31f6d12ae039807521da101406e802d003e00ac2538415106e45941f290e70bca083c11d829d052a43ca0d2c4f30b8a13cc78987c71dba08640bc80f30082037406d807500e601c403280790ec61e440d2914d2126435c466930d1d79069676e821902f203cc02080790ec64df403a8071083212ac4918337067a28844c089bf15420bcc4a0906313aa072408c834f03492506079804103962502789c4f31dba08640bc813500ea01c4037918b032612ac49147c7843206ec3e38edd0082254c255807300ea45340e5817901e6037406d802b052a458c15b934b253a3af69e1919e92a7072c07989408f8f01d4038908521263e6c25580dd00ea01c4015829512a641ec14f82a120fe09ac83844f39dba086420280df01ba036c066807500e213cc0e581c9039a073c831908b212e5a5c1b9859103761384273845b0d961ae40bc80f30082037406d807500e2019403c87630eca1dac3c887710fc63bdc7cd8fd5119a23a4186836d1fc913ce279840501be033478984e108b63b7410c817901e6010403a807100f21d8c3b287910ee23bdc3e38f9a89e7037c06684051e26139c2708edd043205e40798041003e00ac239846f00f21d8c3b4876b0f5e1f8c0fc84f30c7a090a3e3c117118113ce36586b901e6010403a807300ca1b143e384f32296454415a946889e7037401581bb052a13ca3e3c07522ea02543e344f382f203cc03a837905620b9c78e90a51d7a13cc88c4f1d8562037406d8075053a4a649e191608f8f01d40398071226241fc8b8911b022e1f1c3a24f139dba08640bc80f300823c4c9cc87ac9e27169c76e821902f203cc0fd4edd80de01d410c8edd1e9d12ae2d684aa9e13024c10a87489def03b40514edd80ea01bc7b784051e5a140c016801f00ea01bc2848f6107c2116c29d80711e1205c408b80dd00563cd476e80471e3a06d478981d102ae0a543c98f3f0ee2028c05480ef1ded3c7603780751dba3c740768f249e6b1014016801f07c201cc03a806f1e6a01c478494f508e63dac7b6809508fe09e47a382b101fa4a840e581d11e3a06cc7894f2d826a3cb4037807500e23c240b88f391dba04d40e08195299e247a79cc06f00ea01c478481172d2e3c4c0e8933b1e553cb603a807129de14c42c6965f14cb29942a38a729e57011c09f4f278f161e82792c06f00ea01c478481cb022e01cc79a80dd01b601940fd87ad258e2334a29830d06da3d6a77ec04701da4ff277dc6e90a393bde1508f4704d63cb277ac6c50d693bce18988b8928305cc4a04ef185460292776c8cf0e413ba63a884c29daf1e1443d8582957f083c1254ab58cee17fa3aec75d0e41256633b835b2ad124f649c8f4f082e461249cc41108123d3210cc21911ef15dca9f47a5a476498c183475581ea0ac444292a10ec6001403c428d80ea24e411ec23d0822103c8c9423da31a10648c542198eaa08f4207841104320a3413c9192851b037406686cb05dd086610c87a5127a08643aa823d0822102c06e80db00e601c40df828d220a42448a48f1f01e605cc0e588b905624d2c186836d23390c4610a9288851b08643aa823d082206fc038831120da422484080f304e641cc021807103863e7403990790562037406d8065005606e414a906720fa072497b828d061a0db4846431184321d5411e8411037e0c4447b916d21ee09cc07981730396256488e48f784321d5411e8411037e0c4403980f511ee) (ReplayFast.packedGroup 6 0x22ba79cc5fd1319159e0f485669e6f0b348fe4f358cba48aa799c2cb23813cbe318864908053cb62e686589e4b17f43a34f1f8122024ca434f1d81a2034c78dc2970072114a78bc4a5059e039a789c5cd29a13c4625985b09e174754a7142a9846e0aa2784d1d5054d3c1e37b87249e031b943914ef5ac224a7a770d47d28fd1dfe3bf8003002a551276ec39d287d3b6e00a83ee9db305cc7604ed38d8655343904ed181ea1d1a766c6ed06613af694d807a9aeb0e1c1f947dd853a1f72548c49f059e197c3584747a8c21d1a537c84d0d76130422d80ae94cb08546ba4a218e1e13f42cf852e93ef167ca4f49bf876a556249cc9231c2219bc70b49238cee19c470549218e2e14a41984887807e221a2b3c1310acd247603780ff2405240e10782bd0495240627b856e91ff1bbc9b588fd8bbe00ea1f6c6fb07d923e6307964291eb197cab748f182164b42443c0eb2a5a01e242ac1310ad649ca41fc1e7059a0c841b6483786e6510c1b647c1893a15a42d2476182524bca3a2c5e10892198a357c027072a592a356c121063a515210dc21b04b9174635680e50d5d16de33b872d11da1fd444c83170dba18022afc41308c6012c0788481070e594441492d7103e21341dd853f097d13ce96b83ee89570164217808a847b1bf411e43a985e6478a11ec5c92c6648ea10cc9230a7a597c49841a58bfa5932015c0df019a01cc03884050432069411e802b07521044020840b081e41e48489099106e09e47ce908101d612ac27095eb08b642742fe827320e63bc43e0964e895701c4039802b034a086411e83a9082241e4037840f2132102c8488279210220dc7ce80eb008204d447b909b0b760654836827302f24bac839908d09560ce453743a980e201bc09a8f0d081a10247858f07106e09e47668f03075254fc038806f1e1a04d42dd81951dfe09cc0bd8f010546240a20ec4ed0a150fb63b0872a851b011ca034247826a533a10bc7590e41019692e85b8805b072c146402b834a00ac2078411005a086411e88f7237223c4039915502de03d49bf82b10ec64acc13991292532083c41f402d805a0864015816f034a102c0208411022e04d4039807100de01941f6819511ea23dc12394cf0b2a163448f893312421bd4276850b10aa219c2ae855f090e0e340e881570f261e6c3cf874910620fdc38085d1042e1d4c87882f92509091e20281a50822102c10c8135235e23e441b824687db13cc0164247834a08640208411047a01cc8ab8ffb236e2a44047838d26fe1d8c3a28273225500b647b81a5005a091c0158411043205bc207823d026a01c4037965f126206540f885b7110e20640f88a3306fa27fc1a7833713a5091eb2f8aa0805b037c0668405005a139c35c8219005605bc0d2840f0816104408b80730d96091c78f914912024dfc158848f0bfa1d8c3c88839125a514c936868c848f101406f80cd005a139c10c8135299e5a52016c219005605bc0d2840f0816104411e8135080a01d403891ad0a6215dc1239225005a248a123c07100ea14c406f80db07d900b60399155005a007c1f283370c5626fc8d18a948057086409a802b048e0ea21f6d4ef2d221692123c1a500561024206806f048e3d9410c8171026a101420e83ed005a007ca67965a87db01bc09a807107da24c220ec02b00de08640b8813500e21504a67891f07db08140ca4247843200ac0d28135048e13cc1d4d4cf2cbe299429d85411541091e0b88409022e04d403a807100de0654298841d0b1a0fb478d81cb02ae1e4c3cd92c70ee220c43d6824707510fb641b969707d91076491965f0a8e24c21f6c13503890ea603880750a62102409a840501be0374039806f29b23ccc48f853b0a82248c4988595075224ac2fe8ef51ed10ea606f80cd00de17d431683f709c600241c6845b1dee3d8c2378eda848f02e41f6892b1dbe247c29d81fa8057086408b81a5026a1014038806f048e00ac791819503960ea424083ed090e3dcc49581571ee23b7c3c988f9123e1dc47b383af009e247477b846f1dc10ea6123806f043204d4038802b032a23d4791823d039601cc0378f37022e09e47a482b1051b03e4950402b80de08640d2802b080a037c0668219048e13cc270845b09ce01cc0378f37022e08f40e08ee1008e0a343c987990ee24a4405180ef1e921b247bb91bb04d6593c797428d80de055c0e881b51e2d091e0d2806f043205ac0b68f23083a00ae7b9848100e601bc79b811701ba036c032802b038206d47708f17052a023c07881d11e820adc956935b27863d7211ec21900de08f4123816f02e23d52123c1a500e201bc7828411211108f6146806f047a069412389391ea9091e10c806f00e208f4782811700e63cc40d28065106e3b6402389f708b611b47a88487071a091c78c88fd0f260ea40e881b51e2123f6039806f1e620374032802b10763c2421f8f3b119b193c14b43a9847a01bc10c807112823c12123c047011e045c0e58ef701da1dcc3b792c70e9622141238154847b08f407a80eb034a103c20583a922d645a441b8fd2875308f407581a50816104420280df019a0ea436584e31fc611cc8c443a9847a03cc07581a5081e01d47f081c111fd08f610c804100f20a3411e83a900de086409a807111f90ea63b187910eca086402081a5082204d4202807300e2))) (q (ReplayFast.packedGroup 6 0x56860fa8382ab3f15dcb18557189da4742ab5c02500720f82ab3c6d710b1556eb0d8304aa830b7c3ac552daa5a53a2a9ac53d0a82151459e552f8dfe1bf4675503d815a40f2893c027015a0f6c893552d8a7e150c6fe55239c8e151c6f245b78e0616daa8bcd090a7633723aec75d0a1d544e17986ff062d47d694f91f4a9e753cc6cc4ca58dfa329280cd01918be324c29d8c7aa033544c80c854718a1544e62a854118e153ce2a38d80a9e3339c2a08cd4a9d32db45a2853b16b126c604b809d019603644d8491980562462a71c6fb0dfe1bf468d45d98bb208fc2f954d18a8e2bb2627c4b3096e313aa62c54d18a952fe22a94a7893a127c8cb54878b9a19bc32a4ed59daa258aa3fc4b72389449e8938478a8fb0b0c14b547b827e4a5c0fd547991b2219c8e85465826a490aa30c39508a5515613785f2a8a3598c396544d85be510eaa792faa85b19dc35e5405a1a633ca9fec6710ca61b5439652eba5d656129fdc81107054fe61a691eaa7e319b435f53e98cee4f7616f86bea47f48fc1c153a1846e1bec9d053c3872a115a68fc6fb0dfe347a9dcc2df046e4fa29d0d1b125f54e7611b955b2d0e4e6636c94f0a71715ec97452438dee490a9c3c6f322c94dfe9179626a6eb08dc912535b8e2a177e2ef86eea683232c8ba533f83ea21fa12dc6e90dca096a99dc6f12aa63452997c6d5298d096e12d8622a61f48bc446830925c217aa986c06107c54c1609a95b6a5ef1c4c37752eb8db241f2970c3a7026a147296ed5bb06154a2e1ad91eaa2d319fc8b4928b2ad11d663ac923aa5a30d6c9f451d9a3b2589238ec6fd0e394b3eaec8890a58b1bd4a3c52c38dea48f295ec23724154ab61da83b31ba14a7609c850ca4bb1fbc92e527f876a2162931c4ed10b145de1da94e690b70ed48bb885b0a15471e11b91c6a4bb1b6418252338272452a915c53d1a01489617992038dee4f325eecbdd22fa2e6a8edd59f0a25144637a8510a3ab225446349f583e227d28e6c2372383172437e91daa3770bcc3828752a3730fac2ff51b78a7a32328dac6fb2bf946c646487e7060a1b748ed51afab720c2a8d5c1f500c9468e27e961090b31bd442c519f8dea481a8ccc5410e3d0bae17682eaa32f1c1c39d5191846e17248c2d5bb137d45f6382917b8de61c728bcc2370b920bcca7885eaa2ef223cb1251758dfa48ea8b8c6f7046e44c28b6c53d2b99408e11b89bf85e60c12234c3b50dea230c9279023108e223423482a1137d45ae0cf856ea2d3173433f8652a2cb172c9e55163a9e61c928b0c2372be145661799150a2af56e418451558a7a452a8a9c4930b7914464619207060e217436f8510a2a308b4182514f833e527a8a6c49308a5452ead095cca117422c65551498736126c2295147a6ea23ca899c35b24d944c62e592e49deb3bd4298512b8e1e1bba894d259060e0bcc65d512788b2124c23d5125a24a37d42a68b66a24b151c2a58b3ea23b038c1ba487f90fe16ca88dd2330ac54466a74924ea22b00dc22c43d987b2529a889c6f10de6326a883c4b70b7144160158a52941b00ac506510386b6552a880c6f10dee266a87dc035006e0a5c0728458a12f03840719096a1eb0b34879c1e706e521a643494bea1e300dc013814ea1db00d493944d189a2039a874c4ff0075439e26985bca1b3058c29850d78e060d6c39650d38dfe48ea852c3a308b14276389852ea1371c4c311496f8dee25ba84cc70d0c45425e14b803908b1425637e947b2c19424e3959049a09223b2848c53d0a8237e2847c53d0a8237ea846c67724f1422e1ad8c20a10b08b41d385f2a0ff043c273507dad121c8283dc53d2ba13bae91e924f119248bc775923aa0f3127c83bd1cf08b141ce2e493caa0e3227c72bc8b30d791cae38086770e5539467288e56a0d71c243774e518cee3942833c6710cfe3832831c6710cfe394a82fc4ed2c1d417628086eea0b703f499f5059a60a48ea82bc3fb14410dfe91f837e844f521c11392fea0a719bc72a48e791ce1c6a709c3551ae1248e4918e12a0a3133c2de504fa39640fa826c3cd0be5412e031847a90bf217c3f795b6a093232c97d50478dee40e2804c6f12011410e37886f518f540fe33b9568a07b0f6c23d5039a47a232497d50358de240d24bac02b12e940de903830aa06b497cb0650338a7614f47035031896e3b4a521c02b1485088e11182cb052d40be383873ea05b1924548502ba6221cb2814c6f32045409e91792390a1a409636f8306a047172ca68501f859e1aca80ec6fb0dfe309a80cc53b0a7a317a804d25f29893fee29e853f15fd3fde07b96489587152c5614ff380c651427f8c0ed28093fbe0f6944c9fcb073c9874fe383a64ab27eac0f727f53f4e0e9927e810303dc04048f5893e23d2146c0ed05192ad63808ab49f8b03dcb2b4fc189fa52ea7dfc0fd2a2d3eee079938a9f73120cab54fb783de548a46bc1d911ad3e7615c94649f370abc9c3491d812e24727bbc10d288d3cae08c8f2a9de301247784f718ce2544a7b5c1d527b93da624795709ec703c49f84f5f858e559a7a8c04701413d1e078942c9e8b03ec96148e981f223a2472c48b11c9238e24388e291c3076c47048d5807e23527a1c6f123991f060f487c09def011c77b4f418e1e578a79fc2d32a693cf61ad92569e7707bc9d048af81d6) (q (ReplayFast.packedGroup 6 0x57e0af8330af4f1b943738132af4b03fc0574a4d86aa4ba2492c9250a8e152c48d4925924a153452657a38f3e1d9230fc61f0ddd5e862bb85beaf3f0d548f54b0386aa2c0aa8bc1ef06e553c6a789516af3b0774939579b80c2053abccc2ff24e55dbebb78dc4af2f07840e2567d8e2e59f2bcac149040a16fc0e285670a315e4e521802b0a7a2922bc8c6972f061b32152c28705495e3e2c6978d036a16fabc6c58d293d5e2e0a494eeaf130a741bd55f78d2219928adc29d27e54176389905ca22f456cafb9116a1db43b414a506d813a41b25cac35b06aa2e52bc3c355068d58aeba7962aaf0b0d3c613523f8de248fab15c4fd2c555e0e16182c90cc95e061618294aeff0a1c1a25693819e5a4abbed1671fba0a8c88f4f6380963d8abbdc21d05355de60f2812902d15d860f39272a0db0e5401d5017a02e34ec2a08d4ea02f14f4bb04f7588be17da77ccf0d202e3dd477c4f0daeee3c340bc906caeef05b40b78f22aeeb5d6c5c8576987421142a78d4f10a8e5da23f4c7e906095cee39792572e75410e37b9042aee70b5435b57718942100abacd759181d534e38194d2aedf35f41a78d22aedb0d541be5337937e4cdca69576b835615babb4ccd319aa14f466e49eb8df627aca5a57378e2a5d3c3775695ae6e5a52bb3c35519655d9608b81cb25415d8e17a957aaec3151c69b575f9b420d546aa575d81a2033c1b9575b986e0a1c65457599d560a1c6be57578e2e4172baac6690d2e0a52ba9cbcb0a7a2f1aba7c2fd2e9d4e5602e9394aea32f4c5ff853b17d95d3e17f803aae9b125c270574bae962cec2a58dd8ae97151429e8b3c8eab01ac3aa552d83ea54b27eac17f1fa95a566998361199d54b625785b8a9d354b4a7496951c892a8e1aa872f26220d2253aca7515a214f455157418e2e140417f86eeae7f472401d81450a31548eba0973f2a455d260b194bb0a6213fc20157478e2e49aaba2c16306595d0eb0887170dda0cba815c35520560d22a8bd51719e153cea798d8d1b4214ec6d854f3a9e6150429e8d84ae833874730853b1d1d5cfe2a0853d1bfd5cf610285c2ae771c0468c573986aa0d12594c34f16511dfe036877e9a5334a41b08cc4ae6f0d6c1aa8cbeae6b1564aba573386aa0d149888730ae631fd44764125824a049c377572f81a6038c105572d86760cbab95c2f505e632e27e9c2151fa55ca61aa903eae4f12c4a7d57258a8231f2652d23b25f63292614cc1306c230a2b51cc6b095e3172824d0492d455c8e1ad9278ae432d942a18df2ac3b40e4655539d846e4e74284961cae3f0814aefc163066e577a96ec23725b95c76253958cae37492c580571995e215346285717ae2e15042a28ad6ae2f2f1c2a68ad896ab2d542a0854516812d566ef854d16a95c565bf85431c39259e4b38304ae2714d4a13852eae230a8c443570f980e08dc651570d8b7a17142cc9498ae1711747fb57098b96194ab83c35b06f55c161d3823cae0719b49a756ef876a5bbab80c5952c615bfe1029588adfb1bcc90356fb981a08dc65656f991da1cbaafac8572be95bde16f9450adeb0d6c8a390d6ade70d6c930903eade315dc2e056ef87663752b76c3b50766372226ec4dd0e75135633791308993135426480e6aab32b14680546589ea0bcca325157846e455caac43a5878a0e92a32d4650a314f3637993cca7334e642f448fd8e261bbc2eec5dd11f95bae3799038a38f1bcc8e348e78df6239ab74c6f3046e17ac92755e38aee578a2f5c88d245e0c2c18281350dba17ac28e56e78fa62042b72c8cb21a55b8e98584be941328248df56e18a7a5b7e37995d09ddb223c77656dd8b421cea898c6f3247a236489888b3113a1afc14e96baadb707d492056d9aaa23972b6bc3b50766374ab6ac3b50766372a9cdd39b11115776aee88b0ada7224c445881911660decb4486bea67b027499e56d185e604e418356cf8aee4ba2b0bc53b2c2d5b3621c8468ad9712cc03250278a7e04e4813924ead930d34aa856b9ad721afab19c6f32c655b1e33886bead8b192c5e345eb874e17aab61cf3d248e26fab60c6f325d15afe379923cad77172c32a4a09ad762822b5ec33b0e455aee3ec8892ad7355f44595603846e580ab5bc6f7046e493c917888d2d6b0c14b59c6dd0bd14d769ae86c2ad630b7c8e29659902a0dea9f8c2df2aa248f41a688b327e248dab0bc4b72cb1395e25b96171cad433e45e85cb219d5abe92a96adaa1e0c1a268d237094a40ba263c4c709a121b64368652a79b08dc9e656ab874e50f2b54d24b15f55a9e21c8464ad4b04e4aec56a18de644c2b4ec4b108c95a5e09c91daad2b15246f148158eb62052b49c0e309c1563e2a18c54910316c4ac78880ad1f19b42bb9196ad170b7cac691eb2d1319b41a69236ad0713fc8955275886a49d2434c8690ab959f627f86eeacd319c4a215663886a51baa46c4352919596eab39584acaf4a5441448b785be22daac6c2df2b1957960fa95e4acab19c486b564f8cde4f72b26c8951161592e16e82d90f01592611693ccac6b04e4921563385be19c445b5627a47a23ac398561b893a114aa26c6712899583ea16954d24cd57f6467889b0c0157c625385770b6157ae25991c4abc719b439d55a9827256a2aecc2f3248548ce2a29232ab9b15dc39f55c785e60c62addc5770e75) (ReplayFast.packedGroup 6 0x5db2c3ec6fd15f12db65b684b3169561ee98c88aeb0f331ec1da8c6cb0ef045c0ac4861904e21825b4d84716d101fe03f9875a6be56fac39c7711ded61c6413881ca8c703c4adf845f28c561be0eb8940b0db03dcbe0586b88be3fdac34c69b269d619e37f949ab0cb065413e8196b0c71684a1d58619c9a40cc741585d8a826172c2fcdf52066376ac2ec5471c79616e2c98a5cb0b338fc2a58b52b0af2bfc11b8b72b0ab14f42a28b68b0a714f42a28b6aa0830cdc8205133809e44ca064c0fd0191614617a82870695613e2ed8664b09b176c34f8664b0970d3c8f55847b08e18d45b64a09850e2822c23d84715e9612611691beb08f18ac5b391b115b961163799208b0870b7c35f837b2bf319b4afc51b1846e46c2a73d4e729614f6601293d8b08303d4994583f87ae145abd4d7a900755ab625296acb07b1a7c8cb583b8e1e168c39f583989fa5da2c1bc5ad03f960d603380f5055e1e02965c37905664b2ac19c4f530631c5c0b18534a8f7045c0e5947aaf4b014cbd2582f89ea52ea9cdc4ed0b960ed42f38439273560b6a6780610a2d60ae1b082f7068957de2ed95f6b0531b1c54856618246049c2b753fd8d2251724e6c09b059e2732792c48f1e490ef6022838908c20ef4930c0eb00f91cb60e680fb0f091b3e16782968ca71b3c451865327fa1b4493046cf91de22f4367872c8ff7470c1a787faac175984b054a81950216f296ac215091e4b52b35d54d0d8542265588965046e267a840c7af0fc13d26b35817f02e64222781cf0302fe05cc8404f039e0605d47a45827807e0282c12d5790529608e24e85692c7d608624e963e92a700fc4a9581faaf2487ac0ec7392131606e3d781feb03300fc03d546189265182c0bc1f10b89605617b8346b027024c0488fa2b0231e7c3d540c9856a0322172c211053a0b929acc1cb26b20552c07c16d1f0d603604982af053a4a0ac05c8250ef160260839446a7cf03ec9f3580780aa053ac02c1070415600e73f8e490a7a3a42c00c0152fff006c9444f078fde3c1aa06c40d28195ff61ca961aaff7124424285b0863701a4035831aa7334b1c4a05153889615ca2c7c58f22a615b28d8d1b10daa4e628d8d1b124754dc6031937104855fe623f84c0afef04940a757f58aee5992bf9c6e90ade15cc1d1961aafe3127422857ef8dda1b9c29957ebafd62b7429e8ad8afdb2fb45ff853f15c95fae2a5854517c95fa62c181a70f3e21cabf3c4b10762581635e96050bcd59261799648afcb472428b57e3913623babf0c5010a695f7e11a92fea0e341c432957dd80c641b2a82c46f2a095f6e2cf945aa19f1bcc86753378e064cda768c2b11da14d9607e9364a673019c99c57d98082046407981a72f4601eabebc1d912815f562469650af9f1204b28565d81360b2c07355bf890e0e341f7542b823207240d35391882e1184a15422b85320a541158662a67f16ac0e78fba8f1301043c4514583b20572899c3870812407e28483ba94eb197c80f4a058baa19924ffd7cf102127763498664935b0d34ae649a781ea01f248ac35106f50fb63b4807a87031c24524838107da152c29e89150e1e269a48aca13249624524d3ca4907020fb42a5853d0e2e54fc2bb89a7226626e4925890c934f29d4925893287db0e04524807100de0fb44cd89a703e216ac0fa89310e1e065456881350e2e274c4ff8f3d248e49624d3c3ed0e1e2b44a9f85770e2e274c4ff8f3d2cc25db21c0c38107da597c06f80dd01b601d403987170e261c3c88289d315722b441ba835b234245142fe91a50c921ad21f6c70914650e0647b87170e1e0e044d68a3711ce0d844ee43818e2e037406d83ed0e1e0dd437c871b118e472c1c08a0513ae0d544d34a059e7a0d3c50243818e36234c40c88c70fe200ac0b5806f11ce275c4d182f306323d74adf811706fa0e049c843ed8e2e292499f97d5019a036c105871900e60cfcb2e871321fe07d451483ed227d5f5699f891511ce0d6c38b890ca67f1c3c37c8a49146e4cfc49957d3886a198abe8c65f08a55f3e3fe8aa0af9b08dca86450d823e045c2864927847a249a550c2f5068d0fb62fe83ec952b0e9c253843290ff14f443f4a49acbe2a845248a952f971bf4a6357c98e1e01d403884fd2f91458e3789162af93167c29c4a49805618dc524554daa9a48eabe3c16d06f95f1603980710dd61b8c198438181ea03cc1c057c385ee0d3c18b56bd87a2541a7e2c4811f893efe15a8fbe9f3b074c7ce498182da260248ec1ef12393bc60778ef09ea303b47a851138dee444a357c70b2d790e861d086ae87531bdc1d4537982e24de2960c0692581515e1649456a7930adc9e4501180d2404296ac5fd25aa0692be0c415008a01eabdfc7bf0ed201e4003824caa8b05cc7e2840f2422230400c80052a894a8e04892a2af7b015c92d54fd8dea53f2bddc7070e760b5481757b980aa022abdbc7852f6b203434749cb93965622bd9c66d0d79523e2cd85c0939b043c97a49cb8e1e165439f873b05aa27344e5948f2931527616f96d32d0d526ea4d923a8d371a6ca4e56ad8592558a848d6ad2ed939062c68e40a08302240b181989c8342446ef85471c8105be8208f5502de4222bd8c0d101a61acaa28c35528a15ebe04b809d08f15eb6a81943f08e95eae0b285352ee214cabd4d74f2ead))))) (q (q (q (ReplayFast.packedGroup 6 0x63bea9a8f81056263fa3aac0c71f12079c7bd809103c23df407981ef1f2a07ac7bc952131fa54d47c081c7091a24b43aa92111f0a1da49949904a56b10142158f8b008a3af449640c7818e47ea47ac39b11f1031ec7792b51ef2077c7be80f303da3e540e38379018e07fc2d58f92818f4ad47bc81df1efa03cc0f28f7b012207b47ca95351f020af403581c70f561ea49718885018e12347cb88f51f1923a6ac888e8a56b63bca9a8f8106260af4c8192b51efa03cc7799299320164161378f7eb2071e6494895351f020c4c0e38ec1120603d4c80cf7f31ff09bc7c2529ba5364caac7ec1e103d63df40b98f78aff363bca9a8f8100d6071c95d80911ef607940f397f8b1f755e414b4ed9aa6a3e040e381ed03de078c7bc8ed91f11031e05c80c72a6a3e040e384911f2a07b40f797f9a6963e2276cced91ef923d605c80c72a6a3e040e380e30aee12247c7839b269607947bd956f11ea193c7c182152ff163e607a98f4a56b077c0ee8f79256a3dea98dc1e103d6079c7be931b1ef16336c668f88b1ef35d47c558f5a6863b2ac78c1df31e23df2c79c877105963c67c3817f04fa3b2ac77cf932a8605fc0ef8f7c84cf099c7c0531ba6363dea131c2631f0d54a607b9338a63b04349b9530788fe0e2421f521984ca3e128fdcf85197b09e47c348a9868206a230dcf970d76121407e85f5055a03941fd88a91ef201a40eb80171f020b2c30d8f832aee21e4344868d0ca21ca47c78f95197a54a200bc1d700d20c4c82d92db0e9a1ef400b8250a0b70044009931c9c831aec07e82ad05a20b347c08f8331823dfc4a6921931a522a61ff88a8997b0ffc14086831f2e17d404982ad01a214a42c685691ef23dec03481d120b63e14720974d2c363e4432786bb01fa32f2720c5f50ad23dec82d8f8503a25484a7785551f26024c15680d108b639047c891fb0c5a2d3c0b59320a0b70ab416282c71f023e2410a831320b539060e880690d7603f47208ee90a924a8a82dc2510f2e4c1a720c6bb20b51a0e7cb80d1090a123c248848b1f223e347ca8f8f1f26613c1fd921b299e16342cf91fb0c5a548c3418e411c2a3a2c29d8e58b1db04447c88481090662ec7c64b378902120c7c68b371f2963ae0b48f78b1d33df47c981950b5e14a47ca8483039e1622babc2d1006a04bcc7486ef2eae1c4c12e58e9806a0b4430c98cd04b947de24191f6b1cf10140748f912a76042c7be8ecb1f2663960bf932ab1c71aec17358e19f0e097c7bf427184e23dfac6fc06f0212039ac6ec1cd05662212a8ed36b2a394c5e10782b1090201b407e84a5093e3e547c78095262e3df40e798dba5b64b5cc6a95bea62f0254240806d31aa56fc41792d725224b6c12581d903aa0c347bc93171ef56366c6a8f8501fa010c03e8763104e5d2c7cb849f2b7e3e3ac6bc0f700f909de7c282771f0d63562068f929e370b3c24f865f1e35634e14e82e6b1a30c8c7c358cf891e0fd2c66c31f1f0d0c460498310b183631cc6058cb8bfa123c96b87bd07e2632600d81a4b18f03f415f840f1e4951862369460b18b15a490d58c385624a24b2982151efe3cdc7c158c19d9609c61388f86b17f21e442858bd9ef262ee2948f94b1731d847c358b79efa044c0e694131f114d2e7bc9543269562d60f1856924e562ce0e398b31f12074c0eb8f7b1ef215a40d758b3838e4edac58c83f1f0d62b61bc8f88ae973e1415a80fd081e3c94acbcf812a6b099c7c352d59f0e062e0c591739d963cee2088f92907f20fc7be9389031204a47bd81d326923e2241fc1c70392073c0e68f7b1f2a3e2441f8f8105a20db241fc529107e3e0c7c6977903163b2c7c9841102d645cc79d8f96a2e74b547b4800922e553a60d28f8ca68709f47c348a98582121420185290bea3e547c9872903b61a347dc8877115147562fe8387091e0fda8d6c5291e5e3e5427384910e52076c9a150ff8c1a565a7b9c42111f13d9e7b98f67081e46b27b9c40708163dca5a7d4e92e9654d42a68547169d36be6d7853d1b3541a68ba91d53159384e7098db89b7734546dd834f1ae52ed65da8ccb06c234ba5dac35b06aa32ea5cacb9517520d3c5da4b378a42149c1124b2996062ca459b4b0396062c6278cd0ff1e3205dc834576fad2a5dbac57c71f1a29332666483611a5962b62e48604afdb303c600853d17dd40060bb817d02fe40025dfcbbb177e14f45e157ebafd65fb2b11c52d0ddd059e0b39622a0ab62b482a84611f2162b6231845d1f1d5fe61a08292a77f03dc9df97f8b15712042d7840d098950ee2cc943ab1531214c52493781d624dac53c45d2ff21944425883b087d5fe622e97f8a74707449d158a581ee1064262933300f5628e98584c0960b4a84808801907dd2c0e5818b04b1430d541ad8cb8b13f13b443457b982165ee2c4ec50908122ceabb3c35b2ecd355e6798d57069e368a848c1f52121626e27a92f6b1330814a6a58978de247aac4ac8192625624e17b834f2af5624625985b88ff70b7c3fd52318e3e48c48e1588f87ae5ebac46c2df247d582eb058f3cb1170f44a1e486d887221b42ae528f8de64a3aa08d4110ccd424617a9090b1131bdc8f558878dee5542c42c8310e59620e27e8574860300e401b83009df70f5c77d94cc8bbf1c342ef5881813602749ff587f8b3e4eba4ffc35513fe) (q (ReplayFast.packedGroup 6 0x129424f87851f1a3e547c788410ab23dac1c6834128a6110a187c7bf2572131c47081291ef6182c7c0812d025600d418785f50c3a3e342ad83151f05156e0e99219022a00dc10a8341062225340d484870f7615547c792e308b2193c1494315852e197497b430f805e00a406380e70f7e4ae426388e102523dec0e9860b1f0204b40958115006e00d43f097ff061e3e3cb118297240a3e0c2aa88a8861f00dc26397ff11c204a47bd81d30c163e04095812d005e00a406380e70fc21efc40492b9022a00d47578fd3052e1adc7c187270e660d047ce86ef03520c54187855a9fa701ac327852b0dde19747e957ff898e23840948f7b012248640e9860b1f0201ac01b812b025a00bc01480c701ce1f843c288410f7e4ae408a80351f2a5ffc7c785591ed60d047c182970cba193c3778443071a14b47c657ff9ef6588cbfcc56f08b1588e035864f0cbe3f4e7e98f828fc31f847ca848d09123e347c79369a692588a3f0c5291f1a12047c887e1090e3e3a3f0d80f09ae58ec29586ee8f7f131c47081291ef6074c3058f8100d60244096812b243200dc014802f018e1da43c0847d01ce5ffc7ca87bf090214a47c647bf806e04ac09684c70ed204a47bd81d3012248643058f8100d623843c0802f0052031c23e80e72ffe3e543f087bf006a3e44a9d93691efa3e141bc82e90d725fe47c684871f1e603c2fa894d1f0662a632f8296b01f1ac435a865b0e661bbabffc483091a3e34bfcc61d31ce590a470c029005e031c074824901ce12647c844c782523dec3058f81005200bc0638f97098e03a412480e71f22125424b84931f1a3e547c7855911c1514e32782971f052386ab998f311c1131e7cb81291ef6074c3058f8100d6024490c945327a21e0496d887725ae131c7c685fd2e975ffc1fb44c782523dec0e98037005200bc06385291f2a3e4c39488e11f7215542ac8f911f1e50fc2638536a8a71c4c2fa8f9702523dec0e9860b1f0204b40959219006a1bbc2ed82971f060c449e8c12b025212442478f95243a3e32305d8d10c154db6132974a919b2334221460b825a04ac01a825d0e26182c3775219855a48647cb803526da4f44308825ca7a34db41318f850566633279fc0351e7e196cba05219a6da0ad490c461f85da1ac230cc6190c3d4db67c082bd1f120adc7c18035243d4d6639a865d0ddd4d2624f865b2add4c6e0b58f932a8605fc7c38f7d06424d2297ac1db107e0c847c4479b880a16a4241824910a621ec25f845b0a6e10842aa8f8b0f36160a94dd5031d9616a4241824908423e2cbe0879b0ec61db443888530b064b342aa845b0a6d1e6e03a84050b5209240ec81d5039e076c7bc8f7b1efa3e2404c92f52f821db4429879b09363d7c7c283fb25354bd60b598b8a537126c02285a909060924be098a50ec61db435c86bb10e2214c7cb92cd27a2116c39385370aaa16028fbc0670b52120c124888510924b343cd845b0a6e155476b5011839e47da12dc2fd04b64d6a76cc485091e122c7c88f8d1f1e027446248dd90f620c47c588dd2f9e3e3246ec4050b5e092446e8f950906073c75ec4bf08b60dc429b48dd9f1616bc21488dd1d963e5c022817f0d7662a246ec4050b5e07c412484a7094601d416b84290c1e50dc76581131f1605fcbe087690eda1ebc429879b013a62dca0998ad03fd1e6e12484a71f1e415423f84be86e315542c1427785924bd20eec0f302fe01ea0e3d01107dd05869488a64818f63d40b080c71f2210647c94161818e3e44124816109063e540e38ed91d95071e7c995351f02031c7c8816109063e540f78f8903da3de418981e31efa07a4a9082490b5e05d413b935882c3031c7c882492a6a3e040e3816103ba3df475e88dd1f1207ac0f381ef1ef254847ca85ad25363e4c9508157057e1e6c432887b0aa6153c7dc92c30df60dc294dc1751f2523760638f910492058446e8ecb1d7a07747be95351f0201ac0e382bd0f021ebc94d8f7903da3e542d68277263607fa13bc37904ed4c6ec788f92a53754d47c080c71f22092475e81c7057a4db275ec0c71f220924a9a8f81012202f47bd81e503ce3de400b8f8891bb07747be80c71f220924a9a8f8111ba024400180111ef607940f38f791f1205cc75e945291bb07747be80c71f2209240b095351f02071c7578ed90ef63e5415e82b10b5a3e24c7e932b0ed21ebc8f581fe83bb031c7c8824902c254d47c081c7268607740f08ecb1ef63e2404882bd0ef5092607b98f482c363d40b095351f020af41248f8931fa4a6c98d41618bea05847c680e311ba4ad6a1b8f8a91bb0114bfc4161a56a05823aac407281505860638f910eaa3de40ef8f7d03da3e542d68f930b862374206816116794ad60638f9109021d547bc81e51ef602440e395351f0201ac0ef8f7d01f607ac7c482bd0f0221dc96d92d703da3e5407180e1080a47dc35c8f931f720fd47b487270bea1ad47cb48dd9f261d54c788f78918309f4c074755818e3e443aa8f7d090203ecaa298f48eab031c7c884812a6a3e049a181dd03c23b2c7bd8f8901ee2372063d8f5018e3e240f081eb03ce3df47bc95210eaa48444604755818e3e240f78f9531fa07ac7bc81e72a4207847be80f3256a1d547c698ff1ef60244a9a8f8100d6071c3b493291efe63bc3c058ff892212247cb88f51f1d) (ReplayFast.packedGroup 6 0x98c20180f51ef20764241815908523b2a0acc03704c6100c20280f51ef2486408a815902ae4a84908800307d9056607a815884c703d47bc9219022a11f4250849b092a3e547c78f9103b2025412492a102b34d0caa18eca82ab03d47bc9219022a055423e84a1093612547ca8f8f1f22076404a82490e990556c7a81551f0a63e401b8263080617d407a92192a86056413bd2112f7e062630a8f8082ab06247c8803704c6100c014802f018e055408888c504ee20ac3414189806e098c20185f501ea48641248f9326863b2c17481592a8610647c287992422062494887691f0201ec003825085d33e4c07a81592422550c20c8769061d098e07a840504c648443b493431d960ba47c081891f0a550c187d8f92655062601780c702aa0b149a888c51db206247c842e9a6863b2c13192110ed21e64948840524320b941748f8501720552174c405243209c6138807c85cb269c138c0070495098e9a18ecb02b303d47bc81152a8605620aac0f51ef201a490c8115006e055416282c705863e047c48f8303ae024c98f92db04923e4421284030bea354c0d4c79714c9055607a8f792432045401b8029005e031c07398df01d204347658f7d02e6072c0aa92c12422024400187691ef601ec09781310c1506961318f80831311fc7cb8f8f0c423cfc30f40f5a432045401b8129025604b47bd809101ea0c3c0d28f9705920b5416782d31f0a3e247c18f8131f20d0403581891f1a14a47ca93691f1e3dac24492ae831303d40d28f9705923e141698f8100d604a47bd82d51f120b3c7c18341042a63e41878091243204547c3827d1d9609c40b5818b03124cac7be87630ed21dac1bc87c5100e4df444287af0fc60ba41b281ff052606a42438f7084e303d40d28f9705a63e0413882cf1f0603441648f8505aa3e249698f87061a04a47bd834131f2031c1398f7f053a0b945ca8379285e082c7be427181ea06947cb82d31f0201ac0948f7b05aa3e241678f83068208541648f8531f20c3c07280912432045401b87bb0f7a4b8c3cf92db052606a4243864f04e1069607a81a51f0a0b0c1628f831f020c543dd861d0bea253230ec3150f7603d40d28f85058a3e041618f83042a53a407a81a51f0a0b147c0806b061e04a47bd809124320c549e8877d04923e440728037084a100a18ac1291ef603d40d28f85058e3e241618f8306820b147c08215061e039490c8115006e4b8c3cf82930352193c32882718aaa11647c741a5834a3e049a18ecb00ce04a47bd80f505a23e241658f8331f204549e88fe2834b63e418780f501ca04a47bd8091006e0c547ca8491034a3b2c30e8f8d04e217d4347c429080509c6c7c82708c3b63e42fe8271aca609c20d2c30f00d604a47bd809124324b6c96b878325221a3c7c685fd0c3a0692347c30f02523dec048921901ea0394096812b006e131c305c4050c11131e3bd93390bea011495a4315a7a263e4c7a830f00d604a47bd809124324b6c2948f8d1e76632a187c0f501a204a47bd9219005200bc05a81d503a63e547c4941326860b447cb8ecb1f0214a47c68f3b1e4903d60948f7b098e3e3407a81d5317503d60178029018e03d4073868f1efa54ec18a8f97263a3e1424280e9061e3e243058f8102523dec048873531851a3e18a8f9727a204a47bd81c90e6a0c547cb802f0052031c07a80e701d2182c7c0806b0122486401a878310f21adc18894530d1d1cd62638f8d01ea04a47bd80910256486401b85f5080648742029437084a10a47c98f951f163e448fb8eca8d6f04a47bd81c9012248640178029018e03d407380e90c163e04035878510a6131c7c683151f2e04ac01b87270d6e17d433b8403243a10142128f951e8a3e4235bc60b1f0204a47bd8091243200bc01480c701ea039c074830f1f12093c1868376898f0c547cb802f0052031c07a80e701d2182c7c081291ef6024490c85fd091e131c7be81c928d65d2a30ec01b07ed131e07493432a760fc6c6a8f251d950c56063830f1f120c540b28376862b00bc01480c701ea039c074830f1f12182c7c0806b02523dec048812d0256486401b87270e6a1ce43778f9503aa0c547c784890ab21e0443b858a862b196cbfc40f58c163e0407a83151f0611f41878f8902523dec06383f11f1a12847ca81d527890fc62638f910c163e0407a83151f0611f403581291ef6024490c83f11f2e129424f8f951f1e0754c6d455ba5ae56fa1f8c21508fa04a47bd9219034a17f43e18311106207541f88f95071a12747c744c781ea0c547c1847d01a60c3c7c4860b1f0204a47bd9219005e12542e784971f1a3e5c7ca85fd03aa0c4207ad3431d9603d48fd4315861e3e2418a8f87064220fa18ac47d0c163e0403581291ef6024490c878325b61e1494892d710820c547cb84c70936124c7c68f910bfa63241f8c47d31aa0fc2263c1291ef6024490c847d0c163e04035878510820c541878f89006a0a5c7c78f9708fa024490c806b0f0a210496d876725ae1e0c43c864f2986131c2ac8f950942125c7c68f910bfa0e3434483f1096210fa263c47d006e008c2218441071a0e2422d8f8d1f160f8c20284231d964c6c995431588fa00d425184a5093e3e347ca8f8f0ab20e34466430f8c163e0403581291ef6024490c8115006a074c26388e10f7e4ae4187847d0946))) (q (ReplayFast.packedGroup 6 0x9247bf83231f2e631cc7a4249856201b4124847d31823e5c24f84a51f1e3e5404a838d31aa4ac405c80c703b23de49a18ecb2b7e20bc41892910eda4cac138816b06290c8e16b931731b23b2a0b0cfef1f29056e12f8f7f0ed61f8c05c83ed1f12056c7bc8323115605840e68f7c82b71d8c1f68f8904be3dfc3b587e30f22075c0b0830d02b5058607480d102c209743ce8b371f0654ec3ee8f7c87db0344063831f06d90d9602180e900f90c9615898f90172031c3b387bd26560b940b59543062b0c340b4430f872663e426286bb1ee63e5a165cf8b008a10641b293bf1f1e0b163b688530ec61e4420c82b131f202e424d9503286e3e2c46e879b1efa3e542948f792a86099c7c48365058a055cc5a9520858b03140e883151ef5099e7bc81d72695098e20884171f1a47cc7c5421b8baa17ca0d4cf8704ce32f47c28f8703523df4c7c866d094e031c75782b104fa09cc7658f7f1f2605fc94c9329061a1dac3f1821b11d2182a10dc66d1d5e0b544748f8883533e4c08798f90d8a126410d82c51f061d8c3e282631f020b4c0d442c5a6863b2c24c80b9058a4cac03e9543007a011402193891f163dfc192831d085617c4a679402858b105c2088f8b1f1a183ca1b42638172031c95992d3061a4e247bc83131f120b549e4421ba6863b2c08786c50932031c04d82cf139a4dcc03a802b1f1a550c995935f2b7e3e3c548865f0bea5184c7b41a9818e01cc308965d04c21ac47c18f7f0c9e54620c4c3931ee50586033879d04363e0c7bf80930572010c95d415da4e63dea0acc1cf2ad9008605c8031004200cc04e8f8f090e3e3430784252c8903d62fa97be8173031c0178029006e03d47bc80b91f1a06247bd812f0262056423e848f091a121c2408f971f2a3e3c7c8856908b2114432d86ef0e6647c43e08f7d09920b4c16482d51f023e147c493431de63b2a0acc1891ef603d47bc9219022a00a401780c702b23e540ae81611f2e130425280e703523e44a9d937702163df47c28ecb02e600b20d4c15d02b23e540b08f97098206a405c8f8d01ea3de490c811504c63df40e5954525422304765426382ba05847cb84c102b23e540d482c51f0202e47c680f51ef201a490c8029005e4d0cb5698d51d963e149a68263105e20c4948876d05ca054c995426381723e34c6a81611f2e05647ca93431d9603d47bc921900d205740d484c1269a56fcc598f8e82c305740ac8f95005206247bd81611f0a4ddc7c880b91f1a0b147c081a924324d0c1f8416181723e341628f810bfa05647ca815d035203d47bc9219005200bc13b81cb1efa4d0c9b38ecb318e3e420aec2c51f0202e47c680f51ef24864165815d061e3e5c2fe80171f120b1c1668f851f0639044a68f910f8620c4ab991d51f1e47b47c5415d81ca0b147c081591f2a02e47c680f51ef2045405a824931f23e447c2826305920b0c0ae8f971f061e642fe8160861f0b147c080f51ef2486408a82d5059e3e247c181d706264d82165c2c51f0205647ca81891ef603d47bc9219022a15a47c7809505960c3c7cb82d51f12075c9a3430f859606247bd81591f2a15a47c78555058a3e0405c8f8d01ea3de490c85fd002e55d47c48651059a3e0a165c0e502b23e5407a8f79022a02d412498f91f223e1413182c9058605747cb8f830f2620ec0c48f7b01723e342aa856911c63e3a162d3431d960fb41628f8531f203d47bc82d11f12075c1658f830126486418743ed82b23e540c48f7b026204bc07a8f792432045401a81a907da3e5c30c84c104ba0c343a681d72eae3e221f6c3ed04d23b2c05c936d1f190fb60ac8f95035203d47bc8029005e031c7c89367092e3df407381cb02163b2c0b981591f2a06247bd80b91f1a03d47bc9219022a4a843bf809508163e3c7c5856923d906a6014802f018e03a412480e7092e3e420acd59707da3e1405c8f8d0c3e3e5c2fe81a901ea3de406386210c3a05620d4c0f51ef2045416182c71f063e2418981a92289188605c8f8d0c3e3e5c2fe80f51ef2076490c82768c3f0fb47c280f51ef2076490c8115018e0b2447084c10e9a187618683130c170db47c444c1806a024c04a8f8331523e3a1f6d8f531f203d47bc81d901723e3490c803504ee17f47cb83ed012602547c18f8f059e62a21f6c0f51ef248640ec830f822a550c9504277a8d660041fb418981ea067cbd380b92fc1056605c8f8d01ea3de408a8029005e031c074824901ce3e4424b84931f2a235c7c741558c223e5a05cc15903124d0c76581590bea055418680f51ef200dc18980b91f1202d40ec81d102a63e547bd84a1025e04c4a8a8f83129a4acc3b1860b265502e690c80b902b217d407a8f7902aa0c4c7c4827702aa0c34063836c84ef0b1c1668f851f0663e418840b9b1ea03d4aa180b9018a05642fa80f51ef2486408a827702ad0ba67c4952b1f05098e07a8f79005200bc063941502223e249a883131f01056601b8263080605642128f9082b300dc1318403080a03d47bc8029005e129c12481591f2a0ba47659543061e03140e581d703a23df47c48f7b1ebe3e142108f8b2f821db442983650982116c74e905486cb1ae435d93f71f2d0c560228249277e13047c7845b1d390c3e01b826301ea0ba476595430492100c2028f79022a4d12174c03704c61a3a0acc249006e) (q (ReplayFast.packedGroup 6 0x73c2d5815903fe3e3c7c383791f120c8493d87270b12161424884250aaa3e5ca81869f2435006e7c280211f020ac40648763104e4acc0aa815b0c3a093400d83f282b703243b1882702aa3e140108f8105624d0c00392b301723e44089848107de006c125830d27123e1a0aad34322e503269a18ecb000e03a405c80c7019205a40b592d5265503269a18ecb1f0a00847c0800701d2033406580b9061a1c5c0648f950a463e4c208836500fa4cac7bf80450c320884a8e8f8a81930ac49a18ecb000e123406481cf1efa54ecc6a83ed05ca0024a2087c28193001c07493431d96019c13b861d1f22103c06440218172031c01098d102d103269a6800307d9008600380d102c600847c685250a5a089430a825c804305ac00380e926863b2c010876326526382010c16b1f0a001c07493431d96209c7c3818b04be3dfc994815b0bea0fd42478154800f47ecc7c82491f1a032400384a109823e52003c0071f2209247c6807526863b2c8fd95351f0263e4063815d1f1254ac7c180210bea253495987631f264c6c9eb402182ba3e2406480071f2209247c693431d9647eca9a8f8131f200847bc81d91f2a3e4caa18419265650dc165402182ba3e240038f91004209247c695351f0247ecc7c93431d9614a47c98f95263610642d4929b064a3e3c42684bf061e555a0aec0c9049218847c640c9800e3e4401082491f1a01d48fd95351f020ac49a18ecb31f202e406380c91f06026c0ae8f8b008a105400b93390ec61dac04a8013256621c43f18f8f0496126c186952b01ce3e2416783131f2e3e1c7bc8fbf02d24e241ad98e882bb03247c1809b000e3e4401082491f1a01d48fd95351f020ac49a18ecb31f2019c063839302ba4b6c04a8f8f093654ac0738f89059e186c1248f8d012a3e3c24d943682bb03247c1809b000e3e441248f8d00ea47ec063815d0352100ca9580e71f120b3c30d41a981923e0c06382671f1206a439394b2835347eca9a8f81056263e49a18ecb00ce00841248f8d09363e3c04a878510f6001c7c884a103523e52133d1fb2a6a3e0415898f926863b2c033802104923e3424d8f8f012a1e1443d84a11f2a001c7c884a31f2e1ca40d4cfb91f2503260038f91004209247c691fb2a6a3e0415893431d9663e403380c701260854188957725b617d43e688790ece005c7c5839302ba540cb2184031f1e3e5c07286510d760324149868b06aa4f147c4415da6863b2c8fd95351f0210141924017808a1054c6b4007835209247c6849500ea4d0c76591fb2a6a3e04c7c80c7000e1a0ca958f8302ba17d48f98f8b008a005c41e87670f7a01e430f92d2802f099c1248f8d092a05742fa8403070a005c7c78f97018e01d400386832a563e0c3288021087e116c9f182e91f2a073c0ea868e85d314a42dd900282bb005c7c78f9704923e3424a80c700ea099c00386832a563e0c32895351f02085401091fb056202e44a687bb0f864b8c41d880d05261a2435c84e308b611042aa81a102b9001e00b8f8f012a09247c68495004201d48fd95351f020ac4c7c80c706460c4400382e8864747eca9a8f81056263e400b8f8f012a4d0c765802104923e3424a84c70bea098c7c94007804247eca9a8f8105624d0c76598f900ce02e40639289049e001c186831325760c8c7bc46839f1218860eb81db3179099e12484251f19005e1248f8d088609247c685f507f63e5c1338f8904923e3401091fb31f254d47c082b1002e3de4292839b092a4d0c76586090c325efc43b91ac8c3302e4063816b02d20c747c3426784923e3424a807526863b2c8fd95351f02031ca958f83084a540c2fa8619129a3e2c95980450ec6269c20b8f92804309247c682671f2200843418f9709163e3c221c4252a05099e3108f9523f654d47c082b131f24d0c765844304ce3e241248f8d00ea121423f8f971f1e0274a094683818e09247c6807500423e5c2458f8f259211f48fd95351f020ac4c7c93431d96110c1338f892a561a0a010c6211f2a47eca9a8f81056263e49a18ecb0886099c7c482491f1a01d401094128c4347eca9a8f81056263e49a18ecb0886099c7c482491f1a01d40638483092212247c88f971f1e0b54964444384923e342948f95090612442218f908c3f0c3405c80c702d6054cc75461d8bfa110a124d3431d963cec1248f9123f654d47c082b126863b2cc7c8f25088706a47cb424987d647eca9a8f8105624d0c76598f9018e631c124840f09023e5c3a385f508863e0c04d82cf01ce01c47bc86b70c3e025447d902d1f1d110ea9a8f8126863b2c8fd82b1090263e420787470bea631c7cb83eb0492085430e8f8905aa188435b8f792866026404e8f7b1f1e07541c68f950e725dcc192864f0f9220f414981a108851ade0e881cb0d1f3dec0da8f7c8c4354d47c0809309024d0c765840f23f60ac4c7c861f80ce4d3230ed5351f020854049848126863b2c20791fb056263e4033934d09024d0c765840f23f654d47c082b10c3a092c3e192b30ec6269c00494408c3b075c7bc91fb31f20c34c58461988b257dca3044c189823e1a305c2af31a5130697a81d91ef1116621583f188da138a1f6c40f31ad00ce03a80e70066100a191c16b02d10c5624081cb02ea103418a801516090c560ba840d0396071a138c481080e4ec2124cf8d1f02) (ReplayFast.packedGroup 6 0x3f022dac1f10b4e19b433b86bb2fda56ec2da48e98a7a2ecc38285c90dea0bdc46c90730a0a1d4a470c63511c2192c5e748e18a7e238437a864b067a47fc5ea8677247a564447588e89207167c47dc4fd298123a62d4872a91c3192c56b48dd91ae2f1c3258bed0c6e2fa437e864317ce169cbf5808905ae2eec16d82e311ba5fb447088e90cda19e48e0823d22ea08b446388d10fe2220c47d9069048a09fc19b8b85173a0bcc3d28135120607c41bc95990329240e3879867069a57fc3a148fb9296253c1f5940b14424b5c5f192db03e615f42da48e98dfa238eaa686bc91c3172437e84a70d7608f48ba83a7119e10cc44d91b891bb19dc45a85a9209122d6a1693411169235e2d384050a7615242a384b72ea22b6419e86350c8247fc5f48be717de172433b86bd052622d42048899156923363ad87ea918b22f4974888f2955230602583bb3016028a455c23711161f9cb5a48a98b8e1b54aeb8664835306a4374915290c356b4a5a483f874e04d48ab482f8dee409a406d249067a3c02404d6d71bc20ec470f47e1890255123edc1cb03f51efe0bd93e68f7b05ec9e747bb82f25f623dcc2f512cd1aa6354873a8173122c05c479b80c243c41f24797813e0a7c88b4789820e58623c2c48d0b560fbc430854e8eff1c3439f477ba7661cfa3a6c5370d9210ca3a3c1850f7260ec0b44735869e0d846c746c98926114235bc42527c51a5e24485ab0b051a5622e92708d1f105c341d33f25de0772310c17b27ce4a5c9e7461f82321e2230ec4892629186e1f684812ce1186628084ff00761bb40c7825584aa5d1a30ac287290d162609390e88b0b164c2e184950a6114b632a958106890ffe389825924d65d140b186ed0dd614cc29a975d094207bc1ff80e72e6e0b1c04183f304fd13763499458898f5a5469144c180720a5414d82cf0e8912e62259422894712cc35e44418d261cf21bac9bf248e435a1b2c6970d290cbe1898bf10dfa39943158e63236231fa189c32f06264d3a197c6fd0dfe1bec37c8a891cd633fc73b8a8d065e2d940b1825923a60cdca5d85352e8e0cb42c983ff2e9e020c1f9819b1ebe09fa197c4410df61bf473b86370df60d9473986d51be612e41d9832f06e90fce02f805703310cbe27a8e3a86271bec1898e6b065e1bec37e86311ced0cbe37d8c890dfe33fc36c832f066e2d94220872111921f9c183813502720fca220c6fb0dfa39dc2a686371be50cbe37d8e7b0dfa39dc37f8cff04b2322436a83651ce6183c31b8df3065e1bb46b083750bce224c44787ef119e1c8492c8541026a0fcea678e3a86eb0e9c1d985171c750cbe37d866d0daa37ccbf38e25151a1bfc67f8a890df20cbcba3833105aa2d940f5854d09921c8446488cf11161d6c2f386bd074e101c20a847b2c8e3d3a1b2c6fb0dfa18ac73b4323acb21afa189c3230d320c4c192866d1b4a0d9435f82df17e10d96378958a86bb129c2e143258cda1bc4ac9839e86470c8c37e86ff14fe33e473285951e8250bc71a834d05aa36a419286b109320d746f585410b8207c44fd435da85e0dac2ca8a5c864b1bf437f8cf90b2a50bc1b58a7d14fe1be426e43238dfa1bc434f86931cea3994a17834d1b5248f4408837b0dfa0b7c5fa431392be399a188cc0d17fe12cc5ef430f892611bc22a42e9b0aa6162172c09d093a5582165c1e924e505be0b782cb200a05f478242cb82ee05c477742c59ece10547b742938b925812135c76f0ec61f6c457926109620b9a133cf491e31098e27a983e84bf4e04182424d8cde1af2125c66d140909263c5813e844b047499041a9889619a20d2c48303b622120c5c2d52ac9058623893c282bb2c0c594835b06c22c6a0adc1e72f2d055616486c905dd03d623794f7004e4532063c0fb286902e61c49532807b174435a849f0cd10086223945c803711c4abf4007ab2e3e1c00382b104f23e12003d597018e00f47bf820f000e0344010801b278e1d8a00dc03d1efe4d0c76580430036001c074954300f100f61398f868043565c00d8f791f12075c00380e926863b2c76093431d96550c00dc00726863b2c00d810d1efa00840bf8f92804302e47c08021256600f418692d31f0621c4003801b021a3df40888f9101d24d0c765955f1efe4a6448198ed01860afc7c48f972eba1ce43938f95019316b42c440b9b1a200f600d81a5018e02e40b4802110e2001c00d810d1efa04447c880e901a24d0c765803d1f1a14a47c9819d1f2a073c7dc872704d60dd40408f7f1f120d741ad9298807b00844138007003604347be81111f2203a49a18ecb0172103c2408f692b7e0fd47cb8f8f0bea60a47c182b70efe073c41f816080431d8c003801b021a3df40888f9101d24d0c7658f930832639200dd3431d963e1400d8f8d0a4a14b42948f931f2a00843b18849007a3e4424184190b52005c1878f8a807b001c07480cd01964d0c76580b9021e3df40bf932b265201e41318f7f007a0ffc92d40219f263e140108f8105624d0c765800701d2055420c8f912a7603247be82630f5e05fc07a415580363e342948f951f264d0c7658f8500423e0400380e9064a1eb442680c91f22120c2d484bf098a0c3caab86bb1f163e3c7cb80170c1e0b12064c87100363e342948f951f263e140108f8105624d0c765800701d2019c0878f7d02fe)))) (q (q (ReplayFast.packedGroup 6 0x16d41be50e9ab3a569a845d0e92116563c63850e995da2bd429d8af0a117152429f8c50a0d348d4a39505989ea39ec0a54f6b8e1e0e4c7b58402a0ab12cc3614eeb8de23baa0a5c4f5299e60cc0a583930a2d351ebb38d46a09f1084a1e502d886a409e34f945ca00b5d3c01d85e32c59400e91e89ad90fa20440fa9255135a16ca7f2c1f1066e065a1e6c3cd04353f4e3c889809f832044475837d1f065a6a7dfc70f0b2a1cfcac481e10ef5059e2cb81669f73058c8e94ee382ea3b8a7cec2d506e53e5e1aa92409f2b04d44b74f938502613a0b2c16502651a8e351945c9f173e2c3d64f918a6e5da429a4f8f80c617c49d34f8daa364ed27c5d2c727513e2606b83729f0f165439d8f858e7e0e7c59495889f0707c4bd04f7f95fe1c9c7bf4f8186fa204440987e71196528a7bfd4eb160130461ad8355182130e6bc28c389efb0d5446c92e90f2a1b64bc34f7b869e6052787c2f52c6936ee8bf91670d76460a45cd0af213e42a483088b91e1d0af615e82b922590b4e1c0967484bb1e7412e82d314092ed65da8dba9ef30e04b364f738d2661fa7b8c35515413dbe37386ed31f53db62a38c149ed71684a9e4f6986c2495a0a5c143029600ea6d2c1c91b492ca60878b28939b1c044e647bb83921eea3a3c1210e8d1a3e022868e9ecf0e8c9a4431581f60c527b2c1cb2645116624984589ec303ecc554f4f812660d27a4c1e328613d0e24293649e7f121cb4c4f3b88ba4c1a3c4c06f0f111d5624087548627169c189415582220552792c0eb30313c6601f92609e0b061cc044f018926541253ac49f14e93bce0b897d69ddf1c3cc314ed9811e604a766c4f5305906be0f281ae94df03e45374ecb80de5ef2760c6f706fd3abe08b93789d3f4994b9d408182fe020274ec1712eed39ee17e935a9ceb1bc437b8c869c83107c9f14e25ab6a3c9c7954e1f80be496a6d2c0ed03f532ae14f982687e3124c1f84a9b81de2a6a654c1e72a55329e2b49204993f0b3c32f9482991f05d47f24c778dca3b32162c2c51ece104420684091ec90b161628c77082e104c7b64c77a34e10647b042c5858a46a262dd685231517760a681450bb9311e1c992b6971f1bc445e923d111e232491d86d50db2179c970924295f70ed429e94e68d2b1bc429e869493231bc49279585111a1b54b0f469589da230c931886f0d2a157245acb8f195222d46478c7713220d345c78ca9116a323c623924b15862bea4c8cc5b194e26446558b8f19521bc4922871d193d26465c789909b1f559cae44d618b6249d42ae4c5b971e32a445a8c8f18b631deaea8c7698d30b6c33d86be98b75aa45c78ca9116a323c62381f50a961c844688883312231a43fc910718b5325e0c2922c98431bcca7d4b8f8c96316c45a8641192e1bcc6478c47247a22cc6108ca7096e47145c74c218c82325c37988bd111e192c62d862d193e172461085e68db722f442c888f0db6179a6a9d23d096e21f4ac895e30b6132f633b959098430e9c1d9943d18ed2e564188270970b19b482443d387a6146a544c1f50a7e16ca45aca8919522e146238339184222d42bb85950c8232ac8458c970e065b025c2ca89245a32a259bc33d23fd095e12b82590d612a2654488b49607553c91d4a818ba653324fac6771e8522d645a8c4691c70fec38984f50a5d22d64718cab116a2646a648ca8916b18d4a4588e31956327c45a8991195122d658188b5194d26465818ca7195619dc38088e92c52422a4c7c6770e0223a2471cc470b7a129c58188e30b7a16fc540898f13222ca44fa9197195127d64c8898f150216fc2de8b290e761be482c89f4965312640c549f593ea16fa471cca7205e1cfc3a08ca90df219b44714b0396062ca44c78991150216fca1781e130d12ca65c28ca9172a2bec59b8c5b16062ca42a08c77305e2efea6784f511c2145a5c2cb8518d22cdc62d86390c5a325c5f88c9e972b2efc5ca8ca9193e18e45c28c69166e316c64b8bf18de61724904961e972b2cdc5ca8c5a977f2cdc62d862d19522e562a68b28970b2c0c8734b3789b22c0c2de4b29a9d632aa58dc36926112c0e3238ca915131bc42ca961c858b0b148d94a7f9502138c2de43e587be0f9402e847694fb08dcb3d43098bd256e41844a6594ca3a8c33f8ea894cb19c433b8e9e94bb3a9c756866f1d5527ee3898534939b173433f8600934f1bcc37a8dda92cf172439597e3156925363348663059e1ad2474d5dd0d790a4e33b829291c316f48fa85be873b0c041ce48dd8a6a0484b8948d78cee40fcbf1860086130bd418446ada1d641d40b98f308c3344b41a091348c07413c44443f38b92576a1ccc6f52971061627a94cf0a2e01841f1803707320e4c297853503da06140b486ad2c59091646b824511c20fca2dad251062d0fce12288d72d890c4633b9442848b0c4429e824517750f3e1a68742848b0c4437882448623169c5df8bed0dea091612294fb247a16bc9fd424591ba235c47085a7177e237429e88d711c2169cba886f50c6e301c122870f0e2e5fb4b798ba6848b235c46e88e10a7a169cba88637180e190c60285c911d22e9c96185a72fd60cdcba8808902c6066c820896512c60b5c35c887d112e22cc2da86bd094e0c44122853508660f3c30c4245866e058c04483eb07f2180c122974704fe0fccba7494b8b3e) (q (ReplayFast.packedGroup 6 0x54fc43f84fd11ee4a242ca933d0c6e0cb448c48f78c6e295a43fc07500e254fc75a8577170913a60158a0d00ea01bc52884332a7e0e9c2bb84e9157a1d76936835513e513a6a9f80291256036c066807500e201bc38796910b2a14d4536820b05d213ac786875c87030b4c01586310c922942196c0db005203341058a4905a600ac50681f5065a152c29f9006865b01d403796771e46442c88690f7090e3b42169c32d2f9600a400f8a0d00ea01c4037838109d224c4557864904f2172456489631daa0b4a274c64b07010b4e1698f0326ba2044253888b295210ca1c0c32d2f96007c0159105067226cc1c0967f14850e064ba802b149e1bcc0148919240e5b42196d7cb0c86190488242d3941a01c403782df1e061f1a0cdc34f2f12470a0c7d4f7038900a600f8337005101ce33788b48053007c015802900e60cf45294073805600a456289b2805301cc014801f067a01c40378195026a2b14aec899a80e700a400f818f00e6535c28f83a7003e0cf488086372c022ae48398aae80e707c40398029003e0cf45398a0d30ce0d3c4f340738052283403986ff0c9218dc91d88c9118e1f9c8e5955500e201bc29e8a49040a065409a95b71326262c4ac9589134501ce00f833d00e6192476a4073833601cc169863715710b4e0cd807300521c14506807500e214c42bb899b05e6599456897c9150a13b4af68643155d066e01486ff141a01d4038806f0a6215dc0cd8f79040a065409a923b1192231c3f391cb2b6e3cf44d1419b8aee1bfc03a807100de16543878a490a6a14f443f84eb0e3e07c446495f5032905be05a807a805323dc0144073867a007a014c029003e4a5c4eb807300ea01c475a8b85138e424c32489ce80e70cf44e9402980522924038806f032a597c09a89d305a626e429e914b12d500a6524801f03e2063ca9f94cf0aee26e4b2f89d30a7a13a200fc9db245a05bc00f80291262247ca1e8edf31160e9c493892a805300a40cd832d003e01d4039807124ca04d44bd83810a6a31dc51589b8865b007c9168a7303370524932401fa45a007c0cd899a84331724929419b82de283403980710336292410c8909069a0cb4486835b285e24ca484ca492a7e16542bb926d126508660cd80291491066e00f816f033607c450d89088337007c0b789090a7a01d4038853124ca15dc09a95bc803f05bc9168a0d00e201bc00f81350336066403a807300e224c410c8a292b0a1bec37f86fd12662434495832d2f8a6072514c6f51452554c486419b826a066a133c1cf03f5066e039807124ca24c4a9f85950aee24cc936834d06b60cb4486402980e201bc014401fa45a05bc03a807300e201bc00f8931033608141c0853518ee405200fd53f0aee01d40388eb50a0601bc8aa8a490b2a007c014c2050335007e03a80730052007c0a78933207640845c2892b0bfa41220b7c07100de099c038806f037e05ba514c07500e601c463b94da943701c4037819a93b7276c48c807100de05bc0df8a1a93b7283491689db143607c40388073065a0d34882806f1452066409a8975040a5e4c7c04a2993b601d4c194a1b80e201bc50d49db80e201bc4ed8a1b8336099c48c49db805626cc50680db019a01c403781f113b62464105816f026a286c4ba95b70fce20441be8f4106b6295a50dc07100de2464b33816e93b700ac4d9807100de066409a922d220a1bfc4ed897494271724afe4a0d945228dc50688f72a7e192c519870f2f92165450d8a49141a01d40379675142614f439088c911a2215c441841d152a16c294bc5952a7d4a2603a80730bb61a7c84c4a2fad3e1ba4a604a29945e283403a80712a7e3ad42bb8a290c9628ca514cb85212628a25c2c07500e62e1484d4a2f945e1924506526b8de641ca932c06f00e20662930ce032af62f3292dc6630cd20b3cc125255ad120dea928d40129b5491e3878f6b0a6948d61b5983a915f117c4575229889e5d42582c49b30710dde746908f1c85071e39d8376802b2c1400a81c69f57023c04a8faa8acb159424e976882b316b40ac46538ce2194a346d1f1317e121415a86bb0d1929be2428a6ea43b19c471852198de61bd472651fbacfa5ea28fbc06d091e4b621dfc509009e0efa8facd211b860d3c6bd51f1890a1aec262486d8b8a078c2de46a38baa1a8c4a642098b9a19bc43641138412044a10ac215056e0a3a8ead42b2f46469a8e0c177268946e624f97d09e2f026c78b51ad81224d5a0acc47f01f605649d24f05819e038c2734789a45257c4a60444f8a8214f45e54331846e56ba0c8c4fd0a65020e083806f033e1e248d691b9013a062c04181338ade1ba43324083833e1e240378107235a46e404e844f0aca470437586e30bc601bc0f0819f03221644c028f05037e04cc041803a832307840cf833103225e34c02433183c201bc08380e705a2067cbc68f0506620dba8e0c19f00de041c3c491b9235a02740c58664a37307842b885730dd219ac8d9c2d5276d46b606c844d0ae215cca0986e90cd51e26083806f01361e2422685710ae6504c3748662a353484c9d451a7808203cc0bc807894cb024c15792da848b2f941228bea94bb299452e518b9e7e4d4cadf5147a28e40fa8b9c7110b221cfa8abc44b28b94536c1f86e929994516349873aa22f172427a94a90a39441e11695ae8b6b) (ReplayFast.packedGroup 6 0x52aa1f2c01f0e8a1c44ae093090e760da41b585770992479421a83e508e91576336869f1c1a22dc5e744d5917a223ca86871d0773317c11b8bd286ff0bd462f434389da0d0c91e8725119220141bf83b91b1a362437f869f0e364d3ca7943b9a3860a04562984d1c1d0dfe66b90270d3e10d48f285772c5d0d0e27685c906860bdc9c6434399ba1bf4ae48fbf19a90bee6a282fb1a7e1a7c4d995d085f7007c4f286fd22fa32cc3889585202e268c4d942f99bd20be47009027086a13b44cd91e485f3381470386fd05f20824ac242f99c0e1bf433695c92b2237d40d1c4a7073d0686166822b12d6607a00ec01d0c8e0682028d4230efe277200ec1a1134e068c6e38dc91a6a18c46ea84ed1b9a28fc51e8dcf0b921bf41a18dd12d42459446188d92bda25ec2b08051075a21bc44a82fb05f219b400e85630bfe20c4adf43439baa373c37e869312f5068e0d089a7034637a46eb8df12dda216cb768693269e379c144c53d1b1d068e0d181a1134e0a241bf83431bbe378c21c88c310de1c746ee96310aee157436b94c686870d0cb188577273658c42bb8e150d2a5c046fc4343934e13b41da84d50872172c9cd9625077215dc444888f0cda1cec433889d0df255c432c83430dc113568398e0a877310e4a7f437f834606844d3837f1bc61c94402871d1bba58c49fe92452bee15dc21a834d0502479436f834486ff068431882890342269c34983b5249e2234aed96810daa383c57d934f1bed0a260d181a1134e376c70384ed0512380c21c947923ce15dcb188e010dfa17349988f128513381c276869304120a24700963127fa49142bb8435069a15749f0947485131bf41444209a0660822144c6932b9208269a78df48347068469e8d451a7234dc1da81a31a8210e493189cf251d068e69c8d370d2626cc93141a18cd606840d18dd10c6a374c6e68dcf09aa2f120d1c66b134e08240d18dd72dda216a0d1c20903420a240d18de108724a3c337828b8c6a3772144c2090cd606846ef92ad24d618d470542098cd6068410489a71bb6380c6f4843909da381446c91e70f2a22742bb960d13a63802104cd411a7a34dc69c81a3876a10e49cd968f29fd068633589a7041237246ea8d351ba637446e38dcd1afe23643ca837f0342068c336865112f61b641a541a3a2622f120d0c37f087645941dc83ad147e28f40d081a3051219b49a795d52da90a2645e875b219e564435f828b051203f495545618b9625ec8f1866d0686433a1bfc4ed11b2219c45e88a322ca0ee41d68a3f147a1c9cb84947128de15743398675051606840d1834113b61d3c171887729f603241bf42098cd6269c1048dd71a6e29146ef8de11482376c6f18439132637743868d81087223648b29029251e219c3ca83ab076e0a2c144866d0ce6275c4ed94790ac21b7c2bb83cf068d276e0d081a32555275e25a82e329f5264e81a8de090b745946f64209934e19ac104885b13ae0ed48b28e15117a223c4c949d79c0637a427688d923ce1e5444e857713a70e041438bcc90b7350469e8d391a8a10e41da84ed29fe216c4e7c66d1365082610483b524d6459470542099bd2380c7038e051c0213b421c866f212a17341049071206615142bb84a71bea5cf459f49c7a69e379a4cdc5770eb9264e99795da8cd719ac4b590270cd625ac3748993134e35fc6e986630cda22dc5e24993938e19ac27589a71326375c6f08ddb1bba2f1c6c0926b2d1611744d54993934e266c4c989c78cd6193434f90270dd21b94bb485370aca039407190990e8609640e349b9a2ee573a4d9d34f202d268e2ca8f8492d71b94bb48565284919ae4d3866b086a25ac31a89a31b92374c6e384ed178a35fc4d5c8b72d1e47924d1d4a708a20e8c4d189ab1bc22f1c4d386650cda22dc6c049ab934e266c4c9c9a71c0a2f344c98d869347529c22880390cbe487c91b497bab924d3c6e5496b8cd614dc326984d0bb61a7c79990988cd725ac3358dd3178a35fc4d389a28cd719ac4d3897b133637845e38d81134748f445989ab27b9266e1da88bd24d6223c5e7968718b125ee4bd8bcc93275a2c2598df5131748f4459970327b925ee333866d1c0a269c45b8d868cd7176c34f866a92d725ac4bd8707246e55e4353829492f7409c3264975876a49aa4b5c2cd052a08ac114935892c75e0c08182ee92672064ad949318e0e1c8c817983d067a13f451085332a061d84c41492b8e1e23da493cde32dde381a48fd1c71795246648486ee921b566cbf98909803e4e1247bc01f0b2256ac7c285910e7521fe9ee82df2cb1205e9ee96bf116520563e3881527b91dfe2f097f084970a04125475d8d3e58ba2dcc59f205d13a6383976b0ef50f9e40b85b887031c343bf873b069a19b41a286dd0ca90cb61e2851685a7190c1f340df870e0eea06ed8452a19036e0cf8f7a819b12041f740758aaa1142038c555034d01be04a809120c900ae2c6962080530bcc381835b21ae23ac47696f50fce1fd49818318803f00ac06f80cd05a60e040148a5100ea007c273802b00ea54fc43f859511ed00a6169864b0c6e2ae400f802912562834066807100de54fc2bb8f4901b62af4b48859514da292417481f50b663c34a5740db8eba283203ac6350c6e294a00fc01f00560b4c13c802901be037406d80cd00ea01c438c84e913f6))) (q (ReplayFast.packedGroup 6 0x38746c68d4519ba0d84381938b11b24ba46f887950aee036ca4f4a43946e007470e8d451c0e1bcc6c68cdd06c21c0c5214a498b1a0642521d24103e2290a522c4d30b89290eb6785be947b532466f4a37a99200745628cde946755445e947359466330451987351a4928ce6a3834f2ece337a514d5790535288637993ca80a31a4c02884408ac315846a24a1bab5e3512506cad715da46c459f41a1850e5aea028c1a100a1273e4e7873a93f735146c6834f19b9279e17a960293af5d8493986a98b361cfa2d0c70f0b421aa2406d761307649ca00ec01d13ae20344f349f3846e1ee24f3c9d70772275c31a801d13ae1c1ca1e94cf09ea3dac46e45eb8bd6204a4f2c707139e465a4ebc01d2496007427a801d0a3204d44f2801d13ae279cae989f30a962e3c57649f3971e31524f3c01d1c0e1dec62b49e59a8a25bc62f477b848e3baa0adc77b02b61cfa4ebcf410039274ebca92490292081428f85c50b7e01742398567031d007e00f8f16939f007c7c249c7803e47ea0a5c01f029526ce00f90589357007c80249a7803e387a2eec01f0bb9268e00f8b289337007c65442eb803e0baa172c01f05c9162600f85889327007cb1c48fd803e23f21ffc01f07fd0d9600f836492f7007c964496b803e5472498c01f2fb9062e00f818a923f007cb9b48ff803e529247bc01f2fc91a6e00f869a91eb007cb564877803e41b242dc01f2c5520ae00f973e8993007c2644809803e5d3a3bfc01f11fd1d1600f96188e3b007c41546e1803e558a367c01f2a551ac600f8f5e8cd7007ca334607803e52622f4c01f2825164600f941481cf007c073403b803e00ea2c7c01f239115c613786cc8a73007c3838f868a271784b4144e9876a2ce225cc577273508269a78595073e126453f41eb803e5c3200ec01d03d613f4387859f2fb65dacb18950304110d1e349844b09725a7c11586e3065f0b342204209ac221dea0f5c01d041207ac27e859f12061114c3f84e92f7640bc358860f0c0e49420f5c209003a0cbc6f0858f1bf607ac3578b43105e31720f5c59f205e61fc27e87070ef6079c0f5857511ea14e2197c01d0b3e082400e89a7232e19b42c7923d11660cbc6e384a31bb10cbe2b889a7003a08242c791970cda48f4408902f069a0cbc4989591068e12cc2d7837d1afd0d1eb6a91651bf10cbe4d3801d065e08242b8858f11b21e549279239111a48f4459887d205e0d341a38d7f141636141da90551e22624442c8513264e03e40e786df0a0e1224c068344868f007419782090ae2269c817834d2aa22f1446c8795205e0d341da885909d61b7c8b583468ae3082400e89a70b3e3734702923d1166465c336858f094637d2104c32f003a269c10485e90cd636342cf88d90f2a1b3c66e87110e761cfc336834d18be4fcc5508281033e06a42b885911c291b3e46c87951ef61a560cf89f68cd70824197801d0cd6167cb6f86950e1e27dc39f819f069a4b7c80c43cf8cda0f3a2c8c435251d163e2c8858e8bd300744d386e11bc617a4367458f91ee29fc372858e8bd3378c56285e919a51b86104866b0dc23864404908f2cb51b8600e89a70dc237544938dfd264e10d4bed46e1934e1b3e56295d10d2b2d3c4a594f08cd724ac00e42099b0e376c4d382091c090cbe69e832f1a6e00744d3866b1a761a54615882f0d5e2c7234ad24f245e32cc6159023175519ae38388f68bd31c4447b455d876a2bec36a86d7259e179a26ad17729610cbe69e8d451a6e269c1978c2a85f7405cae8428b8a8a26e200ec01d0c8e0a2a17cc2050b89007600e8ddb1bc62f1c8d88c50803b0be400e8de91be2314c5e48de7046e14f4975401d803a0a2c17d82f9134e135480c9229066240cc6fa44d589aa157462f856186622f4a2aec4ed24c6236492788c3074e219c465888324ce1574b70891e8abb315462c959f1ac11356ae98e0686ff0a5c36782cd0e790bee00e828b1a7a0bec6a242f9803a0be414542fb85f25b8469d42f989a60e7a145c2f905f634dc6ed8c5105ea2f1c11b967b05150bee17c89a706fe13546f48def1b06314c5e48237116e22f48b8866d05f637b226ac4d51c0a2f44b5b8c5c89ab13b426a855d176e5adc61d455da7e22e042ae96a52b2a2b5a2aec4ed2c5222f44478c15173226ac11b9171086a543466c902719ad13566c38bcd18ae26ac45b82f511b210d43368795246e0d3493093f30502199a1bfcd3d117a223c6158bab0c6a08dc1bf43b9867247fa1bfd50d1a7d0be600e82f91bc2360469b8ddb134e22f43ad837f1bbe45941d38bc7050e471493a902886ff376c4d388bd178e22dc33682fb046e314217dc7d7111e46fc2f482810b8e199217cc9a705f20bec1bf8e1507725a821f2c50924850dfe1bf94c72ba6257c847437f934e007417c82fb065e0dfcae8934f20310dfe19788bd114619b4ac884a7116a4594a469708865f22f4447832f2956531a197ceeb0a12574217dce051b0e082617d8e070cda0824ae942fb916e2f3217cc9a705f20bec6f883431bd61a7c1bf907b065d0dfeae489c686871bf48bd42fb89da269c00e82f905f60d0c3888725100a13541f28e0f0bb6409c34f8665086a0a048f285770e860d341bf834487cb13b44d3855d1b121a7c1f294f32ba1157627689a70aba0f9445e888f2ba2406477594c70a12) (q (ReplayFast.packedGroup 6 0x388249cd1bd127137666ec9180a0771bcc9725035aeaa198a819c0e1019e0bba610c2df184118463088664a0531a943a050278e1e1a94b6e5015911a5aca803c53d1c9d401614a803c8b3b17846f3920d0d6911262248668889b11342ce4fe1876a39727dfd4e324753d56a1e83931529186e022861a91fb176c47e4f4d88ba372a47ed05d11fa00ea788d5032c86530a715d63f129923a638188e89c2f5c5c5f6854315c937560cb9646927338646ea84b31bf9103e2078f30924724e44914d05a27e05dc83a493d927a3412702d529267203ac7f04df5843621dc9ff440fa272103c89e403d807a19926f6c2cf0529379e3328667013a242269bc0ed2549347e8888fc3054244b249cc9391a3d341e07981fe91d319c44744c5b98b6341c9078f529a0b34148c44d1fa0ce386a68bc28717d9343e2578e2e9a0f59e42038f4c9a0b3d54205918c9a030ecc36dc6f50db5248e4918e1686ef423c1bb4a498e2e058c524437786ee3782676c8ff19c32024b164cd99c223a946048e051c552f26c4783d71791304e37d971a972f007463049cb8de213d428d83a7121f493ca63888d2955128e48784a3158a272c68f490f958a128c682890f0de2492c83d8cec8afb19b445b44a38946243c1029589158a15f466c84a3121e0814ac48b970c52304a66cd5d3299233cc2a08cde960f1634a2784fd160d304ea7194c6972f243c56284a30afa0814ac490052992574c6138cf30a123baa2becac509461bc491e88c925f61dec7a08c26894715f42518ac5162515f62518ac50e32574ca788de71dd6531c60986372a5d128e251826309462b14ae9857d1a025aac9c3457d8a8e15f43fc801c8947128c5628b971627574c38c94f1298e1bf43148d82937748ac67449b78dfa53c431b8d828afb5324613900509ea4b8477544a396262b1438c86f1172e230c45e924f10de1d6c91788cb2476574ca6486d70db21bf46f394f11a6e490c6c18305009a415c3178d07182626dc67089bb19ce33a467284b309464e1c11991e723a253ec33a8673075615f408c82e32555304e37888bd111e14f428496252ab12e5e925890e96272b146658c1322e22e5a586c4b30946624478886c32ff60ad40e792a6960f452484e4a3d840a29124dec0f700f5243eae9890f158a2c4c2a6854519b233b4a1e8d6131160e9c68b823d1a1d243eae98ac5137a28f4586890f2992273c58c4a3d958a26f4ae98a3d298e532437e8b1916223d046fa8b0707a237b251ecac5137a574c58794c70dfa1bec5888b191e8237d45838ded074e4e1a4ded5d30a8a2b1451e8b0d137a273ca648cf2947b574c562854d0a963efc803988b1e8228f2803d88b19a93efeae98ac50a9a152c7df943d1e820e9c802d4c9270e34527dfcd0119aa3584a1e97051a053eae7018b429f3b2bc429e8af49f0f3beca668f85829a051447f4f818e1e57325cccb991929377e4e780d91bbd3de600e8de49e0703ac78149cf8e1e273a2aec53d0ab93b5607e91f0995703ac6554e1f817a3b52064c4830191382e07d8e1e985703ec70547e181e61f822cbcc2b0b2d049e28a81269ebf134c23d4f49821e3d22704c01d1c113c8e0488faa9e2f1bc490c426b81e209aa789c47f314d0e8601b83a0992f1c2464b4f0d823a4e8a781c04b27213b7e0ea97e88c37103c30d479785ae1e5a34bc1cf0d2d187e0be861e9dab02ec82d4ed181f26372063c1cf018d03260e780c89d131bdc8dd4e1f89025032705c1cf306d113e2279750879f15dc1e74e0589624712227d753089e151c5f24b2d965a15142a08b2a965b2cb42a68d8096930ecc1d88b4896b715042a68b5a9537023c54d43778e320dda701c5410a9a2d5a6fcc325269d37de4698819119e1d6cc214df58a8e1534c234def85be4c4a68fcd1f298d37b61fd871309ea2374a6c4de9835a5e32586cb0d0a7a152c5844d079a0e14f46774de7983a14f460c4ddfa85e524c9a74ddd992214f463c4ddb96ea2c3c1ad8b2e9bb3420c0bb8f4a8d6712643594dd7879611ea2d1c5a3275d374e37f86fd1a19374697f89bf1975373e2ac91d497931ba45e488fe961b2c342a28ce69b9b393c2a28b749b9339542a28b769b1f395429e8e889b0b46dc63a4d839a0614f46754d7fa496358638983fb09ea2374a674d478aee516a6a0d4eb267534e601b84ff2e2534de685853d19e51a3607e868c9a6b017c01d4d258a820ebcb2d4bbfa2da37ea2cbc597177d335e3f287f12445334e37f82f32b8933062a6854116a12e864308ba099675e6419a4ca9807623fcb3e469d86d21a7498445d38792174a62bd8531c86152c5ab4c51848208fc01d4127824e5e6a55ec0d101ca13922e9c5d307ba2af21bbc54706ed30ae27a81669793051428e4bab8baa5d025cccc3106aa31025c7c7172f552e160f38f9c9653135c26580e68d531c441b586a890c352d4469881911921ff41aa886122b64c4a57dc66d2c6d2b46336930890570f04415422b8456199a564c0550a392af62c7891e95730da40734aaf8a8a15045764a959d9a0f8ca1e4a858fbe0b9a146c28d05550ffe19b83fe939f16544e74a7f8b1a468a0afc2ff02bd29ce97f950f262529b61fd983294af0b7cbcf435d8aee0d7247ec4ff11f9294e0b6947a94a3176cc4d4a4fa60a533a521ca37148637f400e8e070de6) (ReplayFast.packedGroup 6 0xfe22c4c05f0485111e223822a87f31bcc7c64147853a0d120a0c1630e2e41040a08147007616241fc853484ab0bf412a43fd8cda517206fd87101bd059628081648067058cba38c772fde60c4bb883fd00650ffe1b58b2882cf096438b81632e8a474c29981670b2a3e241ff46e5905623da197c6e50dd20cba2d1d5870d263bbc51285a2815b02b4825415daba626dc2d387190bca1cd419f89d31752133c51b854d1e8250f4a67859706de05748f7939527563f748418f4b037e254c87c4ba993a626dc2e28add837e533a4e9c4a3136e57044e78ba88e6b26dc4e989b715ba133c10295d3094657042df8577139e179451b85410e320f5439a926c95bb0be44dbd6df1aae26dc2f287f9299e28dca1e81350a9a151c1d386a312e22b724dbd24b2ba61c64a6386ff136d3e36927937f20753db688a92729e275de42994e7b9cf6022a2c7c58f12313a2617290f687ab0f545f74e7b821649a2586cf9d0a8a152c63849dd91a2220c467875b1192210ca408b0c865f0cbc4ee4e5f8de608dc8eb4e2b81f24bb26f3c281309937962e48e88975345ec37d86ff175240726efcac519e5355e38c917b0dfe574c72f863729e13366b55890e975346c45d44b8f876645aa2ccc6a90e22452439d93090b322ae25aac5db123d2d261da890e96270a04b9c490f8de2243a4c8c54713212abe07082cd20c529feb559680937717244dd49dbaf9632324ddc2372075171e2e384fa924b18dc6c24923955e5c62274cb4909d11a9ea758f41195d0cb627c832c8ba702444ed458586aa3f02135c03f04d5141e07d901089b70e2478944d99376574a226c89f0ca90f76adc968687ab46c463e43c3b10a0fba089c4db010a044a194c301239d0c76acd84f72a0e39ec2e9403d8c5600aa018c69d246a039a015c643063a50f4ae9831d005600f4018924b063b00ac31e8719007a574c22783772032405ca798b4f02c60bd4104c2df248648fc09a81f130c900c64928b8e805700c40158ddf041213640184209806218f410440318c8600f431e83c324961c5ca1e94cf1d9a0f240a28f6d0062032c06b964501160bbcb399071063a0ca413f43c3aba641641e1971f00790f0e31e802b007a574c28386f1078608140b185852e9215dc82488bd298e1d6c66c43c396aa2cb46f28b5b289a5c5a015c03d31020f0c32183dd0e221754353917309fa500401543c3807a248c31e821b007a1754c40844d040229fc1e183d510b638ac072985a94ff355cab58a7f220911362ea844d0856108453f8de70b851136ab59105200a11342c680d109c6170227dd5ef2d3a19b4be943dd8e22086c2ea83dd0792202482984fb0ddd248ec40821b0baa0f7458945078a0e15044914cd98dfa33646df4f858dd23e1428e4cb3835e32ca12bc2572e892e3e27a83c9171e0f747b6c3c919d9338625385770b79064e0b18192973f058c0cb4b1387923382351d24b29a22bd201ecac5007a1a8cae9877b183a622c7b646a3807a2b1492586431e825324ae98cdf0a9a2c6201ec4a3158a2c4c31e803d04361754321862b0d4e55ac882403d8c7a1c647c6821b0c8655ac910862b0baa00f4802806101ca21dc351403d84361754321862b007a4884ab5900501a20394bc186a32afe21dc02c827f067e08140e285690b7d1e769258b4284bb2b145cf42539922151c62e403d8baa1e7412e8253007937d6c3d941e856f0adc99a46a784361754ab5922122ca1a9c84a82951be932de21a8cb69c07183c29b94c2996f19b4a614735996e1cd26f2cfab1c0615146f04b5b96b637942a28b46a2d7150420e5165940a530c14a80e52c7d45562948432a2931a9c35280e6a2630a1c763d57b2bf228ea72fce5f2ba50dfeabc837e93871bfc17b89c28dc70b7c76346638d26508c33186e3065d3e36a17978d03ce3e3288ec4fd225544363378a3aa0bb0f6c2f9432fa1320cbc8394d2985aa4172493cd29124d442e379939ea20b40140728e2a9c27384c74d51018c920072839c69320e611027f0cfe11c5d345e68b8e94a1ef127c39d509d869e2eca847d427211d42668f092870e7907860f0873ea12b009c01286a70d4a0a5422886688ccf199433385e108a1423e979873ea0f71c1417b95eca0e7506439d50718bde58b21f6c04307d940a62289821205141b62ca974889b313641cf5067a69e165436285bca0c70d94332505da1e6545c2b745a38b460baa82dc42f0a2d4166be594c91b91414e484962ca08b093493a90948c370e1c30d4e5fa98e360e37e86ff1b050146349870f1ee60142728c69300a3014439d49d585ee0d3c4ea4cc98d3e4d3a32ec65d31423322716c517305a4e5a1f3c1f507cd253637a88b6888b1114225894c9bcf164c7154db3a58620426b6d58b2c9d355ea8193bd0cc5349ea6783de998748747164b3f82f24112274cb3b09d22cfa2cec5e30b3918462ed8f330c2132d665a836106b6349a65accb506aa330a68bcd71050e30122cec9090b3a026c6f34d0b81ca447235ace591a2e3552283cd5720c63942260c8bd29fa216444785068893178426084488cbb35b46d9834f1a15174606880d30d6916762e889090cba035c2ce4e5bb0be6174c304d579cbe414c72d4d29a0b2416c7264cb7aede15046ab8d2906aa0d6c65b49bb958a26ea82dc3af076638a282cc3b10766)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x43e082810b1f863cc4087941f12d6450c0858f31077a3a1c89f4e91848644b2743c417082244dc70dc1892271327e2949138877b1d943b8896b2286042c79881051f86044489783bd26f632ac8888c9f22590ef689d98752272109489d9875227244ec4b5914302163cc40828fc303121b1430791370ba20ef42f2801c821f042c798810f21d638360bf913e92d744fc088810b020a3f0c08790eb12d644dc798803f082e077470687650ee244bc0688cab23fa44b270cc569035d38363b287711c3244ba4b5c111225e0ad40858f3100ce04147e1803f011e043c87580e91c1a44e4247913f082207743b18765104e3b444428771226a073c0e481cb228242ac83a896b1c334dec888496b8252042c08780cb1c323fbc38b83271f5625aa70cc129019614ac29183ef070a269a707cef72041383620f839323e6044489782b502163cc40828fc3007e023c08790eb227e05fc706852920ea383c245913b08da47b45cb85550b1a42ac26f8d4b0c4a4c348104e0f839603a49924e0d82163cc408790eb227e05fc088912f056a019c0828fc3011e03a48a085ab0922073c9e94dfba1d63cc43568179275640826f0c7191296362c1744dbd8c963152152c2a52b621f526c5c94b20ae2d3a374c1630dd11c2e385972c9aef0b7c9684b1786aa2c5a6a1c5cd22190cce404833299b7128c6e08d1d069e35e2603cc071aed328e1a6873f0e7a15dc336924d06f21b02603cca3180e3a44b8795ae980f18f466d8ea71a86301c65186f71b7a262c7514d43980e350c31e8ea29a873a1c65186f71b7a48f4459864328fe383a66dcca31a86336c97f4d439b7a0d546a193f30f2a542a6a1cd43053a301a6a1cdbd06aa622268cc70306c24e2a66dcf071945317637a8724907f533c41f943c97a31bdc9274bbf81e64f4a5cbc5692fe10a0e3ba8489012a03b47a8878103f208bc141964b23ad2d0e57b8b0105262bf22cec6f30b392c4e6208c9105be2e22509c6fd142645d255fc54d161a1fe45cb4a4381265072132c27b1eae17f41328f308d031a0421f49d38232156476f46a38e321a8c80c479d89220ad40e782dd27a514162828e1913a6386c62e8d4305ea290c11692ff20fa1fbc469923b12be37ec1bb854b0f39290e6a1850513a6386c62e801d1c32290c01e82f525fe41f43f788d3229a48ec4af837694872f442828e1913a6386c00e803d18ba350c17a8d8b0c56383437e923b0f4a232409a87fd1df6290c1a68de10a0a317470c86fd177e274ca178e1a9487456c3ac49d38a0a532470c49ad87b6086c893493d845a216e37888578e4a4974a6347898c6a5dc22c9c703062e5cc492b457185e60d6cb574505a45a0ce4282833d1685141666d8c5d1e0e5b44adb82471bc1132e09c853f135a112e3f38857060e1b7c94e43658dee236444e89d284c348ec97d8260859f38746c683551a89098637e8e108417216c0b442018dde08840978930815b0ac455f405f82424dac4d3405b8c92016c16791fc80b709bc366805b0402343c8fe405b84025dec323821d0c7a090c011802700c6015c02f805b015a132c13082731e5e3cdc26b9615052a038493981c504165d1449e8a42840318f410e82430046017c02d8201038a0a54070978f24e5080679b809b040e080422582cf06ca520a225c44b0b76080410385930e3a1b32263c5210c11112e121805700c6009c323863104c209cc2b8943f127a5d0c5214243843a090a0d4c1a91a420d1c22581a91a424ff468c863d1a2617246918701197e309417a8ba7203a141467884f729424c3c2bb84c72df11416a768d09197e0bd422581a91a424ff468c863d1a2617246918701203a5afcaf6910b10fa13ac1d385050f1106a648181a9199d20ae415872a91531b7458988a8962f1bdc3388653247a236447587950e6215647b841a9898e348c65f8b17035215dc27e945b298210d43298d1c8353401461282f52e661cc414088eb0ffa3dc40cf81a91fb92c5e65f8c250dee348c2638ce3206e15dc2c68d09096648f446c8f7d249a23ac3ca84fd033e07d439893f30ae62c5c3368671050210d49248d1d264e33c450283b51a2540de61286f711b21e548a78f709fbb3f7468e43d187a2086a7eecc250dee2e9c65f88bd050e56bc451901d1fb922eec4a88baa03b08dc6125017846e5082808d23d118622cc42384faa00b19b433886771a3a455c68c50018dee40da504c2371411375e2678dd69fbb344c31e862b1a42521c68c4fc195ca0a1c5934fab8a4614ac110427188c647e41384f9d81a2033c1b64eff81de299277cc47f08ba4b32773c641003917be03085ef2fed3b8e022807b30da03cc8774e9d9df240047718e9d02f63bfa771d0011dc63b9a7c6c67710293e26b97907e9a1f0344a0d402b9df600aa63bd85715c92b2604584ab15912ea637b976296db1a845024b2996da2dea46bc2f50a590bfe38088d682cb0bfc0b247238e161c8a4e9c6f705ea0a1cabd8655069a2b424dbc5cd1475254e276926324e247941d392749273112401d8c5107b6086a47bc5d52d3d1b961e383db1011167637a86f718e5130637984c085fb1bb417e83d38dca05341e94445888a454c0d6859c8c07180cb4043098b920c22415d2e72d011cd649c8e8d1a1e3862351c6a30a965312374c71920324bc46c243f9846e) (ReplayFast.packedGroup 6 0x44fc004810f227a03a4065832b226e01641f6845b08be44ec1ca85652ffa60845cb8555215607240fe81a7022a047448c852b20e907f6240806d0b5e1e9c95c937d10a61e043d48f6105b607f21f6c10f227a120408390eb227e071c705884d10964b5c3b893d5077b03fc7e1837181d2028a195c10721d603fc7e1810f227a118c705884d25ae5f3a147d12f22220fb498c8ef0848742ac0d2d8232275056607f8f312272071c074804500f61d8c087913d104e1d52004c10f227a450400481258b5244fa01dc2a3053e44448968063048500268a0803b227200247e1812521d6041c064896b227503260838f31007e0324087913d0906071c7fb810d225e041c798808f00da043c89e8483038e03a406980cf0196116c23182712c7644dc89683952c7e0abc229864f02b21f2497187cd0ece1df49468f2507da075483a816b00c642ac094820a82b30a7c157806d051e546410691111262383c77f81d503b242ac0949074824b0324047806d021e44f424181c701d2034c0e78159018e4b6c3be8849024a4b8c25f8f3108b6117c2318109227644dc8978059085e0ef20acc0c9021e44f424181c702b23cc4084912f055e44b40d2884d10964b5c3b8832b2b7e44ea195c10f227a034432f82711de2520c888427188b6118c8dc8395226d06960e3810f227a03a425f84c508b6117c35c860d227505660e7810f227a120c0e380e901a604944268875097e116c22f8463227644dc1b8963e824b00fc0e3876702490326036810f227a120c0e380e922860694897810d21d6032489d838d08be12fc0ac884d109613cc41d86808193450c0d2912f02120434875806d038e043c89e832b04e23d14426884909e621c434380c884e30694897810d21d6073c087913d0906071c07480d30cf619f4138913709e6213443a84bf0b0e116c283c5552c7d13ce0e392d7319d0cae798803f21d6023c087913d038e031c3b18124834b023c036810f227a120c0e380e901a6033c15a86bb1daa141c426884b109243ac3b38771110a06948d6810707da076489a90ab1e6225ac83a803f1e4a44ec09480a302d6116c2318169226e0cacc1c82211261002601d91392282002489d80ff1e62043c89e9141038e174427991368ba3120c022970a89e744ec1c6810121d6073c081912f00da043c89e8483038e03a42e8912d09e629922e8c05d227603fc087913d0ba20fb4121c5f104850fb679883ed222117461c6810f227a120c0e396708013040487581cf020644bc036810f227a120c0e380e900121d8c3b68767104e214c5328613097e3b54896838508b646e48a14009820243ac0e78103225e01b4087913d0906071c07485d1097e131476a845b0d72450c306912d14ca002496b86128c1b46e4548860d239d002608090eb01fe3cc40e380090249184e0e3810f227a120c1f745d1820243ac036810f227a120c0e3884d10924b5c2e88edb018d1746081912f056a0abc8a1912d0cbe3c7407f8f31021e185c89e403b821e44f48a084830ba200ec89d839b0c263f0c07f81031e6244bc15a82af010e450c896884d23721d9c30bc471148d184e8a085d1007644ec087913d0906185c3b987790ece214c043912f021a04243098f308c2f45042e8803b22760e6c06586171e620424083912f21d60ad41579143225a46e432f845b24363bc477b91112042598410e8d348c2f00ec89d810f227a120c751912f021a185a751c1c7010e2134707c7671e31185e01d913b0186043c89e8483038e03a430987630eda21c44298ebc8c2743ac01f81c7024900ee087913d0906071c309884d10961d9c3b8803b225e040c08681091f8643ac798803f024b077489f403b838e043c89e82b5055e450c8968ea31f86117c7789111043a3d8c89b80631e323cc4083803b1c1e43aa01dc0d301960e4c211803b0806485c30b81249d4703fc7989143021e44f40c48a47802e44da309c1c7021e44f407484bf08be11747e19137020644bc15a8a468ba3043c89e91410906071c03e8fc301fe040c0808f31225e174476a8087228644ec0c48ef9226d174679890eb021e44f40e380e91c1a1742043c1c7021e44f407484bf08b6021a2e8c067109a21243b380c7000601ea043c537038e043c89e80e9098a3b5435c91430c1e58ec88e85d080fb043c89e91410906071c074808f00fa41d403481d90c2501f6087913d2282120c0e380e901a60344065808721d6041c98e8f31225e00fc03e8ff70eda118c42991371daa291e0c4914292d73cc401f810f227a120c0e3986a810f45040e7808f021e44f424181c701d2021c309c8851dae21242aa84bf08b6117c4b5408783e2071c08780671e62021c2e18a46838f043c89e80d3080a44fc20c8413081a3cc489b9139021203fc0838393031244bc7e190eb22861aec2d782b50c2645040e381cf0c123a8c292806920e9184e087913d227e10647988109225e103489c8413226e06248a182b5090a041c87585af01fe3f0c04780e90a5241d4034817503964f4a0e3c10f227a44fc209913708323cc402c840d22720e4c0658809020e43ac2d780d3286e184c0c485c3038e44d4a36865c9d47043c89e8483011e03a47748ed708b6117c2aa896b8a6e44ea1f1d2a91301071e06780d1019620240e343bd872a46e422983e3225a193c2f895192221)) (q (ReplayFast.packedGroup 6 0x344069866b1f86041c79881c70ece3c94065c17d227d032601d9141036242ac0ea80090192087c06780d101a619ac7e1808f020e3cc401f810d225e043c89e803b2282120c0e38e05055e0a5489640c9819e0344069866b1f86023c0838f31007e0434897810f227a00ec8a08483038e03a48888f191c0a0a8c3b282b5055e1dc48a1912d115e0294138913a80fb1554087913d0076450409280cb21d6041c0808fc30076450408480c300fa25ac89c80c922750426087913d038e00ec8a0848302023f0c06590eb020e3cc42c18e0f10e9032e087913d00764504241800901d2033c2d681cf021244d406590750b0621ec3d881fb02ea44fa095c4632dc63d8a084c03b2282043c89e81011f8604ac6158379225e0424798933f227d04ae01d9141039e043c89e85ad011e120c0e380e90f521ec443888530b0e3d1425f87270e521ae422f91432f6244ec32f82bd00fa221403691388203043c89e803b2282120c00480e9019e040c080912f21d616b40e7805f019644d41bc8c2b0f5221c42c140cb8256073c19381690b0605ac43d87b103f5017e087913d0076450408090eb0b5a03fc07490750d5a1f6c3d6876700bd02163dd90aa810344ec04a8ed08077043c89e803b226e02140658f3130da1d8c3b488270f221ebc3aa91390a5244fc83a8081275244d4855986f03ae40840bf81a5836243aa0bfc5af1f75032e042803b226e043c89e80e901fe041c0658fc321d644e4294913f20ea16bc195877502b31ebc3ed4085810a041c87580cb227214a4089d13f02ea41d2065c03b226e03fc7e1804b021e44f4231875510521dc41de4085807644dc087913d1e62021430d9138810b14a4682403b821e44f401d84850902386c8a1405f9e62071c996403ba27e00ec00480851e62017c0bf8d0502fa43ac193929f2041021600486e70dda071c087913d019604240838059225e43ac2d780850a6a0e4c21188092ee249ec2fa87270e721a348a1408581fe3f0c084912f00b2002437386ed038e043c89e80d101960c9c09585292e2644e404281832042011ca31913b072a21dc76582290f2e49ec0f58bca80bf00ec004810f227a033c798805f21d6044c83a83270a5244e47e287af27ce072485595e72a3d044e02f90eb038e020490880878ed24cb2040c05f21d600247b293a9061a3edc855405f8012071c06980cf01a219ac7e18f250ec61e4402f9075275242aca8f859f21e5017e00483270256080ca13403b80121bac37386ed038e043c89e80d301a2032c89a803b1f86017c87581070dc23cc489782b3227e02040e981d7215641d42949139010e3c943b18827019a56fc1c2913b172e080422d828e810f05f40d8902081033cc401f808f038e03a499c405fa26a017c7988059227e017c7988109225e0de415981cd00763f0c0478009038e043c89e80cf019616bc040816b02f605d481090750a524eac89c880900da0e141e14081811e34dc50f8a0b0226244a02fc1cd00763f0c0e3810f227a00fc89f85af008707743b487af1f7500ee087913d01fe040c0808f31225e43ac1bc81cd010244fa004c1c7021e44f40748009227e07f4798803b1f86040c080912f21d616bc0bf8087226e0564021805f03ba44d43b48379039a606a0acc485090211fc8a19139227614842938471156d017e01d8fc3010e44dc02e913f03fa3cc408090eb02fe043c89e85af020644bc00481c701d2010c0ee98a50eda1ae435d8853228612fc9fb845b072e43fa021c087226e00ec7e1810121d607f47988009021e44f406580050082010c810911102b244e43f090750a56148c02f415980763f0c08090eb03fa3cc489f8009038e03a4294907503964702043d13f03fa3cc401d8fc3020243ac0bf810f227a16bc081912f0012071c0ac8ee30ed21db43d788531daa3be48a1913b010e03146838379226a1ce4490927a807707f4798913f0012043c89e803b226e0694682855f193d069601d913704d6032c069800901a2069487586e1225e07f4798913f038e043c89e8f25126e1d8c3b682a3053e206c4299111225a4d54a4191430c9e197c79d913a807709ac06580d3001203440d290eb0dc244bc0fe8f31038e0a4401d8936868311fc89d429184d6032c069800901a2069487586e103fa3cc489f810f227a34140be9021024214ac294852326d6269c147913884d7032c069800901a2069487586e1225e07f4798808f00ce15dc0e3810f227a03a475f845b08be118c89d9137072a5ff4c108b970c9e42ac1359143090a0ad435d82911e4a1d8c41c88850d161a240e99548852307f4798913f019605ac682817d204201841b88121121109ae22d8009021e44f422f913b08c644dc1ca8b9721565ff432798210aca032c06980d1034a43ac370912f03fa3cc4138963b225a1bbc157829f0e660d0414887c504d50dc606780cb00c204841054341868234a489a41a583fa3cc401f913f0012071c087913d0b5e07740bf87650ed21dc43d78da52156114c89b837108b6117c0d2445383fa3cc489f803f038e07743b287710657043c7b1913c83fb03fc7e1810f227a0cac89b846303fa44e489f810721d616bc00481c701d23d8c3ba87790f5e214c25f80c527ce05d41f6c52920e90cae0fe91390012034c1c98423098d07f607f8fc3011e041c8758109225e) (q (ReplayFast.packedGroup 6 0x6f40d88fc321563d8ca2f93a882271e44089410d874e0324017810d20ea049e8aa8125824201540c1814e821b03240868f31011302240e5913f227a00bc007980702464f9c7c590aa821b44f489f85af01f6003cc3681590ed104268d487548203003c0de8f471f85033e1798cd72b6d032609a802f245a44fc80c8b4f24865764178974729e1031e9d48087837242aa017c00f005e44f489f81090192021c0a48b3c810f00bc89e80c71e6244fc084808720ea032400785af21d606c485593a924221da47928100818f00bc89e913f0212031c89c808720ea0324034818d21d603ec2d781cb1496043489b80cf07360cb47a6913a821b00bc89e913f0212031c89c808720ea03240c690eb0b5e292c0e580fb00d20e4c067c27b11f244bc8a18ed5090a0ad43a840c98012104c20c91371e6214540a48ac8810f042489f802f227a00240438413083244dc798851503062b22043d13f005e44f408480c7227214a48a085a9001e2cf40c18f31227e00bc89e8419018e44e40848503001e14a48a085a9167a153c0c08863010e43aa063c109227e00bc89e8503001e0fac20684f5024a048408685af0b5243ac8a0818d037a060494f852b1e623f0c48d80df007e01f40a69137019244ec40480cf018d049627a913f005e44f420683eb021241d429885350aee1c5c38781151e62063487585af062a31546ff8cd506c60bcc2c94115801e3f143f0921121d6044e9d4810f836242aa086d13f005e44f420681090a06003c59e854f0306218c7e28f308213101489f802f227a140c007800909ea1fe48279139249205340a2943d09560f047988fc52422218c2a785af0b5243ac8a081bd03c606c47e190ab00fa4ea489d9075013a0424486820a81bf1d54025846301bd042622884572fe2038c4d593ab0a61041ec36845d071259bc3b2402fa87a10ac0174101837a3f0a017c02f0012390489c806d227e018400796931a1e137c270897b0d7211f424c913b22861b2ca7b912f1f860ad403e8f31031a03a413a90eb20ea44440e58a9a805f00240179139092a50f41e5900b23e5032e888800f1e621b2c89782a31be900bea1e913f001e11cc2368fc3227600bc06580e9830647ba017c46d22760f5c1e580e921d644fc22d8503001241d40808149082200ba080c38d001e00743c295bf231645044168555092e169490881e9275242aa074d13f001e50f423983cb08da3f0c89d818d01973cc403ec41100770e3424396711e49003e01d90eb001e3cc489f817d037e4082007c00f227a05ac8f7913700fa408428f80e900125574888913f245a14240658fc304f644bc1518e17178d03a60078431227901f6007913d007643ac07485bb228244fc0b591ef226e5ee40d88427099e42ac89c81d52faa50f4414980721e21e7c08a96610d9201f40d340e9801e44f40b580e9204210c4bdc40e982d600ec875913f02e241d40049446801f003c065c03b014b0704875407d8ab244ea00bc0090955003e0078017226e05ac0048d05005f12ac798400f807643ac0ef8017226e05ac004800f02d24eac0119021005e44fc0be8f310846022a017cfc3007643ac0ef816b001e4eac8108047014a05a4017807d004603c42538009227201b4065913b28c61014045840e819700ec87581df02d65de48558169022a00d400480cb226a3f8cbc0912c8197077c0b4802f058e1ac4685870f1d11003e00b9137001e40840b580090956032c798400f807643ac0528017226e3f0c253816b001212ac07480cf0132026c04e90ab225a44ec798803f01e2129ca9b800f0ee6450c96b81892272103cadf40e99e6200fc2538395072644ec89c840f28c5033e03081df06660b1c7bb81eb06e503261d083932276518c89c40c7813a44e4030852f134e2464147845b2ff9029600b913702d6002425580a4814f03c4c5180a2814b005c89b803b21d605ac798827f00c617c489f8d0502fa408494f81270e2e4f0202bcf31083244fa00bcfc301e205ac0048463002e1014203841522723cc413a808b04f64444013912f05463bc447c877722861f8c15a98e2802f3f0c02b8f31002e1d943b88f6280af3f0c053802700ae444423180a504f644bc77887730ef24b5c4298f43228623e43aa9138814f3f0c0b5800901160296214913f0abe44e203ec4850906450c47a9140807700ec089405f88c6230201dc03b204205ec89f403b9c1a3cc40b5800900aa048404598070076148c82d403b82d63834798800900aa022c0909807007607c48a0805f23de049c89e85c30b5a584429793ad0e1e197489a405f824205ac7068f31287a601a01dc42328790026004807d1f8603fc7988103225e043c89e803b2282120c05290eb039e017c3d78f4f225a08a4068829480bf01f47e1805f020644bc07f803b2282029487581cf021e44f42d6800901d2033c61581fb06f205ac89a83271bf501f601d9141014a43ac087913d0b5a120c0e380e9011e01f425f884b1092213c3b887af1856028c0008049007e031c8888f3104da44bc16c80a680fb043c89e8463226e01f4087913d01a6116c22f963f2275029600480d3019e0344335810d1f8644bc052829f225a08a414a40a581921dcc06780d101a619ac7e181071e6200fc03e810f227a03a4a2588af014a44dc89d845b2c7d03260649021019e) (ReplayFast.packedGroup 6 0x3cc402c8423011605fe294819682fb005c0ab839302fa3cc421186312a0505f604e80052042011c0078f2500b6116c29b8b970aaa00ec8554017a27a1ae489f9139090200148108047081a029c22f913b072a05f4875800f02fe450429885a9314a3cc40c3801682ff1ae489f9139090200148108047081a029c22f913b072a05f4875845b01e2002424e85652c360b940f194cf0c9e0ab47f99111271e44b438e8171002b10bc00a417d890200148108047081a029c22f913b08b603c400785af1ec2213c3d781fb1b4a073c8558b97228105ee202800902ae103c36583f082e33cc4888800f2e2244ba0b4c005299e00140b4805d08e20e541694169a99e53d200ad4f51f8603c40b483952272120400290210012016404583e108b644fc00a818721d63bdc9858e0a802b44e404e8005001e002483a85311d6a065c24e82e5055a005495181d7215644d46538745031619920b4d13902b3103489f4157880a0e54a8180050012055c0ac913d07e218946934159894e10140028055299e01641f04157880a540c1ca800508da0154a6780591dc900ee002902102321d8c3b2937d0ee2069c00481d503a6450489a849d0e8a1ac401d414fa0ea04ae0e580052042045c03480ed008e025400780091d7e26041f18793258e48442d38771252a1eb477b813f027a116c2308503226e016421683e12e9a0e148a082830e9d049e4c09074824b00148d39020822700148108119001e44fc08993cf1e62045489b411d801225ec249800520421e84942811d225e1c741638618823b0014810811903921e840d38555001225ec08e9143001e03e40fd913f23da44dc00290210232003c08693cf0b561e1c8a088270a5244e42479650823b003c16482d5225e03a489a4115872a016421688348227001481081c90f7e44f408680f3267e187c8a091370a5247b489c855508221eea086c1c9000a408408c9075021a3cc40798eaf0c3e1e8489b81a7021f15548f6410d83e200140cb90752042046400791ef226e4f3c080d3eb0f0d03a607c936281935f54b2b93ce8103002404d85e922820014810800f13461264875899b01f2073c855855903f66044a15401b801e002496583791f8607fc00d80810f51031e22d845f07c201747e140c5801e07b40f190750fb643aa044d86d26663be2022c04503b9021e77a85c2800b00140e18fc280c318ac9c9405788b611c41a084be807f03ac0078f25021a1da48a087af04cd00160028086807744b4655912e805f107c24a8056800b06fc875803b1e6200fc075802f226e018400285a7001e00246d287ad0f561d9c3b88f250146101422d85c5227e16fc20884972272015e27191f30c4a311a02ac057227900ee0179137000a002401d90eb040a12aa01dc03b302e001201dc02f226e03a483a800f000a169c01d842d031a43ac3ed87ad258e031a025d143056a44ba01dc0f101da44f4875820523dd00be002802f01e203ac076913d1e6243ac02a820511e100be89f83a7005e41d40dc804b00763cc2025d0ab009600142d3800f082e016c7a38f031e4a116c89e913b0ed2124c3d78da521d616ec94f871730725e3429b852e807750f4092402f800a012c007803b105a1dd401780a32272116c230913b0a6e15540dc90ab03a2089201dc0050b4e003c90887af27521f6c0d290aa805f0e1c204804b0b4e003cbe797d507de56fc89e9141018a123c89d85bb228643ac3ed8ff10f561dc40aa80a3225e116c14f8f1b2259001600780c9080a00140449137005e00ec22d846f1f86012c02d84311e61016e79280eb285100ee002802f09260324202800f001213940e18fc308621b2c798912f11aa0a8c14f911100b644b2017d13f005e04040928f31227600140648405001e109489c803b2276032400284252272121c0449137001200bc08081251e6201140338095080a025c0de81b721d642ac07981dd0d1e07243b19141110a125c0f68109855a039a080d13b000a032483a8431227e3cc40449137008a0324202800f1e063f0c0de81b721d642ac9f681dc8113001421580c8807700ec7e14005805e44f489f8101226e018400285af21d6042483a913d020244dc0648113227210bc08a8f30800b040489b913d019200bc002810f20ea022424084212271043e030810982420422044c005022644e404481d1021d044e080913708420322044d13f227a0324202800f242a03dc3b18089137a3cc2044c101226e10bc0644005819200bc8758005024a022483a40f7904e1e441f7801902ad0016798913d21d600148a08101226e0324202810d01ee3f0a086c0fb001e00fc79287650ed21dc43d780a32a6e369422d824281ef3cc489f913d036e42ac0e48fd4800b44fc89e802f000a41d40928f31021a03dc875410d805e001483a8121020244dc03081098302053a07bc1cf1fa9001689e913f0192101400781d9021a3cc407b87910212055c87580050d0504360a88577020244dc06484230a6103de202800f01ed0426007811281ef03dc3b1932a820344fc89e80c9080a00bc0869141020243ac0849075024a1a3c798410981f6120c2d48109215604746474109836e04ac7e14101821e44f408090750192003c9d48109242244e43b4986d08523cc2080c02f024a0404798410d874e44f4064802f001e0434875812720ea)))) (q (q (ReplayFast.packedGroup 6 0x1144237913d0826060a03cc03b228244fc89c8005204201c4855811900463f0c00780c902d244da02ac03b2282008c7e184351e62015407980a4807700140118fc300f211c489b902100e242ac08c845b08de44f401d90eb001e44fc9e7878d0ed261b4798804f082614243c7882507760e2c89991390f0e4df42bb84351d7e479421481a7014e074483a4079893a00148108071215604640118fc3227e003c0048079226e02bcbd280271e624f3c30f84510f0e02d42aa93f480770014810913f00e242ac08c800f279e1e2c0e48621227a00ec0f6810c80f3008c0b48fc280e3008c0dd8fc2804744fc0029021001e011c01190eb01da01e400a9141092601c4855856923da44dc2848e1920ea045c5298efd0b4e116c3e0870f1f2101c601190eb00f245040029021002a44fc08c81c9021a07b401d878b0f7a044c89b87ab23da1e7c038403b8f5a0472011d13f013a0014810800f00463cc407580852272104479280c32156187c01d8015021e44da061c0231e62003c89f808522721044792876910c61d9440f8763104e10d40619141000a40842b4801523da44dc28483872ca235d42a883bf091e284a042c4350046030c8a08005002a14a40cc8f48804744fc0029021001e037c08a91370a1200542138085014e41d401190ab02023caa011d79d0736126c90b9503013a00d40118131025e14cc47e98c4822b0014211805902f9037e00280df226e045400a40dfa27244fc0b8817b20ea001481081f1001e3afc28484090252037c0ab8015228259448ef848f0d8a450a0bdd13f000a40840078009030e022c02c913729b262720b8c4310029055e284882d10c649342a741299de6484cbea40a7830e44fc0029021001e0024a81808b2aba149402c91110c56146c89b850915e22d4411b8ad880f310d406180052042011c89f800f001203b40e785ab280e00540fd845b022a1eb489b92d72faa44e42138078810b0014810913f001201e423691370a120e6c24d92172a06027c27e80850322029cbc784e681873cc40758054814f45040029021227e44dc28494cf1ebe18b43128b4f1cb652ec0ae8de31c8a105c2d58f31030e43aa042c555000a408400785290ad241d485581d11c4901e624d85372f1e138202dc27b225d015689f913b000a4084798804100ce003c02a913d083216a4241807b314a1d8c3b4886300f2016ca92913680f321c441384830b5244ec007849b093e44e48a198cf0bf619dc06685530cf648ec2c0838f235a446a02dd13f00aa44f42d48f310832120c00780052042010403d876d10a612fc22d87630f223bcc83a876910c6027403380092c7e1554a77805b01ce0ab48d690ab025201e41ef956b1262069203ccf31227e44f420c80052042003c020807b0ec621c441385a9090662942109139019a0fd42c185810722076c17f405b800a40840ef81e5010a43aa02ad13f000a40847988041001e0024249805500b61384202807b0ec6209c2158009227e44dcbea86b72271016e00290210082003c22d846f08da3f0c89b841700b501562d3913f000a40847988041001e01e43b4886300aa549c89b40558032002422c403f800a4084020800f0926125489d95472271006679880192222003c00486b90d96134c362912f22860ad4c20876b0fc64afcabf8fc2803317c4002842b1a4e116c2398fc301d600148108041001e404a00bd111054644bc04f8d1f002a002436581b6802b006489780171e6200fc00a8063001e17c402a88d5053e3a4200cc26f0029005e13a8015802e44440029021002a04648558099022e41d401f913d01e2011c007800904f612ac897818705464dec89f90eb0eee16bc7f892cb0fc6030c0e7913505ce45042f48180802f005c798800f110d005e0b88f31000a408400a811720ea046485581e5003200fc89e80f1008e027c00780091a3e1c7403c87630eca209c3b89537227605ec24d80cd2271005601f8017227a00148108047013e003c004913f014e055c00a8f3100b63c9446a845b0eca4a5409f8503036205c468f81b785860bba0d8c5f126e1069601e8552802b00fc053800500b20054211817daa060186a67806081070e543da8536802b44f401f913f014e055c0029021008e003c00a845b02fa04fc3c3878f26fa21940419141030716a42a74083872a00148108b973042586c8558555285656d487581d3010644d20bec0a7007e0e5400a845b00b2140c21783e0802b44f401f80a701e200148108047001e028c3b9878b027e140c00a4157881a055c89c40a7a27e00fc89e80f1000a4084023800f2276117c05187730ef21e2c429813f014e3cc40be840d0a7644e4900827b031244bc0c0c6bb228505f601f800f000a4084023913d227e44ec22f80a71e620164281809f28c644e41c9842327dd029e20c805a807f44f489b803f00bf104c89f403fa27a44dc0078005204244fc7b187730f1603c428493cf0032017a00bd13d01e200148108047001e44fc00b9137082614247b1805f0ee600641244017a27e1ae489e80f1000a40840238017072600fc89d845f08fe028c0538779080a214c26186310b525dc48a0403f802e0e4c89f86b9227a00148108047001e055c01f91410b52120c05398a508b63cc429b805908461ed201fc01702ae44fc89e8005001205f487585af007e) (q (ReplayFast.packedGroup 6 0x2cea021c0052042005c89b804f0016003c202807b0ed2218c89f85ab2a4900fe01f907500b6002415982af056a44d489691430136173a01fc0c1055a008c89d8017226e0e240029021009e002c24481cf012a003c08b898127ca1e4c41d803f1e6204ac7e1804b008644ba025c053041a008c89d826d222208448969511052e116c327843e8087002c011913b05660abc15a9135225a450c04085ab227d00fe90887690249006e36586c50095005e0029021002e41d44c092110ed2006c8d38f308037005c83a8023227604ac9ca8fc2802f005c798801b215602640f2913f01e6019c011913b001612240e78095001e00242d5803f02122efa00dcf31000a4084011913b1b9e002a00bc0232276002c2448005204244fc2d5801713a642aa00bd1ef00b2005c2028099003644e41c991f324963b9200dc00b227e16ac011913b0912073c04a800f001201b413a827b222244bc07c801b27a644d415a85cf2285005e89f800b039e0014810800f0b5600bc7988017010607ea00bc7ab0ee2005c23980052042002c0e785ab005e3cc402c94f6802f0014810800b039e16ac0178f311f8609d40028017204100be0208042801707c4011913b000a40848a0913f0016121c2459139228601540178f31008207743b187910a52049a017c1f12282008c89d800b090e44e423f913d000a109c01791370a5201760029021227e14240f880232276003c83a8197022e591c0448fc280ab44fc0028009080a3a1c79888f90a52009c0cb808a805f05fc8f7400ba27e45040f8800b228600bc7438f3100aa44f400a80711f8501560059143227e00bc7438f310106015489a81cd228207c4011913b012a0014004805d226e47bc0cb81ed0a52007c89c912d057a01b43c187e304ea09ec88887dd225d01760059143227e00bc7438f312282008c89d8409227202147e18529029d00be005914300aa44d40e6913f2282008c89d8095000a4084004805d1e62010407981dd00f21da415e87af003e00bc06281e91f8616bc855913d0c3e4e5489b405d80aa44d4041809700ba0acc02d4097a28201b489c806907d9017602a9135039a008c89d8095110a1ea400780e900b500be0e6800f002a03a40aa912e8017015489a81cd227e45040f88023227602540029021001e19b4160800b226e00bc7e1804701da005402e80791e6247bc0cb8529227201b41c691f728d209943d480e9225d01e6033809680bb0014810802f1f8603b402a91350582073489f9141004644ec04a805d1e62019c20892db22723abc1f6405d880a00bc7e18005204203b4005913700aa44d416081cd228207c4011913b012a002402c808b032e14a489c806d0efa1dc413a8017802e3d42017c00b226e44fc8a081f100f200bc7988071014d00be02e80090832104489e913908e600ba03cc055226a0b040e6913f004644ec04a8005204201e47988067008203cc04bd27d03b901e6005913700aa44d4160913f228207c40028079227201b404b80a7a72a44f204bc1cd004644ec04a800f01f616bc9e94079884614a46ea400b80aa44d416081cd227e008c89d8095000a408400783a70a1201147988079001601b489c80891f86021404b845d227a147c2138a40812f008c89d8389000a4084027800f0776208c3c6813e8113118477e4079804644ec04a913f00aa44d40e682c1008a3cc4002902100f2102489c80851f8603b423098730ef90216202914103e20014b23852930c901e6011913b012a44fc02a9135039a0b040228f3100f2020e07c805a80f3008c89d8095039a0b040228f31071200148108509009e4b6c41083bb00af116c23097a51f850116033841701e649f40224055a27e4504011913b000a408400481ef00aa125c367912d00ae44dc0278509071201e47988067082e03cc02287630eca1d9c40d881f077611847e180970bd2450c52188e50392072c2aa90ab035e41d203cc005204244fc02b91370a124504011913b001e002403c9143123a17a47e1809908c23bf408c90aa80f3001402b914103de002402a84970d9e07c403c85910132025c0e24079804644ec8968651226e0014810912f04ea444410895191f361f3c7e188410172116cbd24057a282015402b8f31085a07bc00484970d9e44b4011827504f64444897807922861b1416a87390d66503c9fb407981f20844011913b000a408400486512a723e6c35c93831f85015e8a081ef0012015424b86cf225a44fc011913b012a0014810800f01e6015c2088e872272450c29482bb2eca41d202bc0f3000a4084020914103de002402a84970d9e44b489f81dd0eca1dc49ca8fc3014232ac68f826f225d015689f802322760014810800f001244f400a80fb0b5e3f0c02a8f310082022420c81dd226e1db402e885300ae02ba02ac27b03e200547e19141227a03ec89f85af00e2015489c80530012025c2f49143004644ec897855b14dd015600480970bd2450c0f780232276128402a80e70d9e0ab4163912d225e3b5435d885109b621e489b86890726108ca044071a27e0014202840d2c8e05fc89c40558046002448e81ef0d9e581a01dc65f23c1008e00280231f8601540298079007644dc2388423010500ee03c839b093601c4855803b2282075400290210232008c7e1913f001e14249e787870f1e4df443281a70aaa) (ReplayFast.packedGroup 6 0x31c200bc6471a9e0a1c72182df18e21bdc72f8d431c7a18ac71f401585be0a1c378915f11b21c948eb94c7126653ec33986750f2a22743ec86d50db21f1c32c82a7069601247ba400f8c8238f2005c5af29f500268378f2902e64392002c009002a00142109136800b0014810913f0a12003c00b8f31004644ec00a80090082101408384252279002600b8f31003244dc0048417227d002600c9137002a002c875802322760014810800f001244fca6c85091676006c22d820508ba4f8c89e401b801e001400c9021226e44fc2848017004644ec00d914107123cc4020800b21d60eec40e882510361db430e8f25215606cc7e1401b803244dc00b8f31002a0014810800f0a5214840cc913f0a36142420b8b3a803300cc00d8019227a008c89d80150726005c798800f227e106402191410b52372c59e924b018d010e00c913d002e3cc489f8419006600541c980232276001400785290a42066459c8519018d006e00d80338032008c23b800b0149006e2d380171e62006489e8023227600540c49143091600148108041001e006c35c98a5227d006e00d80150312450c00281890726533c916934f08023e3c1ef8f11007a297200dc019227a00540c491430726008c89d8005286e513ca67922d269e031c7c783df007a380c3128cc31c5d006600b80150012125400d93e30032138a00dc009002a4e547e18495004644ec0c491430916002c87580052042116c00d90750a524504a678f8f0086139c2d389d30065010e00b80ca803700549ca8fc3004644ec0c491430916005c798804300364502021c0171e6203ac00290210082003c0ec8941159a1e4a00bc0150086108c00590eb00120164045818720ea00148108117004644ec00b913d08fe0254007818904ea09ec8a19111225e0ad407e86bb254254e40ec81d7225a450489a84a10e89010e00a8429000a408489b80232276005c89e845d227e1424209804308ea371a021c00529b1005e00a8427000a005c8f9805900c1005e0118015084e002c8758009002e08149f181c108f1005e002851f204244fc89b8509002a109c007800901162cec013943f15e218d43158b5916a246c470b4015801643ac89c8017002a010c218817a808744e47988045000a40840208023227644e4007807e802b002c875801503823f0a00bc017000a408483a8117004644ec89c838d090e01b400590eb012a012c3c9883b0ee23cfc21f864f008645042ac90ab03663f0c02380a301de02a43a4912f041a0a14a3e912c808741d400b804b0f261dc43cf804300a6013c8554053801643ac0029021013206cc47a8fc3225e011c07780a2809f002c87581e30012007c89680052042045ca0b91b32269010e89c802322760e342439075002e013c1fb804b0f2620ec21f85cd1e7e010c0029021022e01b404a8ebf228617ec13a9111009a1d24109805326de42aa029c06d004644ec04a80052042045c1c6804d0e920014810804d252a1dc400590eb001e06cc09e8fc3045e02a2025c023227644e483a8017071a121c02180052042045c0368095001e61dc49693a930de0c348a090ab226a09d4888804d009610fc41e874b04225454896404b801202642f480230c9e012a027c0052042045c011913b071a121c0078009105220b441d9211087e61dc49693a930de193c1869141215644d404c85e90097581c2b392fd0e6e0dfa021d0752272008c89d80052042003c79880410096010cadf404b9e6244e4022c411227d006e00590eb001e002402291df08e6006c7e180eb254600ce0da90aa802f41d4011913b2272005c89b846100663f0a021c82d106248443b6816f128100ce0029021022e008c89d8487001643ac00781b3215644fc0e88409279e03dc3c34017802e44f422d9139001643ac00480331f86010c798842d0a6201162dd974c8087008c89d800f00fa44fa019c0a7002f116c011913b0012117c22e8fc32afe44da005c017002a3f0c02591370012002c22d957e8017005c00a8fc3009644dc021800b227a16b42bb81f100120114033806d1e6244e4b2383930b86296c13d8189225e450c35d8a991e5e191c318863d01ca038c54f803302ba2a3a022c00b002e44f42d680fb004644ec24481cf012a003c9e98017009644dc005913d0b5a03ec011913b0912073c007805300aa06248a182b5225e013c35c80450985015600b913d22720564011913b071a4b5c00b80cd2279014e00b800b227a16b407d81cf001e1eb40fd404f855a0024177404b802e002c89e85ad004644ec24481cf001e117402f80fb097e01164ae884e8087002c00b913d0b5a03ec011913b091200148108405008644dc027838908ba12fc4268821203e44fa021c0432272101400b800b227a16b40e780052042108c89f802f1e61010e2028017001644f40e780232276003c1c6913f019a20b43d793e6807f010c09f4017807e008c89d8017226e002c24481cf012a0014810913f008a3cc402590ab00a6155402a81af00b90156011913b012a005c89b800b0912073c01f80451e62001481085090712003c20284270f0a44e2029d13f004644ec0058017226e025424481cf007e011479883890d2e21cc41d80570879012e08c85590f7a010e793942a807f02dc00b803f1e62010c798913703e20014810800f227e067428484170a3e))) (q (ReplayFast.packedGroup 6 0x23b4477888b11321d6cb408ab5080e1af2052d43d001d02663828677014d00160028c931b7a02640029595192502662028099211602a204cc099192202946468b131882001464980af2da613d43208c8b297a5a02054c0050152324a057cc41013232440528c8d17123254380867717325bda054c00f1a02190464540a786b65bda052c0050c6a324a04cc0050c8e324a04bd23b1192233c3e9875b010b46fc12593dc800b276c3788b8912fe260c3158c8b000a307437f8c41010a32541ad8cd9001e53ac974928b24ee49042a2879c810b1c9c318862b19160014620815d18ce128c3278c1d0dfe2e242fa897f1306324458995412cd62c0c1ab8359095212d4bdb4005810a18c40024085812e18c45898c410de24fe434f87150e7900163158c8b116a32445c48b132cd2325462080850e2a00ac002833700162afc6fb8720800b096418685f51306001431b8c550d463b4c10b84ad09760d4c1a8824e812f532464a40858de6319c2e5808501134a3cac8845d144102163378c8d0c6a319c6498671192a19bc646866d0b96261404283fb0112003c14589b915ea378486c84b918fd02261fd825b0105021662a86a31dda587a041c4f507a50206180851280ff0684afc977e80f32d649318b62805701f401584a3010500ae01580790c86358a03cc07d00fe01e46b5407f80fe30c403e8cb9048e28aa03fc08300fa32e461886f7005601fc6b19649008d01fe03e800f02ba2d246a4407d810601f46188247026a003c9198b21208200aa03eceeb186100ae015800f0dea020417d8d6a805702046b5807f00fa30c40428cb90dfe18ac38d88c90fce4564982802a810b01f4315807d1aca021431e8d68810b02046b5807f0dfa01f469d80851a9212c4b358bb105be34b2042c6fd0e36233c3ad89ef07ae41142ec8d67175624e203fc07f010735ac040c64100f901fe03e8d3b13de1534590804b84c613d401e94cf0a2e050c025407d9ac630c403e8d6b23622ec203ecd632c5201e631a8d6518625cac53e8bb080e70ec448740719d5a0d546e14067974e42745e14061981619bc606405595ca2e4409c8bec806701cc656402380aa2e9a00dd4cd0079002e011801b15fe002c57b864300cd006e00d807c804700cc57b801b8032002c57f801b004500ce019863d15f900ce019864115fd00ce0198019285e0d345758071312d00ce03c8b0d15de2bd425989070e423b4c03889dc803300cc576808115fa020c57a84b700c20064580807f00f9020e03080810c6a58a45738af915fa2c04575835b228e263c0f884a70b8901eeb2686bc80c3006457f807b15fe00cc5768b01236a2bd2019c64b15fe002c3218af68033018457b800b15fe192c576806115ee002c57f8b0115e200cc57783b501022bf425882930031018603086430c82248c57f40618c823dfc580403395e2020457e808315ee0184576808500662bd2042c08115fa2c0472b96170cda19c42bb857b116a28bc57940618c960182041c64100c32bc45808aff00161bec57b864300c24b12040c0850c8e2bfa03fc5e50e4e1ae4a1e83a71686006200dc01b00672bac03886f30e4a53ec40c84a7302e0e0a00dcae900162bfc57a808115ce2bac1a7864b15da12dc041400b95a61bcc575801b15fa00cc16f893300165b7a00dc71900fe2c0400d8aef121e0ec43248aec810b18c4c3e94c680672bd4042871900650216b5f88c922ea4bec57c8cc91601020eb588ad28103020445a8aeb0de62b4c0428afd01060d342be9236810b1c44220834d0105020637980810cda48dc575834d15a6020eaa8802281032ba42e586f314760a1c569403395fe00cc580808115f2020c34c832515f9020e9a788b50de22bd43ab88c924761c8436b8547161a2bb447187f920ae15dc57791e715e502061a18afe80ff5bac57f407d8c822bda03dcf4129922c0203cc07931162bb203cc07b119e1d6c03c407b880a1c8449186a31e824bec580407995de12c43618aeb00e30b7c56940678de25744030c2631245017e096803711f214ba02ec5312fde183c76e405b916a19fc65840598bae17ca02bcbb3181e0d545e14055a03a344a029d0431475013e0d48cfc808f0f3401e4045808a5324a63895f195d011602280438086013c64c4043808631ac0238c911892492c57e81f50a961c8446888832a5a16cc2828577287a238c1d3823d1941011e9258047009e3264a1e83a71e8232bc37d805314a21a9c4cb8afd0a9a141417e8d6080a7476445a404f808600f42f8943c80970f246284047af963282021c04b0086011a025d4c9195d011e7a08c90808b3774ae94043aba6169c3fc82528067532457f40238c8e2bf200dc6470046242c00d80410d322be457f86fd0065010634e86cd07fe4c22019d4c715fd008e32380228037191c00d802395fe057431e8af680371b1c16b801b0c8e4c2457a8aff15d60d3410b8547161a1fe4576401b8e22242c354943b05d5002e00587c6803318d457c400f801e2f9200bc4eb0ac5003e6cc800f002e339c5628e44801f005c6738c710dee1c943f79023001d005e6a7801714c6299c00c8e4305be006c72286f1298e24cca649897116e53ec37e87c706a21214bda872c803731c4ad78237001d00663238e4518e246c431e8e3c802f353c00b8e452992391ca6386d506ca) (q (ReplayFast.packedGroup 6 0x1c76c94a70e0e02340f780110b3e52fc83b920501562ae4180401180de000c39c80071db2529c00880bb0122024c2cf9641216a0704333909f08de070c85d900d0c4242f2003d4a70e0e02440478f332132198432f923703de607c367856501563e847d9852121363ce47d4400380de1c1c00190990cbe465c91b8567303d000e03781bb294e1c9c0588011000602fc05d80bd0122023c0498eb3036615a40f48567035e0b2ca8f8f6d22563e64091864f0cb6001c0da92371fa23ed41a6898102da1e4c3cc92c7252a21e43d6813d0d1607e4aa89489127d06ce0478093205e5eec0f3836d03530ce47e4406f835206ec0d987070122025404990b921320b3411580950122024c85c81b3243e00d40d480b100221ce486e81c12142432c86d8c8f00de0cf497941b383521c1c0488095012648dc0d990b921a242646f68f35088208740e08963214e42848628379128625cc11b8641144d06ce0dd81a98e0e025404780931f9a3c8c84c81a9205e48dc2b38f3524b506a6047809501263f3479181a92a2906565458ab3032a52120d8c08f01260cec7e441a986723f7a0d2ca31159e0d544fc419d8dea4f6a0ccc0910126277ca448972832f024404a809314622b3c4fc8a8320d253920cac79510ce024404a809328e6158ca5b8a06805f3f1c7ff85fd1fe9009e84b90fb24e5007e0cc819d0c66191400f81a5004e06e40178431032900bebc781ae804f18cc20285a7034e070cbd2939529ee009c017978f0e9900be05d8091012a436c80790a1005e3c520cac1951d3a065c00541a7931a024404780931f463c8c7998a911f423ecc2fe84251f510696266808d0c8a024404780930b7607040da860713ca3ec47d18f23059a0b0c53a8fa71f4a3ecc0d0c72912d22b3c16f8a38803f2634048808f012617142de886d040e07040da8fa31e46007c7998fb31f4217f47d4978f0a6d06660ce864503320674af08207099e21b417c90510c662634048808f012607040da81bf032e375c23b8fa3000e127400f86cf027248dc7d98a770cee29c20ccc19d2bc225cc49a81c11bae25f40cc8645132906760ce897312ee24d40d28979034e26540cc81a112f9069e048808f148a134c0da81c1040a081c7d6847b1f5e12ac20c8ece834b06943238994834b023c04984b1292e0b7ca7c86c2833b56540cb819d0272063c4f1854310d65e3c4f6419d8122023c04981a1142a253c4f48f1f044e200411b87d7292e06720d0d78f299e50f40df81c3037217148f68f22833b191c3208aaa83331bd47854197811e024c48b890512223c7c40087d70552525c494863d125d0646a4b96e70f8d063ea658f1e830f2674500809101265222052c0d904ba061c06c84a3014a193c0ae8bc517362f6c37f923b1192231c3fe87f10a8e1bfc5dc8bad24625f0c7bd834f13aa08545618f0d0f95061e4c880a50bca28da052c637014a03640ae8bdc814b18dc05280d92f962e340c3855d17d1061ea328ba2814b057406c8bdb17fa08f41d383b50149060e1d383b5287a2f8a0acc4a705d6561a06cd1b1121e0e9ca1e8719298e574c37e89252031035e18595af164e04e46aa409d82b2001204dc09b013a035c06c9410817302e462f418187264c320bfd113241105f61d3926a82f756bc00541739dd6574c005854b000905c663d95af1aa905be1ee902282d313f458297f10a61056692c802a82af063c2e241558b360784a47414f8d36039c39e82c70d99050e27a88dc80c7018c9e0413fa3fe533c27a943d0e8e491a098c1390a2104b625986f52a0247ac3ad8ca282570474325812b1646190408e412b8016043c095823707f2482c09a83a70766147c58f412b82320472094c13512e1049ebd994c2823b2c9c005811d164646c456a40319dde00c208ecb2700160474093803d045a232c917955a824f232c91d87210dfa2c941318629163e1504087411d91be2c9a053c0a7207d046608786f70c6a2b84904968102320e9ca1e8ad882330eccb40863515c1043e0878505023218f40574119823a2d140878118823b002c2f2801d168e4e8456b410f801604745a28a0d023a2d1449e810f1682175408e8b450036086c59d83a7024e0a2459e4127823a2d1448d94c9139e2d1a092c641015d04765958ad705be002c7738b1d168e2b5c5958a73046e02e208ac57b2c4d043e0878641022904663238504822b02bc00e8b47021e2b5c59586472c661412087c00b168a2834ae9885b1dd608b409a803d29c22d3c0878b2c8227453401e410f95ae18f428282df0dee48f4aa888b3069a50bcb638b46821b15242a1800e816f48f44758811249e1fd41ad928b06fa0b8c05b4109912a17fa083d1af202d040687495b681ef1bfcae340f386762e7a077c0d7155d03ae49589d681d30cdc12a40df808a32b2010c6a1004103368148456819750f45a740c9940a0a048df40c786aa22a2062c6ff06b61d6205cc0b9015d030e4db8c068183363416f8bd28173190437b80b90c56236c13040b98c7a141437b8d8d059e28ca05ac0af19be19048238cdc815f02d432380ae816b02d470340af9b0e02bc69e40b785e6435c79e9225244612440e79652816b532470440af8a0a38241aa8bcd05be4c4c19188130cee232c70092fb0c6a381a054c75b108a223cb0f83b10b8d029e2e4867711d6) (ReplayFast.packedGroup 6 0x256a008c0030026004456392fb11921f4c013802f12b5009e008863d15510046009800301220254047801111422294465884710de4bec91d872115661b5c37e898d004e298431291d1159e2a2ca3b8b071549009e001862904c629642a08a768023004c01b898d0022009c03740118006004c01c8acf25f623243fe80108073000c0098037131a00e436a86dd247623243fe86250332024c559973913e100e604a80930cb100de04a80931e59004e01c8003094648ec39086fd131a0234009871920ae252c6c5831d2249004e00184a324761bf44c680ab04b2000c91d86fd006e000c251830d002602f40488095011e024c7d190b92152058490d830f04a242d485b90bb172a1f0a055c00309461c4411180ab016203841b48cb2816306bc11182971ede00d4bb083348157088c14c8003094648ec37e898d061a02c405f80bb017a024404a80e506d21aaca3680ab215a387c83282770a524352055d21b214a426a01bc003094648ec37e898d0b421c440d7880d025e5f8401b850107f61822046c08d139d0206001803925f500ee37f8039007501be3158ab2807748ec00140399196237c0014027800602540499008803f1d5c00140118122024c4fc94e51461000e0c3801f0005001e09c85708007000c0038339012202540478fdf0376432a001c0070006024404a808f06de00440138a0713520d6c01c40278006001c008836f01220254047802713b20d3c01cd0d103763f9a013c003000e00441b7809506aa3b2404880932a110046048809513be28e451189af06c24be4401880510de23cca3992571a8e2872003c091000e15dc01380110072277c4d792f926223da201cc0070aee009c008800306de1f04048803b005626a41ad960b219207d419e89108023009c00180070aee02440cc8011127e24d44ff818f03e204d401c4011800603fc01380111e66000c00387c10aee024403788110c8e00ec4fc82df06f656841a6891106761c2c86182292f0101be048808f01261f4c3fe949729ca191c4fc4027800628e44b48a07011e024c3238acf292e1f443ca8f1f1349004600180070f82024404980111472281c09e836f13b20d3c85940118006001c3e080910126004409189df0122024c1b789af06c242ca008c003000e1f040488093002204f41b789a906b642ca008c5770122024c55183550e021c0c859836f03de0dcc16890b121520c8470f9060800f023c04980070022009c0dd8fce8077024c0488aa30e0202aa01cc091012625544a1893f12d207d455189050e0603cc49d402f811e024c56094971459009e00381bb000e004401387090006023c049802f1f960dbc0f381b110aa3f243b08532805f00ec017803880770d6c1b089de807326bc1aa89a8805f023c04981a8804f000c04780930376009c01c8fcb035200ba01cc08f012606a41b74027940e28e404780931fa22e147e5834f03522762008c0070022009c2b58709145100be3948a39140e0d3c4ec4011800e06ec001803b002200bc323806f000e43d40478fed1ffe3fe40d284b709661aec7ed9781058640cc012864b0c6a21548768445147d00be008866100763ccc003808f0926041401c862d131a110c0174039811e3ffc79980f50102137c01c84e68103023c3198425005e2632008c0070022020432380e701eb000c03781ab1e0a065c31f8633131a19dc0ca40e790aa198401d80e72d3e547c83540e790aa2af438498248103191c04080110cc2001c0739781206608a442a906a81cf000c03790f5011e039c2d48fd91fd61aec0d240e7811e3f5c0d08fe8810306ec0034011800e06ec003808f0006004401d8081036a3ef2040c03b011e16ac7fe403981a25a7c8764007800e00ec003808105320a6c07280392add020600380030122023c33080811f623aec87180e7020a43843238963218e1aec07a4081800e3ccc0408091011e040c0828f9f1d623ebc2d580e6820b124c780846f020a191427041038122023c081862d0c8a07044c695031f423ecc2fe8fa88207124c780907f0c66069a040c091011e02047d68eb901ce040c0e090a2820702442d590de81cf000c0734081800e1984001808101ff01bc31c8a930de6039a040c0810c8e03d6a4f8196810316b425980f5010228e4507857b2d3e287207ac94912d25a7c2bd89508103023c049819080df0244047809301fd001e04880931db242fc037808101ea001c85d40ff94462a940158955153a5394a4a9496800f024c0488eb70006001c07340f588de124c0998666800f3b640488093000d039e048809314462a94a84802a8103024c04890c1000602045528a970cfe02ae31a898c810302440498ed901ea001c85d406f8122024c85f866d1db2000c04880930382427c00885ad21761b1478040118122023c0498a23154a00ac4aa902b29ca1c04400898d0fae18b4a4b8a9c800f16b40e0909e8007023404880930e0e01bca538003000e40bc8cb97bb1ece020485f80111f3a0ca40c5909f2ade3b6404880930d263c044b190bb215e16b4511895505be2a72008c36b0021020632f909880230234073830d0122024c76c90b10cd603fc0818321063e22e2003c011246e000c03780071db2529c383808d0b7260ec09e808120f20c049024081a29202040558450827b024c0488123867242c2008c00300de))))) (q (q (q (ReplayFast.packedGroup 6 0x548c6c797ed0c52036480381868043060c31e923b0dfa4bec0c7802103163a4a010c183023a1c8497d862f27fa176c348960903222d6c0b18195033205a426990e7148a00840cb41999492582434885db27fa60c4a5d85370802134c5228197a6025e44370419589fe0e6cc18419189ea533c7668b5513660e820c7c18f023a62640c1863d0e4248ec37e86d925f618bc7498ea1194a372441f8c08831f060c0c786310315063e0c1811d0c7a1c8497d80af0a8215347278b75299e50f4c198a3d0301062e91d86fd25f632948d88c088307047431e872124761be436a943b2e0219242ca8f4120da00748738cc10a9a13a4510411d8e421bc408e81830316044c116818f0a8e215c002418f823a062c91d86fd25f6063c08e81830316044c11692fb0de218a442b8c60831f18ec708418b8e4248ec37e92fb030e151c0c5862f18120364749418b815e03645ea41879d0a036460041838e4248ec37e92fb0e32548c3178d8e823b1c8431e811d0306003c2a09100830718f439092fb0a7a151c3248f7882f71c64c0180d917d105c691d86fd0e421ba4586411d8e421c6427a81710a96492c28c811d1f2a002a0b8c63d24761bf466c86311cfd018e11080630b12146a0b0c547206102de05b800f1b421c3c63d904302c239646aa923d05ea56bcabd88b3046e3934321863d1bc6397425b8ca282c30584821923d11661c3c1a684411cba02dc0078da118f605c411b8e4d0c8651fc6f141619b42410cb6c8c7b0c6218f460389bb1c9902de9a7866d285e0d346d080b70d2621fc72e40b79b4231ec82180b71c9a18f4b6c40b79cb2172c6aa86b511ad000e00180b68297000c9e9413f80063b5a09ec0032ca500b6001802c8267000c950412f80061df2091c0030f05043e001874a820b000c940410380064a0a07fc37b1b19032662796a2806f12ccac688bd006e19b43eb822d019103d6c278c0681e708dc8c240e78e4e02ee32380ba81af19045af40bd8e0e48b4a178595269e0c8402e85bc817702f46428081017638dc1d980e70d5e2d8406b82f51ab9039e05e804b190a020405d8e37076633ec17980d7166e2d8206bc5432d2d02fe29d8d00817b02fc05d804b017a035c5c382df009602041d996d32d02038631a8c8281af020402580bd0766035c0708891112621743f7959515b6150c09c90250a1d038604083b32d0218d45fa40d781020ecca4e804a817b31bc05e8be2817f02ec040804b1b2e30fc5de83b3046e5a1c44987ef077226fc66340bd85be22ac40b881124a902ee91683390102101402580b18c6a04fa055c2f5226102568b18c84812732145fb91b11cdd024612f91be8103012c0408091015602543218bf91ce2357c11b82f50125025604880ab0c8602c48d8809481632fcc5d780b105ea243c92195d30a121fe45f140b197b2060c48740ab810237c400e97cb0c5637aa04ac6372f9639b2049d67b0c6e301a048c08118a6321c04886fd0c6e320a048c081298e321a040c64b1dcd012e02580811cf9012e0258df30c6e5f2c73b404b810239f402595d2811f00f44d68bc90035020664486411ce658a431a808119fd023609c844a80970234739804b16ca1534047404b811a39cc025808f8c8239f2025c08d1ce62a342a0804b1c75023620285e5011a2d94b90854d0a9238ec73e8e6b0c6a1c24a6784f5287a325cb14814311c20f14bb8408d811e023467f408f866e023c3918e7c811f2a342a08e3b01d2052a046cc89011a322431a8081810239dc71d8a7f11261fbc527408d811a39f2040c0811cfa3224046d1b117f502063258c891be60ecc905823717f501e61cd83a30c4501be826803c80773a6c4958e82805f00bc59a403985ea1bdc927922f22a200de259821b074e4c9c65b9590805f00dc5bd802f16f218f4572800b22e22dca01bc02f16f2002c01b8ae518ee0b7c152811c806f2b940178b7900161bdc3158d6d180d00be08e800b006e00bc5a585d500722d640bd822d04360e9c31e8b7b2a0221143ad84fb007500e62ea802f1696002c37b817b045a086c1e883a7021e4044037402f8256002c01b808116f62b9416f812b005e2dfc01c800b0dee175404695af045a086c82683a700f253ec0d18b4e811b175400591072999020631e812b00162dcc63b92ff0fd618c4447950d180d01be31e8b7a807300e408e403b8c862d1201cc03b16e600e45bf800b00de02045bc8fc10d2a5222040cae500161bdc47b83470cda22dc5bd406f80722dfc495803b16e6002c572957d116618f45bd8b29238900ee005803b09ee5ba4572403b8bca002c37b87250fde31dc06b4039823a002c0178b7b0c7a00de63b95ae805f2b9400582df262629cc4078c7723965ca4013c62b180d007e001850b09e213bc9554011ae4a3182001c003003e232491d86fd131a18ac00840138b5e4712008c0270006007c46492fb00222acc8d889a48023009c001801f1192004c91d86fd131a1c840088cc901b22a4c29e854b0a8e29a44948a6d0039009e001801f1192004c91d86fd131a1c8497d801112d233244aa853d0a96151c4a7890514da251a009c0030102004c01d89a88027007c464800321a6007c46480110006024404989d912da089c116923b0e421bf44c68cc9138202942a389c5008e26d2008c0111dc2000c00888b52362) (q (ReplayFast.packedGroup 6 0x72037cd7d1af619c46bc401d818201ec6c4807b1a7e2f3c0378125003a01bc057823714e6191c16f8504803b01bc03d86410c6a007470840af80f6030462c40ada47a1c94475810280f702e40578199036601ec4dd8bd480f702bc0da8945036606c4379806f247a22f445988eb036e191c282807b0cee1afc81f8c6905c602b41af9291024506de37987250fde48f447587f30e0217241d490d72b6e0d6ca6992412516046c343868502da00b20dac0af137606ce0d8819918c22e04b5f88b300de191c9f4850483632edc05c80af137630ea0d7c13902cd0666773806e80f7172433b87010332259c2ff848300f50666240848d244d064616f9450819b19dc40b40898b960222060c63500dd02e6320806f817201bc05ac021094501be03780b9146e008405c406f8172008405c85d50bca030460a80b500de0692060cac5017302e462f40038dee5bcc00140b98172158405740b997a606bc2828a1b045a02e46c680cd1c2a009c6a240b99a8a02e470e801d0c562f4c0d785051b1a1bdc60381911c2a1c9445e95af10321d6c11680c10f8d06465e986f7035e14141438d42818302e470e80c113f61c4400e8bd3035e14146c68a550baa086ca6686e51bc6066437791c51bfa13ac2d78190818306bc2828bd3310e363205cc1af1b1a14143938bd3018229cc11b80b8804f1bdc45e88a30c2a009a0d7cbd318be18f40578237143506ae0d881af034a3934325801d16a2043400781a51c9a06ac3238e4a836306947268a6b0a7106be0d28b371c9906ae2ce870f1aa500f6120803c834b06ac01095d3298e06943158d82835700840d28d5709b106a63528446802b150400a41a792560c4c91d91b11bee369a0d2c02123d2068e2518cc9247627244e741998d5262042cc80d10331068626489930b82127c0e0847683331654c4090272c79053e34984d326020554176814e832f48c40cd82b72f8506562e485cd1d290646ad7908510b1013e0278d1c831f3a5c06f8d7b2df60c220c5cd71046e30da0c1c8db002505ee92594c72ba6374c6bf912481ff1cfc252873c819b086c16f86b902f6060c45b923d29f619b440894c30c56301c33b8643072a387407f8735069a24ac06641838dee410c1e88c5e82f7086c1d3818302f6062c36986f718da12c48e288b30ffa210cb4e843527fe0a04b9c8c368317060c0bd88b7030f19dc013418385be17540c1845b299a410c45b923d117a53ec46c866d102222cc3eb84b7090a219ca618a052d3e021421a8281054e012405b934f153e39a4aa887c728de0b042fb418385be060c82188b729f619b49a791bc8307086c16f8113030622dca7d866d237a530c4959551069a03320c1c21b074e175437b8c6d0962471445988432d3a10d438784f524b505ee16f817b1c625c9c37b8cb082f7086c1d382df080a1754a668e610dea22dca7d88d90cda129c25b886729865a7c74784351cfa50e493185772e7a5c520b9c1d9026505c60098fbe80831b2c3628040827b151c29d8e38816b02d460a4103a1ae3cf4248835b05e620643f7875f06f60df44df922301f2073c09e40a9987a02a40818da12b96004a056c7010cee1724447889b2a1a02b43004103ac5202a66628c3d05e602a46ce81031b3629f45dd410382e619046d040a982e2367c3158d9b0206360431a8da1198a1bfc0ae8d912476233c05484a28207190c0814173958a3312081c64b1b42366c0b98da3020618dc6ce410382e2367c66286ff2476231c8e588cf0eb62844a16872b207e0c4424180fd03b60d8c08191cd187905ce3258da11b36029450b89ce82e318c46ce86472f9636820b3d2430dbe0e6208ec19b137d044e1e48058807b417401e406f927a006a010d1e9002701bc0098021287a0e9ca6781351e8248ec36c86d525f6490c5108c9c80df004c0108f4125f6622c089822d00de216c630406f8e42153400980211e8248ec42d8c128043004c27a924b0a3204d40b940158a8e003a009c72124761bf497d871900260474009923b0dfa1c8497d80150042059c72a8c09273a15047498e110baa24f4037416782ce00860098721194a00842a280450015008600992fb18f90056010801325f6169c91d86fd0e421bc445e875b002a059c7528dbf157637246048ea12aa222dcc4691c502d619d40e6848501f6052a0b3d23b0db2490c00986d50e424bec022862b1b9a46c4510850917dd011619b8166802b0084022801325f61bc445e875b12660c340b88c4d134222d4aa888b70f8e471400a8675039a121407d83671016048a0b8c01325f62e4a009c0212476004c6fc895e802705ec3908719030e060c0098b0d1f7205c20c1c44f03065faa0c3c17b00421c8462b83770307058c8e992f080271c8406c818724761b6437888bd24861d6c0c180133119061e38c8186830704d406c923b0dfa1c8438c800f0a8a2da40b18183030f53cc3218dae830748ec37e8b691fca62320bdc0210e4248ec37e86d90e3205ec0c182e91b0a190c0b18377089e0824a794183a4761bf4010895f285e4d3c1a6866d0316060c378872522be554442d8805053a4fcc698417ba4761bf401087210db21b54378817b12be50bc1a6818b030e36d4aa88c02831748ec37e86f1171a55446224187a362060e4ab89ce82f71c64c018d8502f605a61f28a20823b) (ReplayFast.packedGroup 6 0x69404b83b3047a17b40528b83033630b2052c8ab02062f8204bcc6311562f5a04acc1711562e6a049d313011f0a74b9c4047802a02942518719011e024c0ae978b1d9a37a40234093803a005405483b30a820294047892b012605741ef84d51b2a24ac1b78cb52339024e37d86ff19a1023e00e8015007a00fc0d280a90a822e3c42e88d1296a1c7c668403f802a128c38c803f029a05140a4815d008f50f47aa8a951a724f6443b85e10e2640d4326403f9396005656280150ef6307a00ac01d011e069400a80a90a82350200ac16b034a00544c38c1f193a31cc1ad85412332552c47392791192234c2bb81cf09221ff440c970701f20ad40a5857b007a527c06d8c32802b05ac0d2803f0a8200546748e4f17ce354410285850fce1ff46e891c3053a5fd42df403f834a2ed4251864f007e232446388d30fce1ff43f888191ba244a40268303008e34545d08cba808f0df41bd80f9034a1bfc07b95130636072c15881971aa235cc023972311ce12440a5408f803a33040d28d40807f52d4c57403d807a190404a801d007e369c04780a91a562ef40dd8c3e811f00fc6d3803f287a533c61f8bbd074e04a2025cc5b003900fe01f804b01263202025c03f007a038401f803d0c8e3214073804b011e029c092408f807e0d5461740818ce222d203ec6f7015900fe01f9595007900fe01e863501b25adc06b803f0b4e020403e80b1018901f606b808f007e07d406c8081007a06647c68cf8807f0364040803d007e023c04b811719ea06643138cf900fa19dc4588815239607c4bd0872a812f02d401f80d90102025c06681b7149d033601e8e631cca18e404c8e66816b00fc047803d02c202d435c86390332033471940b5807a023c09e8633003a02d40918ce4816b04f40b080d7007e020405a803d0c4e38ca09ec161011e0364040813d1c6e38d404c8ce482c3023c04080c519e904f601f803d019a190408b412381ae04e42a18166819b035c05a808080fb00f40cc93e919f100fe03e803f0102036401e8123011e18d40664123836e408a066c0d9010233ec0668cf880fb036411b8081007e399c6bb82df19ea29cc03e4117811e33da086c2f306b61fa207ec549003903660498bf3007a020404b8bf5007e2fdc09280a706aa2eba05ac1b72da102c61238570810300f4025808f0102101404980b1007a012c0738a7b011e14e405a40d7807a035cb5b8ada818b0bcc1ad80c501b22d34abe87f3102223aca69922306f60df479e82b10afe16ac016850d022e217a06cc35b0dee5b6a062c35b14f2003c5ae96d102721f943f380cf2396204486b8f3d06f60df415f81cf092202ee07c813e816b012c05a80bb001e5a945ae40bb807a02ec062809316bd031601e804b0e0e020437b810d200502d601e870719ca2c2c2658cf4812f18d401e40958c9600f2049c6410079023eb14803c807f191c01ec1230de200f431e803f011e060c67b403f807e023e09e804b024633640d2403f827a012c01e8123034a1bfc281863d1902369c5f98d5905ea458c1a789c30f4a08d496f949b02da045c01f404785e60d6c669853d229627ac881972311ce04dc0fb849102e500f601e80b5024500f6091803d0126048ca648047024600f40258081011e30fc5c380d905be0c4cb35923b096237dc632871102b9023e09180472362012c09197cb17ea3324042c0210149011e091803d1b4e3204023804b010235645f982df010a33dc37f834f0eb102163888161034e398a023c03d02464bec46988191b4e2fcc16f93131ab100f6091803d1b5630fc49e8123143218ac023808f1b5200740d280a90a82012c846960f21260c4407e84ad096e076c159813e807b048c0428c8517ee00f4023808f003a069471b8541009621846ae403d824602540428cfb002623243f38c850baa00f4c40822d047e0c1417889c6810b02540918085012e08b442d8122812f048c315808f034a012c0b888c711a6472c40c809717ea5ca45d7409782460b7c98983111ab5021660d8b870026232446787d30eb602149ee822d0c56023c64181a50cee012a04ac1230dfe031402581a5011e08b404a809722c62e1a04ac123011e08b404a40c582460314b7287ff11da435c3368a05050260ac6ae40c582460314091835b13ea0b7c3158bf4825f1dc4097413da992048e64381231c4604f47388bf9046e480c80086dd026a442c1d383b529b238e203dc3b100f504f66af813d009636b45fc863d1cf2048c7118187096200743148c070cee1c040c8418797f218f473c8dad05be04f40258d5f1176471209ecbf90c7a39e46d682df0246388c3938081096239d4a7d4123837a048c7388bf9027a357c6d682df06aa061c19140f58cda19dc07a413d827a06f60df8e78827b2fe409e8e712d6e321a09ec1bd1cd2357c09e8c8701022a1c1eb8f8517f217cc6d6822d28fe233497f413d837a020473481bf1cf212dc09e804b0e1e39d45fc8dad2aa256341e79270837f321c5fc86310c7a301c4dd8e70837b012c54389ce83770ecc4f941b9896200720dbc35b0fca1f9c8e588111e7a3e0c1be41b5876601ea0d9d727003906c61d9801c833333dc31c8cfa820b03e408240ad836e02b2092c64b003903665c380d91901048e64396b717f103065f8807a817303e40e78104815f104c00e407b8c92))) (q (ReplayFast.packedGroup 6 0x8764dd81730306113cc4f4217a0ce001410b803d032e010c31e8011034a068c17b8631042a1c142e491130cc6069cb5f872523c621f440284ed1ef6066c2ab85a300a2129c8f687f92496032c2d84217832e3dcc021407f846e4bfc3f587e511461e5417a807e832f065c31e8011043a0bd410b93cd01c1085e0cb821d0c7a444c318821520ce1ae410f806702e205cc38282f5042e56bc91e8725309627843f9880503ee07d40f983192386182c9cc87de843f0bd488985cd050e1c3c763421d8c7a444c10e4197834a048c10f819684430bd41798106843f4dd4083421d8346069406c9893034d085e06c95d901c106ee0e08237038d06b631e80dd00210666257801c832f18f4008416d8022080c9c3412983aa070441781ba815b06b401e40598c620852021c16d033201640cb82df0086622445a40438332010c0568355025100ee31582148023004401d40478022011a07ac01101e900ce008803280df0044037418f8022063a027c011009d062e008818a816f004405b40278022009a017c011005d01c600880708047004401140678022019a02ac01100a9016e008805a80af004402b42158022301a109c0112ee9084600896fa841b0044c3c420b80221cd2104c0111fc1080e00889268403004435a41ff802247d20fec01114b907e6008976e83df004484441ed80225d7a0f5c0112eb507a6008975883cf00444cf41e5802226620f1c01113a10786008896083bf004456541dd802228d20edc0111a6507660088db083af00446e141d5802238820e8c01119c5071e0088bde8383004463641bf8022364a0dec0111c5d06ee0088e26836f004452f41a78022312a0d2c011186d068e0088c248337004463d4199802237020cbc0111d5106560088cce830f0044678418380222fb20bdc011181905ce0088bfe82e300445e1416d8022302a0b4c011181d0586008896482bb00447464159802234220a7c0111b8905260088eac828f00447184141802235f209ec0111a4504b60088e60825300446bc412580223532091c0111765045e0088d7a820f004465f41038022355207fc011140503de00889fc81cf004465840e180222e9a06dc0111a4103660088b90815b0044755408580223972040c6950079010e02180598c7a0202021c0111816370445a8d7905ea010c9018cdb046e016401d4081802235e445a8c0b007608dc97f922f17a222d202cc0111af2020402c834d1d1622d437b8c0b0c7a3aa416f923d1022568401783370e224c2407f82568103004445a86f70c7a302c4c58ea880b322d40218011116a56bc605863d046e00ea021c0110dee3aa4aa88c0a807f00446068c0b0ce2303a010c0111962020406f4015878e0162009c59f00790046008801300420052009c0130c86004401f802102f500fe00880850022004c321803f015a30cc4c4804301b2273c64e40d980262e2c3788a56815b004432180130de2493c010922f048e44a201fc011002634bc123801312de310a00dc6e501590046010803f002224f4321801a81af04bc0514011834a035ca6495d30c86004206bc1a50026532464e40cd91f600f2062d883007902fea76803c817b10d405ac56d007902c6480803c81570b6c48a408595ba5352009c08501565afcb6f890f2992531c46483a70dfe004c0d1943d1632151467940ab8156492cb7581a507a902b607489c68157140c2f2803f8de248f401088c9034a1c8491d92fb007e1b5436c86ff1a2a05a461340a581d20502047c0bf0039017e1d7801c807736e464d803b1c2635c437b80ac807735c402f87271e8200ea02fc05f005e3a0c64d82f51b72023c01e95a31c9a02943fc801d0a9207d488992412bca0d347c0405f9562273c047805f0156492c01e8e831562393438784ed088245140f785770c92396c0589423086a12740ac886881631c3c220981f243e03a419740ab9ae2326c8898e950e1e301402f80ab0c620654603408f9b72326c889808f0b3e35c4056834d2921023e74d808f1ae102b617a91eb2b5e542c3ca8345053a301201dce9b0b4e00ec3878f172b86326c6dc8ab1180a55445d48e971d2a50ec0a78e50814b02b45b980bd299e0292056cc051b720314047911319363a6c39282f52b5e2014056814723d502b6388834d015a393405a8e9715a202c2062cdb91a26444c64d80c3a47a1c94ad78811100a066a047c727180a444c64d872505ea56bc4028db91c26023c8f540bd826a25bc64d40b5980a02d47a08e82816b326cabe88111b721f1c0fa924b16e502b60b58c051c52317440c8db9069e344c388835306a20d348898aad0e7a19b40588e970f8e563405684b50952052a058d1130882491474a8d17018502b616f812c80bf301474b805f1ae1029e4fb803c814b39344178c9a80bf36e464d911305be5544c25834d1a264c2433696b880bb2cdc325934f0b2a47fc38380bd0b7a017402f908e812f0b14219801c812b4dac9864073846e041a030c92b0079011e6bd802b1a662ecc16f82370bd65682019c18f0066018433796b71d290056a1e80150be2006a01fc1a525f6501200dc6f12ba2005425185d500361bc481c801d0a8206946ef4015807e005400e804700e6025c0ae85411a4a0254ae74097834a306467993a1173901ce0ae80730dfe48ec4698819118e472c46487fd1116) (q (ReplayFast.packedGroup 6 0x144a1e8f41019615dc04a82f104d6490c13181a5034e1b545264051a49600bca679113002204d427a80eb043a0144065857701a603f40cc927081d707044b78124819713d40c0961080a3004410e80cb02ca034c02880ea81a7034c0b9416589be082c8c34157854e085207ac01101fe07bc3dc81e681d7036406ec96f0245034e008800513e600aa056c0ad02c903460fa8f9680a300c4889805101ce07040cc88bd24e221142bb857b017a119201ac3310021009638880610b32175410d80d101a6081c283822b0cd237b4012803501d6055a00bc0f503821bcc06f80d903ca0b7c46c96bf249e219c459888d03420854af583f324d6037445b94fb18d200140cd83a707560edc22e82310cf212d403085170ba6005a0d0c0f50382037c06c96bf11661bcc46c889d05be068482a80048343018466495a5008503d607a81a084bb1c3410a41a18de6037c0aac0d901ce295c0d340f5834e036402485950de6037c12e88b6818b036402480df03ce03d42bb80c520861c3c39d873f0cda0b540d081a72e3a055207ac03b01b2012406f80c5208603d402182131a8503d6030828f2086036407a8435298619b445b81a681eb479403040c581b23d04024407b81b2039c46c879508b601ec31e80f500220acc0d2804303d65b342348349086a0312159c63d034a004445e888f11b21e548e581a7018e179a158d4ab00210ab6462801081eb0ac40d340d7a086066c46c879523960aa406b80e701ea068c0b1cf3d0aee07dc156803c81eb0014461888311b2472c07a8577151200bc0fb816325e20854380872f05630d540d240f5800a0ac47fd82b281af00140cd90431186220c22d80310026037c10c80d701ea0ac40d142b3a4fe0302158c1f729750aa60cd901900be216207ad04311b21e548e580f50086595415480e6855b067c7bd81a481eb410c46c8795034a470c14091cb055a039c07a90d6855b410c46c8795055306940408f7a854f49ac008421984320012152c02f006256a40d3821901ad0a0e02f828285470a748f5429b8536004214fc0dd0429086610c80de85375afc45996b701be069c31b826f23890a660d1835b034d0a5e33b8214837707040dd8304852b00443158643042a06e465e42919bca085208ac57b20be045474f843507f900de01b80108517038406d828b02b10a3e27680b68517065401b81d08513082ca7d40b7816e060a141c23924c5082637988c310ba10e494782890506082404292410b561072144c6f30cde4c9c10a863704390a1609680a9010a000c0c34229893e08a2133c4df0416099c8c74283aa62021213bc139005614fc0b342758292053c0fc9550818b067c06242738c56008a135c0e702d2051c10e89708043008401f823704d509c64b780fe84df037c0dc81c084db1274114426b8086008401f82a500dd099e8ca8559219909962bb80b484c7098410e8a2084c30704b5b81c680f7070431e807b002105fe010817e84bf18a4008425d8cda5b243a0425ba4d6085212bc32900e9007620d801c84ab12b400e4253881a0072128c4bb0039093e205801c8497104400e407780ee0072124c4170039090e2a1801c848312dc00e423f8812007211ec419003908e629d801c8453155422a403d8ade00f2113c573007908962ba803c8447163401e41f789fa00f20d4c0e5035106ae0d58e4e838713e41d240d7805e3feca5640cd8aee15ec066404981ae01240fb81c3042f240c01e41f781be444c82183d70baa5334a2a81a704e61b8a0e1c0df000a48f445981c3003a51fc0d341c3842a03043fc819b09da0694927888d01be00140f3950d2d0208e411883a7075a070c7fd80a520f6068a0e1c1a50ff2066c91e88b311b2219c0f289530af2069c8e28c69094e12f423a85d32cc5035e31b8049309a0a0406f8005003a12dc0d382df28fe53ec459911320861f4cc248a808093085c06f80430cde085433a867304260694002845b03ca069c16f81c320861c948eb8f0910320124aa887c706a607dc06b41c381be069c16f87f9003a12dc0e194fa842f084c02180df034a05fc00290cf0022085c82188d9118626dc3ca889d110608541c086290aee007480c926e842f1fe400e84b72b221af4368844d1165064638882130086037c0e08f41000a12cc8678011032200f427b8a292d7a137c762958d034d064606f91dd113e22cc0c886c082ff010c0d2817f0086084c3158216843312cc0e041c38c56444a0d6c62b0021064616f81a682ff193c01080e701be08543808191034d05f601881691ee205c2060c64300210146b748010808308dc40b866d309e0a048df8091202a1f52018c6470c62085431e8011006206d493540318c62085431e801102fe05f4060805103ce0104934803082ff0304028863d002218c410a81ad03de08dc0208123030605fc09a81c324b211ec3f583a7043105fe31e80110c62085488b863d02fd06b631881ad0429030631e80110c620854060821f838226ec0e340c18c7a004431880c1042908761d8801c842f433c008407f808600440b080ff00fe079a0cbc39d080503be1ce964280a3191c0cb80431ee6065c0218051032e010c2d181970086198c21a832f0c9200f410b863d00222894318821520ce129c26b91ed0e1e1374839914501de15dc37585e3043a14741ec81450b1d) (ReplayFast.packedGroup 6 0x169c0d381c10026035c27580b4804f00942d3904300aa009c0e0819b05520a0c02f84eb002602f4993402780c2010c0b6802b208600942d3872700aa00c410580610086018c03b8027030501de46c8795117a2114141823900be5b2caf494fd264e11ac42c81cf01da15dc09d8435086e162c2758873044a1dc40cf98510141018e82181d5047201dc45e875b049a00ea030c02b05ea00942d380310416410c927922f117a1d6c02a80610252075492192ff005e08e409a822d00ee018c09340778022080c36d4063804a169c018820b208608e493885770e1e086c1d394f510b2056c27594dd0eba3daa030c02500aa00ac01c80250062410c02a8203264e40b43264055805600c406f86f711b21e5402a80598e1e029c009819f15420d3439f4055804a00c406f802b05ea490c09a86f71186220c46c8795249e48e40eb9203037a00240428283054a015432180110466410406d81ff2386612c4f082091c550156015803101be0bd49e680c0804b00c401281df139e0572012c025008600ac02a800502e60164013801080ab00ac021808300ee071c1f4896f108a002409a806108721bdc147805528f208140cf81c5013e018a03bc08300c2010c01582870dee0fa4abe948917521c943eb88a310220d343f7807723ba195c0db81bf08760d44a4b87c72fbe17da041c1a700c2010c0e084390056084c06c80310ff6068c38886a92132020c8218ec3032208a41368077163620da041d4df2aa20d3403b407f8012003a03bc66d0cde097439e4059800a279c0b940178062005c0d34025804a00ac01881a7002e004406c82df0c8609bca7d80092085009601582f5004a05cc0ec8059002208dc53e80911bce085202cc17305be1bdc01886430511009603b802500fe06fa012c07701060b7cc4086f7005625bcad7984b026a08b43218059004a0742041c1c700ff5c0c1f4875b0d7a01e632181b880ef00ac17a80111992085453e821f24d625bc4ba83a7026a147c0c14075a0460042031d1e506ba119a015c1a50dee00c403188bd0eb6045c09181db005657ac0924063834a1bdc0918031022e016e4c581da80b30b7c0d9405184be0852024c3b512ea4c9c8168214808f092c8844033846e06b2010c2f30e0616d2004c009045a011c03a801109ea018c389829e803b05ec12081728013492ca6796ab0066011c19f943d00ea00740178009094e004402d84f5026a008404a8f4103f20dbc326911f23021c4c108823d11ba3d2c13d81891b75008612080fd0422448a00ec04700ea0044a1e83a700b1002627a807907b2492c00e805b001247bc73d40098066492c023833f00b601d400e807909ea0f64028802f002200847a08f051f1201248728f29001205e49d5901a804300440fc836f223e1934011821100ee09fc08882d728ae0bbc8c182c3309e008203bcf330c2201fc8ae4051805e1ae401884d701160cfc0fc836f223e3d2c36586c500ee459c13f91830c623ccc10a915d053a54e4028944880f3007402d807909be011c03a801100b6020c10e826080f300740238075002200cca1e8f41272a01e407381a705320364925833f06de5ac4bbe911f0d96084203cc075287a0e9ca678135008e0044379911880b349ac02c401da49601e400e407f808623a40f44079808e00cc19f91210066011c19f807f1e8200cc023833f00fe01d4008802f00b60126024817302e2019c07e83e6809300c411b8048803b011c925802f00ea016c01984f5003a533c7168087028a509c03c401d848e01d4023924b005e0044379805b0066027404a80fd01624e1c0ab80cb0bea068c06c81a505ee5afc39288c32c2649c49058833100a211c150801d08ca5cd41a540b183a207040b781c6813b01d4023801100b6087407540838c62055a03ad4cf287a17c403a4079867e01e203fc36f03f245fa03ac075249618f48a68047005e016c019833f00fe3d041b781f9210637648c0818d02ea43e203fc4df041601e6843919302ee05d47a9818d21f901d601980d51f0e044c03c924b0242016c02380332ef24eaca1380e30b2e02c403a863d04cd01e601980472d19016e31b864309ea145c0238215074e0a9c023d4cf0c821c24019864b2b2a050ca1e818109ea145c01987092b2a050c32580470a664eac07186352775011e19680330e1256540a1864b0f1100ce0198641008d01468b48168808f3b34a678145006604d4a1e83c919da09c40f34033ac52533c09a871709ea00440a2814d00a2011c02185cb00f200cca1e8f41074e0f14404962511261fbc3bf821500b601cc92c812280670044a678135028a053402880470086172c925802f006601fc8898005034a069c06880e680ff4b740b98171024642440b4407982c24b740f34047889226acbd7816103ce0e9c4b8403380a21fe4a67814d028a492c38b84f5006200cc22489b1135500ce01887f9005e444c00881350086172c03f8079042a00cc0c780830caa011c10940839142227c91788b30106027203cc25924be05342ee891f03862bec03c408384821af2028d4cf029a0514008813509ea0144a1e83c1074e03d404182fd135603742ef825a808f25bc02340dd802218dc10a805b00e6037202dc04301b207ac02d90ce80a31c5c0c28050819725c406e409582e625c40024051a99e444c00881350e2e)))) (q (q (ReplayFast.packedGroup 6 0x228444f8011245e226445992ff045e190c35f86bd2c9e0b8412a814f25262732011c043002e007c01f8015003a005c0b4817101b22c5c02b81f72afa194c475843504ca1cc200ec103002e007c00a8123003a01bc4a681da803b048c0ed81a500821bd40a082150cee22da00bc01500060c3400b81db034a00940b5810320861c9c09182df01ee069422d923d2aa2204445987c7039a00740c5862b0c86085463491c501f6090412a814a803b073445e87d72002475c155813b057203b40518367100e1dba00bc01f003a005c0628010803b56bc05b8003208608b4012801511b2227400e81dd02e208dc008862b042a1854021801b8baa086c1ed801a803b410c00a8003003a55441a6857d2611007600a9043247a204400180ab12de04ec00f80250e1e008c00e8011036249ac36d8215008a113a00ec8d90f2a48f445985e50c5608540138173003a328c126933527e5008e0b080a4802b007c08b801f01be56bc00f802301be0bd40bd8149004a021438780130dea000c116821100220cdc32196ff02ba00ac461896f10ba04d400a84a700ca49c40f885770326042c27381a90932010caf98742802b00540ef903d101200d41d3841d015a03a465440358c56190c00a83370be65eb402588ff04d2057a011c01f01be007c0eb8727010a045c038811705ea0674b9c95af02f61bd41514003806a007c0118285004607e400f8049006a00e4001805101b5000e00f80350442012401181f900721bdc001813d01c20b7cabd8043249e48f446c88bd1e1e3b0491788eb10ce1e543eb97292f0e08540e4805508b6013c1398115051a0c2a02ac049003e00d4110802303f200e4001813d0dee0384abd88d90f2a5e1c0cf9739050248f44759729042a22f4422804303a2015437c805905364ffc5b6825680b307440fb803d044e088c21a8159051622b400880370361000e0fc80390dee000c13a816880731bdc0eb8195029e1c0c01c829724ed015637b8c5d24ee201433693f3050228148b080108047012401a801f0046036c0eb805182f600ee37b80c28047012401a80230152061c1a7818305be1fec9dc828104020044502866d0645008e0118171006a008c0ca86f70e4a1fbc03a8023009200d4012803b0086004c3218051045a086c1d396ff29e6498c10b4051806a56bc024403b8dee236444e81710c2a08548b881ac804700d437b8049117a1f5c46c889d044201442768055004657ec10a862b002218dc0d893868047038414391bf0c2a00ec011405589da00d437b88bd0fae23643ca923d1166004c22d804300aa078c02c828129124fcc0e9835100b6038416f82351e12471445b80f101461214097405ba37e038202cd5af0dee0384011857d1409015602186f70e4a1fbc46c8795247a20441a79225238656dc0559551009a0a0499a984d0521014601a86f700921c943f788d90f2a004c028804f069e4f7c91291c32b6e47ac920942b0f465462028c049006a015410a81ad006a012437b8a0900a1015637b88d9113a1854028c0e100ce02049ef4049806a007c0ed81170092041c02886f702460154021923d244a22cc0c5862b2c9e085202ac12300aa010602081ac80ab048c012816b020e03dc11086f7042a29f40088643247a622445b94fb10220d5c1ac8679048209440a5838280a30b7c091404983b6041c0018140806b00d40d240398e06236493b87950cda19c4c158f93008500d60d381a3003e037c821834f2aa2036200fc031208600d402880490072039c002923d11b223ac3ca81a5003e068c68c8162803f00c406c80e7208648f440881a5000a0d54461885d033607947cb931301a207c407c81f305b200bcaef863d2032004415694fd098215fc0268231003d00e60288049007200d402a95af007200c40fc80510092410c46c879515424fccabe87f312de49048f5829d02d205cc0708d191a96534a02ad04311b21e54abe881105ea00c4ad78055025a024c0c14055a08604c4017896f026a410431e80d32b5e18f4008823312de04dc02688d90f2a0bd4018823924c621649e684ef02d207840be810f1f2e1e84a1540498092060c024819b0c7a004401a92bc8093014401a90430062015407381a506aa01640e084d30062039c0d283550c7a22f4156888f0aee0ac4b9e8049005d016601880e70c7a01ec2bb82ac80ab467c31e8011006200e402a92ff046e05a202ac0510072410c31e80110b4e1ae492c92ff027208dc39282f510322014bb693131ee25ce407c81c9055e0b9c84081fa807300d4091863d0071014682187250fde18f400881db034e4bfc11b817080734af400840358072040c0cd81830c7a00d2024c3551f2e034497481f12de2001201cc63d036a0042015c15d04720212013c031269e273c1cf866d2b26077a012c025005e02dc37b80311e1e045c02d8122804b0094008802f016e09dc09c96fd24b1009601780b70272190c5a7816680270024012801300560bd4821924f245e009c32181bb002100de1da80c0804b02dc0159043004a004c01b80550966009c45e88a3108a012401c804280935a9c21c83b52c1a014201cc0390092004201bc02b0026410c46c879500b1004e009820d0022190c0134013805600942d39043034e00c410c81c1117a211402a9327086a004cb53804301b2005c01b4013804a) (q (ReplayFast.packedGroup 6 0x5ca486b8cba802f002400e80370152332cb688009015204e401b80410fca1fb48e5885d0e564a74ad3857709d60092007c00d003600140078009003a06ac0208005002e013c59740178012001400e81ab035e007401b8041161e008456f400f801200dc02086f7009202a400b800f0482308403281f515b1005e00485c90006005c0798cf2801b004c00d8005001a090c11c8023005e012400e804116ce000c5ba402f80360034121801d006e01043938701000200bc5978ddb161e5bdc8a3803d06e900be000870103621724b4082931112094c0844023803a00dc0208005162a2dac001803b16f900360048013003a00dc0068e4b19de17240798bea801b0024054801d006e00340d585c900460b7c07997cd007233ca011c0090026091400bc00900062fba006c009015200ac00e80370082002c5a88ce906b6015c4ac400b8dee012a002c015002e002400680050e4e006c0208037003a004c005802f048631cc63c8603015e263a00bc009001a006c63a80410486002a006c0050e4e008c01b8013002a0154017836f22de00345c682df1941003600480050e4e00dc017802b06de3d74020800b002a008c01a801b000255a48d288f301de206400b837d008a2cfa002c0090036010400e800b001a00140018c9d18fa090c0d8804c801b0024009801d0b3a0104005802b002a00dc01a801b0046169c84581f500b200340cb803f1846278461a403f801a169c120803f1f3a5114273804680b3002400d801d193a023c63e404d80121b6c63e4023803a310c026800500063134011801318920054622829319c220aa011c009003a310c01180a8809b002400e8c430152008c00480a90082002c29f801d0db6310a01fc03528b21cfc3368577110100f61ad85b7207e083c47588ed0fce1fd4adb94d3009a08ec7e987b280772dc403e8b32805b56dc3f388110fca1fc48e594d3019e3cf486b835b02a6124415f837b01760df2012c0351e2600f2010c03b0255003601b80e501c60db401f4001803600dc00086770082004c00e8c23162a34440068019827206c40398ba4801b00246774001801a000433b80131891003600d80010cfe22d433b872700820064009800906b631e4121800d000a008406483e6801b002463c800d12ea06c46359263017d00860fa8024801b00740098c9880031a1433b86870e021bdc17980010b92003401a802d06b60084035805900b6534a016c02d000219dc00d81b105e6017c121805c80bf476c09c805d8082004c599402d801202a2006d3750003007400086770019000600e800105e619dc016922300ba0182016c35b05e61a1434387010bf2017c3ff87fd245e1fd440894d306fa4c0c016405f8e021a1c342800100d617e402f867700c20d6c37b82a3305501860098d6e80bf0bcc37b8305021a4cdcb6192d10fca073c16e87950ea6047c09981f5027e155c27692f900123542016c35b05e61bdc3ff87fd245e229c40895b702360df4016837a80bb1fcc3fa87e70ffa204c08e40018cee000400e800d802636da000c2f30cee1a1c380835b00ba01a4000800d01660c6c99b87f50476204c3db8a8506f5017633b803506b60bcc37b86850d0e1c0402c922329a617e402dc15100ba15dc02d8811117e13ac299405b86fa016c1bd405dac16599402dc1cb020901663af87f511e6204c397837d01720dea010c5c905e60d6c3808021062e164c0e787f70fea226c409860506f601b4082405785e623ac47688f30fce1fd440c83072f8e534a015c27d0055015613c802a80232c3c0088b0880a706c4b4b4051806604e426591db05e6340a027cf0f1a5d012e2e4923d197a49ac44b84a7074e2ad41f58096809306c4935402f805e30e462640479e42011c88740458bde1e6a001c05d0005010e08c800280835654001403f89a2000a01cd6d3000500deb148002806b1c2400140338e0e000a017cc11185100ae9168002804f090c07e800e804b0334b054023803606c200fc1b123b5007632080028037192c0014017802e006c7ad82492341006e11f824f1eb9005e8ce8f590496466a00ac6350005004e32380038012000a008c1b10db5000e00b8013000604b40a08c5d0fde004497f80e68023005c0098003029e0054096814702d254043ad80e7046e0044321801e8007006c00180152086007402180230246060c06c82f518ba5404921923d2b5e2064402888f027623ac06395db0055008e0018017038d00760018017038e007400880150ce2410c044401d802a410c0018017038e19c403c9590803705c4001c0030152005c0df86f5002a069c0ed95af046e0a52001c0150006006c00b82df31120d540f68125003a00dc02f401d85be62241aa86f7247a22cc098802f003a007e0dc91c4803b03fc052401b802a06940cd8db31bdd005e00a8017003a410c0aa801d003e005cabe8811004a3c3c01780230136009c00195af045a006a015c17101564cd4b9c4027803a008c00b801f0136000c0088027046e060c0b481711e1e55f41f4950b005e23ac4478795014a031c0d885e6804f56bc00e4025803a005c00a812d015237bc0c140238086007400b801500060c3400f8023050e05fc17a8025004e053c0198090804f009c2e581ac804f007400a8671050e014a012c2f500860a1c10a81fd0b9a185453e852d2b06) (ReplayFast.packedGroup 3 0x4002803700823334b528b30801704e412182f3003d0006004801d006e001400d80130016003c0008d11003233ba000c009001e002c0068013003600d400e8005000202a46db81b102de2f02000c2f3000200442e480f300a600245f540118012392c74c800309963a02000c0010051003e004800b0026006c00e8037008200145ab8b1516e206c48bc8ae280170024006801b003a00dc020800b0022002c00780010e4e006c00e80370082001400b8b2f1bb60dd404c803d228d005e02091910085002e007802b000a002c004800f0002003400e80050dee005c45b8be7000a003c000800d003a005c01b808d11d6))) (q (ReplayFast.packedGroup 2 0x90c028400b811e2da2003c0370082001400680010016007c5538b6f1a1a090c09c8007020200b200fc041000a00040d8801f02622c4200fc00b001a01f4002400b808200140008e931a36002c5bb40098012009a00cc00916a5005e0048cea8027002472440118012394a007c0091ca9003600a80090152) (q (ReplayFast.packedGroup 1 0x1c002800d0dee000c018807f002209040208019001246aa003c00d000200140038033000601040058b6f099639fa005c0370006000400281b10016) (ReplayFast.packedGroup 0 0xd801d002a001c0018001001e004c0068005006e01f400b40038002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38828 : (runProg 6 (evenMask 217) (s38828,get4 s38828 0) p38828).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H4_R1.H2 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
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
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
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
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1024 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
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
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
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
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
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
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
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
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2422 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2424 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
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
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2636 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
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
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2708 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2711 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2712 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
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
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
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
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2937 := (m.upC 56 0 [57, 24] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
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
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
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
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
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
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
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
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3907 := (m.poolC true [21] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3985 := (m.poolC true [11, 25] [2] 0 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3997 := (m.poolC true [11, 31] [2] 0 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4039 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4198 := (m.poolC true [21, 28] [2] 1 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4202 := (m.poolC true [21, 31] [2] 1 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4205 := (m.poolC true [21, 35] [2] 0 0 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4213 := (m.poolC true [21, 41] [2] 0 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4238 := (m.poolC true [21, 52] [2] 1 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4242 := (m.poolC true [21, 55] [2] 1 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4245 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4250 := (m.poolC true [21, 62] [2] 1 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4285 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4289 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4309 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4323 := (m.poolC true [26, 35] [4] 0 0 (by decide))
  have Z4329 := (m.poolC true [26, 41] [2] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4361 := (m.poolC true [26, 59] [2] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4410 := (m.poolC true [28, 55] [2] 1 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4413 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4421 := (m.poolC true [31, 35] [2] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4429 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4437 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4441 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4469 := (m.poolC true [35, 37] [2] 0 0 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4525 := (m.poolC true [37, 47] [2] 0 0 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4545 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4561 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4621 := (m.poolC true [44, 47] [2] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4638 := (m.poolC true [44, 55] [2] 1 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4661 := (m.poolC true [47, 55] [2] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4673 := (m.poolC true [49, 50] [2] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4685 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4705 := (m.poolC true [50, 62] [2] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4710 := (m.poolC true [52, 55] [2] 1 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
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
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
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
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6037 := (m.poolC false [5, 12] [57] 0 0 (by decide))
  have Z6053 := (m.poolC false [5, 20] [57] 0 0 (by decide))
  have Z6141 := (m.poolC false [9, 34] [57] 0 0 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6273 := (m.poolC false [12, 39] [57] 0 0 (by decide))
  have Z6281 := (m.poolC false [12, 46] [57] 0 0 (by decide))
  have Z6373 := (m.poolC false [17, 34] [57] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6433 := (m.poolC false [18, 43] [57] 0 0 (by decide))
  have Z6469 := (m.poolC false [20, 36] [57] 0 0 (by decide))
  have Z6473 := (m.poolC false [20, 39] [57] 0 0 (by decide))
  have Z6493 := (m.poolC false [23, 27] [57] 0 0 (by decide))
  have Z6577 := (m.poolC false [30, 36] [57] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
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
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 30, 34] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  intro h28 h30 h46 h54 h61 h64 h78 h84 h94 h107 h108 h116
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u14 := (R u78 Z652 78)
  have u20 := (R u84 Z970 84)
  have u43 := (R u107 Z2189 107)
  have u52 := (R u116 Z2666 116)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u126 (R u94 Z3199 94) 126)
  have u128 := (R u126 (R u94 Z3203 94) 126)
  have u122 := (R u126 (R u94 Z3206 94) 126)
  have u118 := (R u126 (R u94 Z3208 94) 126)
  have u110 := (R u126 (R u94 Z3209 94) 126)
  have u93 := (R u126 (R u94 (R u78 Z1536 78) 94) 126)
  have u96 := (R u126 (R u94 (R u78 Z1542 78) 94) 126)
  have u90 := (R u126 (R u94 (R u78 Z1545 78) 94) 126)
  have u86 := (R u126 (R u94 (R u78 Z1546 78) 94) 126)
  have good : Claims4 f s38828 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3594,Z7038,(R u1 Z3 1)⟩,⟨(R u78 Z788 78),(R Z4415 u93 93),(R u78 Z788 78),(R u78 Z788 78)⟩,⟨(R u107 Z1808 107),(R Z5297 u86 86),(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨(R Z2635 u52 52),Z5693,(R Z2635 u52 52),(R Z2635 u52 52)⟩⟩,⟨⟨(R Z166 u20 20),Z3761,(R Z7244 u108 108),(R Z166 u20 20)⟩,⟨Z1023,Z4638,Z1023,Z1023⟩,⟨(R u7 Z1984 7),(R Z5391 u90 90),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z2838,Z5840,Z2838,Z2838⟩⟩,⟨⟨(R u71 Z362 71),Z3967,Z7461,(R u71 Z362 71)⟩,⟨(R (R Z1282 u90 90) u93 93),(R Z4798 u90 90),(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,⟨(R u121 (R u107 Z2125 107) 121),Z5488,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨(R u57 Z3029 57),Z6750,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z573,(R Z4286 u90 90),(R (R Z7737 u28 28) u108 108),Z573⟩,⟨(R (R Z1631 u28 28) u64 64),(R (R Z5196 u86 86) u90 90),(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨(R Z2422 u43 43),(R Z5588 u96 96),(R Z2422 u43 43),(R Z2422 u43 43)⟩,⟨Z3386,Z6888,Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u65 Z20 65),Z3635,(R Z7097 u28 28),(R u65 Z20 65)⟩,⟨(R u65 Z847 65),(R Z4442 u96 96),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u116 Z1847 116),(R Z5323 u90 90),(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨Z2658,Z5715,Z2658,Z2658⟩⟩,⟨⟨(R Z268 u14 14),Z3805,Z7301,(R Z268 u14 14)⟩,⟨Z1082,Z4666,Z1082,Z1082⟩,⟨(R u71 Z2021 71),(R Z5409 u90 90),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z2863,Z5865,Z2863,Z2863⟩⟩,⟨⟨(R u65 Z415 65),Z4018,(R Z7526 u28 28),(R u65 Z415 65)⟩,⟨Z1373,(R Z4819 u93 93),Z1373,Z1373⟩,⟨(R u107 Z2226 107),Z5506,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R (R (R Z3097 u28 28) u52 52) u64 64),Z6788,(R (R (R Z3097 u28 28) u52 52) u64 64),(R (R (R Z3097 u28 28) u52 52) u64 64)⟩⟩,⟨⟨Z615,(R Z4309 u90 90),(R Z7778 u108 108),Z615⟩,⟨(R u65 Z1703 65),(R Z5216 u86 86),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u107 Z2444 107),(R Z5615 u96 96),(R u107 Z2444 107),(R u107 Z2444 107)⟩,⟨Z3445,Z6919,Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3670,(R (R Z7133 u28 28) u108 108),(R u1 Z37 1)⟩,⟨(R u84 Z906 84),Z4473,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1895,(R (R Z5345 u90 90) u96 96),Z1895,Z1895⟩,⟨(R u116 (R u84 Z2707 84) 116),Z5770,(R u116 (R u84 Z2707 84) 116),(R u116 (R u84 Z2707 84) 116)⟩⟩,⟨⟨(R u7 Z312 7),Z3837,Z7342,(R u7 Z312 7)⟩,⟨(R u7 Z1149 7),Z4711,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2053,(R Z5431 u96 96),Z2053,Z2053⟩,⟨(R (R Z2902 u54 54) u64 64),(R Z6433 u108 108),(R (R Z2902 u54 54) u64 64),(R (R Z2902 u54 54) u64 64)⟩⟩,⟨⟨(R u78 Z467 78),(R (R Z4202 u86 86) u96 96),(R Z7594 u28 28),(R u78 Z467 78)⟩,⟨Z1461,Z4845,Z1461,Z1461⟩,⟨Z2256,(R Z5528 u93 93),Z2256,Z2256⟩,⟨(R (R Z3261 u125 125) u128 128),(R Z6825 u108 108),(R (R Z3261 u125 125) u128 128),(R (R Z3261 u125 125) u128 128)⟩⟩,⟨⟨(R u94 (R u78 Z692 78) 94),Z4343,(R u94 (R u78 Z692 78) 94),(R u94 (R u78 Z692 78) 94)⟩,⟨Z1740,(R (R Z5244 u86 86) u96 96),Z1740,Z1740⟩,⟨(R (R Z2504 u110 110) u128 128),(R Z5648 u96 96),(R (R Z2504 u110 110) u128 128),(R (R Z2504 u110 110) u128 128)⟩,⟨Z3505,(R Z6955 u108 108),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3725,Z7176,(R u65 Z70 65)⟩,⟨(R u116 (R u84 Z1000 84) 116),Z4551,(R u116 (R u84 Z1000 84) 116),(R u116 (R u84 Z1000 84) 116)⟩,⟨Z1931,(R Z5362 u90 90),Z1931,Z1931⟩,⟨Z2764,Z5788,Z2764,Z2764⟩⟩,⟨⟨(R u71 Z330 71),Z3877,Z7389,(R u71 Z330 71)⟩,⟨Z1198,(R Z4779 u86 86),Z1198,Z1198⟩,⟨Z2078,Z5454,Z2078,Z2078⟩,⟨(R (R u57 Z2948 57) u61 61),(R Z6727 u108 108),(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩⟩,⟨⟨(R u107 Z526 107),(R Z4245 u86 86),Z7653,(R u107 Z526 107)⟩,⟨Z1566,Z4880,Z1566,Z1566⟩,⟨(R (R Z2319 u46 46) u61 61),(R Z5565 u93 93),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3341,Z6856,Z3341,Z3341⟩⟩,⟨⟨(R u71 Z739 71),(R (R Z4372 u93 93) u96 96),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1760,(R Z5267 u86 86),Z1760,Z1760⟩,⟨(R u121 Z2550 121),Z5669,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3548,(R Z6996 u28 28),Z3548,Z3548⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3610,(R Z7049 u108 108),(R u1 Z7 1)⟩,⟨Z802,(R Z4420 u93 93),Z802,Z802⟩,⟨Z1820,(R Z5306 u86 86),Z1820,Z1820⟩,⟨(R u116 Z2642 116),Z5697,(R u116 Z2642 116),(R u116 Z2642 116)⟩⟩,⟨⟨(R u84 Z187 84),Z3775,(R (R Z7253 u28 28) u108 108),(R u84 Z187 84)⟩,⟨Z1038,Z4646,Z1038,Z1038⟩,⟨(R u7 Z1992 7),(R Z5396 u90 90),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2848,Z5846,Z2848,Z2848⟩⟩,⟨⟨(R u71 Z366 71),(R Z3986 u90 90),Z7469,(R u71 Z366 71)⟩,⟨(R Z1312 u28 28),Z4803,(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨Z2151,Z5492,Z2151,Z2151⟩,⟨(R u121 (R u107 Z3047 107) 121),Z6757,(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩⟩,⟨⟨Z578,(R Z4292 u90 90),(R (R Z7744 u28 28) u108 108),Z578⟩,⟨(R u1 Z1666 1),(R (R Z5201 u86 86) u90 90),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R Z2426 u43 43),(R Z5593 u96 96),(R Z2426 u43 43),(R Z2426 u43 43)⟩,⟨Z3413,Z6892,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3644,Z7107,(R u65 Z25 65)⟩,⟨(R u65 Z854 65),(R Z4450 u96 96),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u116 Z1854 116),(R (R (R Z5327 u90 90) u93 93) u96 96),(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨(R u116 Z2695 116),Z5741,(R u116 Z2695 116),(R u116 Z2695 116)⟩⟩,⟨⟨(R Z272 u14 14),Z3822,Z7320,(R Z272 u14 14)⟩,⟨(R (R Z1101 u30 30) u54 54),Z4679,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z2033,(R Z5413 u90 90),Z2033,Z2033⟩,⟨Z2868,Z5869,Z2868,Z2868⟩⟩,⟨⟨(R u65 Z424 65),Z4027,(R Z7557 u108 108),(R u65 Z424 65)⟩,⟨Z1381,(R Z4825 u93 93),Z1381,Z1381⟩,⟨(R u107 Z2233 107),(R (R Z5511 u93 93) u96 96),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z3231,(R Z6796 u28 28),Z3231,Z3231⟩⟩,⟨⟨Z625,(R Z4315 u93 93),(R Z7799 u108 108),Z625⟩,⟨Z1714,(R Z5221 u86 86),Z1714,Z1714⟩,⟨Z2459,(R Z5627 u96 96),Z2459,Z2459⟩,⟨Z3469,Z6925,Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3689,Z7146,(R u1 Z41 1)⟩,⟨Z935,Z4486,Z935,Z935⟩,⟨Z1903,(R (R Z5349 u90 90) u96 96),Z1903,Z1903⟩,⟨(R u116 (R u84 Z2711 84) 116),Z5774,(R u116 (R u84 Z2711 84) 116),(R u116 (R u84 Z2711 84) 116)⟩⟩,⟨⟨(R u7 Z317 7),Z3859,(R Z7353 u28 28),(R u7 Z317 7)⟩,⟨(R u71 Z1165 71),Z4722,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2058,(R Z5436 u96 96),Z2058,Z2058⟩,⟨Z2914,Z6577,Z2914,Z2914⟩⟩,⟨⟨(R u78 Z479 78),(R Z4211 u86 86),(R Z7608 u108 108),(R u78 Z479 78)⟩,⟨(R (R Z1471 u30 30) u61 61),Z4849,(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨Z2260,(R Z5535 u93 93),Z2260,Z2260⟩,⟨Z3319,(R Z6835 u108 108),Z3319,Z3319⟩⟩,⟨⟨(R u7 Z707 7),Z4352,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1746,(R Z5250 u86 86),Z1746,Z1746⟩,⟨(R u57 Z2509 57),Z5655,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3521,(R Z6972 u28 28),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3735,(R Z7192 u28 28),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u116 (R u84 Z1006 84) 116),Z4567,(R u116 (R u84 Z1006 84) 116),(R u116 (R u84 Z1006 84) 116)⟩,⟨(R (R Z1949 u46 46) u54 54),(R Z5369 u90 90),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R (R Z2770 u118 118) u125 125),Z5821,(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩⟩,⟨⟨Z334,Z3881,(R Z7407 u108 108),Z334⟩,⟨(R Z1207 u20 20),(R (R Z4785 u90 90) u93 93),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨Z2082,Z5467,Z2082,Z2082⟩,⟨(R u121 Z2961 121),Z6734,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z540,(R Z4251 u86 86),(R Z7689 u28 28),Z540⟩,⟨Z1597,Z4884,Z1597,Z1597⟩,⟨Z2336,(R Z5569 u93 93),Z2336,Z2336⟩,⟨Z3355,Z6862,Z3355,Z3355⟩⟩,⟨⟨(R u71 Z746 71),(R Z4383 u93 93),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1764,(R Z5272 u86 86),Z1764,Z1764⟩,⟨(R (R Z2582 u52 52) u54 54),Z5681,(R (R Z2582 u52 52) u54 54),(R (R Z2582 u52 52) u54 54)⟩,⟨Z3566,Z7004,Z3566,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3615,Z7070,(R u1 Z12 1)⟩,⟨(R u1 Z817 1),(R Z4429 u96 96),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1827,(R (R Z5313 u90 90) u93 93),Z1827,Z1827⟩,⟨(R u116 Z2646 116),Z5701,(R u116 Z2646 116),(R u116 Z2646 116)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3782,(R Z7268 u108 108),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1047,Z4650,Z1047,Z1047⟩,⟨(R u7 Z1997 7),(R Z5400 u90 90),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z2852,Z5855,Z2852,Z2852⟩⟩,⟨⟨(R u71 Z370 71),(R Z3995 u93 93),(R Z7491 u28 28),(R u71 Z370 71)⟩,⟨Z1355,Z4808,Z1355,Z1355⟩,⟨(R Z2161 u46 46),Z5496,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R u121 Z3057 121),(R Z6769 u28 28),(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨Z589,(R Z4300 u90 90),(R (R Z7755 u28 28) u108 108),Z589⟩,⟨(R u1 Z1675 1),(R (R Z5206 u86 86) u90 90),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2430,(R Z5598 u96 96),Z2430,Z2430⟩,⟨Z3422,Z6896,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3651,Z7120,(R u65 Z29 65)⟩,⟨Z871,(R Z4459 u96 96),Z871,Z871⟩,⟨(R u116 Z1863 116),(R (R Z5333 u90 90) u93 93),(R u116 Z1863 116),(R u116 Z1863 116)⟩,⟨(R u116 (R u84 Z2699 84) 116),Z5752,(R u116 (R u84 Z2699 84) 116),(R u116 (R u84 Z2699 84) 116)⟩⟩,⟨⟨(R u7 Z302 7),Z3826,(R Z7333 u28 28),(R u7 Z302 7)⟩,⟨(R u7 Z1135 7),Z4688,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2042,(R Z5417 u90 90),Z2042,Z2042⟩,⟨Z2874,Z6037,Z2874,Z2874⟩⟩,⟨⟨(R u65 Z431 65),Z4042,Z7581,(R u65 Z431 65)⟩,⟨Z1391,(R Z4833 u96 96),Z1391,Z1391⟩,⟨(R (R u107 Z2237 107) u108 108),(R (R Z5516 u93 93) u96 96),(R (R u107 Z2237 107) u108 108),(R (R u107 Z2237 107) u108 108)⟩,⟨(R (R Z3235 u61 61) u64 64),(R Z6808 u28 28),(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨(R u78 Z679 78),(R Z4320 u96 96),(R Z7814 u108 108),(R u78 Z679 78)⟩,⟨Z1724,(R (R Z5228 u86 86) u93 93),Z1724,Z1724⟩,⟨(R (R Z2475 u46 46) u64 64),(R Z5636 u96 96),(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3475,Z6929,Z3475,Z3475⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3694,(R Z7154 u108 108),(R u1 Z45 1)⟩,⟨Z943,Z4494,Z943,Z943⟩,⟨Z1919,(R Z5353 u90 90),Z1919,Z1919⟩,⟨Z2735,Z5779,Z2735,Z2735⟩⟩,⟨⟨(R u71 Z321 71),Z3863,Z7364,(R u71 Z321 71)⟩,⟨(R u71 Z1172 71),Z4730,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2069,(R Z5442 u96 96),Z2069,Z2069⟩,⟨(R u57 Z2935 57),Z6716,(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨Z493,(R Z4223 u86 86),Z7617,Z493⟩,⟨Z1555,Z4862,Z1555,Z1555⟩,⟨(R Z2266 u43 43),(R Z5545 u93 93),(R Z2266 u43 43),(R Z2266 u43 43)⟩,⟨Z3326,(R Z6842 u28 28),Z3326,Z3326⟩⟩,⟨⟨(R u7 Z716 7),Z4361,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1752,(R Z5255 u86 86),Z1752,Z1752⟩,⟨(R u57 Z2522 57),Z5659,(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3527,Z6981,Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3750,Z7208,(R u71 (R u65 Z125 65) 71)⟩,⟨(R u84 Z1010 84),Z4579,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1957,(R Z5375 u90 90),Z1957,Z1957⟩,⟨Z2827,Z5826,Z2827,Z2827⟩⟩,⟨⟨(R u7 Z338 7),Z3885,(R Z7419 u108 108),(R u7 Z338 7)⟩,⟨Z1235,(R Z4789 u90 90),Z1235,Z1235⟩,⟨(R u57 Z2093 57),Z5471,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u62 (R u57 Z2966 57) 62),Z6740,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨Z550,(R (R Z4262 u90 90) u96 96),Z7705,Z550⟩,⟨(R (R Z1602 u93 93) u96 96),Z4891,(R (R Z1602 u93 93) u96 96),(R (R Z1602 u93 93) u96 96)⟩,⟨(R (R Z2345 u110 110) u125 125),(R Z5575 u93 93),(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,⟨Z3373,(R Z6870 u108 108),Z3373,Z3373⟩⟩,⟨⟨Z758,(R Z4399 u93 93),Z758,Z758⟩,⟨Z1788,(R Z5285 u86 86),Z1788,Z1788⟩,⟨(R u116 Z2602 116),Z5685,(R u116 Z2602 116),(R u116 Z2602 116)⟩,⟨Z3572,Z7017,Z3572,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3619,Z7081,(R u1 Z16 1)⟩,⟨(R u1 Z827 1),(R Z4437 u96 96),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1836,(R Z5317 u90 90),Z1836,Z1836⟩,⟨Z2652,Z5705,Z2652,Z2652⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3787,(R Z7283 u108 108),(R u71 (R u65 Z231 65) 71)⟩,⟨(R (R Z1073 u86 86) u93 93),Z4661,(R (R Z1073 u86 86) u93 93),(R (R Z1073 u86 86) u93 93)⟩,⟨(R u71 Z2013 71),(R Z5405 u90 90),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z2856,Z5861,Z2856,Z2856⟩⟩,⟨⟨(R u1 Z392 1),Z4002,Z7505,(R u1 Z392 1)⟩,⟨(R Z1364 u28 28),Z4812,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R (R (R Z2185 u108 108) u110 110) u122 122),Z5501,(R (R (R Z2185 u108 108) u110 110) u122 122),(R (R (R Z2185 u108 108) u110 110) u122 122)⟩,⟨Z3071,(R Z6783 u28 28),Z3071,Z3071⟩⟩,⟨⟨(R Z596 u108 108),(R Z4305 u90 90),(R (R Z7765 u28 28) u108 108),(R Z596 u108 108)⟩,⟨(R u65 Z1695 65),(R Z5210 u86 86),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2435,(R Z5610 u96 96),Z2435,Z2435⟩,⟨Z3428,Z6905,Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3661,(R Z7129 u28 28),(R u65 Z33 65)⟩,⟨Z883,(R Z4467 u96 96),Z883,Z883⟩,⟨Z1879,(R (R Z5339 u90 90) u93 93),Z1879,Z1879⟩,⟨(R u116 Z2703 116),Z5766,(R u116 Z2703 116),(R u116 Z2703 116)⟩⟩,⟨⟨(R u7 Z306 7),Z3830,Z7337,(R u7 Z306 7)⟩,⟨(R u7 Z1143 7),Z4702,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2048,(R Z5424 u93 93),Z2048,Z2048⟩,⟨Z2878,Z6273,Z2878,Z2878⟩⟩,⟨⟨Z456,(R Z4194 u86 86),(R Z7590 u28 28),Z456⟩,⟨(R u84 Z1429 84),Z4838,(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R u107 Z2241 107),(R Z5524 u93 93),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z3257,Z6818,Z3257,Z3257⟩⟩,⟨⟨(R u94 (R u78 Z684 78) 94),Z4330,(R Z7843 u108 108),(R u94 (R u78 Z684 78) 94)⟩,⟨Z1732,(R (R Z5236 u86 86) u96 96),Z1732,Z1732⟩,⟨(R (R Z2480 u46 46) u64 64),(R Z5641 u96 96),(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3498,Z6940,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3710,Z7162,(R u65 Z65 65)⟩,⟨(R u84 Z952 84),Z4511,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1923,(R Z5358 u90 90),Z1923,Z1923⟩,⟨(R (R Z2744 u54 54) u61 61),Z5784,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z326 71),Z3873,(R Z7379 u108 108),(R u71 Z326 71)⟩,⟨Z1184,(R Z4774 u86 86),Z1184,Z1184⟩,⟨Z2073,Z5450,Z2073,Z2073⟩,⟨(R u57 Z2941 57),(R Z6721 u28 28),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R Z517 u43 43),(R Z4238 u86 86),(R Z7629 u108 108),(R Z517 u43 43)⟩,⟨Z1559,Z4866,Z1559,Z1559⟩,⟨Z2310,(R Z5560 u93 93),Z2310,Z2310⟩,⟨Z3333,Z6848,Z3333,Z3333⟩⟩,⟨⟨(R u7 Z723 7),Z4367,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1756,(R Z5260 u86 86),Z1756,Z1756⟩,⟨(R u121 Z2542 121),Z5665,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3534,(R Z6988 u108 108),Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3756,(R Z7223 u108 108),(R Z162 u20 20)⟩,⟨(R u116 (R u84 Z1014 84) 116),Z4621,(R u116 (R u84 Z1014 84) 116),(R u116 (R u84 Z1014 84) 116)⟩,⟨(R (R Z1975 u110 110) u118 118),(R Z5379 u90 90),(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,⟨Z2831,Z5835,Z2831,Z2831⟩⟩,⟨⟨(R u7 Z342 7),Z3915,(R Z7444 u28 28),(R u7 Z342 7)⟩,⟨(R u57 Z1253 57),(R Z4794 u90 90),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R u121 Z2117 121),Z5483,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3018,(R Z6744 u108 108),Z3018,Z3018⟩⟩,⟨⟨Z557,(R Z4271 u90 90),(R Z7714 u108 108),Z557⟩,⟨Z1614,Z4899,Z1614,Z1614⟩,⟨Z2403,(R Z5582 u93 93),Z2403,Z2403⟩,⟨Z3380,Z6884,Z3380,Z3380⟩⟩,⟨⟨(R Z779 u14 14),(R Z4411 u93 93),(R Z779 u14 14),(R Z779 u14 14)⟩,⟨(R u107 Z1793 107),(R Z5290 u86 86),(R u107 Z1793 107),(R u107 Z1793 107)⟩,⟨Z2626,Z5689,Z2626,Z2626⟩,⟨Z3579,Z7028,Z3579,Z3579⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3595,Z7041,(R u1 Z4 1)⟩,⟨(R u78 Z795 78),(R Z4416 u93 93),(R u78 Z795 78),(R u78 Z795 78)⟩,⟨Z1814,(R Z5298 u86 86),Z1814,Z1814⟩,⟨(R Z2636 u52 52),Z5694,(R Z2636 u52 52),(R Z2636 u52 52)⟩⟩,⟨⟨(R u84 Z181 84),Z3762,(R Z7248 u28 28),(R u84 Z181 84)⟩,⟨Z1024,Z4639,Z1024,Z1024⟩,⟨(R u7 Z1986 7),(R Z5392 u90 90),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z2839,Z5841,Z2839,Z2839⟩⟩,⟨⟨(R u71 Z363 71),(R Z3982 u86 86),Z7463,(R u71 Z363 71)⟩,⟨Z1296,(R Z4799 u93 93),Z1296,Z1296⟩,⟨Z2136,Z5489,Z2136,Z2136⟩,⟨(R u57 Z3031 57),Z6753,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨Z574,(R Z4287 u90 90),(R Z7740 u28 28),Z574⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R Z5197 u86 86) u90 90),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R Z2423 u43 43),(R Z5590 u96 96),(R Z2423 u43 43),(R Z2423 u43 43)⟩,⟨Z3388,Z6889,Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),Z3637,Z7099,(R u65 Z21 65)⟩,⟨(R u65 Z849 65),(R Z4443 u96 96),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1848,(R Z5324 u90 90),Z1848,Z1848⟩,⟨Z2665,Z5730,Z2665,Z2665⟩⟩,⟨⟨(R Z269 u14 14),Z3806,Z7302,(R Z269 u14 14)⟩,⟨Z1088,Z4670,Z1088,Z1088⟩,⟨(R u71 Z2022 71),(R Z5410 u90 90),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z2864,Z5866,Z2864,Z2864⟩⟩,⟨⟨(R u65 Z418 65),Z4022,(R (R Z7527 u28 28) u108 108),(R u65 Z418 65)⟩,⟨Z1375,(R Z4820 u93 93),Z1375,Z1375⟩,⟨(R u107 Z2228 107),Z5508,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R (R (R Z3120 u108 108) u122 122) u128 128),(R Z6789 u108 108),(R (R (R Z3120 u108 108) u122 122) u128 128),(R (R (R Z3120 u108 108) u122 122) u128 128)⟩⟩,⟨⟨Z618,(R Z4310 u90 90),(R Z7787 u108 108),Z618⟩,⟨(R u65 Z1704 65),(R Z5217 u86 86),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u107 Z2446 107),(R Z5616 u96 96),(R u107 Z2446 107),(R u107 Z2446 107)⟩,⟨Z3446,Z6920,Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3672,(R Z7136 u28 28),(R u1 Z38 1)⟩,⟨(R (R Z915 u86 86) u90 90),Z4474,(R (R Z915 u86 86) u90 90),(R (R Z915 u86 86) u90 90)⟩,⟨Z1897,(R (R Z5346 u90 90) u96 96),Z1897,Z1897⟩,⟨(R u116 (R u84 Z2708 84) 116),Z5771,(R u116 (R u84 Z2708 84) 116),(R u116 (R u84 Z2708 84) 116)⟩⟩,⟨⟨(R u7 Z314 7),Z3839,(R Z7343 u28 28),(R u7 Z314 7)⟩,⟨(R u71 Z1158 71),Z4712,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2054,(R Z5432 u96 96),Z2054,Z2054⟩,⟨(R (R (R Z2904 u52 52) u54 54) u64 64),Z6469,(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z2904 u52 52) u54 54) u64 64)⟩⟩,⟨⟨Z470,(R (R Z4203 u86 86) u96 96),(R Z7596 u28 28),Z470⟩,⟨Z1464,Z4846,Z1464,Z1464⟩,⟨Z2257,(R Z5529 u93 93),Z2257,Z2257⟩,⟨(R Z3263 u125 125),Z6828,(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩,⟨⟨(R u94 (R u78 Z695 78) 94),Z4344,(R u94 (R u78 Z695 78) 94),(R u94 (R u78 Z695 78) 94)⟩,⟨Z1741,(R (R Z5245 u86 86) u96 96),Z1741,Z1741⟩,⟨(R (R Z2505 u108 108) u128 128),(R Z5650 u96 96),(R (R Z2505 u108 108) u128 128),(R (R Z2505 u108 108) u128 128)⟩,⟨Z3506,(R Z6961 u28 28),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3729,Z7181,(R u65 Z71 65)⟩,⟨(R u84 Z1001 84),Z4561,(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1937,(R Z5363 u90 90),Z1937,Z1937⟩,⟨(R (R Z2766 u118 118) u125 125),Z5817,(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩⟩,⟨⟨(R u71 Z331 71),Z3878,Z7396,(R u71 Z331 71)⟩,⟨Z1202,(R Z4781 u86 86),Z1202,Z1202⟩,⟨Z2079,Z5462,Z2079,Z2079⟩,⟨(R u121 Z2955 121),Z6731,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u107 Z529 107),(R Z4246 u86 86),Z7668,(R u107 Z529 107)⟩,⟨Z1571,Z4881,Z1571,Z1571⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z5566 u93 93),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3351,Z6857,Z3351,Z3351⟩⟩,⟨⟨(R u71 Z740 71),(R Z4375 u93 93),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1761,(R Z5269 u86 86),Z1761,Z1761⟩,⟨(R u121 Z2551 121),Z5670,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3550,(R (R Z6997 u28 28) u108 108),Z3550,Z3550⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3611,Z7052,(R u1 Z9 1)⟩,⟨(R Z809 u96 96),(R Z4421 u96 96),(R Z809 u96 96),(R Z809 u96 96)⟩,⟨Z1822,(R Z5308 u86 86),Z1822,Z1822⟩,⟨(R u116 Z2643 116),Z5698,(R u116 Z2643 116),(R u116 Z2643 116)⟩⟩,⟨⟨Z189,Z3776,Z7258,Z189⟩,⟨Z1041,Z4647,Z1041,Z1041⟩,⟨(R u7 Z1993 7),(R Z5397 u90 90),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2849,Z5848,Z2849,Z2849⟩⟩,⟨⟨(R u71 Z367 71),(R Z3988 u90 90),(R Z7470 u108 108),(R u71 Z367 71)⟩,⟨(R (R Z1314 u28 28) u30 30),Z4805,(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨(R Z2157 u46 46),Z5493,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R u121 Z3048 121),Z6759,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z580,(R Z4294 u90 90),(R Z7749 u28 28),Z580⟩,⟨(R u1 Z1668 1),(R (R Z5202 u86 86) u90 90),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R Z2427 u43 43),(R Z5595 u96 96),(R Z2427 u43 43),(R Z2427 u43 43)⟩,⟨Z3415,Z6893,Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3645,(R Z7108 u28 28),(R u65 Z26 65)⟩,⟨(R u65 Z856 65),(R Z4454 u96 96),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u116 Z1856 116),(R (R Z5328 u90 90) u93 93),(R u116 Z1856 116),(R u116 Z1856 116)⟩,⟨(R u116 (R u84 Z2696 84) 116),Z5746,(R u116 (R u84 Z2696 84) 116),(R u116 (R u84 Z2696 84) 116)⟩⟩,⟨⟨(R u78 Z288 78),Z3823,(R Z7322 u28 28),(R u78 Z288 78)⟩,⟨(R (R Z1102 u30 30) u54 54),Z4683,(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨Z2035,(R Z5414 u90 90),Z2035,Z2035⟩,⟨Z2869,Z5871,Z2869,Z2869⟩⟩,⟨⟨(R u65 Z427 65),Z4030,(R Z7561 u108 108),(R u65 Z427 65)⟩,⟨Z1386,(R Z4826 u96 96),Z1386,Z1386⟩,⟨(R u107 Z2234 107),(R (R Z5513 u93 93) u96 96),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R (R Z3232 u61 61) u64 64),Z6798,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R u78 Z629 78),(R Z4316 u93 93),Z7800,(R u78 Z629 78)⟩,⟨Z1718,(R (R Z5223 u86 86) u93 93),Z1718,Z1718⟩,⟨Z2461,(R Z5629 u96 96),Z2461,Z2461⟩,⟨Z3470,Z6926,Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3690,(R Z7148 u108 108),(R u1 Z42 1)⟩,⟨(R Z938 u20 20),Z4487,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1905,(R (R Z5350 u90 90) u96 96),Z1905,Z1905⟩,⟨(R u116 (R u84 Z2712 84) 116),Z5776,(R u116 (R u84 Z2712 84) 116),(R u116 (R u84 Z2712 84) 116)⟩⟩,⟨⟨(R u71 Z318 71),Z3860,(R Z7356 u28 28),(R u71 Z318 71)⟩,⟨(R u71 Z1167 71),Z4724,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2059,(R Z5437 u96 96),Z2059,Z2059⟩,⟨(R u116 Z2923 116),Z6713,(R u116 Z2923 116),(R u116 Z2923 116)⟩⟩,⟨⟨Z481,(R Z4213 u86 86),Z7612,Z481⟩,⟨(R (R Z1472 u30 30) u61 61),Z4857,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2261,(R Z5539 u93 93),Z2261,Z2261⟩,⟨Z3321,(R Z6839 u28 28),Z3321,Z3321⟩⟩,⟨⟨(R u7 Z710 7),Z4354,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1749,(R Z5251 u86 86),Z1749,Z1749⟩,⟨(R u57 Z2512 57),Z5656,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3522,Z6973,Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3737,Z7195,(R u7 (R u1 Z100 1) 7)⟩,⟨(R u84 Z1007 84),Z4568,(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R (R Z1950 u46 46) u54 54),(R Z5370 u90 90),(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨(R Z2771 u125 125),Z5822,(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨(R u7 Z335 7),Z3882,(R Z7413 u28 28),(R u7 Z335 7)⟩,⟨(R u84 Z1215 84),(R (R Z4786 u90 90) u96 96),(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨Z2083,Z5468,Z2083,Z2083⟩,⟨(R u121 Z2962 121),Z6735,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z546,(R Z4254 u90 90),(R Z7692 u28 28),Z546⟩,⟨Z1598,Z4886,Z1598,Z1598⟩,⟨Z2339,(R Z5570 u93 93),Z2339,Z2339⟩,⟨Z3357,Z6863,Z3357,Z3357⟩⟩,⟨⟨(R u71 Z748 71),(R Z4384 u93 93),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1765,(R Z5274 u86 86),Z1765,Z1765⟩,⟨(R Z2585 u54 54),Z5682,(R Z2585 u54 54),(R Z2585 u54 54)⟩,⟨Z3568,(R Z7005 u108 108),Z3568,Z3568⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3616,Z7075,(R u1 Z13 1)⟩,⟨(R u1 Z819 1),(R Z4430 u96 96),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨Z1829,(R (R Z5314 u90 90) u96 96),Z1829,Z1829⟩,⟨(R u116 Z2647 116),Z5702,(R u116 Z2647 116),(R u116 Z2647 116)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3783,Z7273,(R u7 (R u1 Z206 1) 7)⟩,⟨Z1049,Z4651,Z1049,Z1049⟩,⟨(R u71 Z2007 71),(R Z5401 u90 90),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z2853,Z5856,Z2853,Z2853⟩⟩,⟨⟨Z386,(R Z3997 u96 96),Z7494,Z386⟩,⟨Z1358,Z4809,Z1358,Z1358⟩,⟨(R Z2162 u46 46),Z5497,(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨(R u121 (R u107 Z3058 107) 121),Z6772,(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩⟩,⟨⟨Z593,(R Z4302 u90 90),(R (R Z7759 u28 28) u108 108),Z593⟩,⟨(R u65 Z1689 65),(R (R Z5207 u86 86) u90 90),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u107 Z2432 107),(R Z5606 u96 96),(R u107 Z2432 107),(R u107 Z2432 107)⟩,⟨Z3424,(R Z6897 u108 108),Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3653,Z7122,(R u65 Z30 65)⟩,⟨Z873,(R Z4462 u96 96),Z873,Z873⟩,⟨(R Z1866 u108 108),(R (R Z5334 u90 90) u93 93),(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R u116 Z2700 116),Z5762,(R u116 Z2700 116),(R u116 Z2700 116)⟩⟩,⟨⟨(R u7 Z303 7),Z3827,Z7334,(R u7 Z303 7)⟩,⟨(R u7 Z1137 7),Z4691,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2044,(R Z5419 u93 93),Z2044,Z2044⟩,⟨Z2875,Z6053,Z2875,Z2875⟩⟩,⟨⟨Z436,Z4046,(R Z7584 u108 108),Z436⟩,⟨Z1392,(R Z4835 u96 96),Z1392,Z1392⟩,⟨(R (R u107 Z2238 107) u108 108),(R (R Z5519 u93 93) u96 96),(R (R u107 Z2238 107) u108 108),(R (R u107 Z2238 107) u108 108)⟩,⟨Z3254,Z6810,Z3254,Z3254⟩⟩,⟨⟨(R u78 Z680 78),Z4322,(R Z7823 u108 108),(R u78 Z680 78)⟩,⟨Z1726,(R (R Z5233 u86 86) u93 93),Z1726,Z1726⟩,⟨(R (R Z2477 u46 46) u64 64),(R Z5637 u96 96),(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3488,Z6931,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3696,Z7155,(R u65 Z62 65)⟩,⟨(R u84 Z944 84),Z4506,(R u84 Z944 84),(R u84 Z944 84)⟩,⟨Z1920,(R Z5355 u90 90),Z1920,Z1920⟩,⟨(R (R Z2740 u54 54) u61 61),Z5780,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z322 71),Z3864,Z7370,(R u71 Z322 71)⟩,⟨(R u71 Z1174 71),(R (R Z4768 u86 86) u90 90),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2070,Z5444,Z2070,Z2070⟩,⟨(R u57 Z2937 57),Z6717,(R u57 Z2937 57),(R u57 Z2937 57)⟩⟩,⟨⟨Z499,(R Z4226 u86 86),(R Z7619 u108 108),Z499⟩,⟨Z1556,Z4863,Z1556,Z1556⟩,⟨(R Z2267 u43 43),(R Z5548 u93 93),(R Z2267 u43 43),(R Z2267 u43 43)⟩,⟨Z3327,(R Z6843 u28 28),Z3327,Z3327⟩⟩,⟨⟨(R u7 Z719 7),Z4362,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1753,(R Z5256 u86 86),Z1753,Z1753⟩,⟨(R u121 Z2535 121),Z5660,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3528,(R Z6982 u28 28),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3752,(R Z7211 u108 108),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u116 (R u84 Z1011 84) 116),Z4582,(R u116 (R u84 Z1011 84) 116),(R u116 (R u84 Z1011 84) 116)⟩,⟨Z1963,(R Z5376 u90 90),Z1963,Z1963⟩,⟨Z2828,Z5827,Z2828,Z2828⟩⟩,⟨⟨(R u7 Z339 7),Z3886,Z7427,(R u7 Z339 7)⟩,⟨(R u57 Z1239 57),(R Z4791 u90 90),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u57 Z2100 57),Z5472,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u62 (R u57 Z2970 57) 62),Z6741,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨Z551,(R (R Z4263 u90 90) u96 96),(R Z7708 u108 108),Z551⟩,⟨(R (R Z1603 u93 93) u96 96),Z4892,(R (R Z1603 u93 93) u96 96),(R (R Z1603 u93 93) u96 96)⟩,⟨(R (R Z2346 u110 110) u125 125),(R Z5576 u93 93),(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,⟨Z3375,(R Z6874 u108 108),Z3375,Z3375⟩⟩,⟨⟨Z768,(R Z4402 u93 93),Z768,Z768⟩,⟨(R Z1789 u43 43),(R Z5286 u86 86),(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨(R (R Z2611 u118 118) u122 122),Z5686,(R (R Z2611 u118 118) u122 122),(R (R Z2611 u118 118) u122 122)⟩,⟨Z3574,(R Z7018 u108 108),Z3574,Z3574⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3620,(R Z7085 u28 28),(R u1 Z17 1)⟩,⟨(R u65 Z840 65),(R Z4438 u96 96),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1839 u52 52),(R Z5319 u90 90),(R Z1839 u52 52),(R Z1839 u52 52)⟩,⟨Z2655,Z5706,Z2655,Z2655⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3789,(R Z7287 u108 108),(R u71 (R u65 Z232 65) 71)⟩,⟨(R (R Z1074 u86 86) u93 93),Z4662,(R (R Z1074 u86 86) u93 93),(R (R Z1074 u86 86) u93 93)⟩,⟨(R u71 Z2016 71),(R Z5406 u90 90),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z2859,Z5862,Z2859,Z2859⟩⟩,⟨⟨(R u1 Z396 1),Z4004,Z7515,(R u1 Z396 1)⟩,⟨(R Z1365 u28 28),(R (R Z4813 u93 93) u96 96),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R (R Z2186 u108 108) u122 122),Z5502,(R (R Z2186 u108 108) u122 122),(R (R Z2186 u108 108) u122 122)⟩,⟨(R (R Z3092 u52 52) u64 64),Z6785,(R (R Z3092 u52 52) u64 64),(R (R Z3092 u52 52) u64 64)⟩⟩,⟨⟨(R Z597 u108 108),(R Z4306 u90 90),Z7769,(R Z597 u108 108)⟩,⟨(R u65 Z1698 65),(R Z5211 u86 86),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2437,(R Z5611 u96 96),Z2437,Z2437⟩,⟨Z3430,Z6910,Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3663,(R Z7130 u28 28),(R u65 Z34 65)⟩,⟨(R Z887 u20 20),(R Z4468 u96 96),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1885,(R (R Z5340 u90 90) u96 96),Z1885,Z1885⟩,⟨(R u116 Z2704 116),Z5767,(R u116 Z2704 116),(R u116 Z2704 116)⟩⟩,⟨⟨(R u7 Z308 7),Z3832,Z7338,(R u7 Z308 7)⟩,⟨(R u7 Z1145 7),Z4705,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2049,(R Z5425 u93 93),Z2049,Z2049⟩,⟨Z2888,Z6281,Z2888,Z2888⟩⟩,⟨⟨Z460,(R Z4195 u86 86),(R Z7591 u28 28),Z460⟩,⟨Z1430,Z4839,Z1430,Z1430⟩,⟨Z2253,(R Z5525 u93 93),Z2253,Z2253⟩,⟨(R (R Z3258 u125 125) u128 128),(R Z6819 u28 28),(R (R Z3258 u125 125) u128 128),(R (R Z3258 u125 125) u128 128)⟩⟩,⟨⟨(R u94 (R u78 Z686 78) 94),Z4331,(R Z7845 u108 108),(R u94 (R u78 Z686 78) 94)⟩,⟨Z1734,(R (R Z5237 u86 86) u96 96),Z1734,Z1734⟩,⟨Z2489,(R Z5642 u96 96),Z2489,Z2489⟩,⟨Z3500,(R Z6942 u108 108),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3712,(R Z7163 u108 108),(R u65 Z67 65)⟩,⟨Z958,Z4525,Z958,Z958⟩,⟨Z1924,(R Z5359 u90 90),Z1924,Z1924⟩,⟨Z2757,Z5785,Z2757,Z2757⟩⟩,⟨⟨(R u71 Z327 71),Z3874,(R Z7384 u108 108),(R u71 Z327 71)⟩,⟨Z1191,(R Z4776 u86 86),Z1191,Z1191⟩,⟨Z2074,Z5451,Z2074,Z2074⟩,⟨(R u57 Z2945 57),Z6723,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R Z518 u43 43),(R Z4239 u86 86),(R Z7633 u28 28),(R Z518 u43 43)⟩,⟨Z1560,Z4867,Z1560,Z1560⟩,⟨Z2313,(R Z5561 u93 93),Z2313,Z2313⟩,⟨Z3335,Z6849,Z3335,Z3335⟩⟩,⟨⟨(R u7 Z725 7),Z4368,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1757,(R Z5261 u86 86),Z1757,Z1757⟩,⟨(R u121 Z2544 121),Z5666,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3545,Z6989,Z3545,Z3545⟩⟩⟩,⟨⟨⟨Z163,Z3757,Z7231,Z163⟩,⟨(R u116 (R u84 Z1015 84) 116),Z4628,(R u116 (R u84 Z1015 84) 116),(R u116 (R u84 Z1015 84) 116)⟩,⟨(R (R Z1976 u110 110) u118 118),(R Z5380 u90 90),(R (R Z1976 u110 110) u118 118),(R (R Z1976 u110 110) u118 118)⟩,⟨Z2832,Z5836,Z2832,Z2832⟩⟩,⟨⟨(R u7 Z343 7),Z3927,(R Z7446 u28 28),(R u7 Z343 7)⟩,⟨(R u57 Z1254 57),(R Z4795 u90 90),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R u121 Z2119 121),Z5485,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u57 Z3019 57),Z6745,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z559,(R Z4274 u90 90),(R Z7723 u108 108),Z559⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z4901,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2404,(R Z5584 u93 93),Z2404,Z2404⟩,⟨Z3382,Z6885,Z3382,Z3382⟩⟩,⟨⟨(R Z780 u14 14),(R Z4412 u93 93),(R Z780 u14 14),(R Z780 u14 14)⟩,⟨(R u107 Z1799 107),(R Z5291 u86 86),(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨Z2630,Z5690,Z2630,Z2630⟩,⟨Z3589,(R Z7031 u108 108),Z3589,Z3589⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3596,(R Z7043 u28 28),(R u1 Z5 1)⟩,⟨(R u78 Z797 78),(R Z4418 u93 93),(R u78 Z797 78),(R u78 Z797 78)⟩,⟨Z1818,(R Z5301 u86 86),Z1818,Z1818⟩,⟨(R Z2637 u52 52),Z5695,(R Z2637 u52 52),(R Z2637 u52 52)⟩⟩,⟨⟨Z185,Z3763,(R Z7250 u28 28),Z185⟩,⟨Z1030,Z4642,Z1030,Z1030⟩,⟨(R u7 Z1987 7),(R Z5394 u90 90),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z2842,Z5842,Z2842,Z2842⟩⟩,⟨⟨(R u71 Z364 71),(R Z3983 u86 86),(R Z7464 u108 108),(R u71 Z364 71)⟩,⟨(R (R Z1310 u28 28) u30 30),(R Z4800 u96 96),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨Z2138,Z5490,Z2138,Z2138⟩,⟨(R u57 Z3033 57),(R Z6754 u28 28),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z575,(R Z4288 u90 90),(R Z7741 u28 28),Z575⟩,⟨Z1659,(R (R Z5198 u86 86) u90 90),Z1659,Z1659⟩,⟨(R Z2424 u43 43),(R Z5591 u96 96),(R Z2424 u43 43),(R Z2424 u43 43)⟩,⟨Z3390,Z6890,Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3641,Z7101,(R u65 Z22 65)⟩,⟨(R u65 Z851 65),(R Z4444 u96 96),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u116 Z1850 116),(R Z5325 u90 90),(R u116 Z1850 116),(R u116 Z1850 116)⟩,⟨(R u116 Z2693 116),Z5731,(R u116 Z2693 116),(R u116 Z2693 116)⟩⟩,⟨⟨Z270,Z3808,Z7313,Z270⟩,⟨(R (R Z1098 u30 30) u54 54),Z4671,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u71 Z2023 71),(R Z5411 u90 90),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z2865,Z5867,Z2865,Z2865⟩⟩,⟨⟨(R u65 Z421 65),Z4024,Z7547,(R u65 Z421 65)⟩,⟨Z1377,(R Z4821 u93 93),Z1377,Z1377⟩,⟨(R u107 Z2230 107),(R (R Z5509 u93 93) u96 96),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u61 61) 62) u64 64),Z6794,(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u61 61) 62) u64 64),(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u61 61) 62) u64 64)⟩⟩,⟨⟨(R Z620 u14 14),(R Z4311 u90 90),(R Z7793 u108 108),(R Z620 u14 14)⟩,⟨Z1706,(R Z5219 u86 86),Z1706,Z1706⟩,⟨Z2451,(R Z5625 u96 96),Z2451,Z2451⟩,⟨Z3447,Z6921,Z3447,Z3447⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3675,(R Z7141 u108 108),(R u1 Z39 1)⟩,⟨Z917,Z4475,Z917,Z917⟩,⟨Z1899,(R (R Z5347 u90 90) u96 96),Z1899,Z1899⟩,⟨(R u116 Z2709 116),Z5772,(R u116 Z2709 116),(R u116 Z2709 116)⟩⟩,⟨⟨(R u7 Z315 7),Z3854,Z7347,(R u7 Z315 7)⟩,⟨(R u71 Z1161 71),Z4716,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2055,(R Z5433 u96 96),Z2055,Z2055⟩,⟨(R u116 Z2910 116),Z6473,(R u116 Z2910 116),(R u116 Z2910 116)⟩⟩,⟨⟨(R u78 Z473 78),(R Z4205 u86 86),(R Z7601 u108 108),(R u78 Z473 78)⟩,⟨(R (R Z1469 u30 30) u61 61),Z4847,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2258,(R Z5530 u93 93),Z2258,Z2258⟩,⟨Z3317,Z6831,Z3317,Z3317⟩⟩,⟨⟨(R (R u78 Z700 78) u110 110),Z4347,(R (R u78 Z700 78) u110 110),(R (R u78 Z700 78) u110 110)⟩,⟨Z1743,(R Z5247 u86 86),Z1743,Z1743⟩,⟨(R (R (R Z2506 u108 108) u110 110) u128 128),(R Z5652 u96 96),(R (R (R Z2506 u108 108) u110 110) u128 128),(R (R (R Z2506 u108 108) u110 110) u128 128)⟩,⟨Z3517,Z6964,Z3517,Z3517⟩⟩⟩,⟨⟨⟨Z88,Z3732,Z7182,Z88⟩,⟨(R u116 (R u84 Z1003 84) 116),Z4562,(R u116 (R u84 Z1003 84) 116),(R u116 (R u84 Z1003 84) 116)⟩,⟨(R (R Z1945 u46 46) u54 54),(R Z5365 u90 90),(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R (R Z2767 u118 118) u125 125),Z5818,(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩⟩,⟨⟨(R u71 Z332 71),Z3879,(R Z7401 u28 28),(R u71 Z332 71)⟩,⟨(R Z1203 u20 20),(R Z4782 u86 86),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z2080,Z5465,Z2080,Z2080⟩,⟨(R u121 Z2956 121),Z6732,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u107 Z535 107),(R Z4248 u86 86),(R Z7669 u108 108),(R u107 Z535 107)⟩,⟨Z1577,Z4882,Z1577,Z1577⟩,⟨Z2332,(R Z5567 u93 93),Z2332,Z2332⟩,⟨Z3352,Z6858,Z3352,Z3352⟩⟩,⟨⟨(R u71 Z742 71),(R Z4376 u93 93),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1762,(R Z5270 u86 86),Z1762,Z1762⟩,⟨Z2560,Z5671,Z2560,Z2560⟩,⟨Z3563,Z7002,Z3563,Z3563⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3613,Z7056,(R u1 Z10 1)⟩,⟨Z811,(R Z4422 u96 96),Z811,Z811⟩,⟨Z1823,(R Z5310 u86 86),Z1823,Z1823⟩,⟨(R u116 Z2644 116),Z5699,(R u116 Z2644 116),(R u116 Z2644 116)⟩⟩,⟨⟨Z194,Z3778,(R Z7261 u108 108),Z194⟩,⟨Z1044,Z4648,Z1044,Z1044⟩,⟨(R u7 Z1995 7),(R Z5398 u90 90),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z2850,Z5850,Z2850,Z2850⟩⟩,⟨⟨(R u71 Z368 71),Z3990,(R Z7475 u108 108),(R u71 Z368 71)⟩,⟨Z1341,Z4806,Z1341,Z1341⟩,⟨(R Z2159 u46 46),Z5494,(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R u121 Z3055 121),(R Z6760 u108 108),(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨Z583,(R Z4295 u90 90),(R (R Z7750 u28 28) u108 108),Z583⟩,⟨(R u1 Z1672 1),(R (R Z5203 u86 86) u90 90),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u107 Z2428 107),(R Z5596 u96 96),(R u107 Z2428 107),(R u107 Z2428 107)⟩,⟨Z3417,Z6894,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3647,Z7110,(R u65 Z27 65)⟩,⟨Z864,(R Z4455 u96 96),Z864,Z864⟩,⟨Z1857,(R (R Z5329 u90 90) u93 93),Z1857,Z1857⟩,⟨(R u116 Z2697 116),Z5748,(R u116 Z2697 116),(R u116 Z2697 116)⟩⟩,⟨⟨(R u78 Z291 78),Z3824,Z7326,(R u78 Z291 78)⟩,⟨Z1129,Z4685,Z1129,Z1129⟩,⟨Z2036,(R Z5415 u90 90),Z2036,Z2036⟩,⟨Z2872,Z5872,Z2872,Z2872⟩⟩,⟨⟨(R u65 Z428 65),Z4038,(R Z7568 u28 28),(R u65 Z428 65)⟩,⟨Z1388,(R Z4828 u96 96),Z1388,Z1388⟩,⟨(R u107 Z2235 107),(R (R Z5514 u93 93) u96 96),(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R (R Z3233 u61 61) u64 64),Z6799,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R u78 Z632 78),(R Z4318 u96 96),(R Z7808 u108 108),(R u78 Z632 78)⟩,⟨Z1720,(R (R Z5224 u86 86) u93 93),Z1720,Z1720⟩,⟨Z2463,(R Z5630 u96 96),Z2463,Z2463⟩,⟨Z3471,Z6927,Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3691,Z7151,(R u1 Z43 1)⟩,⟨(R Z940 u20 20),Z4488,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1911,(R (R Z5351 u90 90) u96 96),Z1911,Z1911⟩,⟨(R u116 Z2713 116),Z5777,(R u116 Z2713 116),(R u116 Z2713 116)⟩⟩,⟨⟨(R u71 Z319 71),Z3861,(R Z7357 u28 28),(R u71 Z319 71)⟩,⟨(R u71 Z1169 71),Z4726,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2061,(R Z5438 u96 96),Z2061,Z2061⟩,⟨(R (R Z2928 u118 118) u128 128),Z6714,(R (R Z2928 u118 118) u128 128),(R (R Z2928 u118 118) u128 128)⟩⟩,⟨⟨(R u78 Z484 78),(R Z4214 u86 86),Z7613,(R u78 Z484 78)⟩,⟨Z1553,Z4860,Z1553,Z1553⟩,⟨Z2262,(R Z5540 u93 93),Z2262,Z2262⟩,⟨Z3322,(R Z6840 u28 28),Z3322,Z3322⟩⟩,⟨⟨(R u7 Z713 7),Z4356,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1750,(R Z5252 u86 86),Z1750,Z1750⟩,⟨(R u57 Z2518 57),Z5657,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3524,Z6976,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3738,(R Z7198 u108 108),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u84 Z1008 84),Z4570,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1951,(R Z5371 u90 90),Z1951,Z1951⟩,⟨Z2825,Z5823,Z2825,Z2825⟩⟩,⟨⟨(R u7 Z336 7),Z3883,Z7416,(R u7 Z336 7)⟩,⟨(R u84 Z1227 84),(R Z4787 u90 90),(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨(R u57 Z2089 57),Z5469,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z2963 121),Z6737,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z547,(R Z4255 u90 90),(R (R Z7693 u28 28) u108 108),Z547⟩,⟨(R (R Z1600 u93 93) u96 96),Z4887,(R (R Z1600 u93 93) u96 96),(R (R Z1600 u93 93) u96 96)⟩,⟨(R (R Z2342 u110 110) u125 125),(R Z5571 u93 93),(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,⟨Z3359,Z6864,Z3359,Z3359⟩⟩,⟨⟨(R u71 Z749 71),(R Z4391 u93 93),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1771,(R Z5275 u86 86),Z1771,Z1771⟩,⟨(R (R Z2586 u52 52) u54 54),Z5683,(R (R Z2586 u52 52) u54 54),(R (R Z2586 u52 52) u54 54)⟩,⟨Z3569,Z7006,Z3569,Z3569⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3617,Z7076,(R u1 Z14 1)⟩,⟨(R u1 Z823 1),(R Z4431 u96 96),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1831,(R Z5315 u90 90),Z1831,Z1831⟩,⟨(R u116 Z2649 116),Z5703,(R u116 Z2649 116),(R u116 Z2649 116)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3784,(R Z7274 u108 108),(R u7 (R u1 Z207 1) 7)⟩,⟨(R (R Z1070 u86 86) u93 93),Z4654,(R (R Z1070 u86 86) u93 93),(R (R Z1070 u86 86) u93 93)⟩,⟨(R u71 Z2010 71),(R Z5402 u90 90),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z2854,Z5858,Z2854,Z2854⟩⟩,⟨⟨Z387,(R Z3998 u96 96),(R Z7497 u108 108),Z387⟩,⟨Z1359,Z4810,Z1359,Z1359⟩,⟨Z2171,Z5498,Z2171,Z2171⟩,⟨(R u121 Z3059 121),Z6773,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R Z594 u108 108),(R Z4303 u90 90),(R Z7760 u28 28),(R Z594 u108 108)⟩,⟨(R u65 Z1692 65),(R (R Z5208 u86 86) u93 93),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u107 Z2433 107),(R Z5607 u96 96),(R u107 Z2433 107),(R u107 Z2433 107)⟩,⟨Z3425,Z6898,Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3656,(R Z7124 u108 108),(R u65 Z31 65)⟩,⟨Z881,(R Z4464 u96 96),Z881,Z881⟩,⟨Z1871,(R (R Z5337 u90 90) u93 93),Z1871,Z1871⟩,⟨(R u116 (R u84 Z2701 84) 116),Z5763,(R u116 (R u84 Z2701 84) 116),(R u116 (R u84 Z2701 84) 116)⟩⟩,⟨⟨(R u7 Z304 7),Z3828,Z7335,(R u7 Z304 7)⟩,⟨(R u7 Z1139 7),Z4698,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2046,(R Z5420 u93 93),Z2046,Z2046⟩,⟨Z2876,Z6141,Z2876,Z2876⟩⟩,⟨⟨Z440,(R (R Z4191 u86 86) u90 90),(R Z7588 u28 28),Z440⟩,⟨Z1393,(R Z4836 u96 96),Z1393,Z1393⟩,⟨(R (R u107 Z2239 107) u108 108),(R Z5521 u93 93),(R (R u107 Z2239 107) u108 108),(R (R u107 Z2239 107) u108 108)⟩,⟨Z3255,Z6811,Z3255,Z3255⟩⟩,⟨⟨(R u94 (R u78 Z681 78) 94),Z4323,(R Z7827 u108 108),(R u94 (R u78 Z681 78) 94)⟩,⟨Z1729,(R (R Z5234 u86 86) u93 93),Z1729,Z1729⟩,⟨(R (R Z2478 u46 46) u64 64),(R Z5638 u96 96),(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,⟨Z3489,Z6934,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3707,Z7158,(R u65 Z63 65)⟩,⟨(R u84 Z945 84),Z4508,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1921,(R Z5356 u90 90),Z1921,Z1921⟩,⟨(R (R Z2741 u54 54) u61 61),Z5782,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z324 71),Z3866,Z7377,(R u71 Z324 71)⟩,⟨(R u71 Z1175 71),(R (R Z4770 u86 86) u93 93),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2071,Z5447,Z2071,Z2071⟩,⟨(R u57 Z2939 57),Z6719,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z514,(R Z4227 u86 86),(R Z7623 u108 108),Z514⟩,⟨Z1557,Z4864,Z1557,Z1557⟩,⟨Z2295,(R Z5549 u93 93),Z2295,Z2295⟩,⟨Z3328,(R (R Z6844 u28 28) u108 108),Z3328,Z3328⟩⟩,⟨⟨(R u7 Z720 7),Z4364,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1754,(R Z5257 u86 86),Z1754,Z1754⟩,⟨(R u121 Z2538 121),Z5661,(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3530,Z6985,Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3753,(R Z7217 u28 28),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u116 (R u84 Z1012 84) 116),Z4586,(R u116 (R u84 Z1012 84) 116),(R u116 (R u84 Z1012 84) 116)⟩,⟨(R (R Z1971 u110 110) u118 118),(R Z5377 u90 90),(R (R Z1971 u110 110) u118 118),(R (R Z1971 u110 110) u118 118)⟩,⟨Z2829,Z5829,Z2829,Z2829⟩⟩,⟨⟨(R u7 Z340 7),Z3895,Z7437,(R u7 Z340 7)⟩,⟨(R u57 Z1242 57),(R Z4792 u90 90),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u121 (R u107 Z2112 107) 121),Z5481,(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨(R u62 (R u57 Z2971 57) 62),Z6742,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨Z553,(R Z4266 u90 90),Z7712,Z553⟩,⟨(R Z1604 u96 96),Z4893,(R Z1604 u96 96),(R Z1604 u96 96)⟩,⟨(R Z2347 u125 125),(R Z5578 u93 93),(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3376,(R Z6878 u108 108),Z3376,Z3376⟩⟩,⟨⟨Z777,(R Z4403 u93 93),Z777,Z777⟩,⟨(R Z1790 u43 43),(R Z5287 u86 86),(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨Z2613,Z5687,Z2613,Z2613⟩,⟨Z3575,Z7019,Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3632,Z7095,(R u1 Z18 1)⟩,⟨(R u65 Z843 65),(R Z4439 u96 96),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1844 u52 52),(R Z5320 u90 90),(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨Z2656,Z5707,Z2656,Z2656⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3801,(R Z7289 u108 108),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1077,Z4663,Z1077,Z1077⟩,⟨(R u71 Z2018 71),(R Z5407 u90 90),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z2860,Z5863,Z2860,Z2860⟩⟩,⟨⟨(R u1 Z398 1),Z4006,(R Z7518 u108 108),(R u1 Z398 1)⟩,⟨Z1370,(R Z4814 u93 93),Z1370,Z1370⟩,⟨(R (R Z2187 u110 110) u122 122),Z5504,(R (R Z2187 u110 110) u122 122),(R (R Z2187 u110 110) u122 122)⟩,⟨(R (R (R Z3093 u28 28) u52 52) u64 64),Z6786,(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R (R Z3093 u28 28) u52 52) u64 64)⟩⟩,⟨⟨(R Z598 u108 108),(R Z4307 u90 90),(R Z7772 u108 108),(R Z598 u108 108)⟩,⟨(R u65 Z1700 65),(R Z5212 u86 86),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u107 Z2438 107),(R Z5612 u96 96),(R u107 Z2438 107),(R u107 Z2438 107)⟩,⟨Z3441,(R Z6913 u108 108),Z3441,Z3441⟩⟩⟩,⟨⟨⟨Z35,Z3665,(R Z7131 u28 28),Z35⟩,⟨(R Z888 u20 20),Z4469,(R Z888 u20 20),(R Z888 u20 20)⟩,⟨Z1893,(R (R Z5342 u90 90) u96 96),Z1893,Z1893⟩,⟨(R u116 (R u84 Z2705 84) 116),Z5768,(R u116 (R u84 Z2705 84) 116),(R u116 (R u84 Z2705 84) 116)⟩⟩,⟨⟨(R u7 Z309 7),Z3833,(R Z7339 u108 108),(R u7 Z309 7)⟩,⟨(R u7 Z1146 7),Z4706,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2050,(R Z5428 u93 93),Z2050,Z2050⟩,⟨(R (R (R Z2899 u52 52) u54 54) u64 64),Z6373,(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R (R Z2899 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R Z461 u14 14),(R (R Z4198 u86 86) u93 93),(R Z7592 u28 28),(R Z461 u14 14)⟩,⟨(R u84 Z1440 84),Z4842,(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨Z2254,(R Z5526 u93 93),Z2254,Z2254⟩,⟨(R (R Z3259 u125 125) u128 128),Z6820,(R (R Z3259 u125 125) u128 128),(R (R Z3259 u125 125) u128 128)⟩⟩,⟨⟨(R u78 Z689 78),Z4332,(R u78 Z689 78),(R u78 Z689 78)⟩,⟨Z1735,(R (R Z5239 u86 86) u96 96),Z1735,Z1735⟩,⟨(R (R (R Z2501 u108 108) u110 110) u128 128),(R Z5645 u96 96),(R (R (R Z2501 u108 108) u110 110) u128 128),(R (R (R Z2501 u108 108) u110 110) u128 128)⟩,⟨Z3501,Z6945,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3713,(R Z7167 u108 108),(R u65 Z68 65)⟩,⟨Z969,Z4542,Z969,Z969⟩,⟨Z1925,(R Z5360 u90 90),Z1925,Z1925⟩,⟨Z2758,Z5786,Z2758,Z2758⟩⟩,⟨⟨(R u71 Z328 71),Z3875,Z7385,(R u71 Z328 71)⟩,⟨Z1196,(R Z4777 u86 86),Z1196,Z1196⟩,⟨Z2076,Z5452,Z2076,Z2076⟩,⟨(R u57 Z2946 57),Z6724,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R Z519 u43 43),(R Z4242 u86 86),(R Z7643 u28 28),(R Z519 u43 43)⟩,⟨Z1562,Z4876,Z1562,Z1562⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z5563 u93 93),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3337,(R Z6852 u108 108),Z3337,Z3337⟩⟩,⟨⟨(R u71 Z733 71),(R (R Z4370 u93 93) u96 96),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1758,(R Z5263 u86 86),Z1758,Z1758⟩,⟨(R u121 Z2547 121),Z5667,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3546,(R Z6992 u28 28),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3759,(R Z7234 u108 108),(R Z164 u20 20)⟩,⟨(R u116 (R u84 Z1016 84) 116),Z4630,(R u116 (R u84 Z1016 84) 116),(R u116 (R u84 Z1016 84) 116)⟩,⟨Z1977,(R Z5381 u90 90),Z1977,Z1977⟩,⟨Z2834,Z5837,Z2834,Z2834⟩⟩,⟨⟨(R u7 Z344 7),Z3931,(R Z7448 u28 28),(R u7 Z344 7)⟩,⟨(R u121 Z1276 121),(R Z4796 u90 90),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u121 (R u107 Z2121 107) 121),Z5486,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨(R u57 Z3020 57),Z6747,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z561,(R Z4275 u90 90),(R Z7727 u108 108),Z561⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z4902,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2405,(R Z5586 u93 93),Z2405,Z2405⟩,⟨Z3384,Z6886,Z3384,Z3384⟩⟩,⟨⟨(R Z782 u14 14),(R Z4413 u93 93),(R Z782 u14 14),(R Z782 u14 14)⟩,⟨(R u107 Z1802 107),(R Z5293 u86 86),(R u107 Z1802 107),(R u107 Z1802 107)⟩,⟨Z2632,Z5691,Z2632,Z2632⟩,⟨Z3591,(R Z7033 u108 108),Z3591,Z3591⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3606,Z7047,(R u1 Z6 1)⟩,⟨(R u78 Z799 78),(R Z4419 u93 93),(R u78 Z799 78),(R u78 Z799 78)⟩,⟨Z1819,(R Z5305 u86 86),Z1819,Z1819⟩,⟨(R u116 Z2640 116),Z5696,(R u116 Z2640 116),(R u116 Z2640 116)⟩⟩,⟨⟨(R u84 Z186 84),Z3764,(R Z7252 u28 28),(R u84 Z186 84)⟩,⟨Z1032,Z4644,Z1032,Z1032⟩,⟨(R u7 Z1990 7),(R Z5395 u90 90),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2843,Z5845,Z2843,Z2843⟩⟩,⟨⟨(R u71 Z365 71),(R Z3985 u90 90),Z7468,(R u71 Z365 71)⟩,⟨(R (R Z1311 u28 28) u30 30),Z4801,(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨Z2145,Z5491,Z2145,Z2145⟩,⟨(R u121 Z3045 121),Z6756,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨Z577,(R Z4289 u90 90),(R Z7743 u28 28),Z577⟩,⟨(R u1 Z1663 1),(R (R Z5200 u86 86) u90 90),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2425,(R Z5592 u96 96),Z2425,Z2425⟩,⟨Z3412,(R Z6891 u28 28),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3642,Z7106,(R u65 Z23 65)⟩,⟨(R u65 Z853 65),(R Z4447 u96 96),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1851,(R Z5326 u90 90),Z1851,Z1851⟩,⟨(R u116 Z2694 116),Z5736,(R u116 Z2694 116),(R u116 Z2694 116)⟩⟩,⟨⟨(R Z271 u14 14),Z3818,Z7314,(R Z271 u14 14)⟩,⟨(R (R Z1100 u30 30) u54 54),Z4673,(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨Z2030,(R Z5412 u90 90),Z2030,Z2030⟩,⟨Z2866,Z5868,Z2866,Z2866⟩⟩,⟨⟨(R u65 Z422 65),Z4026,(R Z7548 u108 108),(R u65 Z422 65)⟩,⟨Z1379,(R Z4824 u93 93),Z1379,Z1379⟩,⟨(R u107 Z2232 107),(R (R Z5510 u93 93) u96 96),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z3211,Z6795,Z3211,Z3211⟩⟩,⟨⟨(R Z621 u14 14),(R Z4314 u93 93),Z7798,(R Z621 u14 14)⟩,⟨Z1712,(R Z5220 u86 86),Z1712,Z1712⟩,⟨Z2454,(R Z5626 u96 96),Z2454,Z2454⟩,⟨Z3449,Z6923,Z3449,Z3449⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3677,Z7145,(R u1 Z40 1)⟩,⟨Z928,Z4485,Z928,Z928⟩,⟨Z1900,(R (R Z5348 u90 90) u96 96),Z1900,Z1900⟩,⟨(R u116 (R u84 Z2710 84) 116),Z5773,(R u116 (R u84 Z2710 84) 116),(R u116 (R u84 Z2710 84) 116)⟩⟩,⟨⟨(R u7 Z316 7),Z3858,Z7350,(R u7 Z316 7)⟩,⟨(R u71 Z1163 71),Z4719,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2057,(R Z5435 u96 96),Z2057,Z2057⟩,⟨(R u116 Z2911 116),(R Z6493 u28 28),(R u116 Z2911 116),(R u116 Z2911 116)⟩⟩,⟨⟨(R u78 Z477 78),(R Z4207 u86 86),Z7605,(R u78 Z477 78)⟩,⟨(R (R Z1470 u30 30) u61 61),Z4848,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2259,(R Z5531 u93 93),Z2259,Z2259⟩,⟨Z3318,Z6832,Z3318,Z3318⟩⟩,⟨⟨Z705,Z4350,Z705,Z705⟩,⟨Z1744,(R Z5248 u86 86),Z1744,Z1744⟩,⟨Z2507,Z5653,Z2507,Z2507⟩,⟨Z3519,Z6968,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3733,(R Z7184 u108 108),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u116 (R u84 Z1005 84) 116),Z4563,(R u116 (R u84 Z1005 84) 116),(R u116 (R u84 Z1005 84) 116)⟩,⟨(R (R Z1948 u46 46) u54 54),(R Z5366 u90 90),(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R (R Z2769 u118 118) u125 125),Z5820,(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩⟩,⟨⟨(R u71 Z333 71),Z3880,Z7404,(R u71 Z333 71)⟩,⟨(R Z1205 u20 20),(R Z4784 u90 90),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2081,Z5466,Z2081,Z2081⟩,⟨(R u121 Z2957 121),Z6733,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u107 Z538 107),(R Z4250 u86 86),(R Z7688 u28 28),(R u107 Z538 107)⟩,⟨Z1579,Z4883,Z1579,Z1579⟩,⟨Z2334,(R Z5568 u93 93),Z2334,Z2334⟩,⟨Z3353,(R Z6859 u108 108),Z3353,Z3353⟩⟩,⟨⟨(R u71 Z745 71),(R Z4382 u93 93),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1763,(R Z5271 u86 86),Z1763,Z1763⟩,⟨(R (R Z2581 u52 52) u54 54),Z5680,(R (R Z2581 u52 52) u54 54),(R (R Z2581 u52 52) u54 54)⟩,⟨Z3564,Z7003,Z3564,Z3564⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3614,Z7062,(R u1 Z11 1)⟩,⟨(R u1 Z814 1),(R Z4427 u96 96),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1825,(R Z5312 u86 86),Z1825,Z1825⟩,⟨(R u116 Z2645 116),Z5700,(R u116 Z2645 116),(R u116 Z2645 116)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3780,Z7265,(R u7 (R u1 Z195 1) 7)⟩,⟨Z1046,Z4649,Z1046,Z1046⟩,⟨(R u7 Z1996 7),(R Z5399 u90 90),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z2851,Z5852,Z2851,Z2851⟩⟩,⟨⟨(R u71 Z369 71),Z3992,(R Z7479 u108 108),(R u71 Z369 71)⟩,⟨Z1352,Z4807,Z1352,Z1352⟩,⟨Z2160,Z5495,Z2160,Z2160⟩,⟨(R u121 (R u107 Z3056 107) 121),Z6767,(R u121 (R u107 Z3056 107) 121),(R u121 (R u107 Z3056 107) 121)⟩⟩,⟨⟨Z584,(R Z4298 u90 90),(R Z7754 u28 28),Z584⟩,⟨(R u1 Z1674 1),(R (R Z5204 u86 86) u90 90),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2429,(R Z5597 u96 96),Z2429,Z2429⟩,⟨Z3420,Z6895,Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3649,(R Z7114 u108 108),(R u65 Z28 65)⟩,⟨Z869,(R Z4458 u96 96),Z869,Z869⟩,⟨(R u116 Z1860 116),(R (R Z5332 u90 90) u93 93),(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨(R u116 Z2698 116),Z5750,(R u116 Z2698 116),(R u116 Z2698 116)⟩⟩,⟨⟨(R Z296 u86 86),Z3825,Z7332,(R Z296 u86 86)⟩,⟨(R u7 Z1132 7),Z4686,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2041,(R Z5416 u90 90),Z2041,Z2041⟩,⟨Z2873,Z6029,Z2873,Z2873⟩⟩,⟨⟨(R u65 Z430 65),Z4039,(R Z7578 u28 28),(R u65 Z430 65)⟩,⟨Z1389,(R Z4832 u96 96),Z1389,Z1389⟩,⟨(R (R u107 Z2236 107) u108 108),(R (R Z5515 u93 93) u96 96),(R (R u107 Z2236 107) u108 108),(R (R u107 Z2236 107) u108 108)⟩,⟨(R (R Z3234 u61 61) u64 64),(R Z6802 u108 108),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R Z651 u93 93),(R Z4319 u96 96),(R Z7812 u108 108),(R Z651 u93 93)⟩,⟨Z1723,(R (R Z5227 u86 86) u93 93),Z1723,Z1723⟩,⟨Z2472,(R Z5632 u96 96),Z2472,Z2472⟩,⟨Z3472,(R Z6928 u108 108),Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3692,Z7153,(R u1 Z44 1)⟩,⟨(R Z942 u20 20),Z4490,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1914,(R Z5352 u90 90),Z1914,Z1914⟩,⟨Z2719,Z5778,Z2719,Z2719⟩⟩,⟨⟨(R u71 Z320 71),Z3862,(R (R Z7358 u28 28) u108 108),(R u71 Z320 71)⟩,⟨(R u71 Z1171 71),Z4727,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2067,(R Z5441 u96 96),Z2067,Z2067⟩,⟨(R u57 Z2933 57),Z6715,(R u57 Z2933 57),(R u57 Z2933 57)⟩⟩,⟨⟨(R Z490 u90 90),(R Z4215 u86 86),(R Z7614 u108 108),(R Z490 u90 90)⟩,⟨Z1554,Z4861,Z1554,Z1554⟩,⟨(R Z2264 u43 43),(R Z5544 u93 93),(R Z2264 u43 43),(R Z2264 u43 43)⟩,⟨Z3323,(R Z6841 u28 28),Z3323,Z3323⟩⟩,⟨⟨(R u7 Z714 7),Z4358,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1751,(R Z5253 u86 86),Z1751,Z1751⟩,⟨(R u57 Z2521 57),Z5658,(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3525,Z6979,Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3739,(R Z7205 u28 28),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u116 (R u84 Z1009 84) 116),Z4578,(R u116 (R u84 Z1009 84) 116),(R u116 (R u84 Z1009 84) 116)⟩,⟨Z1954,(R Z5374 u90 90),Z1954,Z1954⟩,⟨Z2826,Z5825,Z2826,Z2826⟩⟩,⟨⟨(R u7 Z337 7),Z3884,Z7418,(R u7 Z337 7)⟩,⟨(R (R Z1232 u86 86) u96 96),(R Z4788 u90 90),(R (R Z1232 u86 86) u96 96),(R (R Z1232 u86 86) u96 96)⟩,⟨(R u57 Z2091 57),Z5470,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),(R Z6738 u28 28),(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨Z548,(R (R Z4260 u90 90) u93 93),(R Z7701 u108 108),Z548⟩,⟨(R (R Z1601 u93 93) u96 96),Z4889,(R (R Z1601 u93 93) u96 96),(R (R Z1601 u93 93) u96 96)⟩,⟨(R (R Z2344 u110 110) u125 125),(R Z5574 u93 93),(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,⟨Z3372,(R Z6865 u108 108),Z3372,Z3372⟩⟩,⟨⟨(R u71 Z751 71),(R Z4396 u93 93),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R Z1787 u43 43),(R Z5276 u86 86),(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨(R u116 Z2589 116),Z5684,(R u116 Z2589 116),(R u116 Z2589 116)⟩,⟨Z3570,Z7009,Z3570,Z3570⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3618,(R Z7078 u108 108),(R u1 Z15 1)⟩,⟨(R u1 Z825 1),(R Z4432 u96 96),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1833,(R Z5316 u90 90),Z1833,Z1833⟩,⟨Z2651,Z5704,Z2651,Z2651⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3786,Z7275,(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z1072 u86 86),Z4659,(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R u71 Z2012 71),(R Z5404 u90 90),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z2855,Z5860,Z2855,Z2855⟩⟩,⟨⟨(R u1 Z389 1),(R Z3999 u96 96),(R Z7502 u28 28),(R u1 Z389 1)⟩,⟨(R Z1363 u28 28),Z4811,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R (R (R Z2183 u108 108) u110 110) u122 122),Z5499,(R (R (R Z2183 u108 108) u110 110) u122 122),(R (R (R Z2183 u108 108) u110 110) u122 122)⟩,⟨(R u121 (R u107 Z3060 107) 121),(R Z6775 u108 108),(R u121 (R u107 Z3060 107) 121),(R u121 (R u107 Z3060 107) 121)⟩⟩,⟨⟨(R Z595 u108 108),(R Z4304 u90 90),(R (R Z7763 u28 28) u108 108),(R Z595 u108 108)⟩,⟨(R u65 Z1694 65),(R (R Z5209 u86 86) u96 96),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u107 Z2434 107),(R Z5609 u96 96),(R u107 Z2434 107),(R u107 Z2434 107)⟩,⟨Z3427,Z6900,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3658,Z7127,(R u65 Z32 65)⟩,⟨Z882,(R Z4466 u96 96),Z882,Z882⟩,⟨Z1874,(R (R Z5338 u90 90) u93 93),Z1874,Z1874⟩,⟨(R u116 (R u84 Z2702 84) 116),Z5765,(R u116 (R u84 Z2702 84) 116),(R u116 (R u84 Z2702 84) 116)⟩⟩,⟨⟨(R u7 Z305 7),Z3829,Z7336,(R u7 Z305 7)⟩,⟨(R u7 Z1141 7),Z4700,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2047,(R Z5421 u93 93),Z2047,Z2047⟩,⟨Z2877,Z6245,Z2877,Z2877⟩⟩,⟨⟨Z450,(R (R Z4192 u86 86) u90 90),(R Z7589 u28 28),Z450⟩,⟨(R u84 Z1428 84),(R Z4837 u96 96),(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨(R (R u107 Z2240 107) u108 108),(R Z5522 u93 93),(R (R u107 Z2240 107) u108 108),(R (R u107 Z2240 107) u108 108)⟩,⟨Z3256,(R Z6814 u108 108),Z3256,Z3256⟩⟩,⟨⟨(R u78 Z683 78),Z4329,(R Z7837 u108 108),(R u78 Z683 78)⟩,⟨Z1731,(R (R Z5235 u86 86) u96 96),Z1731,Z1731⟩,⟨(R Z2479 u64 64),(R Z5640 u96 96),(R Z2479 u64 64),(R Z2479 u64 64)⟩,⟨Z3491,Z6939,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3708,(R Z7159 u108 108),(R u65 Z64 65)⟩,⟨(R u84 Z948 84),Z4510,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1922,(R Z5357 u90 90),Z1922,Z1922⟩,⟨(R (R Z2743 u54 54) u61 61),Z5783,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z325 71),Z3868,Z7378,(R u71 Z325 71)⟩,⟨Z1182,(R Z4772 u86 86),Z1182,Z1182⟩,⟨Z2072,Z5449,Z2072,Z2072⟩,⟨(R u57 Z2940 57),Z6720,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R Z515 u43 43),(R Z4236 u86 86),(R Z7627 u108 108),(R Z515 u43 43)⟩,⟨Z1558,Z4865,Z1558,Z1558⟩,⟨Z2308,(R Z5550 u93 93),Z2308,Z2308⟩,⟨Z3331,(R Z6847 u28 28),Z3331,Z3331⟩⟩,⟨⟨(R u7 Z722 7),Z4366,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1755,(R Z5258 u86 86),Z1755,Z1755⟩,⟨(R u121 Z2541 121),Z5664,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3531,Z6987,Z3531,Z3531⟩⟩⟩,⟨⟨⟨Z159,Z3754,Z7220,Z159⟩,⟨(R u84 Z1013 84),Z4587,(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R (R Z1974 u110 110) u118 118),(R Z5378 u90 90),(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,⟨Z2830,Z5831,Z2830,Z2830⟩⟩,⟨⟨(R u7 Z341 7),(R Z3907 u86 86),(R Z7440 u108 108),(R u7 Z341 7)⟩,⟨(R u57 Z1248 57),(R Z4793 u90 90),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u121 Z2115 121),Z5482,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u62 (R u57 Z2972 57) 62),Z6743,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨Z555,(R Z4267 u90 90),Z7713,Z555⟩,⟨(R Z1605 u93 93),Z4897,(R Z1605 u93 93),(R Z1605 u93 93)⟩,⟨Z2401,(R Z5579 u93 93),Z2401,Z2401⟩,⟨Z3378,(R Z6880 u108 108),Z3378,Z3378⟩⟩,⟨⟨Z778,(R Z4410 u93 93),Z778,Z778⟩,⟨(R Z1791 u43 43),(R Z5289 u86 86),(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨Z2625,Z5688,Z2625,Z2625⟩,⟨Z3577,(R Z7023 u108 108),Z3577,Z3577⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3633,Z7096,(R u65 Z19 65)⟩,⟨(R u65 Z845 65),(R Z4441 u96 96),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1845,(R Z5321 u90 90),Z1845,Z1845⟩,⟨Z2657,Z5714,Z2657,Z2657⟩⟩,⟨⟨Z247,Z3803,Z7295,Z247⟩,⟨Z1079,Z4665,Z1079,Z1079⟩,⟨(R u71 Z2019 71),(R Z5408 u90 90),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z2862,Z5864,Z2862,Z2862⟩⟩,⟨⟨(R u1 Z402 1),Z4010,(R Z7522 u28 28),(R u1 Z402 1)⟩,⟨Z1372,(R Z4816 u93 93),Z1372,Z1372⟩,⟨(R (R (R Z2188 u108 108) u110 110) u122 122),Z5505,(R (R (R Z2188 u108 108) u110 110) u122 122),(R (R (R Z2188 u108 108) u110 110) u122 122)⟩,⟨(R (R Z3094 u28 28) u64 64),Z6787,(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨Z599,(R Z4308 u90 90),Z7777,Z599⟩,⟨(R u65 Z1701 65),(R Z5215 u86 86),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u107 Z2439 107),(R Z5614 u96 96),(R u107 Z2439 107),(R u107 Z2439 107)⟩,⟨Z3443,Z6917,Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3668,(R Z7132 u28 28),(R u1 Z36 1)⟩,⟨(R u84 Z894 84),Z4471,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1894,(R (R Z5344 u90 90) u96 96),Z1894,Z1894⟩,⟨(R u116 Z2706 116),Z5769,(R u116 Z2706 116),(R u116 Z2706 116)⟩⟩,⟨⟨(R u7 Z310 7),Z3835,Z7340,(R u7 Z310 7)⟩,⟨(R u7 Z1148 7),Z4710,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2052,(R Z5429 u93 93),Z2052,Z2052⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),(R Z6409 u28 28),(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R Z462 u14 14),(R (R Z4199 u86 86) u93 93),(R (R Z7593 u28 28) u108 108),(R Z462 u14 14)⟩,⟨(R (R Z1443 u90 90) u96 96),Z4843,(R (R Z1443 u90 90) u96 96),(R (R Z1443 u90 90) u96 96)⟩,⟨Z2255,(R Z5527 u93 93),Z2255,Z2255⟩,⟨(R (R Z3260 u125 125) u128 128),Z6822,(R (R Z3260 u125 125) u128 128),(R (R Z3260 u125 125) u128 128)⟩⟩,⟨⟨(R u94 (R u78 Z690 78) 94),Z4342,(R u94 (R u78 Z690 78) 94),(R u94 (R u78 Z690 78) 94)⟩,⟨Z1736,(R (R Z5240 u86 86) u96 96),Z1736,Z1736⟩,⟨(R (R (R Z2503 u108 108) u110 110) u128 128),(R Z5646 u96 96),(R (R (R Z2503 u108 108) u110 110) u128 128),(R (R (R Z2503 u108 108) u110 110) u128 128)⟩,⟨Z3503,Z6952,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3715,(R Z7169 u108 108),(R u65 Z69 65)⟩,⟨(R u84 Z998 84),Z4545,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1928,(R Z5361 u90 90),Z1928,Z1928⟩,⟨Z2761,Z5787,Z2761,Z2761⟩⟩,⟨⟨(R u71 Z329 71),Z3876,(R Z7388 u108 108),(R u71 Z329 71)⟩,⟨Z1197,(R Z4778 u86 86),Z1197,Z1197⟩,⟨Z2077,Z5453,Z2077,Z2077⟩,⟨(R u57 Z2947 57),Z6725,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z522,(R Z4244 u86 86),(R (R Z7648 u28 28) u108 108),Z522⟩,⟨Z1563,Z4877,Z1563,Z1563⟩,⟨(R (R Z2318 u46 46) u61 61),(R Z5564 u93 93),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3339,Z6855,Z3339,Z3339⟩⟩,⟨⟨(R u71 Z736 71),(R (R Z4371 u93 93) u96 96),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1759,(R Z5266 u86 86),Z1759,Z1759⟩,⟨(R u121 Z2548 121),Z5668,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3547,(R Z6995 u28 28),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),Z3760,Z7241,(R Z165 u20 20)⟩,⟨(R u84 Z1017 84),Z4632,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R u7 Z1981 7),(R Z5390 u90 90),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2836,Z5838,Z2836,Z2836⟩⟩,⟨⟨(R u71 Z361 71),Z3947,(R (R Z7449 u28 28) u108 108),(R u71 Z361 71)⟩,⟨(R u121 Z1277 121),(R Z4797 u90 90),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u121 (R u107 Z2123 107) 121),Z5487,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨(R u57 Z3022 57),Z6749,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z564,(R Z4285 u90 90),(R Z7736 u28 28),Z564⟩,⟨(R (R Z1630 u30 30) u64 64),Z4903,(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨Z2409,(R Z5587 u96 96),Z2409,Z2409⟩,⟨Z3385,Z6887,Z3385,Z3385⟩⟩,⟨⟨Z783,(R Z4414 u93 93),Z783,Z783⟩,⟨(R u107 Z1805 107),(R Z5296 u86 86),(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨(R Z2634 u52 52),Z5692,(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3593,Z7035,Z3593,Z3593⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38828 ok38828)
