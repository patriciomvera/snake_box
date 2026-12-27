import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H3_R1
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
private def s10465 : Store4 := (node (node (node (node (node (lf 155653) (lf 1613893) (lf 105565196386356) (lf 155653)) (node (lf 1433739) (lf 53332287332425) (lf 1026937269984591944) (lf 1433739)) (node (lf 2617548835) (lf 1908913) (lf 7305739392490930634764) (lf 2617548835)) (node (lf 1466419) (lf 3359063) (lf 1466419) (lf 1466419))) (node (node (lf 7158066364012550996100) (lf 48933166964745) (lf 12885688384) (lf 7158066364012550996100)) (node (lf 14161240211) (lf 1810589) (lf 5903633718300100444168) (lf 14161240211)) (node (lf 10773348923200854310916) (lf 1802428) (lf 7305631313796454940698) (lf 10773348923200854310916)) (node (lf 31339772698647) (lf 3506547) (lf 31339772698647) (lf 31339772698647))) (node (node (lf 13221798021) (lf 7449731147) (lf 126458467762266) (lf 13221798021)) (node (lf 14563942551) (lf 1603338648727339076) (lf 6789194527430081380360) (lf 14563942551)) (node (lf 129204361732267) (lf 3490077) (lf 7305793448880598712356) (lf 129204361732267)) (node (lf 12685107373) (lf 1106016) (lf 12685107373) (lf 12685107373))) (node (node (lf 221195) (lf 990910679573217428) (lf 8043735279319965663286) (lf 221195)) (node (lf 1286173) (lf 127558852591782) (lf 8559955859918876213260) (lf 1286173)) (node (lf 3154468903) (lf 3359035) (lf 3154468903) (lf 3154468903)) (node (lf 1581121) (lf 864776895194464284) (lf 1581121) (lf 1581121)))) (node (node (node (lf 548899) (lf 15369674949) (lf 105565330604086) (lf 548899)) (node (lf 3288473609) (lf 1777877) (lf 5460866824533992112136) (lf 3288473609)) (node (lf 11476967587) (lf 1859795) (lf 7231817312605183361044) (lf 11476967587)) (node (lf 12282405043) (lf 3318163) (lf 12282405043) (lf 12282405043))) (node (node (lf 1409392645) (lf 12101532535098123534404) (lf 14227767368) (lf 1409392645)) (node (lf 14295474325) (lf 6913040483) (lf 6789122469836043321352) (lf 14295474325)) (node (lf 1026919682161262724) (lf 3318163) (lf 7305658338692754096160) (lf 1026919682161262724)) (node (lf 1515577) (lf 3187075) (lf 1515577) (lf 1515577))) (node (node (lf 581639) (lf 6107603027) (lf 15704342624) (lf 581639)) (node (lf 14563844233) (lf 127558718603460) (lf 5534689831825006821388) (lf 14563844233)) (node (lf 1417261) (lf 3227943) (lf 7231916401692590342182) (lf 1417261)) (node (lf 12953559197) (lf 15435874315) (lf 12953559197) (lf 12953559197))) (node (node (lf 1269899) (lf 1761367) (lf 864793389479493690) (lf 1269899)) (node (lf 18143888187405) (lf 15638257893) (lf 7969687071156861091852) (lf 18143888187405)) (node (lf 11879702695) (lf 3162439) (lf 11879702695) (lf 11879702695)) (node (lf 1597507) (lf 8412679153700431380508) (lf 1597507) (lf 1597507)))) (node (node (node (lf 1597573) (lf 98531217785703672605851654) (lf 125356540198966) (lf 1597573)) (node (lf 1812127763) (lf 14698569883) (lf 6272523563778688778248) (lf 1812127763)) (node (lf 12013854883) (lf 7986798679) (lf 7305631310497920057364) (lf 12013854883)) (node (lf 1387139475112869924) (lf 3457381) (lf 1387139475112869924) (lf 1387139475112869924))) (node (node (lf 10000343173) (lf 14698504387) (lf 15301640264) (lf 10000343173)) (node (lf 10256777031044682629126) (lf 15772459235) (lf 7231862342004387381256) (lf 10256777031044682629126)) (node (lf 10847144907794593103878) (lf 3293449) (lf 6789167521225479897124) (lf 10847144907794593103878)) (node (lf 1515703) (lf 11543863340) (lf 1515703) (lf 1515703))) (node (node (lf 1630343) (lf 14430134419) (lf 7084387492795500675124) (lf 1630343)) (node (lf 14564139145) (lf 127558718357668) (lf 6124985642184786214924) (lf 14564139145)) (node (lf 26941055082509) (lf 3195179) (lf 7305793452179133595690) (lf 26941055082509)) (node (lf 7084401006900703232156) (lf 119856096346202) (lf 7084401006900703232156) (lf 7084401006900703232156))) (node (node (lf 80999653353768227677749252) (lf 14564384919) (lf 981890277923422272) (lf 80999653353768227677749252)) (node (lf 103914386186381) (lf 129207851638955) (lf 6789140486433576091660) (lf 103914386186381)) (node (lf 1433767) (lf 3408201) (lf 1433767) (lf 1433767)) (node (lf 13624713411) (lf 11543314476) (lf 13624713411) (lf 13624713411)))) (node (node (node (lf 1597579) (lf 126458200121478) (lf 12885491776) (lf 1597579)) (node (lf 10403111059) (lf 1810651) (lf 7305541231908302716936) (lf 10403111059)) (node (lf 8338730055520019054755) (lf 1900760) (lf 7231862349700968775702) (lf 8338730055520019054755)) (node (lf 846777897163571364) (lf 3342703) (lf 846777897163571364) (lf 846777897163571364))) (node (node (lf 11074117765) (lf 1663117) (lf 14362083414) (lf 11074117765)) (node (lf 12416376981) (lf 15504007363) (lf 6494019600652427411464) (lf 12416376981)) (node (lf 1035927981531652230) (lf 3293455) (lf 7305703376888051138596) (lf 1035927981531652230)) (node (lf 172627285393434) (lf 1138760) (lf 172627285393434) (lf 172627285393434))) (node (node (lf 9740205138888510980100) (lf 1531272257522515988) (lf 7896161325630509187124) (lf 9740205138888510980100)) (node (lf 120407060603027) (lf 128108608643271) (lf 7231790286609372577804) (lf 120407060603027)) (node (lf 846771849111306380) (lf 3375413) (lf 7305739412282139934768) (lf 846771849111306380)) (node (lf 1532087) (lf 10469769244) (lf 1532087) (lf 1532087))) (node (node (lf 774704907278172292) (lf 1777753) (lf 8043735284817523802176) (lf 774704907278172292)) (node (lf 2214846487) (lf 129207784521898) (lf 7969759128750899150860) (lf 2214846487)) (node (lf 1369129474381430800) (lf 3391829) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 14161600707) (lf 11543511084) (lf 14161600707) (lf 14161600707))))) (node (node (node (node (lf 286725) (lf 55531042054213) (lf 12080185396) (lf 286725)) (node (lf 11678072966) (lf 14564384981) (lf 119853210615880) (lf 11678072966)) (node (lf 2885984291) (lf 1900720) (lf 7305793435686459179020) (lf 2885984291)) (node (lf 3691421747) (lf 3473751) (lf 3691421747) (lf 3691421747))) (node (node (lf 1089541) (lf 48933166948361) (lf 125357211287616) (lf 1089541)) (node (lf 1220629) (lf 1794263) (lf 6493929528659879837704) (lf 1220629)) (node (lf 810742502000967812) (lf 794689) (lf 7969714100451206758426) (lf 810742502000967812)) (node (lf 12416639143) (lf 3539315) (lf 12416639143) (lf 12416639143))) (node (node (lf 73735) (lf 7449731143) (lf 128657491050586) (lf 73735)) (node (lf 12416376969) (lf 1603338648727339044) (lf 7231916385199915925512) (lf 12416376969)) (node (lf 6862972516324592599178) (lf 3195173) (lf 7969876235535350530084) (lf 6862972516324592599178)) (node (lf 12685107357) (lf 1138784) (lf 12685107357) (lf 12685107357))) (node (node (lf 352267) (lf 972894631594852500) (lf 981884780768084022) (lf 352267)) (node (lf 18143888236565) (lf 127008761233574) (lf 666609718046916620) (lf 18143888236565)) (node (lf 7449468971) (lf 3522875) (lf 7449468971) (lf 7449468971)) (node (lf 35737953509409) (lf 864776896805077020) (lf 35737953509409) (lf 35737953509409)))) (node (node (node (lf 1138821) (lf 15369543813) (lf 12214403126) (lf 1138821)) (node (lf 3288604689) (lf 190221619183642) (lf 5682227753418909384712) (lf 3288604689)) (node (lf 12013838499) (lf 1859763) (lf 7305604288900155785236) (lf 12013838499)) (node (lf 12550840499) (lf 3408225) (lf 12550840499) (lf 12550840499))) (node (node (lf 2483134469) (lf 12101532535098123517960) (lf 14362001480) (lf 2483134469)) (node (lf 12147925125) (lf 7181475939) (lf 6272631650169745866760) (lf 12147925125)) (node (lf 1026919682631049348) (lf 3178761) (lf 7231952427191074488352) (lf 1026919682631049348)) (node (lf 35737953558581) (lf 3219847) (lf 35737953558581) (lf 35737953558581))) (node (node (lf 1122439) (lf 14430150867) (lf 126459138850916) (lf 1122439)) (node (lf 12416458889) (lf 127558718603428) (lf 5682263784414951669772) (lf 12416458889)) (node (lf 26941055131685) (lf 3260711) (lf 7305703377987562766374) (lf 26941055131685)) (node (lf 12685058221) (lf 15704612970) (lf 12685058221) (lf 12685058221))) (node (node (lf 1400971) (lf 12618104419557713788998) (lf 8043744288718243676218) (lf 1400971)) (node (lf 1279038238836817932) (lf 1908967) (lf 7231844329804901122060) (lf 1279038238836817932)) (node (lf 1450159) (lf 3260743) (lf 1450159) (lf 1450159)) (node (lf 4765294659) (lf 98967589650476) (lf 4765294659) (lf 4765294659)))) (node (node (node (lf 1204359) (lf 98531217821735768159698950) (lf 126456051843126) (lf 1204359)) (node (lf 10403094675) (lf 14698504347) (lf 6493884492663606050824) (lf 10403094675)) (node (lf 15235080355) (lf 7986798647) (lf 7969714097152671875092) (lf 15235080355)) (node (lf 1387139475112869908) (lf 3506533) (lf 1387139475112869908) (lf 1387139475112869908))) (node (node (lf 11074084997) (lf 15772377291) (lf 15435874376) (lf 11074084997)) (node (lf 10256777044238822162438) (lf 15369789635) (lf 7305649318299359805448) (lf 10256777044238822162438)) (node (lf 10847144912193109417990) (lf 3195149) (lf 7305676355290286866468) (lf 10847144912193109417990)) (node (lf 1515701) (lf 12886007872) (lf 1515701) (lf 1515701))) (node (node (lf 1122313) (lf 14698569923) (lf 864790089333997620) (lf 1122313)) (node (lf 828750302433935496) (lf 1892455) (lf 6272559594774731063308) (lf 828750302433935496)) (node (lf 97318390292645) (lf 3178801) (lf 7969876238833885413418) (lf 97318390292645)) (node (lf 1581243) (lf 105563585773596) (lf 1581243) (lf 1581243))) (node (node (lf 9887652990688889487364) (lf 14430134471) (lf 1026926274868215872) (lf 9887652990688889487364)) (node (lf 6936696433977169445004) (lf 15772434634) (lf 7305649320498383061004) (lf 6936696433977169445004)) (node (lf 1450033) (lf 3457353) (lf 1450033) (lf 1450033)) (node (lf 14161584323) (lf 116559775957036) (lf 14161584323) (lf 14161584323)))) (node (node (node (lf 1335443) (lf 1035945575395639430) (lf 116561118134336) (lf 1335443)) (node (lf 12013723795) (lf 14832853149) (lf 7969624018563054534664) (lf 12013723795)) (node (lf 1351717) (lf 1900728) (lf 7231916392896497319958) (lf 1351717)) (node (lf 846777897163571348) (lf 3482023) (lf 846777897163571348) (lf 846777897163571348))) (node (node (lf 13221601413) (lf 1810629) (lf 125358687682646) (lf 13221601413)) (node (lf 14563860629) (lf 8634112179769926238370) (lf 7231889363602151653384) (lf 14563860629)) (node (lf 58827831877675) (lf 3162391) (lf 7969786163542802956324) (lf 58827831877675)) (node (lf 12550758555) (lf 14228185172) (lf 12550758555) (lf 12550758555))) (node (node (lf 1188989885118226438) (lf 1531270608053633044) (lf 7084387493895012302902) (lf 1188989885118226438)) (node (lf 120409073868947) (lf 128108608413863) (lf 7305577262904345001996) (lf 120409073868947)) (node (lf 1433647) (lf 3473717) (lf 7305793455477668479024) (lf 1433647)) (node (lf 1532079) (lf 125354795368476) (lf 1532079) (lf 1532079))) (node (node (lf 253969) (lf 53332287348821) (lf 954868680561950784) (lf 253969)) (node (lf 2080595991) (lf 1648378493627318318) (lf 6789194529629104635916) (lf 2080595991)) (node (lf 11879702701) (lf 3473749) (lf 11879702701) (lf 11879702701)) (node (lf 15235342531) (lf 125355869110316) (lf 15235342531) (lf 15235342531))))) (node (node (node (node (lf 548869) (lf 14295802051) (lf 119858847760436) (lf 548869)) (node (lf 3288473613) (lf 14564384981) (lf 125351037239368) (lf 3288473613)) (node (lf 2886000675) (lf 811091) (lf 7969876222341210996748) (lf 2886000675)) (node (lf 3959857203) (lf 3359067) (lf 3959857203) (lf 3959857203))) (node (node (lf 1409359877) (lf 57729259970569) (lf 126456722931776) (lf 1409359877)) (node (lf 46732801187861) (lf 1786070) (lf 5903651732698609958920) (lf 46732801187861)) (node (lf 1026919682631049378) (lf 3187075) (lf 7231916395095520575514) (lf 1026919682631049378)) (node (lf 12282388631) (lf 3252619) (lf 12282388631) (lf 12282388631))) (node (node (lf 188423) (lf 1728595) (lf 15301640288) (lf 188423)) (node (lf 14563860617) (lf 1603336999258325028) (lf 7305703361494888349704) (lf 14563860617)) (node (lf 8633913991695816810634) (lf 3162407) (lf 7969885242734605287460) (lf 8633913991695816810634)) (node (lf 12953559221) (lf 15301927012) (lf 12953559221) (lf 12953559221))) (node (node (lf 614411) (lf 990909030104334484) (lf 864793387868880954) (lf 614411)) (node (lf 18143888236557) (lf 1908841) (lf 7231817308207136849932) (lf 18143888236557)) (node (lf 7449468967) (lf 3350935) (lf 7449468967) (lf 7449468967)) (node (lf 4362477601) (lf 8412670146501176623132) (lf 4362477601) (lf 4362477601)))) (node (node (node (lf 1204357) (lf 1026937276495052932) (lf 119858981978166) (lf 1204357)) (node (lf 1204243) (lf 1558295504352788506) (lf 5903588682303826657288) (lf 1204243)) (node (lf 15235063971) (lf 1728691) (lf 7969687075554907602964) (lf 15235063971)) (node (lf 12282388627) (lf 3514795) (lf 12282388627) (lf 12282388627))) (node (node (lf 4630683653) (lf 1663051) (lf 14630469704) (lf 4630683653)) (node (lf 7822230220957683957892) (lf 7181492323) (lf 6493992579054663139336) (lf 7822230220957683957892)) (node (lf 1368103) (lf 3227913) (lf 7305739403486046912544) (lf 1368103)) (node (lf 12416639157) (lf 3416479) (lf 12416639157) (lf 12416639157))) (node (node (lf 1237127) (lf 14698586323) (lf 864785691287486508) (lf 1237127)) (node (lf 14563942537) (lf 1044961022799544484) (lf 5903624713299868942348) (lf 14563942537)) (node (lf 26941055131661) (lf 3309863) (lf 6789194546121779052586) (lf 26941055131661)) (node (lf 12685058205) (lf 105562444988480) (lf 12685058205) (lf 12685058205))) (node (node (lf 1663115) (lf 14564384979) (lf 954868679756546112) (lf 1663115)) (node (lf 103914654638235) (lf 1908965) (lf 7305631306099873546252) (lf 103914654638235)) (node (lf 11745452199) (lf 3293511) (lf 11745452199) (lf 11745452199)) (node (lf 5033746499) (lf 100067101294636) (lf 5033746499) (lf 5033746499)))) (node (node (node (lf 1204363) (lf 117661100425350) (lf 12482838586) (lf 1204363)) (node (lf 12013707411) (lf 990912328639266970) (lf 6789032397843495747592) (lf 12013707411)) (node (lf 12013887651) (lf 7986667575) (lf 7231844335302459260950) (lf 12013887651)) (node (lf 1387139475112755220) (lf 3539301) (lf 1387139475112755220) (lf 1387139475112755220))) (node (node (lf 13221568645) (lf 1053962173196812426) (lf 14227865684) (lf 13221568645)) (node (lf 10256777044239291965446) (lf 15369789603) (lf 7969732104954111623176) (lf 10256777044239291965446)) (node (lf 819750800901554310) (lf 3162383) (lf 7969759141945038684196) (lf 819750800901554310)) (node (lf 1581241) (lf 12886040640) (lf 1581241) (lf 1581241))) (node (node (lf 1188959098322862084) (lf 14698569875) (lf 954862082686779444) (lf 1188959098322862084)) (node (lf 972865490509791368) (lf 61029942616103) (lf 6493920523659648335884) (lf 972865490509791368)) (node (lf 792728653582860428) (lf 3211569) (lf 7969885246033140170794) (lf 792728653582860428)) (node (lf 1581239) (lf 10469572636) (lf 1581239) (lf 1581239))) (node (node (lf 10537246853) (lf 14430036119) (lf 1035933474257174592) (lf 10537246853)) (node (lf 8117288054694580748428) (lf 15772434602) (lf 7969732107153134878732) (lf 8117288054694580748428)) (node (lf 11215908654132681342992) (lf 3244363) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 15235326147) (lf 117659287601196) (lf 15235326147) (lf 15235326147)))) (node (node (node (lf 1597587) (lf 48933166964805) (lf 117660629778496) (lf 1597587)) (node (lf 14161207443) (lf 1810645) (lf 5682263782215928414216) (lf 14161207443)) (node (lf 55528894341157) (lf 1769656) (lf 7305703369191469744150) (lf 55528894341157)) (node (lf 828761849185206420) (lf 3359091) (lf 828761849185206420) (lf 828761849185206420))) (node (node (lf 11074183301) (lf 1810573) (lf 14630518874) (lf 11074183301)) (node (lf 10805764233) (lf 1876069) (lf 7305676339897124077576) (lf 10805764233)) (node (lf 90067113590792198824411146) (lf 3277079) (lf 7231952429390097743908) (lf 90067113590792198824411146)) (node (lf 846779546229620890) (lf 14362402902) (lf 846779546229620890) (lf 846779546229620890))) (node (node (lf 9195012228) (lf 1531272257522401300) (lf 837769592691966006) (lf 9195012228)) (node (lf 837755303000948874) (lf 127558852821190) (lf 7453151215494289850380) (lf 837755303000948874)) (node (lf 3288719399) (lf 3506485) (lf 7969876242132420296752) (lf 3288719399)) (node (lf 1499311) (lf 128653330300956) (lf 1499311) (lf 1499311))) (node (node (lf 647199) (lf 48934106603593) (lf 981890278326222912) (lf 647199)) (node (lf 1318945) (lf 13503516619794991923246) (lf 7969786150348663422988) (lf 1318945)) (node (lf 12953460909) (lf 3490133) (lf 12953460909) (lf 12953460909)) (node (lf 14161633475) (lf 128654404042796) (lf 14161633475) (lf 14161633475))))) (node (node (node (node (lf 286739) (lf 15369543875) (lf 12080382004) (lf 286739)) (node (lf 2214731785) (lf 1777879) (lf 8412679184486756958292) (lf 2214731785)) (node (lf 11208532131) (lf 1666396739890462770) (lf 7969885229540465754124) (lf 11208532131)) (node (lf 3959873587) (lf 3440987) (lf 3959873587) (lf 3959873587))) (node (node (lf 4630585349) (lf 57730333745161) (lf 128655746220096) (lf 4630585349)) (node (lf 10537312389) (lf 193520556769312) (lf 6125039683181291503624) (lf 10537312389)) (node (lf 1026915284114751620) (lf 3285391) (lf 7231871362397781671968) (lf 1026915284114751620)) (node (lf 828762948696850582) (lf 3449251) (lf 828762948696850582) (lf 828762948696850582))) (node (node (lf 319495) (lf 5839167571) (lf 15435874400) (lf 319495)) (node (lf 12416360585) (lf 1603338648727093284) (lf 7969786148149640167432) (lf 12416360585)) (node (lf 8633913991695749628042) (lf 3211559) (lf 8560181053094384680996) (lf 8633913991695749628042)) (node (lf 12953559213) (lf 15436144742) (lf 12953559213) (lf 12953559213))) (node (node (lf 1155211) (lf 990910679573102740) (lf 7822284280641524072506) (lf 1155211)) (node (lf 15944730714125) (lf 57731273498697) (lf 7305604284502109274124) (lf 15944730714125)) (node (lf 11879702699) (lf 3547567) (lf 11879702699) (lf 11879702699)) (node (lf 12953526433) (lf 8486457122796149047324) (lf 12953526433) (lf 12953526433)))) (node (node (node (lf 1335429) (lf 56630687899719) (lf 12214599734) (lf 1335429)) (node (lf 1543675923) (lf 14698569931) (lf 6051162634893771505672) (lf 1543675923)) (node (lf 11476983971) (lf 15168323762) (lf 7231844334202947633172) (lf 11476983971)) (node (lf 6863008549520194945170) (lf 3391845) (lf 6863008549520194945170) (lf 6863008549520194945170))) (node (node (lf 9463472261) (lf 12175328513094792527882) (lf 786504) (lf 9463472261)) (node (lf 10256632915856606773254) (lf 15504023779) (lf 6789140484234552836104) (lf 10256632915856606773254)) (node (lf 10846928735012479320070) (lf 3260681) (lf 7231871364596804927524) (lf 10846928735012479320070)) (node (lf 12416639157) (lf 3383707) (lf 12416639157) (lf 12416639157))) (node (node (lf 1368199) (lf 14430134467) (lf 94564443029548) (lf 1368199)) (node (lf 14564139169) (lf 125909249589412) (lf 6051198665889813790732) (lf 14564139169)) (node (lf 24741897609229) (lf 3326247) (lf 7969786166841337839658) (lf 24741897609229)) (node (lf 12684992669) (lf 981890281211904064) (lf 12684992669) (lf 12684992669))) (node (node (lf 1155085) (lf 14564384967) (lf 963875879145504832) (lf 1155085)) (node (lf 103914386186389) (lf 61030076604459) (lf 7969714092754625363980) (lf 103914386186389)) (node (lf 1433771) (lf 3342663) (lf 1433771) (lf 1433771)) (node (lf 13356277955) (lf 105564659515436) (lf 13356277955) (lf 13356277955)))) (node (node (node (lf 1335435) (lf 126457193447558) (lf 12483035194) (lf 1335435)) (node (lf 14161191059) (lf 14832853205) (lf 7231754255613330292744) (lf 14161191059)) (node (lf 15235113123) (lf 15638143161) (lf 7305631311597431685142) (lf 15235113123)) (node (lf 103915996881045) (lf 3285391) (lf 103915996881045) (lf 103915996881045))) (node (node (lf 10000375941) (lf 1663173) (lf 119861129461846) (lf 10000375941)) (node (lf 963870385950048390) (lf 15772475619) (lf 6494001586253917896712) (lf 963870385950048390)) (node (lf 1035923583015338118) (lf 3260687) (lf 6789194542823244169252) (lf 1035923583015338118)) (node (lf 172627285393450) (lf 1105992) (lf 172627285393450) (lf 172627285393450))) (node (node (lf 9740205138888510980100) (lf 1531272257522516036) (lf 963869282075738164) (lf 9740205138888510980100)) (node (lf 50031738724379) (lf 61029808136231) (lf 6789068428839538032652) (lf 50031738724379)) (node (lf 846773498580123788) (lf 3244337) (lf 7231952435987167510576) (lf 846773498580123788)) (node (lf 1581231) (lf 116558702215196) (lf 1581231) (lf 1581231))) (node (node (lf 11610988677) (lf 972895731106496662) (lf 1053947873035092032) (lf 11610988677)) (node (lf 2214846491) (lf 15772237994) (lf 6789167508031340363788) (lf 2214846491)) (node (lf 1369121227842879504) (lf 3375445) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 13624729795) (lf 119858310889516) (lf 13624729795) (lf 13624729795)))) (node (node (node (lf 1597603) (lf 40136939708425) (lf 119859653066816) (lf 1597603)) (node (lf 12013756563) (lf 14832803997) (lf 5903624711100845686792) (lf 12013756563)) (node (lf 10773132750418740527108) (lf 1810621) (lf 7231844337501482516506) (lf 10773132750418740527108)) (node (lf 1499191) (lf 3424627) (lf 1499191) (lf 1499191))) (node (node (lf 13221666949) (lf 120959836651660) (lf 125358956118106) (lf 13221666949)) (node (lf 12416458903) (lf 57731139018789) (lf 7969759126551875895304) (lf 12416458903)) (node (lf 96218878664867) (lf 3293463) (lf 7305739405685070168100) (lf 96218878664867)) (node (lf 12685107381) (lf 14362435670) (lf 12685107381) (lf 12685107381))) (node (node (lf 106507) (lf 990910679573217476) (lf 8043645207327418089526) (lf 106507)) (node (lf 981886983751221386) (lf 127558852821158) (lf 7969660049559096819724) (lf 981886983751221386)) (node (lf 7449485359) (lf 3522869) (lf 7969885249331675054128) (lf 7449485359)) (node (lf 105565600006318) (lf 7084387479601361141788) (lf 105565600006318) (lf 105565600006318))) (node (node (lf 81605370723245044590002182) (lf 53332287348809) (lf 116554675683400) (lf 81605370723245044590002182)) (node (lf 12886220956) (lf 1648378493358686254) (lf 7231952416195958210572) (lf 12886220956)) (node (lf 105564995961004) (lf 3539285) (lf 105564995961004) (lf 105564995961004)) (node (lf 15235375299) (lf 100067638165556) (lf 15235375299) (lf 15235375299))))))
set_option maxRecDepth 524288 in
private def p10465 : Prog := (q (q (ReplayFast.packedGroup 6 0xb3608e84ec84af0a0412b42ad855a0cea157c2af0599165e124828a884306ac2104267853e099a2cac24b0506097a133c28904cd164e01b807884cf02a41334591823a0fe2132c29f015209921c9c11d07ed00f6020803d04c9095e10183a304ae0e4a2c7c11d07dd15e6020820c84bb09741c9452385d614860da831a866b060c1898334856b1004191840684170b44165820b056913b60c1819089d30a1c18c44e783620e92262c2eb06350b3e17581ff83620c6a0f8c01f002207fc0f882ce84bb0da412e4487855e0ba41654481885e0c8c20c425184a20c3a22bc2030ae106de0c28311055206da0cac19504b909ee243827f0901043e140827b08ad017e087816d028d00ae015805e894b06d4297449f85ae0012004c01b001a04a2002c00900090dfe01e80ac83db0dfc0f6852285230284148449d85ae15e2246c29d04c90b3e09182ce86ff03a407184e8847b08f4190405f82a2017a0cac37f06be0652245c32b00a90f16082812a864b05841924375843a1312196c32d06e90f061e0852101ce13b21e0c0e901c6139a1dec23305e50b1e163849f0912039424e42c7858e123407384a4858f03a4071848a8423047416340098012000c10842c185520b021d9c1b1063909ae1d981b504d60c721ddc1bf06410ede0e6856087070a6c190426b84f20a24143826b036a0eca135c31b05ca0bac176826a86cb072c093426b876e0f1c135820f077909ae1de83bb078a091c101826b04520d941c143b387820c8c1d9458d82ba04aa002c00502610466184830d0231162e080857982ca04c2148c2910af1044608881348387070c2b040ef81de024a1c3c04f026e005c0414187830e035c1c343a384060aae15582c085870b0c1d183948a5f0a2418e45198a7a14640d0852e8b1306d42c4857302260a922c4c1b50b12059c1524589836a0a6418d806d00ce006400582ed041a08fa1adc1b502cd0cee19d825786d2095a1a6c34d06b5161e0e3806700d605f40ab41938306064a2c2c2ab058515ce0368069052e15ca2c1c35f06fd15ce12682948ad70d3416044ef80da01ac17b41ed81ce13ba0b3c2870639045608a8117061d054e12081ed05ae084a084c16702a604240a1456782d6077a2afc06b02de020a047c08f0122132a0bbc33302ed157604c804c8ab709bc10c43af83760eb60b781de875706ec10b43a985520b0a12cc24704f609621d2c2ed0635024e04980dc83ef07dc05b43a386be0642182c353071e0b04182825684c7092c13143a1849609820e2c1c506410e760c4819c86c30d841a842b5856a00821cdc17b010503ae05280ea851b0924146439985320a52112c0270112089402b4331856e0bca108c2110662015a1c8c3910abe088c2ad4391843e08842ae438d81320372183c09f031603720fdc275042907e60fd81f9061d06de18381b6833306240cc438980160172018c03100b90b1615482c486fb05ac041437983e6083217cc2b105f10dce113805a86c7057416a856b02610c1e1b1830683eb0a7419041f383ea07cc187432d865a01521aac355042104ae023812a86cf01442b3400580920012097c0510105015e021805680e7011c097405f80be01ca108c049042101c602f8070845f019411742138092084a098c047026104ce02381328163011405840b3808a02ca05ac045016901fe1d4807e86c70d9c1b1435f86ce0d7a1b4c38d06f90d061c6834086cb0e6c1b9434d87360e4219ac3af06690d0e1b28398867f0eac1a1430787460c1a19dc3a1060d0cd61ce8306842f01ac2b94135809e04d209bc04f026d04e60278138828f01ac0a3414380d6050a0a2c06b028902de0288216809b013405b407980ce01e206ec06901b90866028821881eb07dc10a40f381ea0c7c079402f805e017210dc051043502be07d81a1015d0cc61b4832a80ab010c02a405b8086016a0b4c04f02d2020a03fc33500fd04ae0958130815f010c0578389069a04bc0038003067502be0218331067e02ba1b7c36506dd04f6031813c86730ce403f4353875a0de21a8c185032506e60c281b8869306140c84345874a0d22196c3a506590cf61a9817686530eac1a84325808e0cf202cc08502a205da002c345069a0c94194832b06da001402c4355869a0e241b6433d820a04c2193c045064d02be02a8001015d00ce019805c86670ccc1d58354866f01b4041432780fe0c9c19b4005800a0842193c327067a02ba2c0c3a906890da61d48368867702bc02a833b07520caa092c06b024908d603682348aff0ca41a6412b869a01fc1948338824b05bc0a2400f824a003c09540df80d2026406f417582ea0d4e03f835307520cd2083c04f02e2041c09b457d806a01722bcc06901bd0d862bc836082270a0c18e41118222044c187426b8622083c135419b8312066a2bdc1b3033515e61d783588aef092412c43a785320c821c2c3af07090e7e1758318870f0a2c1838387074e0e7a1c0c26b06ee0ebc1c04575861e0aee00d801d057515ce0b781428ae309f42b7c24704ad141628281510ab915b603681f7046915ae0bb834507520d4a2b4c1c706410e5e1cb833c8acf085c16cc2d9061d04360df818b0331042e085810d061d0856028821483df01440f7821680bb012c02e45658096085a150c2a10ac7073c190456185420c821c7c3ad071d) (q (ReplayFast.packedGroup 6 0xdf200ac16909a1004e0fb84dc800f011c26d82fb0092001c02584d1008e136c27182d702de134c192834f06de047a003c0070112017c26a40078046132413480550996004c00a800701f2133404182a503ae036407f4007800e016c271400780961344030819f008e136c1b1804b09a20154265802309920114003801b044a04ac269810103760eac1d784cf021205240f0817509a9018627180230992001c046832700b7011c26d804b09a20b5c02a84cb003a018c03283c909a61374149823505e20b8a02ac4e30096134401184c901f6011c26d800705ae090c03f8048809705c40244047842e122402a82d30096067c01184c9000e007403e84d10342135c030807b01f203ec26684cb03ce027c05083af09a6041409885810656016c10a836704de011c270406180fa134400a800700aa0b4c030812f00ff05ac0b784d509a60224112407d8096067c00d81710269018602a801d0026157c047821480bf004c00a837c80ab007405b404b801a02f400e821504de012c26a8089003a02dc1698215000e137c02f8397065e015426882db06e6138202fc0230992023413480b2809705ac00a812e8047138c024802302d61352011c049004605c42684047844e137a011c01d0046090c0fd84da8047011c0448023009202642658061013a026c003801d067215fc0b784d3020a06e424e84890096136a011c0490132132c04e809b000e007403d807d01ee1334011817109c61224268804b09b6039c11080c0809703a413a84e105b2086a024c0150026020a003c4e30092001c0ad801b009601240b184d305e2057c26a805f000e056c00d813706020b7202fc4e302b6001c00d813500be1374024816309a60bc400e818d00fd017e024800702b6006c116804b866204da024c00702b6006c09a800709c6058c26981d900bd001e05884d08003000426d8023099a001c26f80c50242008c266830109aa022c271815f048600cc267804900960344268814309a6018c0a5833c81a30c0426a84e302be00cc267810301a1048602583c102420df426a412182e60c0a003c00109b600cc267800709aa15f41c484d902d207ac10e84d1053e138a003c57d000d040e01184cd03c60404045849d068a0d5c0bc40078002136c26c821d02e600cc267804b0206050c00384d282070d5427140018a1602dc00084d105b613841e0804b0afa00cc0a18169055e0afc1b04001842a09d42718023099a132407c800081a3034426b4089811602242668023091101fe1288214800704ac03f8003091503a602883c10106157c0b8816b09a6134426a8063020a024404482130b1902f602e8488816b072c0cd40b182ca138a011c0b100461342058c04b078205c4041407383f202da011c04b0abe134c0b08033099e040409680cd0afa017405e80cb09be136400580110046132426b837d034213540aa807309c6052c1a3835507e20cfc10a812104c6080c1f9409185aa138a047c4e30486090426d84dd01d20a8c2b6400782aa052c1f8400184d2059400384db000204f40a9400180960d1c1a58329067e0e5c05a80b103420004048808f00d200cc2af84cf0106134c0b5810309a9054e2c58033099d001e134816505ae001c08fc153023e137411b84d8800f0dac1b683970afe02c40038130818b03e406284c886c70b5c27140c18182137a1b0c4d3099e13540aa814b07f50bee12184e2844b018c1e2421380f60b54192834f06860894177821309b9089616a815d05f5084e02882d50abe134c082832506c616040a5832b099e08dc26c8225006612220dcc1050372127426d41b9820a0594098813d85a6142c2b2411f85ae07ac12182128207040c0a5811f027a0d840dc4037806e02b21e1c03f0159056603383c302b112e604f80dc895b10042c78422895713bc249c26b0b35124618482dc83db07b427e43c38016005c09443c18b120ed419183c287630f041d8448f80ce01ac0c7c18f0922123c0a58492892305340a784ac857f133c15f84d8831f124425581510971007e00f801d031d13ae00e825301ba0e6217cc06b00da0be2272c5910889127e176859a851f09bc07a41fd83fa0a3c11a43a182e2068c088425f853a082412f4297852e0c821c0c0b907410ade2b78247070103a615b82f481cf090c24f40e381d2039c07184ea81d31394074851e87630ec426d450b8022017227ec4df0a1a039428944f98a12039428743b18a220394285435589b2134426d8243020207ac10e8354842f003402e4115822a085a179c01f003a063c0f9419384660e620b6c0a503250516035806702aa0ec20a1c06b02da020a08bc1450286045c17942b185620bd227bc35306e113d60c9858304b1015e0448056853f090c080835482fb05f418140a9853e02a2015c08500550d5616b8355093901561a5832f00aa000c09842b985720852174c2e90b350d46052835088bb072c190445983ae020a22ac03b007e03ca187c06700da08fa0dec06900d606f213fc54d0a62054427b417f82fe153c27e814f0a7505fe0bf814b02a213e20bfc4f5029a14d2087c08102fd025e087845904fe115204ac095012e0c3a0c2c18503061172282c5050a85049e00f81268b370df41814599870a165a276c58304b50b0e18c831d05ca06a4161433b8646106a130c283074102a6054828904c1) (ReplayFast.packedGroup 6 0x1fa014c1b301690096012802880db01ac07d4069802606d42404013874a004a025c04b05da159c181404b85da05f2016c04f081e10842034029805200b424b4041846a00e6025814105320eec0e1800f00d200e40208123002e02b2034c299009605041dd800f00da02b201cc039047d012e0a4804b01b601a4176809c80970524176804b05a20c2411b8398823b0ffc1f6811d0821000e00180d28293051c14c80f6828f076c024414383520c6a07bc00b0ae603da0a0c1c1074d04f60fa857882330e64010c119004104ee124825682730bb42904121824212b209bc1af073904d608e82c48267149c0d0852a826312fc2aa821f0aa50076006801c824f049c211412f8a02125410f84fe8213042429e412d83ba012202cc4250836016420e412b800207b410e83b0809f013c0d4812b03aa0c8c02781a9074a108a095c3a508890406140827a816b02d40e58101059e041c05d831c820f0624083404f835201c4167831b008e0b940958435088e10e4027842e82570af40098071059e011c0d4831d04f2075419d8323084a047c20e41278836080c20c41218646022a08fc203041e0c4415b4039807201e2083c107034d026e184809a822f00d4106409b875a0bd200ac015077a0c2404d411380a2074203dc28300f504461a68210821312bc10f853e820b073c1c140a5814a13b40b6410382a2141a080c1ad033103ee033817f0289038e1fc832307dd000607184f9000103e600580f78032083418740f5895203d4295408f811e145207ac21f0a59037602080dc81cb0ec4163821f01c6000407a80e50a1103d6287821f0a21007600e820c81d70a7411f403f807e0832074c5590aae087c26040e78a92087c2a540dd824e083206cc20304ba0e8a02cc20f00b1035e0358158813b027415980d680c30694030404582e60112031c30d0222018a06bc2070591001e1428006812b0aec04a40d587261012068c2e105720b7a062c30904e60b72009c013094a1202009c01303a61202010c26b00410236135808c818309ac17440ad84d6127a050c26b08b10276135820a810709ac1cd404984d6020a009c48106b610a40628299086212040098523038a10bc0ea842b08660aa412383d50816100c19a80a506ee0962009c013018202b2009c0c1018a0a6c2b18415014210bc06883b7054609ac0248323079a11bc23b8013048e04ec04e40d1818a0a6c2b180d0802b09ac277801501a2050404140d1846600540b78116818b10a420a848103aa10c421680c1081609ac12483b907aa004c21982a90626061a060c1c90ac102f6135858708b102ce0b78146816309bc17040af87420b82056c46d064611fa042c08508e1028623983230909027e135837c813b11942298475036e11ba04dc0150376064a04cc30d04ed013e10182a9009d021e04380ae8123130c1ba84c6811f128410f8516811b162422c408b89ca101a03fc461035611e203ec14b09e1008612a8253004101ee1cf808a80e306c4297406f841e0ec2031c30b05bd016613e857109ee08a2028c06306460a8c0e781c103960164046843d063e014420b83d9086a035c124807b06a20d641c2828a80c7023402c82a3039e072c0e081c7063e018c234847d07c6035c028847b00de01ec1a8406f814a09241ac835d070a0d041b4828d01d6096c116806f040208fa031c2a3038e107c03181c7063e07040e5805900a2106a031c08d039e072c0e081c700e20f4c18f80a50aee0ddc1c2806301ae165a038c08d039e07040e3827905020c740d4807108ca035c1a8859906b1018e023828700c60f7c03f807d0b0615da028c287008e092c2ca805105e602da046c1cb038e0ad2045c24b050616540288205016d02261918434810b0c8c241405985d613a2015c02b0666016203fc0a307be1144052826108cd004600e8011015901f622d816d08a101ee0d4816680e30f8414083e280cb12e42ba80dc80c706a418e405180a2044a030c09b0099017e11884ea80b70a4c1524057810a05dc038405582e204e2027c04f08ad01461c08276809f15ac1bd401f803e07e2025c2ed059501262268323089d011e0d88166808b01bc0a6827e808707e410a402782e2077a011c0a50329005611982f680270bac2cd40078496097a002c29908b9000e18b80d48003000c26d800109120054044801305a607bc26c8027065a000c26d801305a602dc0f4800709ba138c028855f09a60bbc002822e8027001c26e84e30006136c028855f09a60bbc01184d1000a00540ae8325069e0d0c17e40078006136c02880010912005401184d10abe134c0fb82d3046e0c9426c8581004e0cac02b8223051e137a002c00309b6001427182410025001600184db00a2138c12084dd0abe023c07a400385f6008c2688363002a057400084890112001c002822109be010c0cf8003099209c402640038006010c0008489002a008c268815d06c60224002822109be03e40d084cd019e135a021c02309a20d8c00a815d02660d3c1a182ff09c5000e271800305a6005401184d102ba0224121826b044a157c2694003802a008c268815d00021224044804309c60b5c12183c90005008e0b8804f066e1374027822d0286020c26984e305de0bdc1e5401589aa005418084e0802b0f0400a809100460f1c0118051009e0b9417040238782))) (q (ReplayFast.packedGroup 6 0xc7c02383a705490016004800303b600140244009801a01c400482ed01f204b2006c00905da000418f80d70259002600481ff000500260ed83c10091001600080170382035a001c00500d200740468003000e00fc000828702ce002400a800d002209dc06180bf01be004c179820d08aa044c11d83208027001c000800f0122045401580e2802300440038001007e0a1c034808d002a13a41728167003a000c009824f0522026c00f80cb005e03cc08b812b07ae0f741ed813b07b1007e01f828700d202340038001002a003404d8125049e091400784e900120b9400e801f041a00ec012800f02fe063c11081210085004601f8287011a001c0008015001a13a400482e502ce007406380b9013209dc04d809500d2000400781250022029c1bc801f848a09cc048802b004900460078069006e00441e180b704ee00a41228024803b01ec0024015803e02da004c08d0acd00161528003800e0a6407b809f014200041d3800903a20a8c01f821900d20a640228015000e124c0ef802705ca056c00780330006091412681fd00420a4411f80350402115407e801d0352033c012800f00d2063c0bf82210086022c08e8097000a040200ec001001e0c7413c8025003a00b4153838b06460e3c0208422804b0fcc1fe83f904ae0fea001c00103a20a8c10c8299000603b40548295046e009406680cb0639009607e8001001e0384034803d004a00c4067802901c500c6000800f00d20c7413c8031005a0a9c1c58323071e0fbc2118127080204d42124031825e007402b80e8800700040e882990062157402d80ef047e15f4001403180d203cc14a80a3046e00c401ec001001e0b94133803d03520c5c01483ed07e60fac1fc84f507e900f6000800f063a09e40908109005a0c8c213841b01b2108a019c0f1047201d408c4009853215a402582990ad20a84151803f008a005400380550606077c07f80810012055403b82390042019408c4009800200cc004804d009e0934085803c809f00041bf8002809705ec0ef4045802a0494059813f00d602840ef40438a6613cc0a68538807b00f409440418556109a01fc39f05d6131401f817103460e84031826d00861242006c00100a2035c006402b80560104022814b0a8208842a140458aa2088409840418056088c10f813102961512015c0410056052c25f821d09790106258814b097500a60488029008212c40a88496808300ac0a8849b043a1262015c4b3043a12d2014c0290446087c081854480531414110854102a2140a011c09100d6019c0368145091e0884111802b0a05004e0038013087d007613f802900fa13ea003c00705da0c6c00e81b100950076176831b0366005e17684e9054a005c17681c1061606f4249401785da0b2410082cb023604140e082970632050c13c804f002e008c0294017813a101a006c051074e0112003c2ed09d20164030804109ce005c100801d000e00040a1804f00be02740068247080e070c052805280c30efc056400d813a00341238407030a1124156844680bf0274207405984f20c6200bc2d10002005c0564053813a0f62027c09d0869007600080c1002e121a003c00704120074075804f091a09942c9404f849a0a9200ec00103ea082409c8041003a07440fe826480830be4158816f009100fe1cf82eb01620102009c001080a017c154808d007e000406a804f00260a1c161818308c60c8c22f4013809e000401f80d500be004c173806107520e541af805303520b3420640538026016410c8001007e035415e800f00be023421b852f041e14fc05a807e809f0ecc01f82bd0002014c007804f01aa004c02c805f05ce0ea41ca835f032206040398349062e14fc107816703b211aa030c03f07ed014e000803f01aa0c6c0d4801300be0b9c02c84ab00a60e541af82bd001e06440c080730a8e083c274843680bf110402cc2eb06360c6415280c504de02ba029c585088500fe05e803f008b012404182a502de014411e815680830bac06840138026021201fc3cf06460f42009c1b5002500ae0a681510a6500a613f8045029e14da00ec1f10081006e1e0812c801b0c4418a8412800b0444166400183660c7426280010312077400280bb070e069a002c00106360c7414382a501b60234262855b03b204dc083838d0066004c07f828905da0c040ee800500160122002c029026e037402780f501d2023403c80e503ca0f4a000c31d050e0c6c1768001000a02ec0268061003600340ce83650af5000618d82ed063a0a2414382a501b6023407f801d098a156c17282790026014c0648033005e0674183800100b200ac1018088805710ec1ed806f08950006115800106e20e3c01583e505820f9a015c353060a15bc1f440058636023418e8287054a036c07f80d301560bb4144801d098a01542ad830105ca004c01c8299000a077c049832100f2056c0cb80fb00b200fc02f802b0211017e02f81e3011e0684253821f0a51017e02f81a10946087c28e405f81ce12da01fc519005600fc0f184c30a92146c0438524807f04cc047402b81d200ac097401d8afa043400e805f009a00fc06940fb81f61022086c1bf031604340f9813c81f70c8c2074059824e0162048c3910121005e00b800b0245036e0e6838280f70a7403d40b584fa047a04ec13906460ed4056407f809e) (q (ReplayFast.packedGroup 1 0x4007803f001a00440058019021e02dc02e82a5050e008c03d820c802300240a38002801b00240e980028013000400281d9001207540e883208013) (ReplayFast.packedGroup 0 0xd80010386000a000c009000600e40348005000e))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok10465 : (runProg 5 (evenMask 217) (s10465,get4 s10465 0) p10465).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H3_R1.H2 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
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
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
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
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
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
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2847 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3179 := (m.upC 61 0 [60, 63] (by decide))
  have Z3184 := (m.upC 61 0 [63, 57] (by decide))
  have Z3185 := (m.upC 61 0 [63, 53] (by decide))
  have Z3186 := (m.upC 61 0 [63, 45] (by decide))
  have Z3187 := (m.upC 61 0 [63, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4156 := (m.poolC true [19, 42] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4164 := (m.poolC true [19, 47] [4] 0 1 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  intro h20 h64 h72 h76 h84 h100 h104 h112 h119 h124 h127
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u40 := (R u104 Z2030 104)
  have u57 := Z2931
  have u121 := Z2932
  have u123 := (R u127 (R u124 (R u121 Z3045 121) 124) 127)
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u64 (R u62 Z3179 62) 64)
  have u58 := (R u64 (R u62 Z3184 62) 64)
  have u54 := (R u64 (R u62 Z3185 62) 64)
  have u46 := (R u64 (R u62 Z3186 62) 64)
  have u30 := (R u64 (R u62 Z3187 62) 64)
  have u63 := (R u127 Z3211 127)
  have u128 := (R u64 Z3264 64)
  have u122 := (R u126 (R u124 (R u121 Z2992 121) 124) 126)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have u111 := (R (R u127 (R (R (R Z3258 u119 119) u123 123) u125 125) 127) u128 128)
  have u95 := (R (R u127 (R (R (R Z3259 u119 119) u123 123) u125 125) 127) u128 128)
  have u79 := (R u111 (R u95 (R u71 Z751 71) 95) 111)
  have u31 := (R u95 Z1553 95)
  have u103 := (R u111 (R u104 (R u71 Z2012 71) 104) 111)
  have u102 := (R (R u104 (R (R (R Z2078 u72 72) u100 100) u103 103) 104) u112 112)
  have u120 := (R (R u104 (R (R (R Z2081 u72 72) u100 100) u103 103) 104) u112 112)
  have u47 := (R u111 Z2401 111)
  have u118 := (R u126 (R u120 (R u102 Z2812 102) 120) 126)
  have u56 := (R u120 Z2878 120)
  have u38 := (R u102 Z1924 102)
  have good : Claims4 f s10465 := ⟨⟨⟨⟨⟨(R u1 Z5 1),Z1712,(R (R Z5075 u20 20) u84 84),(R u1 Z5 1)⟩,⟨(R u71 Z325 71),Z2253,(R Z5666 u100 100),(R u71 Z325 71)⟩,⟨(R u1 Z814 1),(R u120 (R u104 Z2923 104) 120),Z6994,(R u1 Z814 1)⟩,⟨Z1235,Z3716,Z1235,Z1235⟩⟩,⟨⟨(R u65 Z34 65),Z1827,(R (R (R Z5120 u20 20) u84 84) u112 112),(R u65 Z34 65)⟩,⟨(R u65 Z431 65),(R u126 (R u102 Z2394 102) 126),Z6749,(R u65 Z431 65)⟩,⟨(R Z887 u20 20),(R (R u126 (R (R (R Z3210 u118 118) u122 122) u125 125) 126) u128 128),Z7300,(R Z887 u20 20)⟩,⟨Z1349,Z3840,Z1349,Z1349⟩⟩,⟨⟨(R u65 Z71 65),(R u7 Z1993 7),(R (R Z5167 u20 20) u84 84),(R u65 Z71 65)⟩,⟨(R u76 Z579 76),(R (R Z2581 u54 54) u58 58),Z6829,(R u76 Z579 76)⟩,⟨Z1053,Z3456,Z7539,Z1053⟩,⟨(R u126 Z1535 126),(R (R (R Z4162 u20 20) u84 84) u112 112),(R u126 Z1535 126),(R u126 Z1535 126)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z2185 u122 122),Z5465,(R u7 (R u1 Z205 1) 7)⟩,⟨Z652,(R (R Z2664 u119 119) u123 123),Z6899,Z652⟩,⟨(R u7 Z1141 7),Z3589,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z1606,(R Z4979 u100 100),Z1606,Z1606⟩⟩⟩,⟨⟨⟨(R u1 Z17 1),(R u102 Z1755 102),(R (R Z5089 u20 20) u84 84),(R u1 Z17 1)⟩,⟨(R u7 Z340 7),(R u124 (R u76 Z2284 76) 124),Z6713,(R u7 Z340 7)⟩,⟨(R u65 Z843 65),(R u121 Z2961 121),Z7060,(R u65 Z843 65)⟩,⟨(R u121 Z1265 121),Z3756,(R u121 Z1265 121),(R u121 Z1265 121)⟩⟩,⟨⟨(R u1 Z40 1),(R Z1839 u40 40),(R (R (R Z5128 u20 20) u84 84) u100 100),(R u1 Z40 1)⟩,⟨(R u76 Z479 76),(R u57 Z2509 57),Z6783,(R u76 Z479 76)⟩,⟨(R Z914 u84 84),Z3326,Z7416,(R Z914 u84 84)⟩,⟨Z1394,Z3866,Z1394,Z1394⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),(R u57 Z2089 57),(R (R (R Z5174 u20 20) u84 84) u112 112),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u76 Z587 76),(R (R Z2607 u118 118) u122 122),Z6884,(R u76 Z587 76)⟩,⟨Z1076,Z3501,Z7580,Z1076⟩,⟨(R u126 Z1542 126),(R (R Z4171 u20 20) u84 84),(R u126 Z1542 126),(R u126 Z1542 126)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z2189,(R Z5514 u112 112),(R u71 (R u65 Z231 65) 71)⟩,⟨Z663,(R u120 Z2693 120),Z6928,Z663⟩,⟨(R u71 Z1161 71),Z3642,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z1659,Z5023,Z1659,Z1659⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z1788,(R (R Z5096 u20 20) u84 84),(R u65 Z23 65)⟩,⟨(R u1 Z398 1),(R u111 Z2334 111),Z6719,(R u1 Z398 1)⟩,⟨(R u65 Z851 65),(R u57 Z3032 57),Z7075,(R u65 Z851 65)⟩,⟨(R (R Z1310 u30 30) u58 58),Z3780,(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩⟩,⟨⟨(R u65 Z63 65),(R u102 Z1902 102),(R (R (R Z5132 u20 20) u84 84) u100 100),(R u65 Z63 65)⟩,⟨(R Z515 u12 12),(R u121 Z2538 121),Z6798,(R Z515 u12 12)⟩,⟨(R Z940 u20 20),Z3357,Z7502,(R Z940 u20 20)⟩,⟨(R u124 (R u76 Z1430 76) 124),(R (R Z4124 u20 20) u84 84),(R u124 (R u76 Z1430 76) 124),(R u124 (R u76 Z1430 76) 124)⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),(R u121 Z2125 121),Z5327,(R u71 (R u65 Z127 65) 71)⟩,⟨(R u76 Z592 76),(R (R Z2612 u118 118) u122 122),Z6888,(R u76 Z592 76)⟩,⟨Z1088,Z3519,Z7660,Z1088⟩,⟨Z1547,(R Z4624 u112 112),Z1547,Z1547⟩⟩,⟨⟨Z268,(R u111 Z2222 111),(R Z5590 u100 100),Z268⟩,⟨Z686,Z2764,Z6949,Z686⟩,⟨(R u95 (R u71 Z1172 71) 95),Z3653,(R u95 (R u71 Z1172 71) 95),(R u95 (R u71 Z1172 71) 95)⟩,⟨(R u65 Z1692 65),(R (R (R Z5061 u20 20) u84 84) u100 100),(R u65 Z1692 65),(R u65 Z1692 65)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z1816 u100 100) u103 103),(R (R (R Z5115 u20 20) u84 84) u100 100),(R u65 Z30 65)⟩,⟨(R u65 Z424 65),(R u126 (R u102 Z2382 102) 126),Z6724,(R u65 Z424 65)⟩,⟨Z859,(R (R u124 (R (R Z3118 u122 122) u123 123) 124) u128 128),Z7207,Z859⟩,⟨(R Z1336 u122 122),Z3825,(R Z1336 u122 122),(R Z1336 u122 122)⟩⟩,⟨⟨(R u65 Z67 65),(R u104 (R u102 Z1954 102) 104),(R (R (R Z5158 u20 20) u84 84) u112 112),(R u65 Z67 65)⟩,⟨(R u76 Z575 76),(R u121 Z2547 121),Z6818,(R u76 Z575 76)⟩,⟨(R Z968 u84 84),Z3388,Z7515,(R Z968 u84 84)⟩,⟨(R (R (R Z1470 u30 30) u31 31) u61 61),(R (R (R Z4144 u20 20) u84 84) u100 100),(R (R (R Z1470 u30 30) u31 31) u61 61),(R (R (R Z1470 u30 30) u31 31) u61 61)⟩⟩,⟨⟨(R Z164 u20 20),(R (R Z2159 u46 46) u58 58),Z5373,(R Z164 u20 20)⟩,⟨Z632,Z2642,Z6893,Z632⟩,⟨(R Z1127 u118 118),Z3563,Z7690,(R Z1127 u118 118)⟩,⟨(R u127 (R u95 Z1592 95) 127),(R (R (R Z4914 u20 20) u84 84) u112 112),(R u127 (R u95 Z1592 95) 127),(R u127 (R u95 Z1592 95) 127)⟩⟩,⟨⟨(R Z294 u72 72),Z2242,Z5609,(R Z294 u72 72)⟩,⟨(R u7 Z710 7),(R (R Z2770 u118 118) u125 125),Z6978,(R u7 Z710 7)⟩,⟨(R (R Z1207 u20 20) u56 56),Z3708,(R (R Z1207 u20 20) u56 56),(R (R Z1207 u20 20) u56 56)⟩,⟨(R u65 Z1700 65),(R (R (R Z5066 u20 20) u84 84) u112 112),(R u65 Z1700 65),(R u65 Z1700 65)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z6 1),Z1726,(R (R (R Z5076 u20 20) u84 84) u100 100),(R u1 Z6 1)⟩,⟨(R (R (R (R u71 Z333 71) u72 72) u79 79) u103 103),(R u124 Z2271 124),(R (R Z5680 u100 100) u112 112),(R (R (R (R u71 Z333 71) u72 72) u79 79) u103 103)⟩,⟨(R u1 Z817 1),(R (R u120 (R (R Z2926 u118 118) u119 119) 120) u128 128),Z7009,(R u1 Z817 1)⟩,⟨(R u57 Z1239 57),Z3721,(R u57 Z1239 57),(R u57 Z1239 57)⟩⟩,⟨⟨Z35,Z1833,(R (R Z5121 u20 20) u84 84),Z35⟩,⟨Z440,(R u127 (R u111 Z2439 111) 127),Z6753,Z440⟩,⟨(R Z911 u84 84),(R u64 (R u62 Z3280 62) 64),Z7303,(R Z911 u84 84)⟩,⟨(R u95 Z1372 95),Z3841,(R u95 Z1372 95),(R u95 Z1372 95)⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),(R u7 Z1996 7),(R (R Z5168 u20 20) u84 84),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u76 Z580 76),(R (R Z2582 u54 54) u58 58),Z6831,(R u76 Z580 76)⟩,⟨Z1070,Z3489,Z7542,Z1070⟩,⟨(R u126 Z1536 126),(R (R (R Z4164 u20 20) u84 84) u112 112),(R u126 Z1536 126),(R u126 Z1536 126)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z2186 u122 122),(R Z5481 u112 112),(R u7 (R u1 Z206 1) 7)⟩,⟨Z653,(R (R Z2665 u119 119) u123 123),(R Z6900 u119 119),Z653⟩,⟨(R u7 Z1145 7),Z3596,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z1623,(R Z4984 u112 112),Z1623,Z1623⟩⟩⟩,⟨⟨⟨(R u65 Z20 65),(R u102 Z1757 102),(R (R (R Z5090 u20 20) u84 84) u100 100),(R u65 Z20 65)⟩,⟨(R u7 Z342 7),(R (R (R Z2318 u46 46) u47 47) u61 61),Z6715,(R u7 Z342 7)⟩,⟨(R u65 Z845 65),(R u121 Z2962 121),Z7061,(R u65 Z845 65)⟩,⟨(R u121 Z1268 121),Z3759,(R u121 Z1268 121),(R u121 Z1268 121)⟩⟩,⟨⟨(R u1 Z41 1),(R Z1844 u40 40),(R (R (R Z5129 u20 20) u84 84) u100 100),(R u1 Z41 1)⟩,⟨(R u76 Z480 76),(R u57 Z2512 57),Z6794,(R u76 Z480 76)⟩,⟨(R Z916 u84 84),Z3351,Z7445,(R Z916 u84 84)⟩,⟨Z1395,Z3868,Z1395,Z1395⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),(R u121 Z2112 121),(R (R Z5178 u20 20) u84 84),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u76 Z589 76),(R (R Z2608 u118 118) u122 122),Z6885,(R u76 Z589 76)⟩,⟨Z1077,Z3503,Z7581,Z1077⟩,⟨(R u126 Z1544 126),(R (R Z4176 u20 20) u84 84),(R u126 Z1544 126),(R u126 Z1544 126)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z2210 u47 47),Z5551,(R u71 (R u65 Z232 65) 71)⟩,⟨(R (R Z677 u30 30) u46 46),(R u124 (R u120 Z2697 120) 124),Z6938,(R (R Z677 u30 30) u46 46)⟩,⟨(R u95 (R u71 Z1163 71) 95),Z3647,(R u95 (R u71 Z1163 71) 95),(R u95 (R u71 Z1163 71) 95)⟩,⟨(R u1 Z1663 1),(R (R Z5057 u20 20) u84 84),(R u1 Z1663 1),(R u1 Z1663 1)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1791,(R (R Z5097 u20 20) u84 84),(R u65 Z25 65)⟩,⟨(R u65 Z418 65),(R u111 Z2336 111),Z6720,(R u65 Z418 65)⟩,⟨(R u65 Z853 65),(R u57 Z3033 57),Z7078,(R u65 Z853 65)⟩,⟨(R (R Z1311 u30 30) u58 58),Z3782,(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩⟩,⟨⟨(R u65 Z64 65),(R u102 Z1905 102),(R (R (R Z5133 u20 20) u84 84) u100 100),(R u65 Z64 65)⟩,⟨(R Z517 u12 12),(R u121 Z2541 121),Z6799,(R Z517 u12 12)⟩,⟨(R Z942 u20 20),Z3373,Z7505,(R Z942 u20 20)⟩,⟨(R u124 (R u76 Z1436 76) 124),(R (R Z4138 u20 20) u84 84),(R u124 (R u76 Z1436 76) 124),(R u124 (R u76 Z1436 76) 124)⟩⟩,⟨⟨Z141,(R u121 Z2126 121),(R Z5340 u100 100),Z141⟩,⟨(R u76 Z593 76),Z2613,Z6889,(R u76 Z593 76)⟩,⟨Z1103,Z3545,Z7663,Z1103⟩,⟨(R u127 (R u95 Z1583 95) 127),(R (R Z4908 u20 20) u84 84),(R u127 (R u95 Z1583 95) 127),(R u127 (R u95 Z1583 95) 127)⟩⟩,⟨⟨(R Z270 u38 38),(R u111 Z2226 111),(R Z5592 u100 100),(R Z270 u38 38)⟩,⟨Z699,(R (R (R Z2766 u118 118) u119 119) u125 125),Z6952,Z699⟩,⟨Z1182,Z3656,Z1182,Z1182⟩,⟨(R u65 Z1694 65),(R (R Z5063 u20 20) u84 84),(R u65 Z1694 65),(R u65 Z1694 65)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z1817 u103 103),(R (R Z5117 u20 20) u84 84),(R u65 Z31 65)⟩,⟨(R u65 Z427 65),(R u126 Z2384 126),Z6727,(R u65 Z427 65)⟩,⟨Z864,(R (R u124 (R (R Z3119 u122 122) u123 123) 124) u128 128),Z7240,Z864⟩,⟨(R Z1337 u122 122),Z3830,(R Z1337 u122 122),(R Z1337 u122 122)⟩⟩,⟨⟨(R u65 Z68 65),(R u104 (R u102 Z1961 102) 104),(R (R Z5159 u20 20) u84 84),(R u65 Z68 65)⟩,⟨(R u76 Z576 76),Z2556,Z6821,(R u76 Z576 76)⟩,⟨Z1032,Z3422,Z7518,Z1032⟩,⟨(R u95 Z1487 95),(R (R Z4150 u20 20) u84 84),(R u95 Z1487 95),(R u95 Z1487 95)⟩⟩,⟨⟨(R (R Z166 u12 12) u20 20),(R (R Z2161 u46 46) u58 58),Z5418,(R (R Z166 u12 12) u20 20)⟩,⟨Z644,Z2649,Z6894,Z644⟩,⟨Z1129,Z3568,Z7705,Z1129⟩,⟨(R u127 (R u95 Z1594 95) 127),(R (R Z4915 u20 20) u84 84),(R u127 (R u95 Z1594 95) 127),(R u127 (R u95 Z1594 95) 127)⟩⟩,⟨⟨(R u7 Z304 7),Z2243,(R Z5610 u112 112),(R u7 Z304 7)⟩,⟨(R u7 Z716 7),(R (R Z2847 u56 56) u63 63),Z6982,(R u7 Z716 7)⟩,⟨(R u120 Z1212 120),Z3712,(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R u65 Z1701 65),(R (R Z5067 u20 20) u84 84),(R u65 Z1701 65),(R u65 Z1701 65)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R u102 Z1743 102),(R (R Z5080 u20 20) u84 84),(R u1 Z7 1)⟩,⟨(R u7 Z337 7),(R u76 Z2272 76),(R (R Z5687 u100 100) u112 112),(R u7 Z337 7)⟩,⟨(R u1 Z823 1),(R u57 Z2945 57),Z7012,(R u1 Z823 1)⟩,⟨(R u57 Z1242 57),Z3733,(R u57 Z1242 57),(R u57 Z1242 57)⟩⟩,⟨⟨(R u1 Z37 1),Z1834,(R (R Z5122 u20 20) u84 84),(R u1 Z37 1)⟩,⟨Z459,(R (R u111 (R (R Z2449 u79 79) u103 103) 111) u112 112),Z6764,Z459⟩,⟨(R Z912 u84 84),Z3318,Z7345,(R Z912 u84 84)⟩,⟨(R u95 Z1379 95),Z3854,(R u95 Z1379 95),(R u95 Z1379 95)⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),Z2083,(R (R (R Z5172 u20 20) u84 84) u112 112),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u76 Z581 76),(R (R Z2585 u54 54) u58 58),Z6832,(R u76 Z581 76)⟩,⟨Z1073,Z3498,Z7548,Z1073⟩,⟨(R u126 Z1539 126),(R (R Z4166 u20 20) u84 84),(R u126 Z1539 126),(R u126 Z1539 126)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z2187 u122 122),(R Z5509 u100 100),(R u7 (R u1 Z207 1) 7)⟩,⟨Z654,Z2666,Z6924,Z654⟩,⟨(R u7 Z1148 7),Z3613,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u64 Z1626 64),Z5015,(R u64 Z1626 64),(R u64 Z1626 64)⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R Z1762 u100 100),(R (R Z5094 u20 20) u84 84),(R u65 Z21 65)⟩,⟨Z387,(R (R Z2320 u46 46) u61 61),Z6716,Z387⟩,⟨(R u65 Z847 65),(R u121 Z2963 121),Z7064,(R u65 Z847 65)⟩,⟨(R u121 Z1277 121),Z3763,(R u121 Z1277 121),(R u121 Z1277 121)⟩⟩,⟨⟨(R u1 Z44 1),Z1871,(R (R (R Z5130 u20 20) u84 84) u100 100),(R u1 Z44 1)⟩,⟨Z491,(R u57 Z2518 57),Z6795,Z491⟩,⟨Z917,Z3353,Z7446,Z917⟩,⟨(R u76 Z1423 76),Z3875,(R u76 Z1423 76),(R u76 Z1423 76)⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),(R u121 Z2115 121),(R Z5235 u100 100),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u76 Z590 76),(R Z2610 u122 122),Z6886,(R u76 Z590 76)⟩,⟨Z1079,Z3505,Z7633,Z1079⟩,⟨(R u126 Z1545 126),(R Z4424 u100 100),(R u126 Z1545 126),(R u126 Z1545 126)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R u111 Z2216 111),(R Z5588 u100 100),(R u71 (R u65 Z233 65) 71)⟩,⟨Z681,(R u124 (R u120 Z2703 120) 124),Z6939,Z681⟩,⟨(R u71 Z1167 71),Z3649,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u1 Z1672 1),(R (R Z5058 u20 20) u84 84),(R u1 Z1672 1),(R u1 Z1672 1)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z1813 u100 100) u103 103),(R (R (R Z5103 u20 20) u84 84) u100 100),(R u65 Z28 65)⟩,⟨(R u65 Z421 65),(R Z2346 u125 125),Z6721,(R u65 Z421 65)⟩,⟨(R u65 Z854 65),(R u57 Z3034 57),Z7194,(R u65 Z854 65)⟩,⟨(R (R Z1314 u30 30) u58 58),Z3783,(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩⟩,⟨⟨(R u65 Z65 65),(R Z1923 u103 103),(R (R (R Z5150 u20 20) u84 84) u112 112),(R u65 Z65 65)⟩,⟨(R Z518 u12 12),(R u121 Z2542 121),Z6802,(R Z518 u12 12)⟩,⟨(R Z964 u84 84),Z3382,Z7508,(R Z964 u84 84)⟩,⟨(R u124 (R u76 Z1439 76) 124),(R (R Z4140 u20 20) u84 84),(R u124 (R u76 Z1439 76) 124),(R u124 (R u76 Z1439 76) 124)⟩⟩,⟨⟨(R (R Z162 u12 12) u20 20),(R u121 Z2128 121),(R Z5353 u100 100),(R (R Z162 u12 12) u20 20)⟩,⟨(R u76 Z594 76),Z2620,Z6890,(R u76 Z594 76)⟩,⟨(R Z1125 u118 118),Z3546,Z7669,(R Z1125 u118 118)⟩,⟨(R u127 (R u95 Z1586 95) 127),(R (R (R Z4909 u20 20) u84 84) u100 100),(R u127 (R u95 Z1586 95) 127),(R u127 (R u95 Z1586 95) 127)⟩⟩,⟨⟨(R u102 Z291 102),(R u111 Z2233 111),(R Z5593 u100 100),(R u102 Z291 102)⟩,⟨Z700,(R (R (R Z2767 u118 118) u119 119) u125 125),Z6955,Z700⟩,⟨(R Z1203 u20 20),Z3665,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u65 Z1695 65),(R (R Z5064 u20 20) u84 84),(R u65 Z1695 65),(R u65 Z1695 65)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1820,(R (R Z5118 u20 20) u84 84),(R u65 Z32 65)⟩,⟨(R u65 Z428 65),(R u126 (R u102 Z2391 102) 126),Z6732,(R u65 Z428 65)⟩,⟨Z882,(R (R u124 (R (R Z3120 u122 122) u123 123) 124) u128 128),Z7241,Z882⟩,⟨(R Z1338 u122 122),Z3833,(R Z1338 u122 122),(R Z1338 u122 122)⟩⟩,⟨⟨(R u65 Z69 65),(R u104 (R u102 Z1965 102) 104),(R (R (R Z5165 u20 20) u84 84) u112 112),(R u65 Z69 65)⟩,⟨(R u76 Z577 76),Z2560,Z6822,(R u76 Z577 76)⟩,⟨Z1044,Z3427,Z7523,Z1044⟩,⟨(R Z1498 u125 125),(R (R Z4154 u20 20) u84 84),(R Z1498 u125 125),(R Z1498 u125 125)⟩⟩,⟨⟨(R (R (R Z190 u72 72) u84 84) u100 100),(R (R Z2162 u46 46) u58 58),(R Z5424 u112 112),(R (R (R Z190 u72 72) u84 84) u100 100)⟩,⟨(R Z646 u79 79),(R (R Z2660 u119 119) u123 123),Z6895,(R Z646 u79 79)⟩,⟨(R u7 Z1135 7),Z3569,Z7708,(R u7 Z1135 7)⟩,⟨(R u127 (R u95 Z1597 95) 127),(R (R Z4917 u20 20) u84 84),(R u127 (R u95 Z1597 95) 127),(R u127 (R u95 Z1597 95) 127)⟩⟩,⟨⟨(R u7 Z315 7),Z2244,(R Z5625 u112 112),(R u7 Z315 7)⟩,⟨Z758,(R Z2848 u56 56),Z6988,Z758⟩,⟨(R u120 Z1223 120),Z3713,(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨(R u65 Z1703 65),(R (R Z5069 u20 20) u84 84),(R u65 Z1703 65),(R u65 Z1703 65)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R u102 Z1744 102),(R (R (R Z5081 u20 20) u84 84) u112 112),(R u1 Z15 1)⟩,⟨(R u7 Z339 7),(R u124 (R u76 Z2278 76) 124),Z5755,(R u7 Z339 7)⟩,⟨(R u65 Z840 65),(R (R (R u57 Z2948 57) u58 58) u61 61),Z7018,(R u65 Z840 65)⟩,⟨(R u57 Z1248 57),Z3737,(R u57 Z1248 57),(R u57 Z1248 57)⟩⟩,⟨⟨(R u1 Z39 1),Z1838,(R (R Z5123 u20 20) u84 84),(R u1 Z39 1)⟩,⟨(R u76 Z477 76),(R (R (R Z2476 u40 40) u46 46) u47 47),Z6780,(R u76 Z477 76)⟩,⟨(R Z913 u84 84),Z3324,Z7415,(R Z913 u84 84)⟩,⟨(R Z1391 u123 123),Z3861,(R Z1391 u123 123),(R Z1391 u123 123)⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),(R u57 Z2086 57),(R (R (R Z5173 u20 20) u84 84) u112 112),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u76 Z586 76),(R (R Z2586 u54 54) u58 58),Z6835,(R u76 Z586 76)⟩,⟨Z1075,Z3500,Z7550,Z1075⟩,⟨(R u126 Z1541 126),(R (R Z4170 u20 20) u84 84),(R u126 Z1541 126),(R u126 Z1541 126)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z2188 u122 122),Z5511,(R u71 (R u65 Z221 65) 71)⟩,⟨Z657,Z2669,Z6925,Z657⟩,⟨(R u71 Z1158 71),Z3620,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u95 Z1638 95),Z5016,(R u95 Z1638 95),(R u95 Z1638 95)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z1773,(R (R (R Z5095 u20 20) u84 84) u112 112),(R u65 Z22 65)⟩,⟨(R u1 Z389 1),(R u111 Z2332 111),Z6717,(R u1 Z389 1)⟩,⟨(R u65 Z849 65),(R (R (R (R u121 Z2964 121) u122 122) u123 123) u125 125),Z7074,(R u65 Z849 65)⟩,⟨Z1282,Z3776,Z1282,Z1282⟩⟩,⟨⟨(R u65 Z62 65),(R Z1894 u38 38),(R (R (R (R Z5131 u20 20) u84 84) u100 100) u112 112),(R u65 Z62 65)⟩,⟨(R Z514 u12 12),(R u121 Z2535 121),Z6796,(R Z514 u12 12)⟩,⟨(R Z938 u20 20),Z3355,Z7493,(R Z938 u20 20)⟩,⟨(R u124 Z1424 124),Z3881,(R u124 Z1424 124),(R u124 Z1424 124)⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),(R u121 Z2123 121),(R (R Z5251 u100 100) u112 112),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u76 Z591 76),(R (R Z2611 u118 118) u122 122),Z6887,(R u76 Z591 76)⟩,⟨Z1082,Z3506,Z7639,Z1082⟩,⟨(R u126 Z1546 126),Z4440,(R u126 Z1546 126),(R u126 Z1546 126)⟩⟩,⟨⟨Z247,(R u111 Z2220 111),(R Z5589 u100 100),Z247⟩,⟨Z684,Z2735,Z6942,Z684⟩,⟨(R u95 (R u71 Z1169 71) 95),Z3651,(R u95 (R u71 Z1169 71) 95),(R u95 (R u71 Z1169 71) 95)⟩,⟨(R u65 Z1689 65),(R (R Z5060 u20 20) u84 84),(R u65 Z1689 65),(R u65 Z1689 65)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z1814 u100 100) u103 103),(R (R (R Z5108 u20 20) u84 84) u112 112),(R u65 Z29 65)⟩,⟨(R u65 Z422 65),(R u126 Z2380 126),Z6723,(R u65 Z422 65)⟩,⟨(R u65 Z856 65),(R u124 Z3117 124),Z7195,(R u65 Z856 65)⟩,⟨Z1331,Z3823,Z1331,Z1331⟩⟩,⟨⟨(R u65 Z66 65),(R u104 (R u102 Z1951 102) 104),(R (R Z5157 u20 20) u84 84),(R u65 Z66 65)⟩,⟨(R Z545 u79 79),(R u121 Z2544 121),Z6807,(R Z545 u79 79)⟩,⟨(R Z966 u84 84),Z3386,Z7512,(R Z966 u84 84)⟩,⟨(R (R (R Z1469 u30 30) u31 31) u61 61),(R (R (R Z4142 u20 20) u84 84) u100 100),(R (R (R Z1469 u30 30) u31 31) u61 61),(R (R (R Z1469 u30 30) u31 31) u61 61)⟩⟩,⟨⟨(R Z163 u12 12),(R (R Z2157 u46 46) u58 58),(R Z5354 u100 100),(R Z163 u12 12)⟩,⟨Z609,Z2632,Z6891,Z609⟩,⟨(R Z1126 u118 118),Z3547,Z7689,(R Z1126 u118 118)⟩,⟨(R u127 (R u95 Z1588 95) 127),(R (R Z4911 u20 20) u84 84),(R u127 (R u95 Z1588 95) 127),(R u127 (R u95 Z1588 95) 127)⟩⟩,⟨⟨(R u102 Z292 102),(R Z2239 u123 123),(R Z5594 u100 100),(R u102 Z292 102)⟩,⟨(R u7 Z707 7),(R (R (R Z2769 u118 118) u119 119) u125 125),Z6972,(R u7 Z707 7)⟩,⟨(R (R Z1205 u20 20) u56 56),Z3707,(R (R Z1205 u20 20) u56 56),(R (R Z1205 u20 20) u56 56)⟩,⟨(R u65 Z1698 65),(R (R Z5065 u20 20) u84 84),(R u65 Z1698 65),(R u65 Z1698 65)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z1822,(R (R Z5119 u20 20) u84 84),(R u65 Z33 65)⟩,⟨(R u65 Z430 65),(R u126 Z2393 126),Z6733,(R u65 Z430 65)⟩,⟨(R Z885 u20 20),(R u126 Z3209 126),Z7299,(R Z885 u20 20)⟩,⟨Z1341,Z3837,Z1341,Z1341⟩⟩,⟨⟨(R u65 Z70 65),(R (R u102 Z1975 102) u118 118),(R (R Z5166 u20 20) u84 84),(R u65 Z70 65)⟩,⟨(R u76 Z578 76),Z2576,Z6825,(R u76 Z578 76)⟩,⟨Z1050,Z3428,Z7524,Z1050⟩,⟨(R u126 Z1533 126),(R (R Z4156 u20 20) u84 84),(R u126 Z1533 126),(R u126 Z1533 126)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z2183 u122 122),Z5435,(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z651 u79 79),(R (R Z2661 u119 119) u123 123),Z6897,(R Z651 u79 79)⟩,⟨(R u7 Z1139 7),Z3570,Z7714,(R u7 Z1139 7)⟩,⟨(R u95 (R Z1600 u79 79) 95),Z4966,(R u95 (R Z1600 u79 79) 95),(R u95 (R Z1600 u79 79) 95)⟩⟩,⟨⟨(R u7 Z317 7),Z2247,(R (R Z5665 u100 100) u112 112),(R u7 Z317 7)⟩,⟨(R (R (R Z808 u72 72) u79 79) u112 112),(R (R Z2850 u56 56) u63 63),Z6993,(R (R (R Z808 u72 72) u79 79) u112 112)⟩,⟨(R (R Z1229 u72 72) u84 84),Z3715,(R (R Z1229 u72 72) u84 84),(R (R Z1229 u72 72) u84 84)⟩,⟨(R u65 Z1704 65),(R (R Z5073 u20 20) u84 84),(R u65 Z1704 65),(R u65 Z1704 65)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p10465 ok10465)
