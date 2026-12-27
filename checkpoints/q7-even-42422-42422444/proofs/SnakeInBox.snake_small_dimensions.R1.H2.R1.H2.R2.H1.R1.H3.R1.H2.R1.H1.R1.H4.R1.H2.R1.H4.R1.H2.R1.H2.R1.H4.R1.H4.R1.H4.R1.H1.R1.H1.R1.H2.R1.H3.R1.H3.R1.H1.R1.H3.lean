import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1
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
private def s35588 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3457383) (lf 8781587015776552484896) (lf 57349)) (node (lf 87046201075363972919820304) (lf 125351036928028) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 42336231399437) (lf 116554004594746) (lf 42336231399437) (lf 42336231399437)) (node (lf 130857656139946) (lf 7231790284410349322248) (lf 130857656139946) (lf 130857656139946))) (node (node (lf 684626317392527492) (lf 9328656412) (lf 936853188446388286) (lf 684626317392527492)) (node (lf 1433647) (lf 1117024657037197340) (lf 1433647) (lf 1433647)) (node (lf 6107619411) (lf 1144039658134208576) (lf 6107619411) (lf 6107619411)) (node (lf 811091) (lf 8191246156226359771144) (lf 811091) (lf 811091))) (node (node (lf 14027071633) (lf 139646433148939) (lf 14027071633) (lf 14027071633)) (node (lf 135802102669463) (lf 125358553464916) (lf 135802102669463) (lf 135802102669463)) (node (lf 6241869909) (lf 8634031101774372962380) (lf 6241869909) (lf 6241869909)) (node (lf 3318163) (lf 6493929535256949604372) (lf 3318163) (lf 3318163))) (node (node (lf 101715094446217) (lf 1143997876692123672) (lf 101715094446217) (lf 101715094446217)) (node (lf 55531042086981) (lf 1035927976699035702) (lf 55531042086981) (lf 55531042086981)) (node (lf 59930162274341) (lf 1117019159478976598) (lf 59930162274341) (lf 59930162274341)) (node (lf 3522871) (lf 855785094336987158) (lf 3522871) (lf 3522871)))) (node (node (node (lf 1335429) (lf 3391859) (lf 828755801064947750) (lf 1335429)) (node (lf 6644097059) (lf 119852807815196) (lf 6644097059) (lf 6644097059)) (node (lf 114362968211596) (lf 1117018059967332410) (lf 114362968211596) (lf 114362968211596)) (node (lf 69826572574767) (lf 5903651732698609958920) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 9887797112474236461066) (lf 13690830859) (lf 7674728344649111994430) (lf 9887797112474236461066)) (node (lf 12819226795) (lf 139650191573046) (lf 12819226795) (lf 12819226795)) (node (lf 117112082825364) (lf 981901273039798344) (lf 117112082825364) (lf 117112082825364)) (node (lf 8121147495) (lf 8191020978444014092300) (lf 8121147495) (lf 8121147495))) (node (node (lf 7748434236364146507923) (lf 1116976278524887064) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 136901614297241) (lf 131956025983066) (lf 136901614297241) (lf 136901614297241)) (node (lf 105784551419033653416149022) (lf 9150593979034708475980) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3162383) (lf 828750302298767380) (lf 3162383) (lf 3162383))) (node (node (lf 86871821664394) (lf 1053925882802651160) (lf 86871821664394) (lf 86871821664394)) (node (lf 8412670172895966150788) (lf 9371900852629469298742) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 61029808136231) (lf 9372063002007264231514) (lf 61029808136231) (lf 61029808136231)) (node (lf 3260741) (lf 8781587010278994346006) (lf 3260741) (lf 3260741)))) (node (node (node (lf 4630585349) (lf 3441021) (lf 1044942876830105638) (lf 4630585349)) (node (lf 125355399856260) (lf 1144026463994478620) (lf 125355399856260) (lf 125355399856260)) (node (lf 13893198023) (lf 128649974579264) (lf 13893198023) (lf 13893198023)) (node (lf 131407411994799) (lf 1044925282630533128) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 1302673) (lf 9060401210) (lf 7674755370644922777670) (lf 1302673)) (node (lf 16107577488) (lf 14630469696) (lf 16107577488) (lf 16107577488)) (node (lf 6510272537) (lf 1008926169741606984) (lf 6510272537) (lf 6510272537)) (node (lf 2039929) (lf 7305604284502109274124) (lf 2039929) (lf 2039929))) (node (node (lf 84022336846697872777953286) (lf 819738698957897752) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 140200551833775) (lf 139653681234026) (lf 140200551833775) (lf 140200551833775)) (node (lf 1144036915530023070) (lf 1080980466318360660) (lf 1144036915530023070) (lf 1144036915530023070)) (node (lf 3162395) (lf 1044939577087213588) (lf 3162395) (lf 3162395))) (node (node (lf 1302559) (lf 12214255644) (lf 1302559) (lf 1302559)) (node (lf 40136939708425) (lf 9150611981338590085174) (lf 40136939708425) (lf 40136939708425)) (node (lf 127008828350631) (lf 9372063010803357253738) (lf 127008828350631) (lf 127008828350631)) (node (lf 3244369) (lf 1044939577489866778) (lf 3244369) (lf 3244369)))) (node (node (node (lf 13221798021) (lf 819738704393715736) (lf 1071957878195994672) (lf 13221798021)) (node (lf 3288653833) (lf 139646433148956) (lf 3288653833) (lf 3288653833)) (node (lf 101553901350691461164236816) (lf 1144030862041055296) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 132507192074449) (lf 909828288926007304) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 3288473613) (lf 1008922873824018516) (lf 3288473613) (lf 3288473613)) (node (lf 12416491669) (lf 16107044936) (lf 12416491669) (lf 12416491669)) (node (lf 12691900407449786056728) (lf 1117018059967332424) (lf 12691900407449786056728) (lf 12691900407449786056728)) (node (lf 69826438225983) (lf 7010555458514021908492) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 1677910037) (lf 954846689523925016) (lf 1677910037) (lf 1677910037)) (node (lf 5570617411) (lf 100060390490166) (lf 5570617411) (lf 5570617411)) (node (lf 6913040483) (lf 9150666041026793046100) (lf 6913040483) (lf 6913040483)) (node (lf 3227943) (lf 828750302432985110) (lf 3227943) (lf 3227943))) (node (node (lf 12819095707) (lf 100059853537308) (lf 12819095707) (lf 12819095707)) (node (lf 120410416455883) (lf 131948912050234) (lf 120410416455883) (lf 120410416455883)) (node (lf 131957033582820) (lf 999903578733396030) (lf 131957033582820) (lf 131957033582820)) (node (lf 3162463) (lf 882806692772347936) (lf 3162463) (lf 3162463))))) (node (node (node (node (lf 548869) (lf 3457387) (lf 828759099465662500) (lf 548869)) (node (lf 123705863905425) (lf 112155286831132) (lf 123705863905425) (lf 123705863905425)) (node (lf 51132458639373) (lf 1144030862041055290) (lf 51132458639373) (lf 51132458639373)) (node (lf 7584194667) (lf 1044916486537379848) (lf 7584194667) (lf 7584194667))) (node (node (lf 106507) (lf 9328836636) (lf 936856486981271620) (lf 106507)) (node (lf 7449485359) (lf 12214337590) (lf 7449485359) (lf 7449485359)) (node (lf 14698569923) (lf 1117024657037197376) (lf 14698569923) (lf 14698569923)) (node (lf 2023651) (lf 5682263784414951669772) (lf 2023651) (lf 2023651))) (node (node (lf 1543675923) (lf 1117015861950873696) (lf 1543675923) (lf 1543675923)) (node (lf 105015642742935) (lf 139652204838996) (lf 105015642742935) (lf 105015642742935)) (node (lf 6510321741) (lf 981896874993303628) (lf 6510321741) (lf 6510321741)) (node (lf 3547567) (lf 6051225691885624573972) (lf 3547567) (lf 3547567))) (node (node (lf 828750302635278484) (lf 8855355973274968883224) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 97926681115943859833552900) (lf 1144014369366540342) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 128108474425541) (lf 1144042956669141078) (lf 128108474425541) (lf 128108474425541)) (node (lf 3506491) (lf 7231979443291280621590) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1597575) (lf 3252619) (lf 855785095410728998) (lf 1597575)) (node (lf 15235063971) (lf 128649974579228) (lf 15235063971) (lf 15235063971)) (node (lf 6376005711) (lf 1117021358502264890) (lf 6376005711) (lf 6376005711)) (node (lf 110621361578709332299202606) (lf 6051252706886319079432) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 112159649513604) (lf 14630469643) (lf 1044943977952362558) (lf 112159649513604)) (node (lf 16040583343) (lf 14227767354) (lf 16040583343) (lf 16040583343)) (node (lf 6376054807) (lf 1053958868151468104) (lf 6376054807) (lf 6376054807)) (node (lf 8523800663) (lf 5903633720499123699724) (lf 8523800663) (lf 8523800663))) (node (node (lf 10182981044251920580612) (lf 10201137176) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 34638576050203) (lf 128657893703776) (lf 34638576050203) (lf 34638576050203)) (node (lf 123710025195727) (lf 9150611993433217990732) (lf 123710025195727) (lf 123710025195727)) (node (lf 3293455) (lf 7674566191972782178324) (lf 3293455) (lf 3293455))) (node (node (lf 981871590588432522) (lf 8265123213309972791320) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 98530627489893313900199942) (lf 1035927976699150390) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 13208400238163494748198) (lf 9150639026026098540640) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 3227975) (lf 828750302701420570) (lf 3227975) (lf 3227975)))) (node (node (node (lf 2483200005) (lf 3359103) (lf 7010555475006696325162) (lf 2483200005)) (node (lf 88859811120685952352403462) (lf 1026937269984591900) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 16040714439) (lf 954875276826345536) (lf 16040714439) (lf 16040714439)) (node (lf 140203773452463) (lf 1044926382142177288) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 1433739) (lf 116553870278663) (lf 8781587038866296668234) (lf 1433739)) (node (lf 1466531) (lf 15704342592) (lf 1466531) (lf 1466531)) (node (lf 6510256201) (lf 1080983764853276744) (lf 6510256201) (lf 6510256201)) (node (lf 136905708339384) (lf 6272613637970259607564) (lf 136905708339384) (lf 136905708339384))) (node (node (lf 84023517546408279781031942) (lf 819738700836945944) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 139650796011678) (lf 100059853570102) (lf 139650796011678) (lf 139650796011678)) (node (lf 6510338081) (lf 8855419056655101018196) (lf 6510338081) (lf 6510338081)) (node (lf 3293467) (lf 8191246162823429537812) (lf 3293467) (lf 3293467))) (node (node (lf 6375612447) (lf 13690830876) (lf 6375612447) (lf 6375612447)) (node (lf 5436416069) (lf 9150639002936354357302) (lf 5436416069) (lf 5436416069)) (node (lf 9076870068535266394310) (lf 666609718919331852) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3391829) (lf 1044943975536443418) (lf 3391829) (lf 3391829)))) (node (node (node (lf 319495) (lf 954846692946640920) (lf 8191210149419573297200) (lf 319495)) (node (lf 1400875) (lf 1144034160575987740) (lf 1400875) (lf 1400875)) (node (lf 132506252353741) (lf 136347495612480) (lf 132506252353741) (lf 132506252353741)) (node (lf 132507124957392) (lf 1071957875511640072) (lf 132507124957392) (lf 132507124957392))) (node (node (lf 5435957257) (lf 119855827861590) (lf 5435957257) (lf 5435957257)) (node (lf 34638307581975) (lf 13690912844) (lf 34638307581975) (lf 34638307581975)) (node (lf 104576584825608357357961290) (lf 1117019159478976584) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 14093884496544365527102) (lf 7231979437793722482700) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 18143619751945) (lf 1035911484024553496) (lf 18143619751945) (lf 18143619751945)) (node (lf 15235326147) (lf 981884780365217846) (lf 15235326147) (lf 15235326147)) (node (lf 6913024035) (lf 1053962166686400598) (lf 6913024035) (lf 6913024035)) (node (lf 3457321) (lf 7674566193072293806102) (lf 3457321) (lf 3457321))) (node (node (lf 14966841503) (lf 100061329932316) (lf 14966841503) (lf 14966841503)) (node (lf 129207314784459) (lf 5771952186) (lf 129207314784459) (lf 129207314784459)) (node (lf 1925227) (lf 5682227753418909384712) (lf 1925227) (lf 1925227)) (node (lf 3318163) (lf 7231979448788838760480) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 548875) (lf 3309935) (lf 855785095276511268) (lf 548875)) (node (lf 123156108132496) (lf 123151745286172) (lf 123156108132496) (lf 123156108132496)) (node (lf 114912724082885) (lf 1008926169741606970) (lf 114912724082885) (lf 114912724082885)) (node (lf 7584194637) (lf 6124994647185017716744) (lf 7584194637) (lf 7584194637))) (node (node (lf 1155211) (lf 475143) (lf 936857586492899398) (lf 1155211)) (node (lf 4228243495) (lf 12214517814) (lf 4228243495) (lf 4228243495)) (node (lf 6241820741) (lf 112155958018120) (lf 6241820741) (lf 6241820741)) (node (lf 1859763) (lf 6272559594774731063308) (lf 1859763) (lf 1859763))) (node (node (lf 10403094675) (lf 918817891967795224) (lf 10403094675) (lf 10403094675)) (node (lf 7010591510958326464662) (lf 15704342614) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 6241755165) (lf 1117004865827684428) (lf 6241755165) (lf 6241755165)) (node (lf 3260681) (lf 7010456383720266088468) (lf 3260681) (lf 3260681))) (node (node (lf 1269787) (lf 8265096191712208519192) (lf 1269787) (lf 1269787)) (node (lf 125908377247941) (lf 8412634131997808754742) (lf 125908377247941) (lf 125908377247941)) (node (lf 127558718603460) (lf 9150593986731289870426) (lf 127558718603460) (lf 127558718603460)) (node (lf 3408193) (lf 7305793441184017317910) (lf 3408193) (lf 3408193)))) (node (node (node (lf 1335443) (lf 3449251) (lf 936849888703545382) (lf 1335443)) (node (lf 12013887651) (lf 954875276826345500) (lf 12013887651) (lf 12013887651)) (node (lf 7449731147) (lf 1144050653250650170) (lf 7449731147) (lf 7449731147)) (node (lf 132507192090831) (lf 7010483398720960593928) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 647185) (lf 15435874315) (lf 7674737355146901635140) (lf 647185)) (node (lf 62126769446959) (lf 15301640250) (lf 62126769446959) (lf 62126769446959)) (node (lf 52232641372183) (lf 119852807929928) (lf 52232641372183) (lf 52232641372183)) (node (lf 7986667575) (lf 7674521151578461880332) (lf 7986667575) (lf 7986667575))) (node (node (lf 14295408787) (lf 119856968712216) (lf 14295408787) (lf 14295408787)) (node (lf 11585104751532957843482) (lf 131956697071716) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 140202833862815) (lf 9371981929517390020684) (lf 140202833862815) (lf 140202833862815)) (node (lf 3227925) (lf 7305658332095684329492) (lf 3227925) (lf 3227925))) (node (node (lf 15944730714125) (lf 8855446045267516456984) (lf 15944730714125) (lf 15944730714125)) (node (lf 98531217821735768159698950) (lf 8412697182392592056374) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 135805726957799) (lf 8855491123045232099428) (lf 135805726957799) (lf 135805726957799)) (node (lf 3162443) (lf 7674566195271317061658) (lf 3162443) (lf 3162443)))) (node (node (node (lf 10000343173) (lf 3473791) (lf 8781541985277836836906) (lf 10000343173)) (node (lf 127005875364007) (lf 1117009263874179100) (lf 127005875364007) (lf 127005875364007)) (node (lf 62127843418185) (lf 1117004865827602496) (lf 62127843418185) (lf 62127843418185)) (node (lf 9372026984762365821102) (lf 7231916385199915925512) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 1695879) (lf 123154631229512) (lf 1695879) (lf 1695879)) (node (lf 1515699) (lf 13690830920) (lf 1515699) (lf 1515699)) (node (lf 5704851481) (lf 1035951066443415624) (lf 5704851481) (lf 5704851481)) (node (lf 1040507) (lf 7231844329804901122060) (lf 1040507) (lf 1040507))) (node (node (lf 6715326495144419672198) (lf 9371765728147973521432) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 35738356162593) (lf 100061329965110) (lf 35738356162593) (lf 35738356162593)) (node (lf 12986944728738600452128) (lf 9150593983432754987092) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 3490077) (lf 5903651740395191353366) (lf 3490077) (lf 3490077))) (node (node (lf 4228112407) (lf 15033171996) (lf 4228112407) (lf 4228112407)) (node (lf 1663051) (lf 4832362554) (lf 1663051) (lf 1663051)) (node (lf 9076870068535266164902) (lf 101166210834470) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3178841) (lf 6494001599448057430048) (lf 3178841) (lf 3178841)))) (node (node (node (lf 1368199) (lf 1035911486239457304) (lf 7674737344151785357360) (lf 1368199)) (node (lf 10994736874783047434250) (lf 1080987063388209180) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 1080987069898670284) (lf 1117012562409111616) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 132506722107568) (lf 7674701293364533772296) (lf 132506722107568) (lf 132506722107568))) (node (node (lf 9731940489) (lf 125353654517846) (lf 9731940489) (lf 9731940489)) (node (lf 11437512780695877238806) (lf 126457528238156) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 122610245066955) (lf 1144042956669141064) (lf 122610245066955) (lf 122610245066955)) (node (lf 140204243271902) (lf 7305793435686459179020) (lf 140204243271902) (lf 140204243271902))) (node (node (lf 88520954929301) (lf 954846689523990552) (lf 88520954929301) (lf 88520954929301)) (node (lf 14161633475) (lf 1080963973643763766) (lf 14161633475) (lf 14161633475)) (node (lf 15369789603) (lf 1117015860944044118) (lf 15369789603) (lf 15369789603)) (node (lf 3244331) (lf 6494001593950499291158) (lf 3244331) (lf 3244331))) (node (node (lf 35736342732825) (lf 1080963973643681820) (lf 35736342732825) (lf 35736342732825)) (node (lf 8043708269824413548682) (lf 126450682888250) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 109412288176133265261609034) (lf 5534689829625983565832) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (node (lf 3375461) (lf 7305793446681575456800) (lf 3375461) (lf 3375461))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3457393) (lf 1044939578160955428) (lf 77978150488493595035746308)) (node (lf 2617548835) (lf 139646432968732) (lf 2617548835) (lf 2617548835)) (node (lf 114362968260804) (lf 1144034160575987770) (lf 114362968260804) (lf 114362968260804)) (node (lf 69826572574827) (lf 7231799291609604079624) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 1155085) (lf 1138752) (lf 127556906319946) (lf 1155085)) (node (lf 11879702695) (lf 126456051843126) (lf 11879702695) (lf 11879702695)) (node (lf 102762974726246480931749908) (lf 1080976068271767624) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 958565) (lf 7231790286609372577804) (lf 958565) (lf 958565))) (node (node (lf 12013723795) (lf 1008889885857382424) (lf 12013723795) (lf 12013723795)) (node (lf 9076653869361651826838) (lf 123159932829786) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 69825498701911) (lf 9150566957436944203852) (lf 69825498701911) (lf 69825498701911)) (node (lf 3244301) (lf 6051252713483388846100) (lf 3244301) (lf 3244301))) (node (node (lf 85231410240267290920763402) (lf 9371900836136794882072) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 1026937276964839618) (lf 8043735279319965663286) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 127558718357668) (lf 9150639022727563657306) (lf 127558718357668) (lf 127558718357668)) (node (lf 3547567) (lf 8781532967083465801750) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1089541) (lf 3219847) (lf 7453340380972290916390) (lf 1089541)) (node (lf 6778298403) (lf 1026932871938015260) (lf 6778298403) (lf 6778298403)) (node (lf 14027448523) (lf 119852807815232) (lf 14027448523) (lf 14027448523)) (node (lf 140203907735759) (lf 828752500516749320) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 647215) (lf 16644137080) (lf 1044949475913236548) (lf 647215)) (node (lf 11879694480) (lf 17046683706) (lf 11879694480) (lf 11879694480)) (node (lf 8120885333) (lf 128649974693960) (lf 8120885333) (lf 8120885333)) (node (lf 17114783975) (lf 6272586616372495335436) (lf 17114783975) (lf 17114783975))) (node (node (lf 14295408773) (lf 128653061865496) (lf 14295408773) (lf 14295408773)) (node (lf 69823350956091) (lf 136354877866086) (lf 69823350956091) (lf 69823350956091)) (node (lf 1008928926708908190) (lf 1008922871206690900) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3227927) (lf 127555698065428) (lf 3227927) (lf 3227927))) (node (node (lf 51129237020685) (lf 9150611964845915668504) (lf 51129237020685) (lf 51129237020685)) (node (lf 126457663250566) (lf 8412724203990356328502) (lf 126457663250566) (lf 126457663250566)) (node (lf 135805324288167) (lf 9150639029324633423974) (lf 135805324288167) (lf 135805324288167)) (node (lf 3457357) (lf 855785094605422618) (lf 3457357) (lf 3457357)))) (node (node (node (lf 11074117765) (lf 83571943637016) (lf 891813893100847152) (lf 11074117765)) (node (lf 1035927981531652230) (lf 125351037157404) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 101553310987325458780586000) (lf 1008922871206674496) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 62129856716849) (lf 1044931879700398088) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 7600842271574581133446) (lf 981896878281670732) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 1466517) (lf 15033172040) (lf 1466517) (lf 1466517)) (node (lf 8120967193) (lf 1144037459110920264) (lf 8120967193) (lf 8120967193)) (node (lf 1007725) (lf 8781370831999322030092) (lf 1007725) (lf 1007725))) (node (node (lf 819742003734659206) (lf 1035911484024504344) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 1597507) (lf 1035927976698921014) (lf 1597507) (lf 1597507)) (node (lf 123709957996704) (lf 9150621005030519259220) (lf 123709957996704) (lf 123709957996704)) (node (lf 3277089) (lf 7674539171474529533974) (lf 3277089) (lf 3277089))) (node (node (lf 10805829783) (lf 16107044892) (lf 10805829783) (lf 10805829783)) (node (lf 99740291179273090748661770) (lf 119852807749690) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 136905372803303) (lf 936845487368699952) (lf 136905372803303) (lf 136905372803303)) (node (lf 3391835) (lf 1044926383752790048) (lf 3391835) (lf 3391835)))) (node (node (node (lf 4899086345) (lf 229387) (lf 1071984266475061296) (lf 4899086345)) (node (lf 1053937981793255562) (lf 1117018059967332380) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 1080987069898653840) (lf 1117015860944044096) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 974947) (lf 7305793433487435923464) (lf 974947) (lf 974947))) (node (node (lf 10805715081) (lf 131950455947350) (lf 10805715081) (lf 10805715081)) (node (lf 105015777091751) (lf 139651667968076) (lf 105015777091751) (lf 105015777091751)) (node (lf 122060489244826) (lf 8043735291414593568844) (lf 122060489244826) (lf 122060489244826)) (node (lf 1148553160883421374) (lf 8781541968785162420236) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 101715631349911) (lf 1026904284635660312) (lf 101715631349911) (lf 101715631349911)) (node (lf 55530505150531) (lf 100061330079798) (lf 55530505150531) (lf 55530505150531)) (node (lf 15772442819) (lf 1117018059967332438) (lf 15772442819) (lf 15772442819)) (node (lf 3359031) (lf 8781415873493153955862) (lf 3359031) (lf 3359031))) (node (node (lf 53330676293657) (lf 4832313372) (lf 53330676293657) (lf 53330676293657)) (node (lf 8634058124478159274122) (lf 139646433034298) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 131407411962027) (lf 6124985639985762959368) (lf 131407411962027) (lf 131407411962027)) (node (lf 3506533) (lf 8781532972581023940640) (lf 3506533) (lf 3506533)))))) (node (node (node (node (node (lf 90117) (lf 3359083) (lf 828753601907441700) (lf 90117)) (node (lf 87046201075363972919787536) (lf 136347495383068) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 44535388872717) (lf 981901273039798330) (lf 44535388872717) (lf 44535388872717)) (node (lf 130857655943338) (lf 7305577260705321746440) (lf 130857655943338) (lf 130857655943338))) (node (node (lf 79174032212100) (lf 9328721948) (lf 999903583229689918) (lf 79174032212100)) (node (lf 3288719403) (lf 1144046255204073500) (lf 3288719403) (lf 3288719403)) (node (lf 14698586323) (lf 1117019159478976576) (lf 14698586323) (lf 14698586323)) (node (lf 811059) (lf 1044943974328483848) (lf 811059) (lf 811059))) (node (node (lf 14027202705) (lf 139647305891926) (lf 14027202705) (lf 14027202705)) (node (lf 105015642841255) (lf 128657088397396) (lf 105015642841255) (lf 105015642841255)) (node (lf 6241869901) (lf 8855392030659290234956) (lf 6241869901) (lf 6241869901)) (node (lf 3350935) (lf 828744804740546580) (lf 3350935) (lf 3350935))) (node (node (lf 101715631349897) (lf 918817892639277080) (lf 101715631349897) (lf 101715631349897)) (node (lf 55530505150469) (lf 1053942375476953142) (lf 55530505150469) (lf 55530505150469)) (node (lf 13134604257418382426180) (lf 1144040757645852758) (lf 13134604257418382426180) (lf 13134604257418382426180)) (node (lf 3359035) (lf 891813891356016662) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1597573) (lf 3424627) (lf 828759099599880230) (lf 1597573)) (node (lf 11208532131) (lf 123151745351708) (lf 11208532131) (lf 11208532131)) (node (lf 1695823) (lf 1144039658134208570) (lf 1695823) (lf 1695823)) (node (lf 69826438324327) (lf 828747002958528520) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 79174300680324) (lf 13691347020) (lf 1044942878440718398) (lf 79174300680324)) (node (lf 16040452267) (lf 524346) (lf 16040452267) (lf 16040452267)) (node (lf 117112082825364) (lf 1008922871206674504) (lf 117112082825364) (lf 117112082825364)) (node (lf 8121147479) (lf 1044916486805815308) (lf 8121147479) (lf 8121147479))) (node (node (lf 1220629) (lf 1143997876691763224) (lf 1220629) (lf 1220629)) (node (lf 16711622809) (lf 136354072559706) (lf 16711622809) (lf 16711622809)) (node (lf 105785658228184424664121374) (lf 9371954907919625748556) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3211535) (lf 7010483405318030360596) (lf 3211535) (lf 3211535))) (node (node (lf 981871590588432522) (lf 1080947480969527320) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 1026937276964839556) (lf 981884780365398070) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 65427854647335) (lf 8486529217773582450784) (lf 65427854647335) (lf 65427854647335)) (node (lf 3342661) (lf 6051252716781923729434) (lf 3342661) (lf 3342661)))) (node (node (node (lf 1409392645) (lf 3473789) (lf 7674737338654227218470) (lf 1409392645)) (node (lf 1368103) (lf 116554004594716) (lf 1368103) (lf 1368103)) (node (lf 14966972619) (lf 131948912115776) (lf 14966972619) (lf 14966972619)) (node (lf 140203773485263) (lf 828753600028393480) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 1433745) (lf 136348502523962) (lf 8191291226307494019142) (lf 1433745)) (node (lf 1466419) (lf 15033172032) (lf 1466419) (lf 1466419)) (node (lf 8120885321) (lf 1026940568519524424) (lf 8120885321) (lf 8120885321)) (node (lf 206716307161204) (lf 7674539165976971395084) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 84023517438318590189256710) (lf 819738699360550936) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 140200551833759) (lf 136355548954736) (lf 140200551833759) (lf 140200551833759)) (node (lf 1843297) (lf 1117009263874195540) (lf 1843297) (lf 1843297)) (node (lf 3195163) (lf 7305793440084505690132) (lf 3195163) (lf 3195163))) (node (node (lf 2214846491) (lf 475164) (lf 2214846491) (lf 2214846491)) (node (lf 5436416071) (lf 9371972910223507357750) (lf 5436416071) (lf 5436416071)) (node (lf 135805726941383) (lf 9372063014101892137072) (lf 135805726941383) (lf 135805726941383)) (node (lf 3293521) (lf 1044942876024799258) (lf 3293521) (lf 3293521)))) (node (node (node (lf 1105927) (lf 83572212318232) (lf 7231979457584931782704) (lf 1105927)) (node (lf 3288637449) (lf 1026940568519524380) (lf 3288637449) (lf 3288637449)) (node (lf 123709085573325) (lf 123151745466432) (lf 123709085573325) (lf 123709085573325)) (node (lf 132507192074417) (lf 936849886690279432) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 5435957261) (lf 1008922874092453972) (lf 5435957261) (lf 5435957261)) (node (lf 1351829) (lf 16643981384) (lf 1351829) (lf 1351829)) (node (lf 1794139) (lf 1144039658134208584) (lf 1794139) (lf 1794139)) (node (lf 14093884496544902529118) (lf 7305703363693911605260) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 18143619768329) (lf 83568655597592) (lf 18143619768329) (lf 18143619768329)) (node (lf 13356277955) (lf 918834384642506806) (lf 13356277955) (lf 13356277955)) (node (lf 7181475939) (lf 9372062998708729348180) (lf 7181475939) (lf 7181475939)) (node (lf 3260711) (lf 7010483406417541988374) (lf 3260711) (lf 3260711))) (node (node (lf 14966579355) (lf 100060390408220) (lf 14966579355) (lf 14966579355)) (node (lf 129206509478091) (lf 136347495432250) (lf 129206509478091) (lf 129206509478091)) (node (lf 136355080093924) (lf 1071961172771455038) (lf 136355080093924) (lf 136355080093924)) (node (lf 3211615) (lf 891813892027105312) (lf 3211615) (lf 3211615))))) (node (node (node (node (lf 155655) (lf 3162479) (lf 7305703376888051138596) (lf 155655)) (node (lf 88521290481808) (lf 116553870213148) (lf 88521290481808) (lf 88521290481808)) (node (lf 59928551661581) (lf 125351037157434) (lf 59928551661581) (lf 59928551661581)) (node (lf 7315742821) (lf 8781316786604770230280) (lf 7315742821) (lf 7315742821))) (node (node (lf 221195) (lf 119856096296988) (lf 999906881764573252) (lf 221195)) (node (lf 3154468903) (lf 12214403126) (lf 3154468903) (lf 3154468903)) (node (lf 14698569875) (lf 1144046255204073536) (lf 14698569875) (lf 14698569875)) (node (lf 2023635) (lf 5903624713299868942348) (lf 2023635) (lf 2023635))) (node (node (lf 1812111379) (lf 1117015862219309152) (lf 1812111379) (lf 1812111379)) (node (lf 135802505322663) (lf 14630469718) (lf 135802505322663) (lf 135802505322663)) (node (lf 6510321693) (lf 1026932871938097228) (lf 6510321693) (lf 6510321693)) (node (lf 3178761) (lf 6125012668180596998164) (lf 3178761) (lf 3178761))) (node (node (lf 828746454143238280) (lf 9150503878454858579992) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 117111747289283) (lf 7822338321638029361206) (lf 117111747289283) (lf 117111747289283)) (node (lf 128108474425509) (lf 1117024657037197398) (lf 128108474425509) (lf 128108474425509)) (node (lf 3522875) (lf 7305766419586253045782) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1204363) (lf 3375481) (lf 882806693175001126) (lf 1204363)) (node (lf 11476983971) (lf 131948912115740) (lf 11476983971) (lf 11476983971)) (node (lf 7449747535) (lf 1144042956669141050) (lf 7449747535) (lf 7449747535)) (node (lf 110621361574202983892762670) (lf 6125039683181291503624) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 139275) (lf 15033171979) (lf 8781541996272953114686) (lf 139275)) (node (lf 1450033) (lf 704570) (lf 1450033) (lf 1450033)) (node (lf 5839052823) (lf 1080980466318344264) (lf 5839052823) (lf 5839052823)) (node (lf 8523800631) (lf 6493929530858903093260) (lf 8523800631) (lf 8523800631))) (node (node (lf 10182981046451145187332) (lf 112160387203096) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 32439015923739) (lf 131956428636256) (lf 32439015923739) (lf 32439015923739)) (node (lf 140202833862875) (lf 9371972922318135263308) (lf 140202833862875) (lf 140202833862875)) (node (lf 3326223) (lf 7010501419716539875348) (lf 3326223) (lf 3326223))) (node (node (lf 18143888236565) (lf 9150566928849641881624) (lf 18143888236565) (lf 18143888236565)) (node (lf 98531217785703672605851654) (lf 1116992771199778870) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 131407277777123) (lf 9150666047623862812768) (lf 131407277777123) (lf 131407277777123)) (node (lf 3260743) (lf 7010483408616565243930) (lf 3260743) (lf 3260743)))) (node (node (node (lf 4630683653) (lf 3383707) (lf 7305703380186586021930) (lf 4630683653)) (node (lf 100617059360931) (lf 1035944469373550620) (lf 100617059360931) (lf 100617059360931)) (node (lf 16040845519) (lf 981896874993221696) (lf 16040845519) (lf 16040845519)) (node (lf 9372026984762366017742) (lf 828755799051681800) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 1695883) (lf 116553870278667) (lf 8781650092559614853200) (lf 1695883)) (node (lf 1466515) (lf 16107044928) (lf 1466515) (lf 1466515)) (node (lf 8120967253) (lf 1117012562409111624) (lf 8120967253) (lf 8120967253)) (node (lf 16712122552) (lf 6493974566855176880140) (lf 16712122552) (lf 16712122552))) (node (node (lf 100615582834835) (lf 8633895965198249279512) (lf 100615582834835) (lf 100615582834835)) (node (lf 139650795946142) (lf 100060390441014) (lf 139650795946142) (lf 139650795946142)) (node (lf 53332689952801) (lf 9150566961834990714964) (lf 53332689952801) (lf 53332689952801)) (node (lf 3326235) (lf 1044943975133790228) (lf 3326235) (lf 3326235))) (node (node (lf 2080595991) (lf 14227767324) (lf 2080595991) (lf 2080595991)) (node (lf 44535120437257) (lf 9150666024534118629430) (lf 44535120437257) (lf 44535120437257)) (node (lf 9076870068535266394278) (lf 891797396467007514) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3424597) (lf 6125057710773940551712) (lf 3424597) (lf 3424597)))) (node (node (node (lf 581639) (lf 83571944112152) (lf 1044939578966261808) (lf 581639)) (node (lf 58827831894059) (lf 1026943867054456860) (lf 58827831894059) (lf 58827831894059)) (node (lf 123709085556881) (lf 139646433148992) (lf 123709085556881) (lf 123709085556881)) (node (lf 132507124957360) (lf 7231979435594699227144) (lf 132507124957360) (lf 132507124957360))) (node (node (lf 3288604689) (lf 123154362794070) (lf 3288604689) (lf 3288604689)) (node (lf 11437260579116744491030) (lf 119860458373196) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 104576584825608357357961242) (lf 1144040757645852744) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 140204310388959) (lf 7305766414088694906892) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 2214797333) (lf 1116976278525181976) (lf 2214797333) (lf 2214797333)) (node (lf 13624729795) (lf 1008906378532094006) (lf 13624729795) (lf 13624729795)) (node (lf 15504023779) (lf 1117012562409111638) (lf 15504023779) (lf 15504023779)) (node (lf 3522857) (lf 1044923084546768918) (lf 3522857) (lf 3522857))) (node (node (lf 1318945) (lf 981884780365135900) (lf 1318945) (lf 1318945)) (node (lf 129206509461699) (lf 119852807815226) (lf 129206509461699) (lf 129206509461699)) (node (lf 59930564976683) (lf 5903588682303826657288) (lf 59930564976683) (lf 59930564976683)) (node (lf 3342687) (lf 7305766425083811184672) (lf 3342687) (lf 3342687))))) (node (node (node (node (lf 286739) (lf 3342703) (lf 936849888569327652) (lf 286739)) (node (lf 1008894837821472912) (lf 125351036977180) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 114912724082829) (lf 1026940568519524410) (lf 114912724082829) (lf 114912724082829)) (node (lf 7315693645) (lf 6493929528659879837704) (lf 7315693645) (lf 7315693645))) (node (node (lf 1269899) (lf 475147) (lf 999907981276201030) (lf 1269899)) (node (lf 7449468967) (lf 119858981978166) (lf 7449468967) (lf 7449468967)) (node (lf 6241820693) (lf 981896874993221704) (lf 6241820693) (lf 6241820693)) (node (lf 1728691) (lf 6493920523659648335884) (lf 1728691) (lf 1728691))) (node (node (lf 12013707411) (lf 954846689523630104) (lf 12013707411) (lf 12013707411)) (node (lf 9076653869361651925158) (lf 16107044950) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1826911) (lf 1144026463994560588) (lf 1826911) (lf 1826911)) (node (lf 3326217) (lf 7231817312605183361044) (lf 3326217) (lf 3326217))) (node (node (lf 50031738724379) (lf 8634031073187070640152) (lf 50031738724379) (lf 50031738724379)) (node (lf 117111747289221) (lf 9150503894947532996662) (lf 117111747289221) (lf 117111747289221)) (node (lf 127558718603428) (lf 8855464095949909688410) (lf 127558718603428) (lf 127558718603428)) (node (lf 3440961) (lf 7674728322658879438870) (lf 3440961) (lf 3440961)))) (node (node (node (lf 1597587) (lf 3473785) (lf 999900283486847014) (lf 1597587)) (node (lf 15235113123) (lf 112155958018076) (lf 15235113123) (lf 15235113123)) (node (lf 6375989319) (lf 112155286896704) (lf 6375989319) (lf 6375989319)) (node (lf 132507192090799) (lf 7305631303900850290696) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 385031) (lf 15704612970) (lf 1044943978355015748) (lf 385031)) (node (lf 4362477585) (lf 15704342586) (lf 4362477585) (lf 4362477585)) (node (lf 65426780905495) (lf 123151745466440) (lf 65426780905495) (lf 65426780905495)) (node (lf 17114800375) (lf 8781325796003048243212) (lf 17114800375) (lf 17114800375))) (node (node (lf 10268876933) (lf 123155503644696) (lf 10268876933) (lf 10268876933)) (node (lf 11585104749883086422042) (lf 136354743648356) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 140202699612367) (lf 8855491109851092566092) (lf 140202699612367) (lf 140202699612367)) (node (lf 3277077) (lf 1044926382947483668) (lf 3277077) (lf 3277077))) (node (node (lf 18143888187405) (lf 9150593950447406153752) (lf 18143888187405) (lf 18143888187405)) (node (lf 113263053914246) (lf 8855419040162426601526) (lf 113263053914246) (lf 113263053914246)) (node (lf 131407277777095) (lf 9150639028225121796196) (lf 131407277777095) (lf 131407277777095)) (node (lf 3195211) (lf 828753601236353050) (lf 3195211) (lf 3195211)))) (node (node (node (lf 11074084997) (lf 3539327) (lf 7674755355251759988778) (lf 11074084997)) (node (lf 819750800901554310) (lf 1144030862041055260) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 62128917192781) (lf 1144026463994478656) (lf 62128917192781) (lf 62128917192781)) (node (lf 9372026984762097385646) (lf 7305703361494888349704) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 1433759) (lf 128652189450312) (lf 1433759) (lf 1433759)) (node (lf 12416606373) (lf 14227767368) (lf 12416606373) (lf 12416606373)) (node (lf 8120868889) (lf 1053965465221333064) (lf 8120868889) (lf 8120868889)) (node (lf 1007723) (lf 7305631306099873546252) (lf 1007723) (lf 1007723))) (node (node (lf 711652314142883974) (lf 83567179153432) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 175926223028272) (lf 981884780365168694) (lf 175926223028272) (lf 175926223028272)) (node (lf 123710025113761) (lf 9150611997831264501844) (lf 123710025113761) (lf 123710025113761)) (node (lf 3178785) (lf 6125012669280108625942) (lf 3178785) (lf 3178785))) (node (node (lf 6375596055) (lf 15301640220) (lf 6375596055) (lf 6375596055)) (node (lf 50033081294923) (lf 112155286831162) (lf 50033081294923) (lf 50033081294923)) (node (lf 9076870067985174806694) (lf 101166881873968) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3277145) (lf 828753601639006240) (lf 3277145) (lf 3277145)))) (node (node (node (lf 1630343) (lf 1080947482513244184) (lf 1044943977012838448) (lf 1630343)) (node (lf 90068884532267569981440010) (lf 1117015860944044060) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 1008921229322190992) (lf 1144034160575987776) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 958547) (lf 8191210127429340741640) (lf 958547) (lf 958547))) (node (node (lf 10805715085) (lf 126452897726550) (lf 10805715085) (lf 10805715085)) (node (lf 11437512784544503480342) (lf 128656551526476) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 122610245066907) (lf 1117024657037197384) (lf 122610245066907) (lf 122610245066907)) (node (lf 140204243271870) (lf 1044942875085275148) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 84122774184073) (lf 83568655663128) (lf 84122774184073) (lf 84122774184073)) (node (lf 15235375299) (lf 1116992771199598646) (lf 15235375299) (lf 15235375299)) (node (lf 15772475619) (lf 1035953265466703958) (lf 15772475619) (lf 15772475619)) (node (lf 3260715) (lf 828753600967917590) (lf 3260715) (lf 3260715))) (node (node (lf 53328528777241) (lf 1116992771199516700) (lf 53328528777241) (lf 53328528777241)) (node (lf 8634004080183119200394) (lf 128649974579258) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 109412288176133265261609002) (lf 5682263782215928414216) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (node (lf 3391845) (lf 7674728328156437577760) (lf 3391845) (lf 3391845))))) (node (node (node (node (lf 1106053) (lf 3482023) (lf 8781505953182282924068) (lf 1106053)) (node (lf 2885984291) (lf 112155286896668) (lf 2885984291) (lf 2885984291)) (node (lf 936861435992506508) (lf 1026943867054456890) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 62129856929871) (lf 7305586267904576503816) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 9887580933094851559428) (lf 1105992) (lf 127557308973136) (lf 9887580933094851559428)) (node (lf 12819243183) (lf 128655075131446) (lf 12819243183) (lf 12819243183)) (node (lf 117112149942421) (lf 1117004865827602504) (lf 117112149942421) (lf 117112149942421)) (node (lf 958549) (lf 7305577262904345001996) (lf 958549) (lf 958549))) (node (node (lf 14161207443) (lf 1026904284635299864) (lf 14161207443) (lf 14161207443)) (node (lf 9076653868811560468630) (lf 125358956118106) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 53332690001951) (lf 9371927886321861476428) (lf 53332690001951) (lf 53332690001951)) (node (lf 3260685) (lf 6125039689778361270292) (lf 3260685) (lf 3260685))) (node (node (lf 85232590831888008332066826) (lf 981868287690981400) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 954875284410613892) (lf 8265096208204882935862) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 1892455) (lf 9371999951612480929882) (lf 1892455) (lf 1892455)) (node (lf 3178821) (lf 7674737329858134196246) (lf 3178821) (lf 3178821)))) (node (node (node (lf 872488965) (lf 3375485) (lf 8191210143922015158310) (lf 872488965)) (node (lf 1315106069256880132) (lf 1035940071326973980) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 14027448519) (lf 123151745351744) (lf 14027448519) (lf 14027448519)) (node (lf 140203907735727) (lf 7305649318299359805448) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 81605370723245044590002182) (lf 17046683659) (lf 8781587035567761784900) (lf 81605370723245044590002182)) (node (lf 16107577518) (lf 589888) (lf 16107577518) (lf 16107577518)) (node (lf 5839167513) (lf 131948912230472) (lf 5839167513) (lf 5839167513)) (node (lf 17114783927) (lf 828747003226963980) (lf 17114783927) (lf 17114783927))) (node (node (lf 954846693886673028) (lf 131951596797976) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 69823350956087) (lf 139653412798566) (lf 69823350956087) (lf 69823350956087)) (node (lf 1144037465621479582) (lf 1026937269984608340) (lf 1144037465621479582) (lf 1144037465621479582)) (node (lf 3277079) (lf 7231979442191768993812) (lf 3277079) (lf 3277079))) (node (node (lf 10477894764999764770828) (lf 8634112137980363456536) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 1035941177349128326) (lf 9150593966940080570422) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 128108608413863) (lf 9150666050922397696102) (lf 128108608413863) (lf 128108608413863)) (node (lf 3490125) (lf 127555698114586) (lf 3490125) (lf 3490125)))) (node (node (node (lf 13221601413) (lf 83572212072472) (lf 909828291610361904) (lf 13221601413)) (node (lf 8486322024707295297670) (lf 128649974693916) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 101553901283135817486237712) (lf 1026937269984591936) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 1657386792662171728) (lf 855785093397463048) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 1187857) (lf 1144026464867303500) (lf 1187857) (lf 1187857)) (node (lf 12013838485) (lf 15301640264) (lf 12013838485) (lf 12013838485)) (node (lf 8120770585) (lf 1035953265466703944) (lf 8120770585) (lf 8120770585)) (node (lf 893021) (lf 828753600296828940) (lf 893021) (lf 893021))) (node (node (lf 1253401) (lf 1116976278525132824) (lf 1253401) (lf 1253401)) (node (lf 4765294659) (lf 1080963973643714614) (lf 4765294659) (lf 4765294659)) (node (lf 123709957996704) (lf 8855491114249139077204) (lf 123709957996704) (lf 123709957996704)) (node (lf 3326241) (lf 8191048005539336503318) (lf 3326241) (lf 3326241))) (node (node (lf 12819112095) (lf 16643981340) (lf 12819112095) (lf 12819112095)) (node (lf 99740291233317385855918090) (lf 123151745286202) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 136905372803301) (lf 127555160989744) (lf 136905372803301) (lf 136905372803301)) (node (lf 3440987) (lf 7231916398394055458848) (lf 3440987) (lf 3440987)))) (node (node (node (lf 4899151881) (lf 1138716) (lf 882809992917844030) (lf 4899151881)) (node (lf 128654538793098) (lf 1080990361923141660) (lf 128654538793098) (lf 128654538793098)) (node (lf 1728595) (lf 1144037459110920256) (lf 1728595) (lf 1728595)) (node (lf 974931) (lf 7674728314962298044424) (lf 974931) (lf 974931))) (node (node (lf 11879456905) (lf 136348502523990) (lf 11879456905) (lf 11879456905)) (node (lf 105015777091735) (lf 14227783764) (lf 105015777091735) (lf 105015777091735)) (node (lf 122060489179290) (lf 8265096220299510841420) (lf 122060489179290) (lf 122060489179290)) (node (lf 3195139) (lf 8191291194421656813580) (lf 3195139) (lf 3195139))) (node (node (lf 101715094462601) (lf 1053925882802536472) (lf 101715094462601) (lf 101715094462601)) (node (lf 46734412161093) (lf 981884780365283382) (lf 46734412161093) (lf 46734412161093)) (node (lf 15772442787) (lf 1144039658134208598) (lf 15772442787) (lf 15772442787)) (node (lf 3408183) (lf 7231916392896497319958) (lf 3408183) (lf 3408183))) (node (node (lf 87045020344130017658339344) (lf 5771837468) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 1679437) (lf 981896874993221690) (lf 1679437) (lf 1679437)) (node (lf 131407411765419) (lf 6493920521460625080328) (lf 131407411765419) (lf 131407411765419)) (node (lf 3359079) (lf 7674737335355692335136) (lf 3359079) (lf 3359079)))))) (node (node (node (node (node (lf 155653) (lf 3391851) (lf 7305658340891777351716) (lf 155653)) (node (lf 87046201075363972785569808) (lf 139646432919580) (lf 87046201075363972785569808) (lf 87046201075363972785569808)) (node (lf 51132727140365) (lf 1008922871206674490) (lf 51132727140365) (lf 51132727140365)) (node (lf 129207784521898) (lf 7674512142180183867400) (lf 129207784521898) (lf 129207784521898))) (node (node (lf 83572078723204) (lf 112159514787868) (lf 127556101013566) (lf 83572078723204)) (node (lf 3288719399) (lf 1144050653250650140) (lf 3288719399) (lf 3288719399)) (node (lf 14295916739) (lf 1144040757645852736) (lf 14295916739) (lf 14295916739)) (node (lf 679987) (lf 1044949471886704648) (lf 679987) (lf 679987))) (node (node (lf 7674638256168252833928) (lf 1008926172627337306) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 105015642841239) (lf 131955623329876) (lf 105015642841239) (lf 105015642841239)) (node (lf 6241869853) (lf 9150539935839179931724) (lf 6241869853) (lf 6241869853)) (node (lf 3449251) (lf 7010438369321756573716) (lf 3449251) (lf 3449251))) (node (node (lf 6789122479188201341064) (lf 8265060162915189489688) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 97926090784102505085681668) (lf 1080963973643829302) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 13134604257418382426148) (lf 1080992560946430038) (lf 13134604257418382426148) (lf 13134604257418382426148)) (node (lf 3391803) (lf 999900282413105174) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1204359) (lf 3473779) (lf 7305703377987562766374) (lf 1204359)) (node (lf 11476967587) (lf 125351037042716) (lf 11476967587) (lf 11476967587)) (node (lf 5436465227) (lf 1117019159478976570) (lf 5436465227) (lf 5436465227)) (node (lf 61030076833839) (lf 7305604282303086018568) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 918813498284261508) (lf 14227767307) (lf 7674737351848366751806) (lf 918813498284261508)) (node (lf 12819226791) (lf 589882) (lf 12819226791) (lf 12819226791)) (node (lf 14295793812) (lf 1026937269984591944) (lf 14295793812) (lf 14295793812)) (node (lf 8121147447) (lf 8781316788803793485836) (lf 8121147447) (lf 8121147447))) (node (node (lf 10182728842672787832836) (lf 10201022488) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 136351858475160) (lf 139652607492186) (lf 136351858475160) (lf 136351858475160)) (node (lf 105785658228184424395685918) (lf 8634103159368411021388) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 3244303) (lf 7231844334202947633172) (lf 3244303) (lf 3244303))) (node (node (lf 119857371897994) (lf 1116976278525362200) (lf 119857371897994) (lf 119857371897994)) (node (lf 1630279) (lf 1008906378532274230) (lf 1630279) (lf 1630279)) (node (lf 13208400242012121219142) (lf 9150612004428334268512) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3162439) (lf 6125039693076896153626) (lf 3162439) (lf 3162439)))) (node (node (node (lf 2483134469) (lf 3506557) (lf 1044943976341749798) (lf 2483134469)) (node (lf 3691307043) (lf 981901273039798300) (lf 3691307043) (lf 3691307043)) (node (lf 16040714443) (lf 136347495497792) (lf 16040714443) (lf 16040714443)) (node (lf 140203773485231) (lf 7305658325498614562824) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 1695889) (lf 9060401216) (lf 1044949476047454278) (lf 1695889)) (node (lf 3959873587) (lf 15301640256) (lf 3959873587) (lf 3959873587)) (node (lf 5839069209) (lf 1035947767908483144) (lf 5839069209) (lf 5839069209)) (node (lf 136905775456441) (lf 6051252709085342334988) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 84023517546404981246148614) (lf 819738699897421848) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 105015575691422) (lf 139654083887216) (lf 105015575691422) (lf 105015575691422)) (node (lf 6510338141) (lf 1144030862041071700) (lf 6510338141) (lf 6510338141)) (node (lf 3244315) (lf 1044942875622146068) (lf 3244315) (lf 3244315))) (node (node (lf 2214846487) (lf 524316) (lf 2214846487) (lf 2214846487)) (node (lf 44535120453641) (lf 9150620988537844842550) (lf 44535120453641) (lf 44535120453641)) (node (lf 135805726941351) (lf 792708309060026376) (lf 135805726941351) (lf 135805726941351)) (node (lf 3342673) (lf 7453376403172240179226) (lf 3342673) (lf 3342673)))) (node (node (node (lf 73735) (lf 83571943997464) (lf 7305766433879904206896) (lf 73735)) (node (lf 162730942447652) (lf 1080983764853276700) (lf 162730942447652) (lf 162730942447652)) (node (lf 132505178595533) (lf 125351037157440) (lf 132505178595533) (lf 132505178595533)) (node (lf 132507191877809) (lf 999900281473581064) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 2214731785) (lf 1117009265149542484) (lf 2214731785) (lf 2214731785)) (node (lf 101167016476820) (lf 17046683720) (lf 101167016476820) (lf 101167016476820)) (node (lf 52233044189211) (lf 1053968763756265544) (lf 52233044189211) (lf 52233044189211)) (node (lf 14093884496544902529086) (lf 855785093665898508) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 2214797335) (lf 981868287690801176) (lf 2214797335) (lf 2214797335)) (node (lf 13624713411) (lf 954863182198341686) (lf 13624713411) (lf 13624713411)) (node (lf 7181492323) (lf 1008926169741606998) (lf 7181492323) (lf 7181492323)) (node (lf 3309863) (lf 7231844335302459260950) (lf 3309863) (lf 3309863))) (node (node (lf 12819095703) (lf 918834384642424860) (lf 12819095703) (lf 12819095703)) (node (lf 120410282221763) (lf 112155286896698) (lf 120410282221763) (lf 120410282221763)) (node (lf 136355549880550) (lf 5460866824533992112136) (lf 136355549880550) (lf 136355549880550)) (node (lf 3244383) (lf 999900283084193824) (lf 3244383) (lf 3244383))))) (node (node (node (node (lf 155659) (lf 3244399) (lf 7453277329477995986980) (lf 155659)) (node (lf 1008894837821472912) (lf 5771886620) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 100344827939109294114947140) (lf 136347495612474) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 7315742797) (lf 5903633718300100444168) (lf 7315742797) (lf 7315742797))) (node (node (lf 352267) (lf 136348502523932) (lf 127556503666756) (lf 352267)) (node (lf 4228243499) (lf 112162400469046) (lf 4228243499) (lf 4228243499)) (node (lf 981901281160872082) (lf 1144050653250650176) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 2023603) (lf 6051198665889813790732) (lf 2023603) (lf 2023603))) (node (node (lf 1812127763) (lf 10200776728) (lf 1812127763) (lf 1812127763)) (node (lf 135802505322647) (lf 15033172054) (lf 135802505322647) (lf 135802505322647)) (node (lf 6241820749) (lf 1053954470104973388) (lf 6241820749) (lf 6241820749)) (node (lf 3211529) (lf 6272586620770541846548) (lf 3211529) (lf 3211529))) (node (node (lf 828750302635278472) (lf 954846689658306584) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 125907840311491) (lf 8043699250522946633782) (lf 125907840311491) (lf 125907840311491)) (node (lf 125909316706469) (lf 1144050653250650198) (lf 125909316706469) (lf 125909316706469)) (node (lf 3350935) (lf 7674701301061115166742) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1335435) (lf 3408249) (lf 891813892429758502) (lf 1335435)) (node (lf 12013854883) (lf 136347495497756) (lf 12013854883) (lf 12013854883)) (node (lf 5302214727) (lf 1117024657037197370) (lf 5302214727) (lf 5302214727)) (node (lf 132507192090855) (lf 6493974564656153624584) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 253969) (lf 15301959780) (lf 8191291221909447508030) (lf 253969)) (node (lf 4362477615) (lf 14630469690) (lf 4362477615) (lf 4362477615)) (node (lf 52232641470535) (lf 1117009263874179144) (lf 52232641470535) (lf 52232641470535)) (node (lf 7986798679) (lf 7231799293808627335180) (lf 7986798679) (lf 7986798679))) (node (node (lf 10268876947) (lf 116558433779736) (lf 10268876947) (lf 10268876947)) (node (lf 11585104751532957909034) (lf 136354475212896) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 123710025195679) (lf 8855473095452583051340) (lf 123710025195679) (lf 123710025195679)) (node (lf 3178773) (lf 828753600833699860) (lf 3178773) (lf 3178773))) (node (node (lf 18143888236557) (lf 9371927857734559154200) (lf 18143888236557) (lf 18143888236557)) (node (lf 98531217821732469624815622) (lf 1144014369366655030) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 128108608643271) (lf 9372063005305799114848) (lf 128108608643271) (lf 128108608643271)) (node (lf 3293511) (lf 7231844337501482516506) (lf 3293511) (lf 3293511)))) (node (node (node (lf 4630814725) (lf 3408255) (lf 127555698245674) (lf 4630814725)) (node (lf 127005338427555) (lf 1053958868151468060) (lf 127005338427555) (lf 127005338427555)) (node (lf 1712209) (lf 1008918473160097856) (lf 1712209) (lf 1712209)) (node (lf 9372026984762366017710) (lf 7010528434717234380808) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 1302663) (lf 9060401224) (lf 1302663) (lf 1302663)) (node (lf 12282388643) (lf 16643981376) (lf 12282388643) (lf 12282388643)) (node (lf 6510256153) (lf 1144034160575987784) (lf 6510256153) (lf 6510256153)) (node (lf 136905708339384) (lf 828750301761896460) (lf 136905708339384) (lf 136905708339384))) (node (node (lf 100615985504407) (lf 8855256894083166552088) (lf 100615985504407) (lf 100615985504407)) (node (lf 1144019320927797406) (lf 918834384642457654) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 6510321697) (lf 9371927890719907987540) (lf 6510321697) (lf 6510321697)) (node (lf 3375389) (lf 8781541973183208931348) (lf 3375389) (lf 3375389))) (node (node (lf 4228112411) (lf 704540) (lf 4228112411) (lf 4228112411)) (node (lf 4899512329) (lf 9372026953419035902006) (lf 4899512329) (lf 4899512329)) (node (lf 8781695141208057757862) (lf 1071944680097038368) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3473749) (lf 6493992592248802672672) (lf 3473749) (lf 3473749)))) (node (node (node (lf 1122439) (lf 1008889888475185176) (lf 8781505959779352690736) (lf 1122439)) (node (lf 58827831861283) (lf 1035951066443415580) (lf 58827831861283) (lf 58827831861283)) (node (lf 132505178579089) (lf 1008926169741606976) (lf 132505178579089) (lf 132505178579089)) (node (lf 1085498367650955440) (lf 7305766411889671651336) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 5436088337) (lf 123151745466379) (lf 5436088337) (lf 5436088337)) (node (lf 11437512784544503578662) (lf 123158993305676) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 104576584825608357357895706) (lf 1080992560946430024) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 140204310388927) (lf 8191210129628363997196) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 1677893641) (lf 1143997876692058136) (lf 1677893641) (lf 1677893641)) (node (lf 14161600707) (lf 1026920777310011446) (lf 14161600707) (lf 14161600707)) (node (lf 15772459235) (lf 1026943867054456918) (lf 15772459235) (lf 15772459235)) (node (lf 3162411) (lf 6125057705276382412822) (lf 3162411) (lf 3162411))) (node (node (lf 35736342749213) (lf 1008906378532012060) (lf 35736342749213) (lf 35736342749213)) (node (lf 129207314800843) (lf 123151745351738) (lf 129207314800843) (lf 129207314800843)) (node (lf 61030076604459) (lf 828739306377019400) (lf 61030076604459) (lf 61030076604459)) (node (lf 3408225) (lf 7674701306558673305632) (lf 3408225) (lf 3408225))))) (node (node (node (node (lf 548883) (lf 3375473) (lf 127555698196516) (lf 548883)) (node (lf 123156108083344) (lf 126450682822684) (lf 123156108083344) (lf 123156108083344)) (node (lf 112713566560397) (lf 1080983764853276730) (lf 112713566560397) (lf 112713566560397)) (node (lf 1957999) (lf 828744803935240200) (lf 1957999) (lf 1957999))) (node (node (lf 1400971) (lf 1138746) (lf 127556637884486) (lf 1400971)) (node (lf 7449600047) (lf 123157516910646) (lf 7449600047) (lf 7449600047)) (node (lf 5704818709) (lf 1008918473160097864) (lf 5704818709) (lf 5704818709)) (node (lf 135255098540210) (lf 828743704692031500) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 14161191059) (lf 83568655302680) (lf 14161191059) (lf 14161191059)) (node (lf 9076653869361651925142) (lf 16643981398) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 53332690034775) (lf 8412697194487219961932) (lf 53332690034775) (lf 53332690034775)) (node (lf 3178765) (lf 7305604288900155785236) (lf 3178765) (lf 3178765))) (node (node (lf 50031738740763) (lf 8855392002071987912728) (lf 50031738740763) (lf 50031738740763)) (node (lf 125907840311429) (lf 9371864823832450269238) (lf 125907840311429) (lf 125907840311429)) (node (lf 1044961022799544484) (lf 9150612001129799385178) (lf 1044961022799544484) (lf 1044961022799544484)) (node (lf 3473729) (lf 8191237156723686408214) (lf 3473729) (lf 3473729)))) (node (node (node (lf 1597603) (lf 3539321) (lf 127555698212902) (lf 1597603)) (node (lf 8338730055520019054755) (lf 981896874993221660) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 7449731143) (lf 116553870278720) (lf 7449731143) (lf 7449731143)) (node (lf 140203907735783) (lf 7674566185375712411656) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 385055) (lf 16107266160) (lf 8781541999571487998020) (lf 385055)) (node (lf 7583834161) (lf 16107044922) (lf 7583834161) (lf 7583834161)) (node (lf 6510272597) (lf 125351037157448) (lf 6510272597) (lf 6510272597)) (node (lf 16712130791) (lf 6051225687487578062860) (lf 16712130791) (lf 16712130791))) (node (node (lf 117108257235077) (lf 125354526933016) (lf 117108257235077) (lf 117108257235077)) (node (lf 1564735) (lf 139653278580836) (lf 1564735) (lf 1564735)) (node (lf 140202699612319) (lf 9372062994310682837068) (lf 140202699612319) (lf 140202699612319)) (node (lf 3162391) (lf 7010555462912068419604) (lf 3162391) (lf 3162391))) (node (node (lf 51129505521685) (lf 9371954879332323426328) (lf 51129505521685) (lf 51129505521685)) (node (lf 1035941177349128326) (lf 9150566945342316298294) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 131407277777063) (lf 9150666049822886068324) (lf 131407277777063) (lf 131407277777063)) (node (lf 3244363) (lf 7305676349792728727578) (lf 3244363) (lf 3244363)))) (node (node (node (lf 13221568645) (lf 9328361479) (lf 855785096081817648) (lf 13221568645)) (node (lf 1035923583015338118) (lf 119852807929884) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 62127843418129) (lf 116554004594752) (lf 62127843418129) (lf 62127843418129)) (node (lf 9372022478413690945710) (lf 7453277314084833198088) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 1695903) (lf 131948912115719) (lf 1695903) (lf 1695903)) (node (lf 12416606357) (lf 704584) (lf 12416606357) (lf 12416606357)) (node (lf 8120967241) (lf 1080987063388209224) (lf 8120967241) (lf 8120967241)) (node (lf 1007707) (lf 7674566187574735667212) (lf 1007707) (lf 1007707))) (node (node (lf 819738705199775878) (lf 83567716024344) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 175926223028256) (lf 1008906378532044854) (lf 175926223028256) (lf 175926223028256)) (node (lf 15101313232) (lf 8634112170965712289876) (lf 15101313232) (lf 15101313232)) (node (lf 3211553) (lf 7010456384819777716246) (lf 3211553) (lf 3211553))) (node (node (lf 6375858207) (lf 15435874332) (lf 6375858207) (lf 6375858207)) (node (lf 58829979623499) (lf 116553870213178) (lf 58829979623499) (lf 58829979623499)) (node (lf 132506789404901) (lf 101166881923120) (lf 132506789404901) (lf 132506789404901)) (node (lf 3342681) (lf 7305658338692754096160) (lf 3342681) (lf 3342681)))) (node (node (node (lf 1122313) (lf 1116976279532273688) (lf 8781541988576371720240) (lf 1122313)) (node (lf 129204361715875) (lf 1144037459110920220) (lf 129204361715875) (lf 129204361715875)) (node (lf 1080978823360118928) (lf 1026943867054456896) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 958515) (lf 1044939576281907208) (lf 958515) (lf 958515))) (node (node (lf 11879456909) (lf 128651921014870) (lf 11879456909) (lf 11879456909)) (node (lf 101717107957927) (lf 131955086458956) (lf 101717107957927) (lf 101717107957927)) (node (lf 122610245001371) (lf 1144046255204073544) (lf 122610245001371) (lf 122610245001371)) (node (lf 140204243140798) (lf 7674737324360576057356) (lf 140204243140798) (lf 140204243140798))) (node (node (lf 101715094462613) (lf 981868287690866712) (lf 101715094462613) (lf 101715094462613)) (node (lf 8338874188302428700867) (lf 1144014369366474806) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 15504007363) (lf 1053967664244621398) (lf 15504007363) (lf 15504007363)) (node (lf 3309867) (lf 7305658333195195957270) (lf 3309867) (lf 3309867))) (node (node (lf 35736342732817) (lf 1144014369366392860) (lf 35736342732817) (lf 35736342732817)) (node (lf 8634058124478226456714) (lf 131948912115770) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 109412288167125515646877738) (lf 5903624711100845686792) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (node (lf 3424613) (lf 8191237162221244547104) (lf 3424613) (lf 3424613))))) (node (node (node (node (lf 1138821) (lf 3539313) (lf 7305793448880598712356) (lf 1138821)) (node (lf 2886000675) (lf 116553870278684) (lf 2886000675) (lf 2886000675)) (node (lf 114362968260748) (lf 1117015860944044090) (lf 114362968260748) (lf 114362968260748)) (node (lf 69826572574823) (lf 7674521149379438624776) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 81000833945388945089052676) (lf 1138760) (lf 127558248497246) (lf 81000833945388945089052676)) (node (lf 16040468655) (lf 131953610063926) (lf 16040468655) (lf 16040468655)) (node (lf 14295908548) (lf 1144026463994478664) (lf 14295908548) (lf 14295908548)) (node (lf 2023543) (lf 7453151215494289850380) (lf 2023543) (lf 2023543))) (node (node (lf 12013756563) (lf 1035911484024258584) (lf 12013756563) (lf 12013756563)) (node (lf 12416639129) (lf 126458467762266) (lf 12416639129) (lf 12416639129)) (node (lf 69825364451415) (lf 8412724216084984234060) (lf 69825364451415) (lf 69825364451415)) (node (lf 3293453) (lf 6272613642368306118676) (lf 3293453) (lf 3293453))) (node (node (lf 85232590957989897410068490) (lf 1008889885857857560) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 1026932878448541828) (lf 8412670160794827784246) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 56631493189671) (lf 9150666044325327929434) (lf 56631493189671) (lf 56631493189671)) (node (lf 3195205) (lf 8781541974282720559126) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1409359877) (lf 3391869) (lf 1044939578295173158) (lf 1409359877)) (node (lf 15369281699) (lf 1080976068271767580) (lf 15369281699) (lf 15369281699)) (node (lf 14966989007) (lf 125351037042752) (lf 14966989007) (lf 14966989007)) (node (lf 140203773485287) (lf 7453223270889304653832) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 1187979) (lf 100064618528822) (lf 1044957172494745668) (lf 1187979)) (node (lf 131953275027600) (lf 13690830912) (lf 131953275027600) (lf 131953275027600)) (node (lf 6510272585) (lf 136347495612488) (lf 6510272585) (lf 6510272585)) (node (lf 16577781943) (lf 7010456379322219577356) (lf 16577781943) (lf 16577781943))) (node (node (lf 1237015) (lf 136349643374616) (lf 1237015) (lf 1237015)) (node (lf 69823216705591) (lf 131957099724906) (lf 69823216705591) (lf 69823216705591)) (node (lf 9371954918371161129118) (lf 1035944469373567060) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 3293463) (lf 7305766418486741418004) (lf 3293463) (lf 3293463))) (node (node (lf 10478164982626875818004) (lf 8855473066865280729112) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 44535120453701) (lf 9371954895824997842998) (lf 44535120453701) (lf 44535120453701)) (node (lf 131407143526599) (lf 9372063008604333998182) (lf 131407143526599) (lf 131407143526599)) (node (lf 3178833) (lf 7305766421785276301338) (lf 3178833) (lf 3178833)))) (node (node (node (lf 11074183301) (lf 10200743947) (lf 936849889374634032) (lf 11074183301)) (node (lf 3288653861) (lf 131948912230428) (lf 3288653861) (lf 3288653861)) (node (lf 101553901350691461298487312) (lf 1080980466318344256) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 1657386792662171696) (lf 882806691161735176) (lf 1657386792662171696) (lf 1657386792662171696))) (node (node (lf 1140957193) (lf 116557292945492) (lf 1140957193) (lf 1140957193)) (node (lf 1515685) (lf 15435874376) (lf 1515685) (lf 1515685)) (node (lf 12691792315561036808216) (lf 1053967664244621384) (lf 12691792315561036808216) (lf 12691792315561036808216)) (node (lf 1711434936395595868) (lf 7305658327697637818380) (lf 1711434936395595868) (lf 1711434936395595868))) (node (node (lf 18143619768341) (lf 1143997876692008984) (lf 18143619768341) (lf 18143619768341)) (node (lf 5033730115) (lf 1116992771199549494) (lf 5033730115) (lf 5033730115)) (node (lf 15101198496) (lf 9150639019429028773972) (lf 15101198496) (lf 15101198496)) (node (lf 3309861) (lf 1044919786011836438) (lf 3309861) (lf 3309861))) (node (node (lf 14966595743) (lf 17046683676) (lf 14966595743) (lf 14966595743)) (node (lf 99740291233317385788735498) (lf 125351036977210) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1117024664621465828) (lf 104465953628222) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3473755) (lf 7305703374689027883040) (lf 3473755) (lf 3473755)))) (node (node (node (lf 79791760533807327459983364) (lf 100064886702108) (lf 891817192172601406) (lf 79791760533807327459983364)) (node (lf 128654337392778) (lf 1117019159478976540) (lf 128654337392778) (lf 128654337392778)) (node (lf 5839167571) (lf 1053967664244621376) (lf 5839167571) (lf 5839167571)) (node (lf 974899) (lf 1044942874816839688) (lf 974899) (lf 974899))) (node (node (lf 14026940553) (lf 136348770959446) (lf 14026940553) (lf 14026940553)) (node (lf 101717107859607) (lf 119860995244116) (lf 101717107859607) (lf 101717107859607)) (node (lf 120410617757850) (lf 8412670172889455689804) (lf 120410617757850) (lf 120410617757850)) (node (lf 3227907) (lf 5682272796012252938260) (lf 3227907) (lf 3227907))) (node (node (lf 88520954912905) (lf 1080947480969412632) (lf 88520954912905) (lf 88520954912905)) (node (lf 55530505183301) (lf 1008906378532159542) (lf 55530505183301) (lf 55530505183301)) (node (lf 8634112179769926238370) (lf 1053968763756265558) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3424567) (lf 7305703369191469744150) (lf 3424567) (lf 3424567))) (node (node (lf 87046200935750735069642768) (lf 119852807700508) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 44535388921925) (lf 1026932871938015290) (lf 44535388921925) (lf 44535388921925)) (node (lf 129207851638955) (lf 828743704423596040) (lf 129207851638955) (lf 129207851638955)) (node (lf 3408231) (lf 8781541979780278698016) (lf 3408231) (lf 3408231)))))) (node (node (node (node (node (lf 286725) (lf 3441003) (lf 1044926384021225508) (lf 286725)) (node (lf 123705863954585) (lf 4832362524) (lf 123705863954585) (lf 123705863954585)) (node (lf 59928820162573) (lf 1117009263874179130) (lf 59928820162573) (lf 59928820162573)) (node (lf 1071985919098699946) (lf 8191020976244990836744) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 83572548509830) (lf 9060401180) (lf 891820490707484740) (lf 83572548509830)) (node (lf 4228259887) (lf 12214288438) (lf 4228259887) (lf 4228259887)) (node (lf 14295916691) (lf 1117021358502264896) (lf 14295916691) (lf 14295916691)) (node (lf 111830139851395718072385586) (lf 5534689831825006821388) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 1204243) (lf 1117012563415990362) (lf 1204243) (lf 1204243)) (node (lf 100617327796375) (lf 136353669906516) (lf 100617327796375) (lf 100617327796375)) (node (lf 6510321749) (lf 9371900864724097204300) (lf 6510321749) (lf 6510321749)) (node (lf 3482023) (lf 7305586274501646270484) (lf 3482023) (lf 3482023))) (node (node (lf 720660063086346376) (lf 8412634115505134338072) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 97926681079912863791333380) (lf 1116992771199664182) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 13134604257418382180388) (lf 1117021358502264918) (lf 13134604257418382180388) (lf 13134604257418382180388)) (node (lf 3440955) (lf 127555698081814) (lf 3440955) (lf 3440955)))) (node (node (node (lf 1335431) (lf 3539315) (lf 1044931881713664038) (lf 1335431)) (node (lf 12013838499) (lf 126450682888220) (lf 12013838499) (lf 12013838499)) (node (lf 5436465223) (lf 1144040757645852730) (lf 5436465223) (lf 5436465223)) (node (lf 110620845065368920025317422) (lf 7674539163777948139528) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 112159850864778) (lf 704523) (lf 8191246185913173721150) (lf 112159850864778)) (node (lf 16040452263) (lf 13690830906) (lf 16040452263) (lf 16040452263)) (node (lf 6376054855) (lf 1035944469373550664) (lf 6376054855) (lf 6376054855)) (node (lf 8523800679) (lf 5682272791614206427148) (lf 8523800679) (lf 8523800679))) (node (node (lf 83418980732527781374738436) (lf 10201071640) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 34638576115739) (lf 125359358771296) (lf 34638576115739) (lf 34638576115739)) (node (lf 105785658223678075989245982) (lf 8855464088253328293964) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3260687) (lf 7305631310497920057364) (lf 3260687) (lf 3260687))) (node (node (lf 119857170497674) (lf 1143997876692238360) (lf 119857170497674) (lf 119857170497674)) (node (lf 56630687899719) (lf 1026920777310191670) (lf 56630687899719) (lf 56630687899719)) (node (lf 13208400242012121219110) (lf 9150621011627589025888) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3211591) (lf 6272613645666841002010) (lf 3211591) (lf 3211591)))) (node (node (node (lf 4630618117) (lf 3539325) (lf 828759099868315690) (lf 4630618117)) (node (lf 6912663591) (lf 1008922871206674460) (lf 6912663591) (lf 6912663591)) (node (lf 14966972615) (lf 139646433034304) (lf 14966972615) (lf 14966972615)) (node (lf 140203773452495) (lf 7674593206973476683784) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 1302667) (lf 112155286896647) (lf 8781587036667273412678) (lf 1302667)) (node (lf 1499315) (lf 15435874368) (lf 1499315) (lf 1499315)) (node (lf 8120885273) (lf 1053962166686400584) (lf 8120885273) (lf 8120885273)) (node (lf 16712122600) (lf 6125039685380314759180) (lf 16712122600) (lf 16712122600))) (node (node (lf 84023517546408279848181766) (lf 7527091320773662916632) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 139650796011694) (lf 139654620758136) (lf 139650796011694) (lf 139650796011694)) (node (lf 6510338129) (lf 8634058127770183745620) (lf 6510338129) (lf 6510338129)) (node (lf 3277083) (lf 7674737328758622568468) (lf 3277083) (lf 3277083))) (node (node (lf 4228128799) (lf 589852) (lf 4228128799) (lf 4228128799)) (node (lf 4899528713) (lf 9371981917422762115126) (lf 4899528713) (lf 4899528713)) (node (lf 131407143297191) (lf 666609718516678668) (lf 131407143297191) (lf 131407143297191)) (node (lf 3375445) (lf 7674737332057157451802) (lf 3375445) (lf 3375445)))) (node (node (node (lf 188423) (lf 83572212432920) (lf 7453340386469849055280) (lf 188423)) (node (lf 162730942431240) (lf 1117012562409111580) (lf 162730942431240) (lf 162730942431240)) (node (lf 132506252353743) (lf 131948912230464) (lf 132506252353743) (lf 132506252353743)) (node (lf 132506789224625) (lf 127555697967112) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 3288473609) (lf 1144030862913814612) (lf 3288473609) (lf 3288473609)) (node (lf 1499191) (lf 116561923440716) (lf 1499191) (lf 1499191)) (node (lf 52232909840411) (lf 1080990361923141704) (lf 52232909840411) (lf 52232909840411)) (node (lf 14093884496544902398014) (lf 127555697999884) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 1677910025) (lf 1026904284635594776) (lf 1677910025) (lf 1677910025)) (node (lf 14161584323) (lf 100061330014262) (lf 14161584323) (lf 14161584323)) (node (lf 6913024067) (lf 1026940568519524438) (lf 6913024067) (lf 6913024067)) (node (lf 3375401) (lf 7305631311597431685142) (lf 3375401) (lf 3375401))) (node (node (lf 14966579351) (lf 954863182198259740) (lf 14966579351) (lf 14966579351)) (node (lf 129206375243971) (lf 116553870278714) (lf 129206375243971) (lf 129206375243971)) (node (lf 136355549880548) (lf 5534653800828964536328) (lf 136355549880548) (lf 136355549880548)) (node (lf 3277151) (lf 127555698163744) (lf 3277151) (lf 3277151))))) (node (node (node (node (lf 286731) (lf 3285391) (lf 1044931881579446308) (lf 286731)) (node (lf 123156108132504) (lf 119852807749660) (lf 123156108132504) (lf 123156108132504)) (node (lf 100344827939107644646129676) (lf 139646433148986) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 7584194661) (lf 6051207670890045292552) (lf 7584194661) (lf 7584194661))) (node (node (lf 614411) (lf 12214255627) (lf 1071964475802632260) (lf 614411)) (node (lf 7449468971) (lf 116560447045686) (lf 7449468971) (lf 7449468971)) (node (lf 1744981) (lf 954875276826345544) (lf 1744981) (lf 1744981)) (node (lf 1859795) (lf 6124985642184786214924) (lf 1859795) (lf 1859795))) (node (node (lf 10134659219) (lf 83567715778584) (lf 10134659219) (lf 10134659219)) (node (lf 135801968320663) (lf 15301640278) (lf 135801968320663) (lf 135801968320663)) (node (lf 6241820701) (lf 1080976068271849548) (lf 6241820701) (lf 6241820701)) (node (lf 3227913) (lf 828747003763834900) (lf 3227913) (lf 3227913))) (node (node (lf 828750302635262088) (lf 8043735262827291246616) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 125908377182403) (lf 8265060179407863906358) (lf 125908377182403) (lf 125908377182403)) (node (lf 128108474179749) (lf 8486511200076538052698) (lf 128108474179749) (lf 128108474179749)) (node (lf 3375425) (lf 8191210135125922136086) (lf 3375425) (lf 3375425)))) (node (node (node (lf 1597579) (lf 3424633) (lf 909828290939273254) (lf 1597579)) (node (lf 15235080355) (lf 139646433034268) (lf 15235080355) (lf 15235080355)) (node (lf 6375989323) (lf 1144046255204073530) (lf 6375989323) (lf 6375989323)) (node (lf 140203907735787) (lf 828750301493461000) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 385041) (lf 15435874311) (lf 8781587032269226901566) (lf 385041)) (node (lf 7583703087) (lf 15033172026) (lf 7583703087) (lf 7583703087)) (node (lf 65427317907527) (lf 1144030862041055304) (lf 65427317907527) (lf 65427317907527)) (node (lf 7986798647) (lf 7305586270103599759372) (lf 7986798647) (lf 7986798647))) (node (node (lf 117108257235091) (lf 10201251864) (lf 117108257235091) (lf 117108257235091)) (node (lf 11585104751532957909018) (lf 128658162139236) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 140202833862863) (lf 9150621000632472748108) (lf 140202833862863) (lf 140202833862863)) (node (lf 3195157) (lf 7010510426915794632724) (lf 3195157) (lf 3195157))) (node (node (lf 51129505521691) (lf 8486511163792654336024) (lf 51129505521691) (lf 51129505521691)) (node (lf 98531217821735768226848774) (lf 8265123229802647207990) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 128108608643239) (lf 9150621013826612281444) (lf 128108608643239) (lf 128108608643239)) (node (lf 3342663) (lf 7305631313796454940698) (lf 3342663) (lf 3342663)))) (node (node (node (lf 9463472261) (lf 3441023) (lf 1044942877098541098) (lf 9463472261)) (node (lf 127005875298467) (lf 1080980466318344220) (lf 127005875298467) (lf 127005875298467)) (node (lf 53331750395977) (lf 1026932871938015296) (lf 53331750395977) (lf 53331750395977)) (node (lf 8855513644349823500462) (lf 828759097586614280) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 1433735) (lf 123154362794056) (lf 1433735) (lf 1433735)) (node (lf 12282388627) (lf 17046683712) (lf 12282388627) (lf 12282388627)) (node (lf 8120868937) (lf 1026943867054456904) (lf 8120868937) (lf 8120868937)) (node (lf 16712007864) (lf 7010483400919983849484) (lf 16712007864) (lf 16712007864))) (node (node (lf 100615985488019) (lf 9150404799263056248856) (lf 100615985488019) (lf 100615985488019)) (node (lf 1144019320927797406) (lf 954863182198292534) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 6510223393) (lf 8855446078252865290324) (lf 6510223393) (lf 6510223393)) (node (lf 3391773) (lf 7674755343157132083220) (lf 3391773) (lf 3391773))) (node (node (lf 6375596059) (lf 14630469660) (lf 6375596059) (lf 6375596059)) (node (lf 5436416009) (lf 9372062982216054931510) (lf 5436416009) (lf 5436416009)) (node (lf 9076843046387410583718) (lf 101166210785318) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3490133) (lf 1044925284241145888) (lf 3490133) (lf 3490133)))) (node (node (node (lf 1237127) (lf 1008889888743620632) (lf 7305793455477668479024) (lf 1237127)) (node (lf 10994520702000933650442) (lf 1053965465221333020) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 132506252353681) (lf 1026940568519524416) (lf 132506252353681) (lf 132506252353681)) (node (lf 132507124760752) (lf 7453340364479616499720) (lf 132507124760752) (lf 132507124760752))) (node (node (lf 5436219409) (lf 123154631229526) (lf 5436219409) (lf 5436219409)) (node (lf 11437512784544503578646) (lf 125358016593996) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 104576584816600607743361050) (lf 1117021358502264904) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 140203773386943) (lf 1044939576550342668) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 2214797321) (lf 918817891968155672) (lf 2214797321) (lf 2214797321)) (node (lf 15235342531) (lf 1035927976698970166) (lf 15235342531) (lf 15235342531)) (node (lf 15369789635) (lf 1080987063388209238) (lf 15369789635) (lf 15369789635)) (node (lf 3195179) (lf 6493992586751244533782) (lf 3195179) (lf 3195179))) (node (node (lf 53328528793625) (lf 1026920777309929500) (lf 53328528793625) (lf 53328528793625)) (node (lf 129207314768067) (lf 125351037042746) (lf 129207314768067) (lf 129207314768067)) (node (lf 58830516477995) (lf 7305541231908302716936) (lf 58830516477995) (lf 58830516477995)) (node (lf 3514795) (lf 8191210140623480274976) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 548899) (lf 3441009) (lf 8191210142822503530532) (lf 548899)) (node (lf 1335331) (lf 136347495432220) (lf 1335331) (lf 1335331)) (node (lf 114912724033677) (lf 1117012562409111610) (lf 114912724033677) (lf 114912724033677)) (node (lf 62129856929895) (lf 7010438362724686807048) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 1663115) (lf 524299) (lf 1071965575314260038) (lf 1663115)) (node (lf 11879702699) (lf 125356540198966) (lf 11879702699) (lf 11879702699)) (node (lf 51132995510293) (lf 1053954470104891464) (lf 51132995510293) (lf 51132995510293)) (node (lf 991349) (lf 7010429357724455305228) (lf 991349) (lf 991349))) (node (node (lf 10403111059) (lf 981868287690506264) (lf 10403111059) (lf 10403111059)) (node (lf 9076626847213796245654) (lf 17046683734) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 69825498701915) (lf 8486484170782192386124) (lf 69825498701915) (lf 69825498701915)) (node (lf 3195149) (lf 7674539170375017906196) (lf 3195149) (lf 3195149))) (node (node (lf 50031738707987) (lf 9150539907251877609496) (lf 50031738707987) (lf 50031738707987)) (node (lf 125908377182341) (lf 954863182332723254) (lf 125908377182341) (lf 125908377182341)) (node (lf 125909249589412) (lf 9150621008329054142554) (lf 125909249589412) (lf 125909249589412)) (node (lf 3522881) (lf 1044942875756363798) (lf 3522881) (lf 3522881)))) (node (node (node (lf 7158066364012550996100) (lf 3187075) (lf 1071957877524906022) (lf 7158066364012550996100)) (node (lf 1351717) (lf 1008918473160097820) (lf 1351717) (lf 1351717)) (node (lf 7449862223) (lf 5771952192) (lf 7449862223) (lf 7449862223)) (node (lf 132507192058031) (lf 1044923083607244808) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 647199) (lf 16643981323) (lf 1044946177378304068) (lf 647199)) (node (lf 62126769446929) (lf 16643981370) (lf 62126769446929) (lf 62126769446929)) (node (lf 5839167561) (lf 126450683002952) (lf 5839167561) (lf 5839167561)) (node (lf 16712130743) (lf 6125012663782550487052) (lf 16712130743) (lf 16712130743))) (node (node (lf 14295441557) (lf 126454038577176) (lf 14295441557) (lf 14295441557)) (node (lf 35738356244535) (lf 131956831289446) (lf 35738356244535) (lf 35738356244535)) (node (lf 1144037465621479630) (lf 981901273039814740) (lf 1144037465621479630) (lf 1144037465621479630)) (node (lf 3211543) (lf 7305703368091958116372) (lf 3211543) (lf 3211543))) (node (node (lf 51129505521677) (lf 8486529178191163850776) (lf 51129505521677) (lf 51129505521677)) (node (lf 126457193447558) (lf 9371927874227233570870) (lf 126457193447558) (lf 126457193447558)) (node (lf 135805324288199) (lf 9372063007504822370404) (lf 135805324288199) (lf 135805324288199)) (node (lf 3342667) (lf 7010555466210603302938) (lf 3342667) (lf 3342667)))) (node (node (node (lf 10000375941) (lf 9060401163) (lf 882806693846089776) (lf 10000375941)) (node (lf 1035927981061849222) (lf 123151745466396) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 62128917192777) (lf 981901273039798336) (lf 62128917192777) (lf 62128917192777)) (node (lf 1974385) (lf 7674638242969750470664) (lf 1974385) (lf 1974385))) (node (node (lf 1695919) (lf 136348770959432) (lf 1695919) (lf 1695919)) (node (lf 1466533) (lf 14630469704) (lf 1466533) (lf 1466533)) (node (lf 6510157849) (lf 1117015860944044104) (lf 6510157849) (lf 6510157849)) (node (lf 1007675) (lf 8191075021639542636556) (lf 1007675) (lf 1007675))) (node (node (lf 819742003801809030) (lf 83568655548440) (lf 819742003801809030) (lf 819742003801809030)) (node (lf 175926222913568) (lf 1026920777309962294) (lf 175926222913568) (lf 175926222913568)) (node (lf 15101313184) (lf 8855473099850629562452) (lf 15101313184) (lf 15101313184)) (node (lf 3244321) (lf 7305604289999667413014) (lf 3244321) (lf 3244321))) (node (node (lf 10805829787) (lf 15704342556) (lf 10805829787) (lf 10805829787)) (node (lf 99739700883462732043010058) (lf 5771886650) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 136904835916005) (lf 855780694075883568) (lf 136904835916005) (lf 136904835916005)) (node (lf 3359067) (lf 7674593220167616217120) (lf 3359067) (lf 3359067)))) (node (node (node (lf 1677860873) (lf 1143997877296545816) (lf 1044949474571059248) (lf 1677860873)) (node (lf 95668988559498) (lf 1080989262411497500) (lf 95668988559498) (lf 95668988559498)) (node (lf 1080987069898670224) (lf 1035951066443415616) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 1007735) (lf 8781505937789120135176) (lf 1007735) (lf 1007735))) (node (node (lf 14026940557) (lf 128652189450326) (lf 14026940557) (lf 14026940557)) (node (lf 101717107957911) (lf 136353133035596) (lf 101717107957911) (lf 101717107957911)) (node (lf 122060489244874) (lf 1144050653250650184) (lf 122060489244874) (lf 122060489244874)) (node (lf 140203706269886) (lf 1044943974596919308) (lf 140203706269886) (lf 140203706269886))) (node (node (lf 88520954929289) (lf 1008889885857742872) (lf 88520954929289) (lf 88520954929289)) (node (lf 1613893) (lf 954863182198407222) (lf 1613893) (lf 1613893)) (node (lf 15504007331) (lf 1080989262411497558) (lf 15504007331) (lf 15504007331)) (node (lf 3326251) (lf 6494019608349008805910) (lf 3326251) (lf 3326251))) (node (node (lf 53330676293661) (lf 4295442460) (lf 53330676293661) (lf 53330676293661)) (node (lf 8634058123378647646346) (lf 136347495497786) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 131407411962059) (lf 6051198663690790535176) (lf 131407411962059) (lf 131407411962059)) (node (lf 3457381) (lf 1044942876427452448) (lf 3457381) (lf 3457381))))) (node (node (node (node (lf 1204357) (lf 3359091) (lf 7674737337554715590692) (lf 1204357)) (node (lf 3422871587) (lf 5771952156) (lf 3422871587) (lf 3422871587)) (node (lf 112713499443340) (lf 1144037459110920250) (lf 112713499443340) (lf 112713499443340)) (node (lf 62129856897071) (lf 1044917586049024008) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 9887797105876965343236) (lf 13690830855) (lf 7305793463174249873470) (lf 9887797105876965343236)) (node (lf 11745452199) (lf 136351656640566) (lf 11745452199) (lf 11745452199)) (node (lf 14295908500) (lf 116554004594760) (lf 14295908500) (lf 14295908500)) (node (lf 8523817079) (lf 7674512144379207122956) (lf 8523817079) (lf 8523817079))) (node (node (lf 14161240211) (lf 1053925882802176024) (lf 14161240211) (lf 14161240211)) (node (lf 16711622839) (lf 128657491050586) (lf 16711622839) (lf 16711622839)) (node (lf 105785658228184424664186958) (lf 8486511192379956658252) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 3326221) (lf 6493974571253223391252) (lf 3326221) (lf 3326221))) (node (node (lf 120407194820755) (lf 1026904284635775000) (lf 120407194820755) (lf 120407194820755)) (node (lf 1026937276495052932) (lf 9150539923744552026166) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 65428391780423) (lf 9372026973210245202010) (lf 65428391780423) (lf 65428391780423)) (node (lf 3227973) (lf 8191291199919214952470) (lf 3227973) (lf 3227973)))) (node (node (node (lf 2483101701) (lf 3416479) (lf 8781505954281794551846) (lf 2483101701)) (node (lf 15369281669) (lf 1117004865827602460) (lf 15369281669) (lf 15369281669)) (node (lf 16040730831) (lf 126450682888256) (lf 16040730831) (lf 16040730831)) (node (lf 131407411994831) (lf 7674584199774221926408) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 1187975) (lf 1144014369366392839) (lf 1071984267817238596) (lf 1187975)) (node (lf 131953275027600) (lf 14227767360) (lf 131953275027600) (lf 131953275027600)) (node (lf 8120967255) (lf 139646433149000) (lf 8120967255) (lf 8120967255)) (node (lf 1144050661371723958) (lf 7231817308207136849932) (lf 1144050661371723958) (lf 1144050661371723958))) (node (node (lf 47832447000599) (lf 139648178307096) (lf 47832447000599) (lf 47832447000599)) (node (lf 69823216672815) (lf 136355146301546) (lf 69823216672815) (lf 69823216672815)) (node (lf 1144037465621381278) (lf 1053958868151484500) (lf 1144037465621381278) (lf 1144037465621381278)) (node (lf 3326231) (lf 8191210134026410508308) (lf 3326231) (lf 3326231))) (node (node (lf 10478164982626875817996) (lf 9150666008041444212760) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 4899528773) (lf 8855464076158700388406) (lf 4899528773) (lf 4899528773)) (node (lf 131407143526567) (lf 9150666053121420951658) (lf 131407143526567) (lf 131407143526567)) (node (lf 3211601) (lf 8191210137324945391642) (lf 3211601) (lf 3211601)))) (node (node (node (lf 13221666949) (lf 10201686040) (lf 127555698294832) (lf 13221666949)) (node (lf 2617548809) (lf 136347495612444) (lf 2617548809) (lf 2617548809)) (node (lf 101553901350691461298454544) (lf 1117009263874179136) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 1657386792527724592) (lf 891813890416492552) (lf 1657386792527724592) (lf 1657386792527724592))) (node (node (lf 2214731789) (lf 116557561380948) (lf 2214731789) (lf 2214731789)) (node (lf 1515669) (lf 15704342600) (lf 1515669) (lf 1515669)) (node (lf 12691900401952093700120) (lf 1080989262411497544) (lf 12691900401952093700120) (lf 12691900401952093700120)) (node (lf 2089087) (lf 7453232280287582666764) (lf 2089087) (lf 2089087))) (node (node (lf 13745439023113) (lf 83567716073496) (lf 13745439023113) (lf 13745439023113)) (node (lf 5033746499) (lf 1144014369366425654) (lf 5033746499) (lf 5033746499)) (node (lf 1859683) (lf 9371999948313946046548) (lf 1859683) (lf 1859683)) (node (lf 3162407) (lf 6493974572352735019030) (lf 3162407) (lf 3162407))) (node (node (lf 10671579287) (lf 100059450884124) (lf 10671579287) (lf 10671579287)) (node (lf 113813212455107) (lf 126450682822714) (lf 113813212455107) (lf 113813212455107)) (node (lf 1117024664621465828) (lf 15570763899) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3490139) (lf 855785095008075808) (lf 3490139) (lf 3490139)))) (node (node (node (lf 684626317392527492) (lf 9328607260) (lf 909831590682116158) (lf 684626317392527492)) (node (lf 1053937981793255562) (lf 1117021358502264860) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 6107603027) (lf 1117018059967332416) (lf 6107603027) (lf 6107603027)) (node (lf 1007715) (lf 7674737322161552801800) (lf 1007715) (lf 1007715))) (node (node (lf 11879587985) (lf 139647037456470) (lf 11879587985) (lf 11879587985)) (node (lf 135802102669479) (lf 123159530176596) (lf 135802102669479) (lf 135802102669479)) (node (lf 6510321755) (lf 8486457149184428113996) (lf 6510321755) (lf 6510321755)) (node (lf 3260675) (lf 5903633724897170210836) (lf 3260675) (lf 3260675))) (node (node (lf 101715631349909) (lf 1116976278525247512) (lf 101715631349909) (lf 101715631349909)) (node (lf 55531042054213) (lf 1026920777310076982) (lf 55531042054213) (lf 55531042054213)) (node (lf 1876069) (lf 1080990361923141718) (lf 1876069) (lf 1876069)) (node (lf 3473719) (lf 8781442895090918227990) (lf 3473719) (lf 3473719))) (node (node (lf 87046201075363972919820312) (lf 123151745237020) (lf 87046201075363972919820312) (lf 87046201075363972919820312)) (node (lf 44535388921869) (lf 1117004865827602490) (lf 44535388921869) (lf 44535388921869)) (node (lf 130857656139978) (lf 7010429355525432049672) (lf 130857656139978) (lf 130857656139978)) (node (lf 3424615) (lf 8191291205416773091360) (lf 3424615) (lf 3424615)))))))
set_option maxRecDepth 524288 in
private def p35588 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x27a4efc9df067627da03fc17300fd1cce4078732a467196422d523186a207ea917c08d237512be25784ad21d948b63d2870a8e07019404787032421207640e87990f2e0d5a915c0710b760ee28f0d1e1040548a628890eca44f1e9c3d9c8390f65489604a829701b10fd604b83f4a4471b842935195817646540a1522186120d3a1fcc09707f1487e038829901b148761e58458a42f07340459216a4370d445035219887a150290bc10d05d246ea906d20d07f1485601d809ea4231094032835f2421484e0329211878a0eaa907c7bd08b5483601480d88e571cac05d520b80ca058c0a152098bda0f728fbc54b23ed481e38787c08e431c8405d4821907e20843435205863a0c52901c54b08bd480632b82bea3ff0ce45a951fd8cce0af28c4c0190176462437d47758fd21dd213fc09504fd47ee14e86548f3f20a43cf47af8f1a1eba8fcc663057d46ae8d580ba8e471c8c05d518b865202ec8c58198a20f02ec8838458a3ef02ec22f9107a20e1c828fac29d0cd147ce01e806501ca06ac03e872f024946461119190a3e3019406e809b00fa47be387871884df0ca413751ed89fe120428a84eaa2ef01c48bb51eb85360d2a8f4c08d04dd479e8e982650ed220ca8e9c69723a5479619c8352a3c721343c2c83f0f09478639c8756a3bf1f143c6871ea3bb1dd43f4871ca3b703d415c51b1812203d48d851d9905e1e4a8ebc6c323ab1b74416883f10791da640d8768a3370304066919aa2ef0a648bb51d38d3e1b0a8e8c84d0fb320fc3ec51cf856a0d4a3c7c6a50d851e0e3c1884b0f1d20be418882e8e531ca405d47c9907e1f228e6c4690cdd1b9e35485190dcd472e162833d065d472607991789093212c424916a8e5f1cbc41c870ca38f2c8c28e8b14a38b10fc06c51c381e246a28e0c2710edf02ec8c4876e8edb20dc3b651bf80a602123b0c8290ec146f63ab870f90521c3a8ddc067017646540a451b990961e0a040c05101011c5e41c8716a1db1a1c36e90ed103d46de8d986e6a36b1a5c8b591b38dba43b4424517d8d0e45f43f851b180b2028a8d7c8390edd46b60e181ad017602748d5c721106e1c528d4c091009e028a381c7af01761c0c39547258e4a02ea8d3c35b234b02ec1d587250f5320a43d451a3888615028d0c35f09620ec28cfc10d23254676029910ca337014403f5199812e10e406c5197a32a02ea8c9d19301751ce64148738a32b1ce44148724a3271c9c89a8140a2f302448bc4735906e1cd28bdc0bb22f61c2a8c8c2a500e20be41294747901e1d1a8c7c1cb02811d7e41b875ea31b01b403f474390721d0a13fc22504fd1e9641b87a4a3171d0c8c4c8390e45461e3a981fc834b024c0d2476381820ae239dc73b101e1d8a8c2c735106e1c2a8c1c755230320e4397517d9096207a894c09522f91d9604b91288e031c043b2517f909a201641f8804a2fb0a8413d41a98126045c0d4517b906e1c828bcc057014545de1118252a2eb01c4152822304a9206632e87078e0e20628b9c05521fd45c604981a8a1b71a7c86d4349888e15521a3c34901a60d1a8b7c0d506951e0631a86f28e131c243c0516d845a08bc34a478f8f1e0d520dec193037945ae34f915aa2d307a41a580d70a7d457636e855122ba20f28b3c6b7063e1b2a8b2c227006d458e15a8b30a2c31aac373515f8f1e1de64258778a2bb20fc3f6515b8da21b9a8acc137093d455e09f82ee9047208c34347cb90621f2a8aac6b30de51e263ef87ef0f111f5e42587d6a2a71f5c425882aa2a31764363514f81fe0ae28a6c19313a51c16382877d05dd452e27586870fb620c44115149854209da8a3c29f04f145161c88418a2870fa420c44798da21b8c32d884910962052238c471018a11e28a0c6ab06760bb289fc01f00660e6a89ec22504ed02160368084a20b0dac882513b812e11041b583f8a2730f0c74143b380e60eca040c06d01f205f404051378f5644d6407873a876b0ed4899c5ad0b6e1a52898c0cb01a200da897c6990b0e44b636e87f510622102113c22704521a52895c07308820eca894c44307f1449e07c81d902ee082a892c6690ce20a74891c44b01b1448608a848ca23f10f488ec1dd0a711176212845c841b03e40ec81770419446e07c806d030601fa3f0c8370fc144660b8810f0275085605f80cd0421083e10a80c1041d445e35986caa22b034c10851138bce44462f086b50d95443e03680fb010544360368082a21703fc15f510988b21e94883c8370f79441604b844107e143e604b836521f1440e21d853b80e60d8c1da45378a76035429b5101887611da87fc06d01fa020a87ec1dd0aa610f429e50fb80da03f404050f9882210e41f850f788760eca87ac6dd06a620f441f8790a1e708fc11e8036a1e3140c36a83d50c1a43be27486dd0fae43b6425883aa1d70a8c13d50e9845609da873c6970d861614872c82d0fe720fc3f950e38d261a2c0ef81e10629438636a850307aa13ba86fc4ff09d5437634b869f0da2174c30a90db8d861b9441590d99096212286bc3210d95068e08f81a29a9f435c6a784b91add435e25f84cb1a8143562428487006d434e36b82c5066e0cb2868c6110a121032631cc63097e130c61d4c63986e13546314ba5a1a22de426a8ba4a1a312fc2618b7ca19f31a463c84bd1889433622884571a41) (ReplayFast.packedGroup 6 0xf1c1e6906ea6370a6c96d5319809e029298bc02522e14c560ef81170341068e27981a2a547026c95181fca62704740d0531181f64c3e02a910ca61b07441748140a617163c1ce5309831e0542983c111260b075c0d0530386c64a12980c0e3008e100c04f52ff8342069408f84f6a51703fc94552fd81f6021a97dc66508ed494e2bd9252a5f30a7497645c38066044c08a83bb0b7b16f42e18694a5ef1b7c2a052f58afa1a52979c15b25e303fc10552ef81a6082a976c665057d4bae35d86f0a5d303fc10580d305714b9e1b7836d0d29462e046828d23151dbe046828d06521dba972d20907354b8e21d83baa5c3202c3ed84e8a5bf18e4378476381a61d8a96ec17b010d4b6e08191fca5b3111c1dd52d788521c8296ac0f522f14b4e2a98212a5a301f4967d1ef01394a2e0ec928aa59b457c1a952cb8c861bc2964c01b01454b1e2b68590a4f7079414d927aa58b18bc30152c380a24432960c29d23f148f6037923ca57f0a6c8a752bd851e1c9295dc0d708e54ae60f48344a56f0a6c0f49236a56b07a489152b38a9e1162958c35b07514abe31880d8a55b0a6c15c52ab821e056292cc1e500de4962954c153254f00cc1d952a583fa0274951c7170ea94a86904839ea4ff112c93f529f861a0c1434a51238552448a94ec56d0c094a6e3988718a533481c22c5285888e0eca93fc6ef24fd04969428124a42b1c3c3988739242a01f290bc0eb0366010c90b52978cae178294ac05101094a4e201809ca52306c4092528f8a9e07f2946c43b08e54a2e0bc820aa51300d41ce5287844e0902942c7350e594a0e2588148a30f1c848c3520f8e42483a940c78b0d0d49fe1548652a4fb1254093527b85f60d12937d26f068949e63778346a4ef05fc10552758a22484a939c4490a7549c6029918ca4df0aa4378526d86b60eaa935c553042149a60878150a4cf1ef422c52658fae13a2931c09b24871c643988124a4731c24343522381ee105c052521d86c60e7a90bc09b23ba09c290ac127096e050a909c6dd24171e5c1aa520986d20d9c34a5203839e1c828f9c1db041547c60be91cb80a246328dbc7bb1081463e0b1918e863303dc051431186221a3418c51b581e6082a8d5c089235546b636891b6a343037c8d643b580e60ed2381c42d0e0509be046826ea2c303a490e51398852480a86fc08f2411436e21b9222a1a30a4490b50cf885e4682425c10b23e5211e36891b4908b02248f848438da2436a41fcc63219d20f60e29242810701cc041483980e648e241bc1c5241520c621392129053022490a48238dae472a40dc6d122c1204e1e7913880fb019403e45f58da617d22f9c6d30be517c636985f089db1b5427644e98daa13a20ccc08b0331027e044809e84e30234138419b8116066a0cec08b03390eb603583ac875701ac1d5409b8112026a1ecc08f07b10ea603583a8876301ac1d843af80d60eba124c0690491052603381488287019c0a1414580ce05120a3c067028d0506033814087af023c1eb43db811e0f6a04ec0890139028604480a09023114c86844998d361262139c08d04e50f7604783dc8d871a5c36146e38da21b8a196c6d7065913be36a84ee89d71b54275480f8daa437a199c6d706650cc636b8330865f1b5c19746e58da21b92374c6d10dd1161e34c85868b071a642c145858d32161203fc06f00fd202e41888228fff20c43ff477d90621df23fac8310fe91fbe41f883c8e9f20fc3a746fd90521bf2398c8290e611c8641b87208f6320dc4054799906e1ec23cbc7990f2d1e2e3cc878a8ed71e643b547df8fde1f7a3e7c7ef0f9d1eee3f787ba8ea31fbc3a8480990362022400c81b10011ee640d87b88fef206c3fb46ff90961bfa401c84b10051fee42587fa8f1b1e3440947eb8f1a1faa3eac78d0fa91f163c687c48f471e343d147e98fd220423aec7e90eb91f9e40787e68fa7203c3e94759901e1d6237dc8390df51e7641c879c8dbb211c36e4841908a1b7241ec83d0db920ee41d86dc904f210c36e482590821b72343c8270d0d207e41286868dff207c34340198dfe006237ec6fd00311bee37d8018a31f0434033918ea4ab070c92a526181e2013c8c6522b887648aa8f6c6d523d91b9e36886e6a28f02548a35149812a452289ec0952279497e030910ca1ef01cc87b510181fa44021f8c09707e102a604880a884a701c412943f3812e0fca1fbc09707ed096e038825a84af01c412b425580e2095212cc07104b109de04a827684f3025413c427b812a09ea874c09521d109f604a827c82a301bc0a8415780de055a0acc06f02b1021e0368086814b024405240a78122029a0aac06f02a9054e03781528347024c0d141a1812606820d3c093034d0ede03983b6877301cc1dc51518d6a454292ec36b2255443e029910ea4b703f48ce52598552471292bc16f03f94956045810b03560662929c579006d49460ec820a81470244051524f82b6021288fc553223d493602c924b812203cc05143bb80e60eea924c1dd0a81491e31786f68f6f1e343db407f80a201fa3a0c8370e81491604480e1008a026a921c10902ba0502920c033074148fe04981e3246d48f60ec80d8a1f7088c120476f8ede09ca875c09521d51c9e02a90fa81771c9c05d523b80a6446a91cc1030876036291bc103246b10f406c51aba356)) (q (ReplayFast.packedGroup 6 0x130426288ce90cb21b443284bd10d53e16a3f806f00e601c48498f85206612ac36586b50d6e52064798247117951fe06880cd0d961acc29f547d82ca3852a3ccf2128f237f4037806d28f7057470a547980de3c840368e2e9e433c840b181691e053c86790815f1ec151de124873b029151d606680bf042551ce19d881b28e30d4ca37c79710a5396612e8e58a8db01cc03886350ba14bb606780bf25d951ae03d8e2ea8d301cc037806d1f06397c0b18fe2a8bf01c40368e4328be408aa33c6af22955196130825f2011518e2b585cea8c301cc0368e5f04c24162a2fc2632005517600d80270481516e0108252a8b31c443d583c50752002403e5457a2be0d52a2ac68f0d2608d2a29c35b077e0ea2a28ca59097e29aaa27c055010951360118029005e00d4250d0d50941512e3cf87b4a89344c41dd544788920eeaa22c5bb27d548861529220a887031406186ef0ca951061b283f0a3bb1aec37941998512038439240078652001c0cc800500264772003c7490e8e1dd438d826f000e026aa1fc4e70339477614191dca87b072c0868148a877019c0e98728a8730dcc34a543782e2054aa1ac4f5220950ce14582489c4f138c0c981a51c4d352622285f706e60fca532ca650a0214145274a659a92143c5324809904e20242f854318d462c4a3eec8090fb950be0388255005a0362a16c82d0fe6160a8a5c5050daa0b140c9914aa85718d4a14c6b90de150863099420a84f127c25284850739509635b85e10d8d508e2b18582a8430df42c1541f8906154c27c930726e150762f8917f0dc54e262b6929d271217fa9bfc3e9083d46de2c9859100c24dfa408c509236e2042a0dc6170aca17c2920c01f2481506619d8354a82f016c05454159c8640ac1e0902ca827408481785ed206d504612390348aa3144c2a8540f812e024420e47818d721e02a06c5610d3243b275cc097012a4a74048802f003a3ae2791c62d0cd53c3e7908f0f035a3a5275cc39f083d22ce04b80950c261834456929d11652366288850511b13a9e75c8f2306523a9aa05cf19035a3a32a03c697067a210a753c09101263a9c79151d7812e0244234841c9e3b1a5c8eb4ec9812e024c29584fa9d73025475c8ec9035a06c478e4ec99d72024404a8e9103563b228abc3d509d13bf604b80931df93d4635891569dfb120c27e4ea7a80e0ba477e8f5103663a9aa04c5ab0d29501e04880931f4a3c2c0d98eb6a80b209c383865a903320644134fa7904e3c363fb85829d73024404a80931d723e9c0d98f0ca80746cc3725401812e025496253ff9166182445a4fdf9fbe3ee2791c09101263af675e8ecfa7ee3c8c0d88ece9f571e143bd47058e0a213a75ecebd1f554ff63848834a7f711dc20e51ef807601f48f788289d8706cc0d58ec2a7f318bc3374f11906a1b0a75ecf1103663af29fbc1ab035a3a5a9fac02b018e05627efcee5035a3f7a9f9c29f045609529f8c29927d54fbe11882330d294fb604682830e514fae1118254a7d310c41af85a107614f9e2d083aea7cb04348ca53e3811e10bc39053e18a8e14927fac5470a9e3fd29efc5e904f14f7635386e4a7b703fc9ecc1db01b14f5e33382baa7ab03fc9e9c1dd01b14f4622483b8a79f199c21d8474a79b0a5c89e53ab83b64eaa9e5cee700863ce29e4c60f27212126424882aa1cb439436153c780c24a829e2c3ff07fa3a629e1c65d27831c1c419531fa63e0ea29dfc1671d0d47468e884eaa77b13843ea871285e704040798e9e85d70bac33e82f2a777139c1eb51e98f1a1dda8eec09b23ba47a29dcc5ed07b14ede1528344a4fb012c93e53b5812a0a8406c53b38c0244ea9d8c2a504a54ebe24a84dc8e5f0f3424a872f00f94eb6084810d1d114eae14d83448e5f1cbc09353a9823a45c29d3c1db068946560339194a74b018401b53a38aea4e8635e8694a73f031406186ef0ca14e76141821b04e14e6e06b80c527330954010910ca72f077c08b8158a72b111c1dc538788824e1a8cbc1c5232e051a9c9c1e105420d1215ec29905790b0607a80a485770b0406182baa72315842c2538f8d6e176c364538d8c321b929c5c48309394e26151913ca70f0dac1dd538585be1b2a1d1c7f5100d0e661cc802307454e0e41387070cbd4e0607b80a4a6ff0d941cd537d8d8e4dee3448592a6f3176c99e537785ba164a9bac2e50d22165a9b9c3230d954dc6241849ea6df120c251536d86720cc29b5c39109454da641388090be94d9e34785930b2201841b3839aa6cb0e442525363858e0b929b0c3910b2d4d7e08881a0a6bb11a42ae535b8ada17fa9acc3e909ed1d463a88840a6af15c401b535585420d2a9a9c5710ade00da9a8c48309ed4d3e34584f6a69b07840d053378a024cda9a5c63b01b14d268ec8354a68f11a42aa5345889a07ac2ac5341a68213ea9a1c37708314d0634586f5267f078497f474da3721d3299ec56d0b251ee63dc87dca67710f423780d8a6731114327533788fe13ba99ac08f08621c82999c09101e60362998c36307654cbe2d38801103d4cb602d80a4a6530fd41fc836508413d6e7ad81cb26513d6e7ad8f5503a63efa7adc1d1039a07547ad532b820249aa994c1cf039a3e3a867c0670962433c89b8148a64f1cd438a53258366026a991c5730bfd4c8602083c107564c7e916807ca63b) (q (ReplayFast.packedGroup 6 0x6847ab4e0ba592034405f8e0b08e60fec434802902d200f4039807100de38947ba8edd021206cc92189069c4b034405f8e0b08ee21a4a48826104be01cc16e94a12015386ea5c80731ded382e05f801b1c16028c434802901ca00f43aa871700e6034405f8e1b1c4a02741fd84752922528416e94b91def4014740c25f2015389603980cf00e23b741308ee325b63bda70dc0cd00e60094a464e0b8a8621a4014816901ca0334039802503fa4b24a4648cf895221aa434c02910d2233a6f7c54b28d9241e0d989068df7023410e86fa920f037c04e48cf80da01cc0378e1b02c201b403980cd004a3cc4705806d00e601bc70d810902861cdc8c0801b017e241c0848043252122369b888dc90d300a4036807300de386c72f80cd004a233c43481610952130c25b8e810aba22347368e0b00da01cc0378e1b021201c4722930d0e6e460405f801b1186241e0518dee9187010c0d88126911b01b403980cf019a3d2c7128345069614ac06680bf04160c84483888d0326230a812c7310e893d2e066802503413cc6036807300de386c06680250396382e0d08e249c0b033405f820a921306cc952486990d2242243ac68b093d21a6014806d00e601bc70d88cf1c0a38cc0ae81090246034405f887508ea0fec0c384b710d2129420b8def1c0f010c06f929a90eb00a4036807300de386c4678e051c66057409184691c0a01b4037801b030e130c25b887510d2176ca134e0580da01cc0378e1b0aa612a474048cf80da01cc03788cf1c35380e34784a2921301cc0368e82919f12a425e84c3119e2422700c6671e9137e62b585909bef14843f5873e90b33a3c42bc2611d251bfe30e85a484431cfc3f58524842b05fc72f83cd210d05fe1e383bf1cb900a61108df70052238437f821510ae144c03683c3094e155443288eb02fe49da42bc07300da144c0378e7f1c36151c254855511d5085603983c710b20f3c1309070805308541e38028842b0854039807110ae0b7c79848579bee0854039885705be3cda42bc261005108560148df700e601c41e39461205900a66fb822101a202fc039807100de01b46fc8e4f1cbe390c70a8433094e0efc14281d31cce397410a802908ea23e420b8ded29620fec06680bf0416215c031815b118a0adc8d58005232900a6038806d1c8601cc72f8029003611a4330839d1c0e39a210ac06f00da08544324df985be37dc110807300e201bc0368dfb1c0637f46f88df909620efc7048e011c0a409403680711bf201cc7018029003611a4330839d1c16381e2ea8e069c0b034405f847710ca23ac32b84d511f60c84a404df7819e01b46fb86ff1c0a4b6c7044e059bee0f1c37f80cf00e64b6c7a546ff80e638141e386fe9c0b01cc0368e051c0537de1108df705be238293bc5491c6937de06780731bee0b7c96d94989c0f16844794df785be144c06880cf017e01b4733866708ee442c2ab4deba95e38ba470c073296a21de1e383cf212121ce03683c707863a12438c3cd2165088693b83c7044249dc039887110b20f3c703909090e323841108df70aa60344067807300de01b46f5818d28d252ec234887310d6130c43a86cb0d6a1acc329887110ee187484b54bb81a202fca488474a9730aac1309004a96f09a48694df780e637da93bc22124ee0b7ca5a48499092474aa5ac07300da52ce72f83c31cc549de11088e124ee01cc037806d0aa637ac72f8e15296338bc0c694aea95b3a0c1df8e7ca9571acc36354a782ca0714101527780da399406680bf24ee155a7a4c0cf017e0afa783c5fb04f1381e12f82e1203d37de16f90929bd70b7c11048e1a94e233c4848deb099e23826f5d4a7119e242411084db026e21b242cc07300e237dc82145d1879e4312110c22100e601b470185d10dff0f3c7a345d180da01cc1108e031e9201bc783801b0ba2154c0c38167079a3d0c43584b710d24dc46f5922300e63c5479386ff1d35174611085d100da01cc70180711e62034405f84770cce098479b4221878e088237fc1ad10b108860368e0729562194036806f1be252b4a578df4843f088410f86fea95f0594255886aa95b154c702c3c31c0952ae0368e0700de37c4a5394ab1bea0f0c2558e050aa623aaa55c06d00de07ac0c354a98f561ea489a8725001a050aa53c54328d952962b1860b0b09528e2b58592a943033c05f82b89cb33964724549f8bce17942b58596a93b13d48b851a181164682a4dc5610b0517460398f4a8b9b174434485cca9330f1c84a5497a11a0f0484a5495a12242261e09088a8bf5194a2f549380220ec2a48c07300e240b4a308667212951762c7945ca91f163c12052c9817e4b2294dc1b3253552360d08ec19d823ebc0d88ed29d8306cc0d58ec0a9171a7c371548987d217faa36c8cf09aa12f447d53e58d7251b298bc33922d538861af83d69be7072c9f24deb819a4c5a6f4cde91bea37940d68df29bd337a46f581b11c4137a60d981ab1bd14a6e04e929b024d521ea418e5ea90b010403e83870f3a1c32a3cc06f00da51e2a40c8f90bb25202a41c3c50796421a10ac215031951fe15a83569edb12ac7b6532186b64c82812c8c5056a23e2802c07300e201b47228f85a00a098c8124df780e601c403683c3079e3912467cf8506462192466cdf702c2383a432c865119e23ac26b88cc919f) (ReplayFast.packedGroup 6 0x35c06294d6a9c3159431185f0a9bf19a4335829929bb040c15c54db965e184c57954d98c1a2bbaa6bc2b92991103e42087bb081d33ee1cd8596946f28dc67d8a310a12291a67dc50b0a2233ea51bc50d0a0e143c51b54d580b20292a69ca510a223412624cc490a22282aa68c1f72425533e21c8554a99b11342aa54cb8ad617542c954c98872111433754c788720fcaa62cda5096a35e2905c36b08820fca429d20b10a5530e25c8a56a9831b4c2b1860b0b0b44b42c254bf855219baa5ec6d30ac6182c40454bb898625e2a5cc6b50ba552d60c98a24a9631aa428e91aca2a70fe421c842089df454c27754afa60e155aa4fd49f0b315286355833b0dc951d636985650d422084a3a54958d7215ac2e95481888a0a8ca4054918d72174aa46c37306ca1642a40c279006a0fe2a1bd437109d06a60ef81a8a84f1b44a135479888a1942a3ac82d0d8551b62b0860f1f4d37e62eb8df89aab356c30e8d54a8d318643118ce69aaf18643118d56a65713349955461897e135464f545f81de483aa2ecedf031951661d385a4a87f0ecc2e94e2b9c5633b2a1bc82f23a550ce30e93dca85b075c06c54278fde20b48e9519780ce465aa0dc4c9099633829f3c69f21cd4c6634c9318a7c30a8c33553db8d661bd29e7c1f719114da626484cb096a32f2995c4c9096a25ca992c1d704214c66369860b0ac64da2003c287000d4c2e030930aa547037c951530983ce4c228c5c1cd23151dbe0e6876e9f0b012c7c24e2381d2388a37dc0df0df51bfe35386fea5d703a4a2c41998112066292bc0e524ad4b2621493e0a19f074c86745c38892170a90bc283242d1c0e07487029c1711347054e278122389a461c10b11854a96022809e90e30f1c438529b839e50fa949c43527cd4a460719292a4ef040c9e7524385364f6a89cc043264909be146826ea1bf03b489c50db8862437a7bac1d521b5212e0b4884a908b00ec42248438d2e210a116c22d1ee938660308e189213109448448e983c623a28fec1e32939241e0218906a3b70764a1b518583ca48828a3c60928350af607d82bca2470cec40d510b83ba4caa41ec067107943a607d80829053037441448e18b5e2382849c2a12279068e0f181a2a01b0a7c8744e5588960a8c06c4e3d9caa38f4130900c9cab097412f8e54a10f20bc36150138bae1b1a802c22304a53f5614c82589f0b12540944f838532476a7bac2f504ad3d5e11182569e97183c2c14f318d260c5a77bd18500f90eb61ad83ac9dbf055c955818e9b6303dc0534d33888a0a8c2fd864e9a4f0874a194a358a0228d2692cd271a6618443078d249a67349c6d886131a65349e304860d0c16349a51ac50f0a1a28d276ec6ad0d461aa46de498f931e14144894e818d7a0eda705c3c51c1539967158ceb0c2e33c2715c61d0c323392409c6bd0ad617222e8c5d110263a122e8c3c70ba1389e03680f12245388e1e7854f08bd387607893189c3701440878173027538662c78e05844a0902700c48309f137be0f1935e837b14140de4ded8aee00da6f5c36321ed24261ae83fd07ad23fe2d9944691f708ac8a348f98b1e018412048f59f0a098474048f381f2021a475c34b25d60d12474c44309ea14f2326c57907ce17fa325c64b01ae1932470c6890d1e45b446ec29904a9231602d80a2918301548c648bd810e0214062888d80460eca443c6130b0521a63508561285a1b0a00dc86900360f1c037806d00e238441e183bf1c3a386470f8e011c26517412e8e0e90e70974708486b85ba165a432c1430e6e460409446fb808624220bfc25d1c55034615a8202819f0714075919480c744dc1d840298112023c76f4027891a1a5200dc01b078e21a200dc8690956009c47584d50036018c432402790d20f0c036802700e2391c439802902c212ac00d80cf01a223ec2ae886b06422314a408657056a442c72b40d190d20f0c01380290956048c267888d019a01b447488871c4e2302013c02902c221a4255801b024601c4037802703d621ac0688553118a221c19188fb099e2374446849f11d21a2c34986d50a0a05fc1aa833506361bd445e833b11fd05fe34b87910f261fbc41786c323a61a8447f88f30de218f4a1588f50c1223e2068c8eb09aa018e19188fa804f0584255812300de01b40c3886a8037006c014812328f2056c702401b91c201b4434817f005201b4037801b1c2a04244348e1b1bda010c06883fb08223984216835f004e1cdc6f581cb1e96388a013c07100da390c0678063004e1ecc37d83d927be392a6f5c01b00da00a40378e1510d20424255814281a3006c43480290246034405f806f00da11cc6f5855303163994253886a9bd701b4037801b1c2a21a40148123030a37aa00dc869078a01cc038801b004e37bca4a90312136097ca4790129bdf21a41e080cf017e01cc0388def292e40ac13091fd20ad37be6f78e0128ba517a6f7c071206a0984a50905e919f074c436c4b1028521a6434802900de01cc6f78f8302be21b4036812310ee062ca3a8553119e424a712c41121f24dc41cd4e1b8036488a705d0b307964312436c07310da382ca508fdc9c1721b4434807300e209847ea486d9c1615744368def90d20b74a508e1a90db382c434802902d2048c039806f00da42440c28def10d9382e066807300de009470581c50386)))) (q (q (ReplayFast.packedGroup 6 0x53fead594ff1a9555ee35e95f50d29552eaf5957aa6130ce45a5518b8216462a71cd30903092f565ea8e38aa93552caa4560589aa2f9ab01c3172c03046c34a55ff818603041a555fd8c0a18cc13b55fb85920b2c01b55f5859a57d2911c05b244557e65718b2d09922c1aafbc1e7031957be06180c50ca951d634b947497ab57bc5ea55f5859e00daaf9c43d08e557c61538254aaf72f8c19e8b72aaa314646b55461aaa25184abd8d50abdf098c12e8e42abdb399c82f958984c240d29eec513286d1ba637493dd1b2e145c6d354658d260c4a5a8c33906762d42995cc3b18b3311462f84c918f130ee62c84cf099630ea4aec33712b92676ac489a90a3a26724c6d32b131926b64d68515134d2f5681194651c9d2d965ea833d16c957ae19d833916b957a65d08c0921a63182af3c77d109d579608981150d2956de34f95b6abc7077429f55e183b60d2a190c3210625577612391408edf08743b7548b8a0652c26eccdd92705360e3508d82a86f50dca4549999332577426884b7134d26666a28999098a32baaefd5e12bbe134425b8962abc3315461a84c512c1577e4af84bb186d577665f84bb1301570e24483f288f3186423c4993ab86264a1efc41d26520f7c3b255dbaa161292aecc33b1085575eaeb8ad509b624baaebc4c32bab131c49455d3aba612e4269892eaba72bec263892cab9f573cae8c4cf09722b52ae7cafb09862b4a65cd5cf099e12e465c55cf9952130c69f55cd986a130c62a55c9ab92133cae5c4b91961572669b84c31941571e1bf912cab8b11fc2809568ab87570c4d084b712f5570e26884bb1971264e69f8993098a32a2ae0cb07162a12ec49e55bf986e2d8409f895e91371a7c3528bcc8037006c44d500986c60eda2f8c5630be138e671c900304c24022adec3d51a21357e36886d31abd56ee19d8352ab730ddc43455af870256baab4d569107556de35486ab175556d6a3786e490a70cec42994a0ab671ecc3df55b1818a1502ad7c37f193556b61c0837f192556ae23f84811a8556a6235846301b154ee36985032a7537b62ba8decab4f546401b55a58716128aad1c061073a568601a8240ab3f1a14275559d897e132c57d559b80c2128aaccc061250d565e0ad8324ab2b182c59f5593a3be1162ac8c635285619ac95b8668ab1f1e6438a5565aaca1fc2ac6c38106fe32623dcc7b90819562e21e8538a4cb49943f851d18d52120428e91d122b5483604b920c965f2cbc304860b1661562628b8519133517ce2b185f2a25b1b4c8969422aaf355e432f4b1f8daa1b4c58f481d903a197aac3c5650d5e185cac2c2470b4d560e2218538ab031114a1c83f88fbb1f742f854db806a1232a6cd4d929b555fe97383baa9831a64a60498d931a327c2608970aacf559c65984bb12ed55f6062853eaaf7135c65655798e0e1e52abbc0d508e555d630a851329d155ce08d8154aae31ae4379556f856a2aea9e0d3c10cbd4f0e30c93c2aadb0f449a1556ba3021e9aab4c7d709d5559e25b84d11339263625e84d7131955963eb9558aac7144c19a93da8d9b0c843665561856a197240ac7fb1029557e3f7884d0dc5557636886d31b81556e22183f28b2b15ac2ca4b0395ce1834581555988fe4382aabc021006a0e6a9d0c56b2741366e3698d9aaaa35544a3055538daa1b4c6a35551899a134466b4c5998b2135461a4b9b9736133c5be5461936625fc2648996a7f7024404b80bd01964fea9b4d55326d25184aa85553aab2555caa955599a7235442618ca2aaaf12e42678cb2aaab11b420e555399ae12dc6b855519a8612f4656554f8d3e1a943508bc6aa9b110c22294e8aa97136425f84d512e55526aa484c709b632caaa4c97709862672aa3c0c50a715516aa290ad0a9e3fbaaa2c5490a8e3fb2aa1c5710469454e8a9841eaa830a5c13c553f824e54f68c181fcaa7720ec3eb90e0aa730d941f94b419682183457c519f80ce467aa9bcb210c122c7aa9acb3f0c122d0aa99cb3f0c1a2bdaa98c5d70d9954be34586c6aa5b51c437253c3a786474aa95c61d0cb554a62e785cb08920ecaa93c51d0dc5366e36886d51b3554963f795238f220d5aa90c3730b212cf61b283f6965f2cf43078b2eaa3f178c338551d890213a2a8dc33b0dcd546635e85770d29545e28e85171ae15456a8a8d910a0a29caa8ac4ff0a16299a403c8072a2720bca73550f8d1e1a2ca875511941e13fc508550f849e174aa86c3770945542e1bb90e4aa13120c24e937106ca017c1ce550798f2142c50b55058ad617542c84d218c16274a68ec60b158915362a68a3f0a1229ca2a6c5110a1634822a2c33b0a9a15141aa946f103529ae53585090a1628e2626cd1d189a14445084d1d8a12142c5044a6b9a3a14445354d23aa0a348c2888a74aa0b14242858a40a9c3120c030805d094545fe31194e122fe4f72a81c615055619ba872c60b21ca508aa80c47f29ff11f46b547ad8fd21eb2a7cc43929f153f6030839ea9f7188c35386e2a9f311a41fa54f784ba3a3aa7ac7fb105553ce2b086a121cd51662b2862328b14d5e2cc8593072a4d5a8fad1f50ce147ee8fd8670a9e3132c51154ef8d7a0c5aa76c4690ab153ae2348668a9d31acc37848098c2a2022a73c6a10d85535ea6b83f2a9cb0164054543986e250e2a71c5db0cd1536630594d8a9af) (ReplayFast.packedGroup 6 0x194073828301753d56a7492b722a904ae24781b30a86010c09581eb02461b7c2a1953d01be010c0d9953f0aba4dc42ab96e9087a15040f381e91ea954fe08481c52a7d04ae06f81c7025607f2a9ec1b301be230c0e1953ca8970d741ec944b070d5c6602c9380a4cb140423f85630702221c1ea9264ac230cf4a32c2c50659455e24091569f5315ccb084ebba8ca3ea475d57178cc634cab8ac111022a13e2b89c46908315c463169322a8cb06cc75d4eb7836606ac75b4c858d1651925b7cc8517be0cf45b7570f84460c249d8570d89564c7ab85c1c701da1caab84c64b0c9e112c37a54f98d5e091ca7c4fad88760ee2793d01520be097481a4f25a8de506278dc5550202155a768c69b0a1e1fba75fcebf036206ac7684ebf9d7e06cc7d64f0b9e163a6a766cecd1d1d3c5687b802322193c4e78981ad1e493c2e79381ad1e293b3678581ad1e353aee76681ab1d755c1e1df849514393ea60d88fa88ebb17b4469471d8eba1c72b82c03f00f951f60b7947cae0705bc0b28e12ae0305bc0b28e0eadff096412a82ff22d95bf670983c71ef95bee017839c813700ec04d56f9821a050ab7bd3ef04ed5bd622184f5288104ae3ab873102555bce2219440ade3079c24f848702a508ae11585b504a95bbe290810709c645c2b76c36907395bae9f79148add3155c0d1849eadcf16bc34a56e585d2051ab71c4ab09b95b861af842d07555b7e01d807cadbb183c56d56db8182035423a56d982360562a9cc4392a715b4600f96d0adaf0b1419756d583c60682780c1e702ad21be780886f1bf55b4e21584351de9262e4c58d11027e2e4ab68c033073947860e291e102815b3e8b9855c8f471e8c38f56cd81fa021a48eca6d123a07e450a528f81da4a3ab65c9ed048e29b28cdc22b053e094a0a8c10f23360542b18c1172c6151c6a1982b528e15b26b6481f903ee2452b64c96303e62832959c3c325655b1e21b862aad8b0fa427e56c38a5613e20bac1752d83043c0aa56bf854e0962b5ec1e502ad533e29494cf09ed5aee212845aad7351bca5056b7863e5ad635b86c8ad671a8431186e2ad631a3c27c84fd06e6556ab57c44307e15706ae08933099624b2ae0c4d909a62bfaa64d5d32b811f8e290819b0e861f8a318d4c90c6217fa428c80110a15ab61f784f6ad5714143f756a980c258123c4c78909d51c163558705103548ce0779232809b0d740268018ad4f45b412b56a58b7614eab2ac03d021606ac072819b2caa01f2116c22d077655fc01a82ff04ad5a8e0e984a92c355a862199452ad3f109c2559452a46b03f403681e924695a7607c855cad3710b41af83a8a5a3042c0e1819a84f70f3420092d0846709ec13b82330bfd5a662a481c924ad5a5e08b91fc8e5f00f4397528383a64a0a993c35b077e12541c2483d920e4c9c41e4f0182d2058c78056958ada1802b49c62f0cd55a46317860090231844408568fa8de57aab46c5fb07e547b60c991eca37b0b1417641fb81ca07ec8de807cad170f0485c56899c86168472f54f9858a0cdc1764e039c06165a994d4f926515a1e9f78278ad0b171caf8531f82ba4c7a2f8c60b0be117ce30585f2a90317eca4054238c16508a713c1e91c4d4a9607092a4a273037c89c56838da25912615c6d11855476e08791daa1af1adc86b521582c248523c7c6970f1d464e0339192a953019ca5450138d6a404a98fc1c52c354bae1e5804100f920de0b192eb078a44d441b8015000a4c7ab40c08b1be559fe0299164acfb140c412567b8d661bc415493daacf31ae432486f2a7834f043615677856a43d2b3ad42b0c6a1e042ea92b70cd559ceac88780ace3017c1cd566f8d664dcab36c1db24dd4e9e37886f505524e9a9a4d3490d854d2e31c934aacd70a749ea56698a5615628fdd1fb0cd1599e28b881aaccb034c06a8650acc7180480685d2acc3024404b841eacbf024c04b84fcacbb10bc2738e20acb7052c18b56598d161a3409056578ade0e3c2c84d639b1a33dc25b8d62800f038400348d18b32164c2b7839a90df05a40ae8e1290cf21bc26a84d910cd21be43784db11a159563a1870c8b8b171434a56538a26155a4a0c33912815946af081848b9f1af42e7564f8906121c8b8564d83ae45c2aa8d5172aa23642b04d6091919592e814825f1cb5587e2b8961e9b073b746c15649858e4e8aae6c3010d2951ee31996370cdd30deae684b9099e30da790cf211c5e51ec6fe5647874e3632615c6d70da630aab22c6d50dae3062b21c38f289958463168600a11f09a4b08508ba0f6422c370908eac0b025cb024a8786760ce45435641887a14fab1fc0bd01920ae2b1ec68b2a5158ee92e85ccac730a5c13d562d81ae58b2b1bc297053a1802b1ad1b726b558ce14b8276aaef0304abb563183be054a791c5d51e4558beaff92acac5b031415c5291808e4a42b15c22504f958a60ef811702a1589e239866eac4b07848b855bd9ad656f46c3562386e21232b02c365006d3016b028bed099e3012b02c4cb2c0958862898848ac3f008401a8cfaac3b050c0068720ac3704240a156198bda09c2b0bc37107e1585618b831303ca054ab09c68f0b2d56c606095b0ac231854300560f854a0952b06c2a90ca9582e2588df2ac1330c419b8bceac0f035c1a555eb86720d52ad5c3ef26b519b697194470cd9)) (q (ReplayFast.packedGroup 6 0x3f47498de5031e5e8e17e979f84c23a3a037c14d00de4d2c6f2818f05fa0c0417b8e8f2f3e3a6cbd0d2e721ed5e7e211842d086a3a74752809701b20a7442b579d86d643dabccc25f2f133a5417e8e8ea74b48249d2539f9d2a0bf474351f9878603b41af806b084a023c03691f91d2608acbc487b50f821c940e381c9038a070c74b8ea11d0e3a24bbe8093084a195c32c8ea5256a4e7c2f483dd09c606a28fcc0ed06be109403680fb26224f14bcc8ea123f2071c0e281c31d2e3a1c7448093256a4acc75287c10f520eac2d0939706123a3a8fcd3111d3203ec076835f00d6109404791f907561ea43e087252d760a0490051f9a6224f1407d80ed06be01ac212808f25661efc3de87b30e420f64140862523f23a92bcdc1e702a55e6698893c501da10942a584590f821ea4253969aaf135e240e281c31d0e3a249a59630af1308ac035808f084a03b439087bd06be1ea41d5859b2d3603b421292b32efa12ac9e286570cb23a1ca27930f0bca3a940bd80c3018a445c329422b85020a0c14282891d223a3c1158ea4a44303e41318de4a3d310ccbc48ea0901b37943d8c0f9010e060c74a440fa4423a3c11180ef0f621ef440687a90fd210d403583c508be103c2cd93f327d63a4415293ed1d2e074474382570a370bf474a440f878a10d44189211075e103c74e851b230a3a82138c28f04e247a4313579788865caabcac14d06295e4e8cd979185f23a52bc7c35d261e3a62bc6c2e71d224e4c744578b84ba09847468de52477488492d8e9ea443168421a80ef0cb209846f28e9524763a2cbbe83c30f821ea41d583af06be103c2538e9d24423a82a9cc4112a715e2621684271d3a3a7c04b9234af0f104474c47c38fd21f0abc2c117269948860e281c31d125a5c7435185884e461440687b10f521ef41d5923306b20d6c1fd97851d314616144865901de109c31386290bd21b7c91083ab0f521f0422f854311d23a240e681cb1d2e4614743522183820d643b284f51d1207340e58e9724423a1abc2cea32de613d4744930b039a072c7468e971d0e53dc184954b1d29103e1ad8e9900220d6475182890cb203bc213806b0e561ca490787c50f1a1dd41fd845f081e189c2cd85a11d1e4c2c746939d2f074fcc748578184c63a32207c50906be0d6c6e38dc90c1a103ab04c17b078e3792aa5c1c12a963a2c0bc8156aa97070c9cb8e88a5174a2c745540981f6021c9a5c17b1d293c3e2d0835b086a0ec275dc5b12811309e06c934b25be10f433746e98dca1a7c3744bc78c262be25e1c61312552dbe2658a8e96db3aec7874b5996de309c19b8bc696af2f0c640833718452a1e5438b6d067a2f72543c33b06722d5a4b6cb6f06762d624aec95d15122a8c19e8ace92bb2a1c5508337157125464a0895d12d925064a089509ec338bc0b38f6097b7552cb044b6b96d60cf45ed4eff82ce05b40b78efea8c35704a304f4faf023d3c2008e9eaf03100c1fe8e9cad0b1124b4285c7006a0eeabbfc1c50956051abbec4270a9e0f0c22f577b8a5e4b7a8f7c0dd23dd5de61fe96bb0bda1efc3d983d8ad770ff4b5d577781d20f3c22f920700f95dd68ef845aaee74654a549771802a0ea2bb7d015206a097c733576d840e155a4a0c94112852d5619c833b16a95dae35395b4aed30b74720530981fa472a635cc6b1486134450f4c6b898a12ec50e4c61921e244c25b891498130cec9844ba19742302419b8c60981f303c5d6833718d55d9eb1b86330cd55d963098ad08d9b1adc3664b5986722d62bb1c3c5077a39f2bb0d1b7073154ee16f849e99ff143c2888cfe9f471834a9d49058ad618d4a1586b91f461722442c4e3120a140c44254bd846e23be18e936291c7238c25c84cb11dd238e46f84bf11c52416285850511b2475c482540b872259823eec3d50c1a1f742744fa3a606541278cc69929793c26a058f089d8b3b147d181b11e313c2e28586d703ee5492763c1b11d8d3b067608f0aaebf02f400e910caebb06b40fe575b8192031c1a2501f8d7215cc80f57598192031c1a55757a70e4b8c20e57558da6183428887eeaea700cc24496d589fa5b5427b4c1194a2141c53949ff93fe304428589fc93ff141427f89feaa235444285850518d95d4604a8097253956d619c95b52bd5206634b8818ae9f0e04a11414582120512ba6c7a50fa148b6916969aae9745f42c157498e2e241aba3c7a50f355d160e8961aae8715847d3574181d24baaa33c56128cd5cfe305912ca6931a949a4532788de4c9aa0dcccf28363292b9ed66b0cd14c9e104855c936b012c99349ad933a26b44da573b8d7a0c6ab9cc5730c01561635795849eab176ca718f550cd55cdeb5f8fd50cd54e3e18f938eae6b15ccb99c63d0c015cc608891fcae5f07a429c572d866e1b5c87a572b86e213c41fc5729abca00dab93c313062e0794b018152ae4b120c24f972389fa37bc27b57218d2a174cb8fd16d2e3d407e31e85c89c7f38fc1e3901ea5130084944571f854a0c0c129571d80ae02a2b39c5d92ce5197e228865eae370e4424e56758c6a1754b3a8668acd7112cb3551bd8c7a53a2813c33d0d4a39649fe91d2a01f112c2219322a00f1ae431e85ca9cb3091c8de4e41a00e39647205007a00e098412f900ea00f401c1319026add30ad45824ac7959e2b1ca198acaaa7b) (q (ReplayFast.packedGroup 6 0xf2422c88c70f7e1ef43d987212f5a24240e18e9709c6589474444618b763a8a15fc06305020a24bd98e9280f31c04693406380f2018c9cc83cf1d3d070647f8ea280c7018c74793991d3e07042148ea103d23a5c0f38e8705d2077474581e3275a1f5474d84251d3a0dac2158ea5101a153c0b2930d23c21cfc15f87c50cae11841fd920b0c5a511a0e0c1c100f301e46f242bf8182034c1a882be80f31f5403c8e9a83835e6474593991d3e20340318e8f0382022c001800d1d12077c0f08e871d2e058c77b930c83833a8cbcc8e8b27323a7c40687d51d36018c74780d52f9a3a942d9853b1d320704148828b050a3a5c7488e9303d25ee4b8b8ea125d63d3c2a59298838303543ea8e9b2f9a3a942d9853b1d324e6474f880d00c63a3c03481c10e4a1c3cb8292eaaf9b4e6474f880d0faa3a6c0318e8f00d2070406a970505261c9438792eb26623a62bccd3991d3e20340318e8f03821ec40ec81d703b637947438e89275a3a5c045829105d25c148c9480d81d203b4406529380fa00241d5486d877a4ac23ead3991d3e1f5474381d91d16079c750854b0ab60f0c2538cb28fab4e6474f842700c63a3c25587d51d161ec40eb81db1bca3a2474b80e921a11f5625593991d3e0f0c21380631d1e01a40e08dc901da153c0b2886d0e7e1ce43d787c50faa0ea494984592efa137427080110c221434392828510314e669cc8ea290db05940318e8f2efe21b4bcc539980c63a3cbe68de524b63a34069825d27315f3e06992daaf9b018c7478ea301a609849cc57b983b6079474581631d0d5e661748e96af273c1c74e488d81d6039c406c80d1d1521b60e081e503c207a474393ad10da3a82116d7911d2d053e2dd825480f30354060888d2219018e06080d300c63a1c0a78079045a094c010939fa6964632116c063273d053e0318e870182034c0ad97051bca4634010851b04a5018e0a780631bca5c1403c414f8182034c1298021029e056c8c697051bc9053e069825300420304886807880c7053c2cd80c11d4616d42dd8ea51d365f4421a80c1261e3a6417387b11d16034c1168e9f00c63a5cbe680eb27334b6c749422d886a0d6c07683bd2f9a0eac74b87ab03c207a489a93ad25063a820a7c0c101a64e62066c4351d4901e60e080d31bca3a8c03c93eb27e6096474697cf1d220b9c13197991d4a02341478e931d0e3a5417c92db045a3a7c74597b901d2075c9d6919280f33a8c6f280650382034c2cd85b50b7616e47528e9b086a01e474381e503be076474b8e891d160a5404580e526421c8c74c91af019a094c8cd821704de3a42066c0cd018e093cbcc8307029e4e9474640799d4616d475285bb1d3610d46f297d700f23a840f481dd2f255f5e6f280c101a6094c1118e8d04c60ae47495793845a3a2a03cce9b09623a942cd81c105ce051c39f87af11f20ec403c8011002a464c14a828f2f263a5abead137028d5f3e74682631d465f3c74957d38fce1eaabe8c15b010d5c169df816f03b23a2a47cc4b1075d0afe15f8e92845b3a8c6f280e51d2e07040698065045a0b9c802919b04b23a3474885bb0b6a098c74d8ea51d2610d4bd2870f2e0a0f1496d8e9e845b3a8c6f280e51d2e035447c8e8d04c63a4c74a97cf1d4a5f3474d85bb04595f3e06092c0af9b070414a84352f9612c475081e31d124eb40459192af9752a48cb808d2f93004474883b10b364fca47ccea31bca03940698223288a4fac74d859b0b6a3a9421a932111f23a62be3c2e704a55f1674f810304c63a4ab95c6012e555f0e0f28158af275e4c74857c1850e0a547498ea5020610fc90f548f8446523a91ec0ff24795e1e03883070d2a482408d90d5091948d6212835d07b1018e15280fd0f623a2c0e2975f22e6443491a8e9900423a841ad82550962166c0318146a7db166cbe08e9f053e3a4404682991d260a9c75280670502035c06193ed2f4a1c843f487a90ea65f0c314862b0cae17b47518e9d0b763a6c1d8835b2f0e11d2be1c0d701a61b7c3708ea10a7e150c2a98e8b06a2059410157c1853e3a4404682991d260a9c75280670502035c06980ef0856196439587230f1a1d0c31386290bda1b7c3708e9d1d42150427184f51d124eb4bdfc329033951de0e8806705d2003c39291bb0ec2004c124400f801a003ca3b543d85020a6414d8e8f1d2e087417482490e7650f2a2fc65928bd5ef62da8ea2af770464b0057b9884a109cbdbce9d270e3a6a8fbc42923ed5ed674a91911d195b968b98e9901fa44348ce91071d1a3a6c12e8f0f1d263a8c3d5931b226a5b9474b510780a63a3412e8e931d2a03ec04381831d163a8c011910721ee3a7a883d1072f4d58763e087bd0e725872883c425011e03b49878087221a3a649e2802311fe3a94bda8e8f00d20a4c74a817b1d0e153c1e481c5220d5ed62dd939b07755ece03680fb01b15ec6745806f02b6019403a80db031e0bf417d8e8f1d2e0a440e3872100065ddc32b82baaf5f040c74f80ff1d16036c06280c11d324f1497583cb0e161c4c3cc87c51212116427185430a9614e475057ad838e0a1c39057ab83423a22bd2c08d051a1c92037c06f2f4a5ea60bc8e9480df05dcbd4806f1d3d5ea621384251d365e9e92e8e9caf4b108c0c7830105ee01bc74f8ea3084e10ac74d8ea50b6655fa037c06f0206) (ReplayFast.packedGroup 6 0x22c1168447088211247508e9d1d4a073c273872b0f6e436cbc78de504c248a674a927b1d253dd625685eb245116f60bd8e972f7a3a3c40687731d3e3a9421d8e9b2f163a4c98d8ea287b705ec74b83db1d2a0becaa543db88460314bde8e8f00d2045c744808b045a1ca439587e90f6e16f475283db08823a6c2d0978b1d263dd42f49201a402189a7bac03104f11dbe21183c307550f6e08b8e89011608b421197bd1d1e01a439587b70b7a00c413c8e9d1d4a108c045822d00d21cac3db87250f521ca43f485e926b60f6c2738ea1088e10f474d8e9f0b420d7c31383ab08a20f621edc4230066007c1ee83db06ba0fec1ce8e988b7b108c01884490896111474d8ea11d3a139c1af93de82f75ef47478069022e3a24045822d020e00c40e6817b0ee616f43a3876f0846112422584450e563a6c7508e9d0f6e139c94d835f06523dd41ee476f82f6046c08c876f1d763a8a3b7c02b004a018c06c85bd0e8e05ec3b981171d120734bde8e8f0236046408380330062403c949876f1d3a5b1c13c87651d22138cbdf476f806605ec94994471d361dcc08b8e89011608b40e697bd1d1e01a408c811b0056009403180d9201e1cac3db87290eea00c41af876f04f23a44137c21d04dd1dbe03480630bd20f7427197d70d2a17e43b757d78dd61502949c17b0ee6045c744808b045a0734bde8e8f00d200cc08c811b0056009403180d9201e1cac3db85bd0e8e041c0188ea12fae3a74273929b06523a4413c85e907ba0d7c94957d79d125b1cbe9c4f907f15b1e03485e90bf61dbe3b78e90a01f403c75084332527511c74d500f80c6511c74d84271d3e403c2168e9ca01f4a4c236846f2ab618bc29f45bd82f61dcc08b8e89039a5ef474780690116046c08c822d0176403c21384251d363a742de9386a01f00cc08c811b02f6045c74481cd011608b4bde8e8f00d21dcc05d802b004a018c21180d9201e3a8474f923701fa582674993e984c23792949c64f0ca617dc3758694a01f10cc74d85bd288d1dce012802b00c6036c40680d9087e3a7a0bdc1171d125ef474780250056018c752817b01b6203406c8e9f087610f421c8e9b1d423a7427384a70ee53dd62f482791d211dce9f497d31ee905ee752900f022e3a24045822d039a5ef474780692f6e1ca43f48701006605ec75087730b420edc74d47738dc25ef4747822d0062018cb6385e904f23a4469382e70ee6055a0bdd7b700664b6474d8e952f7a3a3c2d08069022e3a24045822d039a1c9438787a92fae3c040ad817b2c124a4c6f257d7af7a3a3c2d08069022e3a24045822d039a1ca438082e71a4e092474882192f163a349e68e92af6f10d421897b6a01f3a94bde8e8f00d2045c01980632fb61ae435e81570ee65f5c2f4859b1d4a3a240e6808b045a1ca405d87e90e8e1d6431586e11d42403c0ad81cd020e0094015806301b2150429f84e30a8608240ce8e8b0672080a3b9c1171d120734bde8e8f00d2022c1168107006600c413c8e91043a0ca43b982731d2a17b40bd8e9d1bca5f6405d874704c2067474984e32c5a0fe2bedcea5022e3a240e697bd1d1e01a408d811900621a542b982791d220874194877304dd5f6601997d7885610d474f90f71d351dce045822d020e1dcc8d787470e46067421a843109c63a6c89d8e9caf7b146cbde53dfa7be0f72bdec03104a508b6beb82810062094cbeb97bd1d4a0a5411657bdafae0a0401897bd04a917162df85c4afaf3a3c1488e9705163a440189148af9b1bb42fc8694af731bc434485feaa330754aa582fb1d2d543e8868de4a3ef00d41db50e9839247da3afc615042e00d4018802100c6166c2bb950f05ce1af412785cb1d1e054c87482930492056c6f2875f0e1643dc74f880d25d6097c74c8e8d0b1e4a2492e841caa1f00c40318158859b0b34a879518af073a4c1538ea30b6a5b969f59780a7e30744033880d02c64fc4bcc870b0e1e1e9439a8141001a0054b728ea52d0a3a6c21388312f4a166cbc15799901a5bbe1e7807ca7e30744033880d00060024002803f02823a3439f873927e21ebc2cd88311d36171c75296e588560a54392528b9d2e074474381c725155736167811b2b99441e2248063053a5ecc00e90e89be712a40b28069011e0724214854f101a018c142872b1be646543f596ef1d110af6081808700c601b4baf91c51d4a443415e8e8f2dca441c74d56e58f623a2c0ad8ef71d420724a048e8709625b9215ec6670579471614e91c4ae2f097492d8e8cac33586474793992e0b5e2c749561980820d6c21a83bf0b360eac3d787130f5201acb0c8e9301ce098c03e8e8d277e464417e8e972336552cb12d7a51d21586614c94f7a5b63a8a9d6c0e502de01f29ccc615074a4f5c2e651a7877a469a986c1a32e414b7614796189def3a8c07e843d118e3a6c3d88e8b00da018c77b8e932ebe036490f92b7053a3a3c74b8ea5038e502474384ab2dc93bde8b9925b01fa10f44638e9b00da018c74c835b077e3bdc74e809701b23a5411587b11d1603ac74692dd1d0e07142559299086a3a9415394f6a53352a41d44ef7918e3a6c74c83bf04561ec474580eb01fa023c2168e9525ba3a1c0e284ab2ee5231e94280231d4643fc3eac02321d23a4c11587b11d1603ac1b58e9d011e0d8c74c80331d3e106c7a784250a9e))))) (q (q (q (ReplayFast.packedGroup 6 0xc48dd97a500223a441d8829f0b36067412d8ea5062a1aec37089008157118474d810700ee3a1c04192830e7e1ebc39c800f1d1e074c2588067045a02ac8dd97a52f9102ae00b8e89023e223474982992dfe166c3b74083801e3a3c1a78e93111a0b9c03b8e8703a6118474d84b10062095c9f68252801f01dc743800f05d202ac74b400f81063a4c2308e9b043e3a942d083dd00ee3a1c0e984b1045a041c3b7800f237502ae0558e8b01063a4c2308e9b043e3a942d083dd0a26005c74480771d0e08b4083801f00c60b9c74a9393069a3a44a74808d0432036c072950e8433074c2589597232902ae0418e9308c23a6c10f8ea50b420f7403b8e8703a612c41168063043202ac007947705ce12ca10cc0831d26118474d821f1d4a16841ee80771d0e018c1ed82190edd0f762308e9b00ee3a1c083829705363a4474b82e907ba4a0a1edc4611d36020c74980771d0e074c258822d020e018c9799194843f020c74980771d0e074c2308e9b096208b40838063053a1dcc0ce91bb04330b9c2f7419d8062023404797931d21020e03b8e8703a6118474d84b1045a041c00f888d04c237940ce8ea50106493c8ca40838062020a0cec4612f163a6a041c08d011e3a4474e82a31e0d005e04180171d4a12bc74780771d0e072c04584611d3608b408380250056018c14e8773033a0364bd980ff020637947458e9f02c6109cb0591931d420b9c2de419d802e3a9403b8e870396022c2308e9b00ce08b42118445089610fc3958e9d1d423a7c3d7835f09620f0c1d440839d2601dc74384af1d1e06741748e9705ce020c376419d9d26020c2578e8f08c23a6c0ce8e97043247a49f442199d26223439d419d810622342578e8f00ee3a1c2308e9b033a12ac868419d88c23a6c012802b00c6108c21380d91d3e03f49f44083911a005c75284af1d1e01dc74381cb08c23a6c083803300c6035c15482a31d2e3a44174832901061cec0ce8433085a138c7508e9d07f219142a04017895e3a3c03b8e8708c23a6c00b821f1d2622341ed82191bca0ba42ce8e96843f005c2308e9b095e3a3c2d080771d0e0a5c74884ab2879005e2308e9b095e3a3c2d080771d0e018c00b821f0ede17be17484b3868a3a5a10fc0771d0e12bc747821905d23a5c00b86ec843311842f78e9a802f118474d8435095e3a3c2d0807703223a1c0e5808b00ce08b40838dc71b920b9c167812108f61dbc394872b232646ec38087af09665e2c12480170432087c1d5876700f6099a3b7c4611d3601dc7438107004a00ac03180db101a036474f843d08723a848678e9c895f00c4257876f111a2374749476f895e1dbc018817b0e751dbe2308e9b004a00ac0318423086a10cc2138ea51d423a7c153923701b203f4bc18de4895f00c425782a52f22094a3a4c6ef2b6112be75184af101a223474f8e9305324b6a257c59b1d2e3a8c2d785b5095e118474d8ea50bdf10d42f7473b88c23a6c2f7c0771d0e022c0e58107045a12ac8dd44af88c23a6c752843500ee3a1c0e5808b00ce08b408380330062018c173834f1d262234129919b0e461ca406b8e910e861fa4194819d09c618041fc8e9d0bda4a6c31592f71d41118603b8e87095e118474782e91d2e17bc6f282e700c616741a246ed80c60d122cec29b10ad1186230859c8bdf00cc00f910d0bd703141d945bd85d249e474b45a380ee3a1c012802b00c64adc0818e97243e0ba4747459d80660eda257d2a7088e3a8403b8e870846074c21d8e9f101a041c11684411d3a023c25491ba87bb1cec693434f853200c4be3426fa37605ee173825681071d243ba826e80ef007c0bd80c300ee3a9414e8e93054e3a3c130939f1bc901de1a7817b022e3a24045811b023208b40418e9305320f7403b8ea3095e44cc74d44af9d1e01a421a8723101a4e6474f407787ba05ec0418e9305323a3c03481171d120a6c74b82971d220ca41a7808b045a5edc39184af1d361684a048e951bca039403b8e8b02f22562257c17b01ae00cc1dd43dd822e3a240bd80831d260a6c74b82971d220ca414c8e8f043a0d3c06b822d020e00cc8d7874304e606742f485ed09c60fe474e408381063a3c018811902363a8c74a82fd04ae16e4b73408382f6030c00f82612f1637940418e9a87b7097491d8e8c869f05ec06b81171d12009401581c3039a3a2c74b87b124860a9442c8de482f70f6c08d811900663a8c0bd83b51d3505ee0bd8e972f7a3a3c1a792291d490d3ebde8e8f07b63a8c0bd8e970236046475d834f1d220f7432986550cc619842fd8e931d3e3a741308de50f6247e474543dd8232046c01897cd04f10d3e01981170232046c1ed802b004a018c06c97bd1d1e3a8c75d900f01b605ec74b80691d12022c1168107095e1a541a786ef1d42073c05d872b0e8e1f9c3db83dd1d3a17dcbe9434f80c60d3c293c2fb1d2912be376830d069d0f760e78dc71b920d7c273929b07ba0f5c0cd832b0bd217bc2f585112c1a1b7c257852687b705ec74b97bd1d1e01a408b8e89011608b4083802b1b8e372406284230b7a0f6c748927b1d3648a475292590896111474f8ea11d3a073c27383c306be02ec392872b0e8e1ea43db929b03361dbcb4d83dd07ae0cac2ce85a31ee948a6bc59228a4f75ef474785bd07b63a4421180c502f63a5c03481171d12) (ReplayFast.packedGroup 6 0x10ec06c802f1d4616ec971411f9d4601cc0bd8de500c6047c74d8427029e166c2da85b90b5e3a94144865904c63a3474a840f2322401417e86290c4e3a5c17a8e870bd21b8434a81d11d421c0c74e844309e248320a7c07302f65b946f2411f8b76053a039ce931d46047c0398e8f053216ec12d407388b63a7c749811f00e6018c224821d085610947528e9d053a025c06c421d9d263a8c10e92c11d49087674982bf07ba3a44145845b1d3e20340bd8de500ca168c04687250ec2349c1738449023e01cc0078063043a3a7404b80d905363a5c17481591d0d087674982bf07ba3a44145845b1d3e20340bd8de500ca168c04687250ec2349c39487750e561e3410e859d0bda0a6c3158273067a3a5a2d1ce950b463a4a224c3dd1d220a2c0bd8de51d2a116c74f880d1d26047c15f806501ae108c223844108923a8474e8ea50b3a54640e98e868b3b17b4046872b0f1a48021eec3dd1d25116e22d8e92895f104423a411f823e116e9eb8ea2823f58b474d82bf1d4605ec6f280631d3e20341e28427095e3a7490887a90f82047c7488095243e3a3c2ce865708b64f1470c825f1d19047e13484af1d3a3a6c0bd8de51d3e0f14b168ea300c616f474788e1023e487c303875d1d4916f615f817b1bca0a2c3818e950b474ab4945459d80c63d2491244b3af4a1d8469344afac5a018c04b921f1d1e05ec6f28e9504be0b747464461843e3a2a15fcea3057e4f5c74f42bf857e0f7614b82b8857f203475192c11d4a0afc74785a11d36166c9c38e9d02f63794748834d1d3258b429d434d8bda1134218804107963d3c1ae944b2ef215fc94b42bf8b36018c14c962d285d0af68b6825482f705ec751422b85121c920bdc17b057e3a941158e9b0faa23fa115c7b11d160d34743817b1d3e203415e8e9304560c2e21381c502ca0f0c255830b00225dca15fc2bd1d2608ac0bd8e9f101a1ec4745834d1d0e0714033842b0cb20afc74d81652efa12acb0e430b82ca0f0c18542bf857e0f6c74797a7057a3a4c0bd8e9f069a3a1c3d88df31d150f6e2dd939b07710af6baf83db057a3a921edc17b1d3e1ec47458063220e0d3c74d91f91d390af6baf93111d3203ec1a68e872fa20af425584a91d360afe4638ea0857b05ec74f83c90f623a2c2a7842b101a0d3474381c51966156c4638e9b23f20d6c94c8e9d08860afa0bdc17b057a3a4a0bdc17b01fa3c520bdc22b111a005c752834d1d0e1ec474580fd2fa23bdc7508437038a3a6c87f84b100420154a548e991e1e0d6c74783b10b3605ecbe5434f888a0a74bd9434d801e018c9a5815286170714255929884df109c1de926c84b73a8c0a7d1f7029d08b6031844704b60a64116942e84b7111c74983bb079e203401a835906c60dac74c8e9d084a4fccaf88e911d4a1964bbc422d9faa03fc74581031d3e087e74a82e705fa0be474393f11d2d067617c8344829310d4144888d033a3a44046814904330f1c8c88f571d2e0bf474393bf09560744bb9419da7e60522055c56d0b2d005e0ce80fd1bca02ac00b419d81563a4c0ce8ea280f3071c03c419d887e018c08f8e8f04c25c5c6f2411f854e16d4a1740cf86c623fa055c29d29ed020e0e493e280f30d44101407782064712012cde5004a01dc9768e92804b01e40318025053a48da03cc00f005a007401780971d3a3a8c2168e9b0b66512203bc0712f3d00966f280179d260984bc18e8e801f018c0158025006601dc74384611d36005c744811d023e003c2118435086610b42138ea51d423a7474f84f507f20fc42fb86950dd643f44748e8b2b520a9c14e81651d1e3a4c77b93e8801f005c74480771d0e08b408380250056018c0078ea1043201e412d8ea5033a112c06c80831d3e0bcc91f80fd1d163a4c6f28163019d020e12d8ea501563a3c0078ea1004a00ac0418e8b0f6259acb04408380f2096c752819d001e3a84041821908c23a6c03b8e87045a041c00f81c5106e087c8ca425b801e3a8403c80830432005c74484611d3601dc743822d020e007c012802b00c6096c749923f1d3e09bc74581c5106e3794bd980fb0886463474e815b011e4652137c079001e3a84012825b1d2600acb1693d484b7118474d80ab02935e2c7474079843202ac74784611d3601dc743822d00f2096c75285a128ee3a5c14d970480f3035c10c80ab1d1e003c75084611d3601dc7438107015a20344468e9f1d26168c14e829702923a94748873d0b4201e212dc21901563a3c03b8e87045a041c15482a31d2e3a440e882e9245d08662308e9b00ee12ac74340ab88c23a6c03b8e870956086403b8e8701560a64749888d054a3a5c0e893ec843f056c0428de4843301dc74384611d3612ac05582991d26223403b8e87054a3a5c0e8829f1d2202341168107006209ba055c0171d12047c019801f004a00ac018825304aa55ec2d78ea281070094015806301b6203406c843d1d3d003e018800f1d1e020c15297c7001e3a3c04182a500ee3a1c0e984611d3612c400b8e89023e0474116810700624a0c39f87af015646ec046808f00223a4474e83b10b3623ec12d85fd06161a52055c0310431020e0078e8f00623a5c04180ab111a3a4c14c82198ede166c12a40ab9d2e02ac2308e9b020e01dc743808325061cfc3d78739001e3a3c0e984b1002e3a2408e8067045a)) (q (ReplayFast.packedGroup 6 0xbce22182f2928306840d381e309ed0096218802492034b9c1d948fb804200c409d48e9854a4ae2470c0c325dd237601880352aae4d5c1cf48c780be4a82446c0f3014d221e02d92a090b31b5c3f748578866152425383a92e9a1372406c6b90de91f5693786f481631e9c38683a9016201f23dcc1e5276d1ec619b833d188d1dce21c83f08edf05ac947918324f91cbe085872e8ecf10bc9dd4761817a031c108475f904a19fc2c1475d858e5924ad347518ea206f239ec1112c991cee02b80a48e074b9c1db47018916122487946ed96a22d9a370d5511b5918ce228881c8bfb00d413b827d054619322f7c6b90d66178a2dece4f20ba0f2c82b417f8b7a05fc716825f1fa105fe131817e8b7b3f3471482611f95168e018801f04811676229865a8a4f176c9bc8061258d146e31786f289670cdc0f8934888c318cc957445b8702221a224c68f047e0e5c2cb440f8726128a1eec67f21cd0eae163831d02660b921a6c1f124e90bfe842904d06523eea17bc421083a0bce1b283f885d31a8c58542d38a1e288215fc09708864f4a14fc6bd06290a660f1958285270a4c781816d1c290a4e0b381611bf90a2eaf88600850b034c12a42738a0618341ea87b922ad096e9ad96ed0bfd0866bbd932701b101c60388218849b51f47b042498bce58ea116c1e90a7d08ae1f48604843f028c06180f7228609e210ecc110a1e142c6a841c18daa067634d95c482f71a443448312829f10a40ea872082930aa49ec411f822245c2066c0eb045501ce4a0895106760cf44a9406f8852038c1ff84e703361d2c3a387b70e360f5c004809c80c703b496b402586ba4ee200bc64b0ca61114302400f87c64c8a002c005001e3a3c14282931d263a9475186630575003e0078e8b000a02e400b80bd02f63794031806f1d2e0a1cbe08e931d3e087c0a7400f802e03fc7498005050e3a5c1428e8f24425ed2002c005004a3a6c0078e8f00e610ac2128ea51d3a0dac0e04073802e05ec6f28e9f0206215a007c01702f637940078e8d2f8a009474d817b1bca10a42158ea11d4a171c116402582f6109c21a84331d3e3a940128ea0801f088c00b80c304aa3a8ca2285b5019a3a6a002c0051d1e003c037c0170186018c0ce8e94800b003c0378e87002e036c062817b1bca0194130825f1d263a8c746810301fe3a7c7458163038a047c39087250e161ea497580731d3200240029193048e20c49988e9a823f01bc743801701fe3a2c0e2817b1bca058c046808b2f1a047a039c01701b605ecb778de4801f01bc743801701b603140bd8de500ca3a5c0e880731d26040c07f8e9f1d16058c0078e8f05d2097c75181491d19003e0398e93001e3a5c0a7c17b1bca45dc746803f002e01bc74380ff1d16058c0818e9f03a2036c032919b1d225e94387979880e7003c0bd8de504c609840398e8d04463a3a05fc0c304a501ce00b80c302f6379413082531d1d003e74b80731d1e02fc0458e89001e018c0d040bf85ce01bc74381d1002e036c061817b1bca019439287a90e7208740a780bf1d263a641318ea31d1a51149f58e9b0b3609ba10ec06f1d0e005c0bd8de5001e018c1798e8b231e5eaa05fc17b1bca005c05f80bd001e053c7498e9505ea0bfcbc0821984464e920a7c01702f6379407f846080e70b9c0378e871d2e074400b80db018a05ec6f2806500e6097c1308e8d1d463a4c0818e9f0293047c390872523261c2c3b0800500264bac03e82491d320f142cd853b1d35047e00b81031d3e01bc74380db02f63794046800d1d22050470c91351d321c44975407380de3a1c00b817b1bca058c74580ff10ad01be007806302b25e24037811f1d2501be007806302b201bc2938e9680df005c07f8e8b02063a7c0398e9b001e018c0ac815300de056c17380db02f6379403281c702923a3c12f8e8d029e166c2d08ea51d46198c10c8e992f5e4bac74e870f1a66589210cc58f0bc1053e00b80db02f6379412f8e8d01fe3a2c0e3806526423a647518e1909663a420a4c00f00c6146c0ac4073801e018c0ac8153002e05ec6f280731d3e0bcc081818f2f463a4a039c00f00c605640a98017018a05ec0a48ea500e63a4c07f818f06020bdcabf85b31d4505260a480731d2505260bd8de5079e003c031815302b6056400b80db018a02fc05e80ff1d16063c2a7830105ee5ec4abf92e70e161d7c01b803900f901ce0bd844d001e018c0a9801705565ea4082401780e6005c747811f82f64fa200bc073111a05ec6f28065001e01c400b80c905020a9c14f82a51d4a3a4474b808d02923a7c2158659029e3a6c1e282631d463a34111840f0432166c2dc86290c4e1b842f68e951d423a7408f9185234e3a6210cc17b1bca01cc446801705020a9c752829f1d22052474f814f1d36098c746842b011a086474a414f82923a7c00b829f1d220a9c75280d700e622340bd8de51d465a942dd8e99270e0d3474e41499d4605249158e9a829305ec6f2814f002e0a9c752807304c63a340a48e94829f005c1538ea5019201c403985b9049a05ec6f2800f04c63a3474a811f2c323a6208fc2d32749005e0388073111a05ec6f2806500c6047c74f91991d3a023c0a78e9b085a0d7c13180171d1a3a5475293eb2322401417e82890b363a5c74381d10e4a1ea41e383aa829f047c74f807100c6) (q (ReplayFast.packedGroup 6 0x100c77c4ed99ff2100c76c51d18126438cac1811e839710ac033808b039604349f4919301da3f72041c54b01051f0e0c991d08c53543c3e18628ab6710d41d7462988560a2432c8628875b431c1d690baab4f1fec2d4559f856a2d0aacbc6990d36354a5d6c6a31759477e21283ff08b2477c04f559586b64692ac8c4a90956429a8d2c06b086a4692ac6c6bd24095616af891dca40b0b1c90255838d2a559e2458489006d552e5e58c89066e30b2a9ec3712c914a6e347929a828307140b28140aa4b1bcc2a04a31946228fc25c8a32aa47204c87d5519aa3212ac1a89070aa333e3425590a4aa1f10ac32c845ea9ef15740ee8554a9a715b43208d38a243126c89054d18dea155c7b08554a99b1b54281946ca97f1adc36554a981aa0fc2a43c4db0986268aa3ec46f0cdd30c636886d71861353e6a78dab1b1612d46b05477874e3b02a37cc43145607dc66a4df7896237daa2fd00d22520c4aa25c4452d19395604a8e54a407022c9015449895242c2041c42501da020c93352838182035423b49df93be4a0c50254458a2e145465f543d899e132c56c40bf817e4432a13c06d00a25ca2a04c5110a1a28729f8c4c3099e2bea9f6d4d30a1e143451f53e98856517a931c04301c2042c0d89262a7cb44dc8584dc1811a0a0c39244c1aa92335c260897e9b7f36fc6e052279c42489cb4d53e388d219c420e80f511894f7eaa489a5197a135c6b84f8b894e12a47c548c5883a231420c53d99666184c57b53d7ab2a2cca9e9c61110754f3e2b09420a78b1aec29586f4a77f144c878440d8a26533420653bb9202174a9b0d71b0d1e4d829dcc5e526794ede3be94f8a73f183ca06539b83ee4e660c98782a70b064c945537f8d32183c42c5379866e515ca7c4faba5163eaca7c480f8d325cfa3ecc7850fb20cbc342880e8ea3078c0d241c183261b5c0e085490ea11e0e19b878325154d2e511850519814c9e6048bf8a63703e48ce52fb803a5bea97cc33925ad356e6ad860d1a054bce2aa855d0a264bca97bc1f106a94bce0f58f24a5df0cdc9a44f059bfe059c7824df182ca37c2976c34b053652fa1a4c43b06914bae15a8a80a5af0d548ecd1d923a54b4e4fb850517b14b462ab817903b24aba320c64126454b0696087568f131e24b6b4951832614144a849dfa506277a960c73921614a0e9418a19067a2782957cf1b0416155a955c1eb2ca54a9e28594d0a53704846f65299983a142c501529781be027a949c1f728314a2e19b96d6a5070ce419b89f4a4f707dcaf54d019a0218246815279a4c2513cb668420a4eb165c05596b0a4df11a4338526d8dea0a460f087d4851b0a441469020a49f36ac9e78a80a487352427b523f83c24c4a5abc56d0b2646dc9c44a87950e2d5a91dc0f91cf148de34686932d0d48d608c97c2975b1a9434f8baca46756dc3588bcea45f114c1394da1aaa2368209ac12f026a00da8bbc1c322ed3d860808f609a4f070c69348f9886623e2185c0ed061548ae0b2977ea45303b4bbe49058baa24121f2c3e52ea54886046953ca42b077496951a7885648ca8c7c68f234d07368c78780800f07340034e21885a3882751c3fd246921b60818ea28f73109c436430986121ee2908c05321f50d3e04b834ea41b040c97c50078ae6401a900c0dd2dbd05460b98150a3f30a6caf051f782c25a8a8f4c4a72d4147160d592d09b071b046c151c180da59fa8ddc109242946ae1679602a34f1224b1e518fa7ca56426c1c69f1b0546166588ccd0a3233026fbcdf72c35460e079932c853313d414c516580ba45928bbc0df2eb942c60e596f89e6310bc1fe854b121256cc8b044af887212ba73fc2a30bf609fa73dc68b1e6139e673c83c707860efc73d4e799cf20f341e48e7e9cf342c41e78e78a123521c848516b854a096274bc685065d0cce74b8332a2af0cdc80751078d620e9c2b082470b5143f615a9524a1a31abc72c45338a664b7a867c1f71e491676308859c83df07bc8d5505d849e08d2319c6110c65403e1628f50a00b1aa419c91e528de456a7e8d6d92556127a7e6c505032655a27e5c697284d3dd69c5953926a13d8621f81489e9f0e44a824f49848e4112792cf2522453c3e24194e1250d3c1e78d84750aa93c0e2ae9173030d3bde1cc8ea5873e016c20e4dc39b3e064c5414dbf9b8636ec3118dbe9b87186430e8db89b8336f46e186171b813a8e21f92fa9d43182c5644e9fa5fe13ea74ec63d26453a6e34c869b19493a661f49723091604ec02f805726fd34e630285ff0546194a4c8d73d0ce126364c69567194626442628d389d2f02348e04e958bb6164a15ec315062e0a9415e41639fa63dcc0b18e428e9b40841949028837b064c0f88337037a1d34b6b4e938d164e12748c2b520bd3a3e0c996d69d1b12d456a4e8b8a16272a744c3350df120869c187ef0a9e548a40bc6d7058a20822a8c6150cb2154437c47ff902e1ffcac24e87add22afa3d1c047070a1e8c04e4e1984561a3cb624e15a9ba19a2373c3390dcd37f667b8cd9097e32fa6f9d58d19560df46814837884e20da6f2c1c503f937260b5928e9b8f05ac93e4d2782d25952343c5610d5a1a1a608c48307d25c8c2514b678c16571a10fc56d045602ac9bf822500b2087a4acc5b52d7d254e35c852f0c8e1bc24a8d16b109a1e143ec959f065d) (ReplayFast.packedGroup 6 0x559cb5680368bef14ac347868909ee17dc7b24f798d663dc27bbc01b24a53dc600d852b1d9253447b24f69a6e230da7b3c2092cd13d9629586f09eb315e4b5744c189824f7a7a6c63d28513d1e29585569e871b5c5524ea59d4a450a79bc5052ad13ca62f094aa9e1b25dc29589809e131b548774efb8716127277cc103243d3bd608781529de35eec0a9420586b60e120ffc5111e3902b610280ad03fd233612e88cc9dc705fcb81816f02ca21ccb804ed984be3dc276bc8750d8d3b567e78e3704be3f62769c10d1d893b2e21383a89d8b138c0cd4eb58d26128a759ce0d02c237d2758c5df1c813abe36a967c9d5b56447c74eab815a01f2754c5611e193a0e7bf84ab20e9396628288589c1715cc31e9490961b5224347935891db04dc9b848d58d3251b2394c7291d0a5a2c862483d8bfe181415196f6902b0a8491b47299c165d8c741465dab0e205432e462981f24c3c25245bfabca126c8b243db8ae2088c2c943b1866e39649fe94e6875f567458684b915fd0eb61ff88288747508c1d185f085eb0bd4784437186e206c40d68f2886e300140d58ed4860f17b482d4303812650b217acec5036606ac75a4007835a001a0e8cee703663f9a0e5d43d2bf10506a51839e817f0154886806d86c617aa006c0530446443406180c527d600341ed85c12662072a006c22300a602fc88680c327d600342da85bf0282014c886806d017a0b1c35e9583237e563434a90d501fa03148e195ff203e072c17b92e48397014c05c414180da014c111910d001a02f405f80c327d616fc16386bd2b0616d4bc380b98b22090205acc37002731a425b8c5e801b088c02980bf221a030c9f586bd0b3646fc0ad80fd01b6031406080bd221e4c6c8e1806d2a4616bc05a948f1eee003403580130786109c05c814103963dec7b28ead0cb2153c04492290c5243a43de86df1f2a5eb42a08f890606560a0e5c3c304de0ec43d48eab1d521f042a7950e82833acc1d88f988173109c1e182e7061612aca4e83af0f521f0405c845902823b6205cc2230a8602e476b83b11fe90506a8784591fb6100c76540138d7a166c0ad82e701b6004c7b48ff31daa4004255835b077e022421a949d234a5a047bc4013817a1af42cd815b05ce036c06280c10282004c0e584ab24561cfc3d781d1086a524c8cb41d1a1760efc1d641cb8b363e847588f9301120efcaca81c703863e349868f588027156c00984a7086632cc47683bf232e3e4a0a0c2e70a86152405c80139f3e432c77d84ab086a02248cb400d80da014c11180bf221a02f406193eb2a461af42d7948f01fa0314060931b001a3fec00985430a92430c05cc5390a7e4e2cac1936905ea445a009c053221a03f400690c726363fec887907101864fac8df8223017e548c7bb8f9b0b5e1af40ad82e701b603140608013086e10c486190c101724294a92835109ea47840868fc6802701b4029910d01864fac8df8223017e548c7bb80fd001a3e6c98d8ffb038a470c77a808900ce02d42d786bd02b60b9c06d910f232e1c848c9919f0ea604247e394a71e8e54640c083032b890036029910d01864fac11180bf2a463ddc8e1910f291e02d417380fd01b64c6c0098eaf1da63be47718ef100ce07142a796d30792543c3e087bd0e721c8400681408027014c88680c327d646fc11180bf2a463ddc887948f016a03f498d80131f220f242018f671f3a072c044854f03a219649f4866f11a907460ad8f7d20de05cc20186fb1e6d072e0098053044602fc887910d01864faca91948f0482175ca8281d1038e072c32c8f7d2e1e41920e8c053221a030c9f5806d017a088c05f95230b5e1af407e80c501824c6c7b3970f060e0dc20e5c01300a6470c11180bf221a030c9f59523291e03f40e381cb1f225c3c84f41cb8792100c2108c98802702240298223017e46fc887910d01864fac35e806d2a4616bca4780b502b60b9c06d931b00ce04f40098ffd1fba3fc421586590792100c90781cb03a23ebc7f5919106065c848e881888027014c8e18223017e46fc88680c327d6548ca4780b502b60b9c06d883d00263d340c090968027470c029910d01b6088c05f82e7237e056c05a910f01864faca91948f107a153c0e2813d00ce02242159193233e1c8439480130f7a1dd47da8f431e6e0f24a874fb5a01a46fc0c08053221a030c9f5806d044602fca9185af0d7a0b1cac695c501723ed496e8fc4907b07140448109107a464c2158ff89ef33fb47d8930d1ffd0ec61d8857f21f50ec62018047077a0d6c1379747070d02d688780b5201a412a1b8d58307621a5205cc22300a602fc88680c327d61af498d91bf2e1e46441818371031102d6029910d01864fac11180bf2a464844806969500a6443406193eb0b5e088c05f86bd0b3646fc0ad80fd018a02f4887806d016a02e47bb8f7905063dfa7bbc053221a030c9f585af044602fc35e80fd018a030405e931b00da5c3c18382412b061a542eb83b1aa4a43542ad93688173443c14a828f05123ddcb879048816b02e405a82e70956051c39f87af07620ebc1ac835f078657d4ac183f921920a3c829504ba0a241d4147904aa0a30a0c1449050ab8b4744b90549d83a612c4bea88f89fdb07140e88feca84f0444a4e519f8116467a1b8c0970d2a0dc4a1350b589e2110cb0b4ff9a16a)))) (q (q (ReplayFast.packedGroup 6 0x67674d819515b6181c1948379033a33a431e84ea833b140423f8e9b033a30fc31e845526550676280847f1d36103422a8f43099633440ce81931445115600d864d0d763ae48ee86f106820d0c28995a91e120f4477b8418881b14047a188270e0e185431e956119cd0de6303832908fe0de46798c45081a1aec22a44eb8d7611fc22acf430de2144c7e68a2c881b3d0c280826d904e1c1c13643798a020de21c1cf430de2144c7e68a1e8653140423f8f4306521b743c58383081a30dc622440d9e86434c13483d32e6a33a21e9c6a51e390e0e5c08e9d0c7a0f442758f088653140423f8f430ac20ca416286af21d90ca65c3832789722de20cac19515a109ae20682a104661eb4b75419584d6065474d8327194232941e98ca90652120464f4329a77e0f54281838329d10c9e13581951d360c9c1e983290fd6331a194c3810c2614340cb832922a233921e9c6b30c5e146ca7481e9081a0a848b38344864f330c23f83d328560c9c28990f119b90f4e661847f0a1a336c1e98cdd0aca11549df94e888ab0f543068f4310110f4e66d8cc307a61ab465a43d38c5e53a428986b30a3607a423f916707a510369628f592d210f4e19a8bef1e862dfc1a282c505420f4c2af969084d709ac20643278f0218d435c8573064e5c421e9c80b25c21e1c1e8832d04d24b12135c26b06573284ae58cca84d7181c0ca8faf04d62b4c195942b0a26499465c8cee86573a6c19543838c2a3c62195c47f0702184c2818f4307a60f542b1926528460e0c28987f10fee185437887d710061a74aac85f50656207a1e9cf432e8633921c1c3d5074509ae7d786130a06181c0ca8e9b1e8609ac65686dd0f160de4653942b2e221e047d4851307a20cd41348f090d0a0cb21bccf432a262092135c1950c5e09ac35c85732e221e04193d1050f5a5c82135cfaf1d3609aa15bc01b0c5e19a4b4994012f7217fc95b86890a3509ae1c086130a063d0c41287f5293618aa0cac3271a4a06541358c9317ca30cc64c8e9b1e86323c23f82b70a263f3450d42b7991e14047a188270e0e53a4136c6152ac109ae1938e9b04da09ac65095ad0f9e331a135c26d032a3a6c13581971956065c1ea85031e864f4c78c87d70c2a53a4289951d193d09ae28183271a4a06541358e9b19da31047a19117056a43d418f8337170509b6193819504d63a6c1e98ca484d72fcc5f78be717d6065e1c083d524ca55d41d14195881a0c9c6928e9b1e8614946508be7119632a465588c9194a32b41ea87f9194e1ae461a83d50a064f4c89693191e321f5c8dc8379070609b413586150c360adc0ca8fa309da1a142898e89065d06560ca819723110ade22a82b727051fe66558807228d1fae1c087cf8a1a5cfa292ce9b064e181c1e98d250a1a3a6c7a18827104a1fdc41783812846116c67786790d8513ae289942887a73374661847f296a3e8a193c32707a63ca435991bd0ae6068c0f193a90d290f4e6f983d2833b06742898f4c87a710347cc8811064e3e642ee81a903220e6436f8faf07023e5c27583811992339c1e9949a89d70e042868fb487a71fe43e787f10fae143423f933709d612641e984a903a647dc39f87eb0a4a4b242a1847121713ed67da862b99d212e465b4327864e1eb474e8f290c553e7601894da8c5718ac6f9c5e71be53e6e7cd8be69be7407c8828e9c8c5710347cc862b102332846568ca70d42140c3ddcf431e391eb63459617216a4b2a315c50d0bba3e6430383991d363ebc1c08fc31e8618acba18ce68c573d0c46a8cc50326289a303cfd917cd0ca67a19742864f0c9c88283290d6655341f883730d2a0b0c315860715a118ae35986950c7a52e4b8f91548c0f2b4c7cc8e9b1e8614343038cc3198a56b4ba146079d3611fc3038adb1f3a0e04286862a8c0f11fc7cc8f4317de2fc41c085612e961abca128b4a86530ca4206cc9b191e12e46484329864e441419485e7203d0ca619391051e861eb47cc8f430a063f1c19485dd1f320e6474d8f4308fe10345fa8cf319ce337c6f986a10ac23f0c827832b2e95103623f85031f320f4474d8f431f5e0e044088fb519a2210478487bb08190ca62818f991e8617ec7e3832919e612e465d43298a0617741cc8faf07023f0c85990bf201a41042d08bf103263f12193c3270652181c7944f9d99ce15847a19425170a116c16286af22f918ae7a188d515b90ca61938ad10c0e0e647a183290f59181e2b9863d0c0d0ca62818f991d363d0c2ee8faf1f8e17a436f8f4308fe0e048278f9d1f8642dc1e98fd906520cac85186ef0c0e42fc2af8579051e5d2c96c90b30b3e18acb704fd997ee3e6e25c8be8864f3e6c19386b322aa4fbc7e7c64504ed3ed67a188d4864f2b447cd8e9d1e860c9c3d6ccc31942332466295ad0a1a2352193cf991d3a17741cc8e9b0f5a3ebc569847f0702428c7e181931f6a0c9a3d6c5031f320e6474d8f430bba3ebc3d68fc7995a329c3508f1c8f5b140c23f838121463f0c7e283268c571eb431543279e862fd46798ce7064e1a842b0974a9f8b3d0c46a8a269f6b53345f84faf994a3e866708f9f897232d27ced0bd216e139c7e14f9b854209dc11982312f993e66308861319bd3e56054941700ae128a7c9d36709ed3e461f4933f09f53e362f285929eff17948db4f7d995a56bc6704f7b8036) (ReplayFast.packedGroup 6 0x32dc30386b90c6a3d9465844558aa25d9422a8524900f18bc2fb845504d7146c13586f090075c2437945f38fe2200c2f943799e860de22a8cabb0aa2445c1918ad70aa2459c4038bf519aa25f45c28ff91975201e2a891671932445c56b8cc31042327c2858b7d19660cdc15a8806993f183c34c937f20ca1e4419b8c9f1289326656b8ffc90433d0c5f78bed20ea1a6430782b510412b5e2a881952196459c65e8c9917ea25f45158b8515ae332264cc6990c1e330c7a58c990a0a41c46588975066e3fd264cc60f0d323d0c9bf8791056a59dc64c833712893d2e7a1895517d607c487e4cc393f2243c4f18a1f056a0cdc9669156997b2fbc512897919862dfc56bc1f12731235e668849e8aa3235c56b86990aa22fdc6798cd7216e28b22a8cad72186235c0ca8cbd0aa2335425f8cba8aa3154428585050fdb23b466045518c1e1a647a18f1d104a1fbc33c867b0d3a1a8c3fa87ed1e962fa465983771e1607dc953938b066a32c42a88fcd0a8e501286ac137297932f651184bf143d2b5e46b8ce1199e12fc65a48d7832a3d0c86588d719be33cca188a2b19920ca487048d7832a432c86a89c711ae141456b48d78c1e1a647a18825107620bc8dc90ed17ee235c65e8ccb032612047e6928b0a262e1c35d90ef9f6a1bc2876c60f0d323d0c41d91b929ce3c7433d867d0d460ba45f48cb703263f341978513066a203286ac195219628946708cb519861a8c28290d4a1c3141478e50d59e865b7478e50c38982430c67990c99976131c4be50c3832a432c82090c3201e141486450cb89064dc4b61852b295d4326571860f1e863c743518ad4a18f064c8704c938a0a144464950c3945a287c263890ea183140c50d50bf826e23ba7fac1f11fe942ee679897d09662e1285bc60f056a3c2a84bc8350f2e473a5bec9e30a162df283ac9f90a162fb2838c9e30a0a2dea5f5c9f90a0a2faa837cbef19c230f4512897909662dfa832cf430fde1e441aa90f5056a51ba82dcf43140e5aac61c5053adb61562828c08105c9413e061911491d716d42d5972683b71bdc0ed88eaa097031406a820a9c535c0471450498a621bd2820cce112f2131c65a501f898e3242807cccb12ea131c65847f992521a647a18add15162b542b083370ff140061a096789fff1acc7da94e89ffb2fbc61e8ccf16fe32d44bc8ff9866e07e47fad457201d3fcea8493509fe3338461e934916fd3fb6778831a9fd71a3c34993ba9fbb28b425c8a1e8b7f1a8c78e401b803616fa250c01b0941395600d8e548607006c1814fdb803647427ecc01b2b053f1e00d95669f8b006c94d4fb5803653427d7c01b22c904d600d81349ec3006c7b0499180362642380c01b0e010afe00d82be91bb006c46e4ded803637b23aec01b0eb9086600d821888c3006c2304fa3803646627d0c01b27493e6600d96a880ef006c03b414980360522613c01b184d3de600d957a9eb3006c9a94f55803659d279bc01b1ea93ca600d96049e33006cafd4f09803656a275cc01b26ad3a5e00d92249d1b006c9ea4e8980364ed26f9c01b2665349600d933a99db006c95a4ce580364ada66ec01b2249336e00d90f281b3006c06c4037803600da668c01b21a9327e15a8c9983e20d5a266c52b26b106565698195099a3de47468ad8988314acb6195c309f5232e150851a903f49742e948118c5e491c378868b0d121aec27c93932d2120269a78f648bef18bc2958f650bee491c34586bb2d224e4cb61480786a61e4c3be8323063e25dc8078b7c8ff30b1480786b124710bee17d96bc8f9f072ca048c8e899b2b8c9b481950a562a942668c351ee2155c35d81eb25de2dda266c195154a14ac25c8f710aae1aec0f58c3725de2de21c1c52b1ee23c1c34594ce8397143c2868a1a833b1aec7b8419595a606540e5819d1d362a948b387f9070630e45108cc1198a2dec0fb937887073d0c23f8383099a30fc5b08a070ac20b143578247229655d499744cd899a1f3a3fcc01b2ce65d6c3c047cf99a22e049cd8a26899b11fc7a185610f9e064c3fc8b7d099a59bc4a247f9858a1abc940928a8f9f3d0c4f182c50d5e48e4a7c419580362a940ca81cb033a475cb398e9b0f9e2b5c8b3801b08fe475cb3988070a261fe461f8b6128ce281a403c6b327b659b4a7647f9938e2b7454587eb83263eaa3e7ccc3187a289466d81931f56459c5bf4685ac7e19aa315c2252d21186e34686910592146c8a496908397072c56946078a0a20ec8dc819328561e0428983351d2e3cda0e5c1cb033a065422a85f588d24d1c2ae83df01e6492c46280230ec914963058ade88ab11a4317864d0cd219bc22a852f0766178c2f784ed8ae6598a22ac62f0ab2491c37886bb27550b4e28082d2833b2b4c0ce81951d362a9456b8adb15c213b4307850108fe3d0c41d91b908aa271a276c60f0a0211fc7a1882710761fdc3eb91b909da064c7e693370a260f44a7493db0c2a0cd4a02832f089a1a0c9a1858289db459c4f144eb866e4a9a22ac1931f9a558cb6b440d866e59da1c1cccf099a59bc4bc426d80b6492a0cecad315ae2b8c61b819d1f4214047a1826d19da182ca188f1c84db2a9474d8fa1081a09b435d860f08fe12e41c1426d9e861404307826c881b14047a1860f06f30f4c545432b8a263f320cec32b15b60674194c60f15c1)) (q (ReplayFast.packedGroup 6 0x3c34529850d14813c3628785111a0d3126624850f0a1a2822750c50f0a1a28e268eca970c162a6a63ecea11a3a31f2777c05d006d18de31b85cc9a4334844eb4eb993ca14244f64b8b9d722e2c28889e69d73143c28689e497531a8c3528ba89b1f140c2848d8e99a71a246694dfd890e336a64bc511192d2b46568860d15bd072e36081ca8a4b149456d4d938a0a364a6adc52b1ab5370e6e18c2e9ab748fc37a4b8d8a2214145c64a6394c6140c51c4d158a0a345269dc33b27193406570860915bd28f6287850d1479338626184cf1a75337e087979a99ab18ec35d8c910431334e347852b24863d92666c38d0b210d0e1a1979499975a5494e864307e13316af2813a9987093c1894cc19a0218446ad4cbf8ad6518c1b195288c770d0431d91dc99630e3c6584cbd8c222bc209accd1026932deb67818e99670c741678cda996315ac1cb8b7a994b412c2ac4135826a127a651c5050a22345a650c2dd11a10a2e9f9828a948f530c52349af923a07c40fb89ae993f08fc1d54c9dabe2537a64cc599071a3ae264ac18b26360622236c46d08ca0362649c0c501aa0842648c6bb0686412251dc50d1475310e01a8023048130f62888cfc981338042218be497df4fcc2bd860097d708cc3014be98312063402890fe97cb120cb914a458a0629125c4c0c12af92e1e24d869496ff18b43344b7d89061a525bdccd11ef12d2e2d1848c95af122424583f3260a13ea512c4c709b62fa24a8c13912a10e2e512849f093a0e2c09a4a25890a334409a8393094927f629f81e309f927ee4fd851d13f9221e20c88870839288e8a7855c93f34d1c4c8935c92ff04440d34973841205224a8c131006d0b3e167965a90b3093c2e748479f8e1d72410c6d12805201e08783168ff3401c3f6d00d2e691f66a5095032b751c1664990c11441145e0ae953e89670cf4b33851703261f64426432783962b8a0ffd213255646b20e5c4b3032a13640e58a8b03fe0c9c3828c63032a1fe496b81f103ee25dc403851312a21fb2403d2d703ee25cc0c881931c0233023fcca2325ae1524424470597da12fc5f4432795161a940ca84d90d2e0c9c16287f9187a281c403851312a21c1461c8f69026e56fa403cf43268e155c2aa8c33283e184c2728c388ff34b5c0f596210aad0c9e7a18bef17a227e419381eb0aae4d742898be522b6184c28891b2864f2fbc792897f0a262fac9a38ff283ff06545fc8ce31bfa311c51786a51e860c9c0f5935d193a184c0ff43278a861e0c0c88193199a32fc7009371098e04dc78641cb832a136425983270ff2072c602932b28364b5c42381f71946143c40386130c16325466988212c225b5c13481910326386466048078d2e21644034847a9e228720e5c19509b2072c50d8c3725ae07ac9ae8a25191e184ca048846944b4b5c0f5935d0972143c42386131921286e7cf8ca4839728745128a0725ae07ac9ae8a1b0396184c423d653108d25fe7a18f252426144c309934717c91fe60ca881e864f0c9c5bb47b1a30a145c28e8cb2896706547a187b1096633dc6708cf3170e2fdc34c860f145a13943fc8cca8f7704fc162833d0f763d423fccb87188a181c0f888ed12fd154619e90d92372154440d47bb8ef61c143c285518a261544b6b46079e4a1e0c289855183223802272c1930a0a1542259c60715ae1ec40ca834709b22d2c3dd84b31456310c9a487f9217512ce26c860f16f604dc8e988491f9620b428987852dae06442728e01144230e4259897496f713649b8860f0d2e474c7e5882d0f0a416cb6b9349035e271a3ddc7bb100f20b44034b4b832a13641a387b1144a41bc7f887f9826e179c3fc49e3856a56ea3ddc7852dae33d45178c4726fe06bc9a446078f6206545bf8b850c1e278c26c8b610f7604dc4a281f10c0d1eee34b937120e21eea56bc7b1032a2fbc5fa89f90c1e2fe45a58f4309b20f4c42188490a222fac30c851317ca120c9ac8bf292f3466cb1d47b195c6065440f8f9b0f6232946558a1d0c1e2ddc19e8f43186a4d241e981af12e7208441147b1832a207c25c8cb51976183c3d8850f1f9520863c3882f100d207e65784b9197d154641d91b910450b4e16985511439201e36191d30d4a2e223fcc1eb1e8206cc0d58eef1f82470c98a81868f772e245bd94b116f10ca619496dd19bd1ec67ee8a1c8c0f2e245c392d716c1154628785051941136626c8b6109b21ec45e844d9a64e0cdc6048b888657207c99141958656459c55d832b2cde2b6c552911705be0cac0ca855122a2127c23d87f888ab14e43ea432b86562b8a1d1c44712010de6298976c86570cac56c84bf15a90cae55d89c70aa2065434b83a3026e4dc424f84a508f61a2c1bb880715b611542fa8c9310d20cac19a8551032a04dc24f868b2ef6129434b8f43242607ac2ab855d0a6211a423792fb01b20d041bc432b9e861e0437a8bf1065633121d1c3a3032a25e422a84d90a0a432c4ba44d992e61a8c3dd43a395c60e8c26c8ad88747271c30385110a0a06540ad8551104233846658c9b0bee120c2958cef2d864d44a7683d111c24c1c0ed84a30c2a0ddc1d14821938e181c28885050db606542a88821098e32446588469090614acb3496c328564c1c65b95b9094520860ad90408c0f2b8c4e38adb08aa154434c8f430fde20b426394e717d2) (q (ReplayFast.packedGroup 6 0x2e344f2850313d5275e269849113ee27a44eb8b9d0a1e27ba4ebc4d30922275c4fb89e90db61b4c4f38bad0d862a3c41649e793ce3dc434e90e503960dfc84149e991da41c42618ba30a0a27a250ad1c9014611ac2ae49f793ee124450a8ba709722e7250ac6d30922182c507cf1d0d462a424fbc4d3026e12941bb86d3092234743fa49ed93da14145d749d789222e92417ceb505c912464eb84d3092220bc65c8137094a1a9436188350f2e20ac3bc8ab3058a0cdc5f3835493af12444178b290d4a1b0c41a879715660cdc1aa81f713ad20be2488ac88ebf1b0c416882f0fe61d7a4bdc50f13ed22262888503141d1246269888909222e0cae74961899e2b52248c6a512c212e458786d30c1643942488f1c92c325842698889142a286c4b084d3111228544bd86df27e232ba4bdc4d30d4a2584361888912f62854872837718fa20ac86c8b091a762c1263ec46920ca5c4c8e1925d1cf2072a50ac97b0da61a9409b9371094a0ddc8728a1507a617d45974a15a6e228524bdc97b075e2e0e09b936492f70ebc35286c31056436409b84a52a1625ea444c4d31706222463e860d160612e45744c7d89a62e0c44486d307a64fc43e74889826e4dc424f8485090e22243068ad109862ba2444c6a50d8620bc41686d30d2e0f4c38284c311125d542828d0897071a94361882d09a61a5ca6c8b8318fa272cbaa8ae698fb1fcc3698ed118f92e0e36981372bb62e0a63ec4b914665d3c52c4c558a1e14344e44c018ad6343a5f3c2ef03d604f47814b8391da2914a6c8f1c957f08fc2504a77866e473a525cbe709863002521cd41098632aa512ce611cd217b47254a1d9486292c1d38a1c9437338450d4a158396130c52c85051acd28366c98a7692f725ec6b684d5196925ee2618ccf2a36338a4b0c6a512c228344bd86d30d8620b486090c3138927de2808a0e92f7134c476813712f612941c886970d8620b441789f7142a3964baa8c4a942b28247578a0e941b30dc4b084d311da04dc4bd849f2c86129423d84870722226466d94cb0da61a9434b86c31e3a20b441989f710020b145069475194518a62528a250c5232da506ca07141a28524b0cabf18ca258425c8c5a957f182c4b086d30d4a1b0c4168abf097231524b0c4d3026e129447686a506ee1b4c8728ea112c1289624f818f0316121c103815892f742ec44c839126c23ff46fe84a292c331f478e494b8c163c7249bcccd19b63262269c4d3126e252c26d8b82926f134c51289a112f5134e26989371292130c4a2493789a6136c2638b7889a733fc2698961201e1a9436188350f2e20ac3bc90d9105a1b4c34b95c1121a24b4baa8ed10c1224dc49d500f8d4a1b0c41686d3121a24d4496860b1da1134e67f84db09a625848788be692c3258467fca25201e1a94361882d0d2e43ccbaa898328164d84b8d839119fe1292807ca250d4a43cc80794bb133d289651290fc9113222452a8cdb1d5e4d845194d6594ae14146b250fd89b62aea512d0f11449403e36986c10c16439478e83770a0a4e2c80784c31335260e4c184c312dd43ce48a84c3121d43c635286c310561de4162833705de05949a44ac383e62b0a4fbc9f72eaa2f4a49bc925125653e423489370fb2241449f4a0d8aca091c2d483a7141943b60fb8932a1970e3c78c50c78d161bd2861ced1157d43063048acaa177183455e50b7a6120f04733508396ee130c5cb4caf832a32ba840c60d151909ee06e827a881f1a4c20740ef81de543a1d8c6a1076141fe35192328137037404d43dd8cee0f7246ec02d11b941d6221972a9fe303b47f8483781ca20da6adc68d1ab541be0f081a4a0cb11a4210505b86ce4482824c1012429338e0ca8ce2999b15bc66650078d2e565a182c30524693ff624295a49f9b1b5c7e6475f8d321d7a13dc04704f51f8e0e787e29feb00f48dd46878d321a1a1eec6d907b9237601088dc8e5f05b43974ff381d65eb2031c1c900c51f7628187dc9fe3109c959404d811e01327eed08d212a0ef484d4c35a87a135457f4a47948e132c25f8a4292c3258426984cf12bd25864b084db18693e963458fea9343136c26189a09f3f42a473a83c121453b3634982d51d9930265f283f301aa4d7c6044d5b8d26356cb6143a1a412017c1d04f9b88ea17427b4c6952412126cb3849f988d2475c4fc4f51867642127a1c3772845207e7a1881e9e97127ca644f438986133c6a24d37846e0b84a868586983328142828c189733290c2828d3693cf279c287850113d5279e5cc850513cd3b36ad2840e9d8f120c295926d2d853a86509850518dd2a564e18505155927064e0850b1529103e1648951081e3c6262acc551da22832547ca8f1da2270268ac52b274e59a23fac697104a3c743fa86790d461a942c18ba69a1f1ae47ec4cff8262121466d4bb38a0a2eca67cc1552d822e6e243849e96df120428e8fcc96b300cc1f94a63854e0f6c1294a4594c6144468a4a3596de2e6a518ca35146214442828cf894773d0c67f8a3a946328d45228a30947b28f45ac4b91972214444f74d039a1e18346c24b599a0614445274651887e1942037d08120fe420c7dc806f1dc925b64b68b58987b3b3475b8ec71f4929267508a4897531a845d44a49987a29227a1ccff149511fe23f90c69d7345cc2cc4b8f9d72142c2888b8e9e4b) (ReplayFast.packedGroup 6 0x2c520c8c269032238626dbce61214e07e453949b9abde51f2286d00709224f5caae8db31a52354c6d78bc11b6e4164311850d0d5e500a1a6cd29137236dc63f8a7920b21b441a650ad8c262af2855ccef0c4633a2853c96b1cc2285a6a0c56d046a3502850d5eb2b6a1e4430a8785296e5a5284fcb47213e1a64599509f97b6410c6188b390fde2134a198b42911753cc44550919e3a183c5a2508989222b327b1c1f113b538c6718816f02ca385a718ce3102ce3d8a841ca0312b62f8c1a68bfea0c7418c24a8f3494d314045345081969e1bb425c8bdaa0e34e1c93985fea0c3112c2a0505998fe2f0419d8db6924715cc80685c50c0104ae0958922a08f411c4ef505790e2127421d868b1201411e282904718e6306419b8bb6a08f411c19d833d25a5411e8ff8b689c97392c4df4957975a1b0c41687850986136c4d389492c22255a821cb430c1e2cca4d9c9b3124140769e88fad0cd13d9e3d88f6697af4e1c5f5803517ad3aa67d082e48aeb209c75485749657183c595500fa9ee082c2ae419f833e13e27b3cf3f1fde3efc4258e7286930d241dc4e6b9ece39aa7add2a11eb60e627f1c5010a1e29524ddd423293626ea735d09f078e39aa7f0d5f728b93ee61cb90ca9ecf0f341df8e6c9c7338e42ac4bd38aa22f4a5a6cb4d067a0cec5e94b4d969a0ce45b14f5b873e1a241f349d98c1e27624b6c9df09b21bb4a3b896c974326b45d04e2f9c5e42841e1909e9c5f0efc1e490a49aab05640c24c0fa5ce44c4abf43c19c5e0f047f0406f9eb63e047dc810d00dd172685590af078a39da2bac80f1b710dd62ba83750b9117f62bc83e78bfa0f9a5decc1f18f60cdc5de4653818603143294bd78af2391a376c6ed181d2d4607e88708ddb1bb419e8b5117ad2ff65fe8d55096e35f430e8d849ecb1b44aaf4e7da7b2133c5734b019cfa42e41e190b295cf2c043098ae69d0b5d9456d4e7d87920efc8624d059aa235842298d04974339cc85383c521592e3673e8e851aa52d964ef850f169d25ee5c68d4b0a0a2942402c97b10092d3e5d08b6506720cec5a74ed18326294275ac6891c8d2bae36888b38dae2ae2451c8b3114512ce5e3861313922a9c5468aed09662baa757c605054617fa742c37b06fe34a273ec37d06fe34124d8d0cd136139960558f291079398e37085371bc23efc79f8eed0362297c54294b114cd39860f981f118f139765b689de936726cc0fb896a9c972f2c09f8d8a87830f047f145858d3216125f5c3bb288e4e1c06b8bea9c8f57f42ff425b9e5257f412d4e2b80662cc26fec9af12d134b62da8600982b161c9c883811a59304e1f78be492171b5436b8c1691fb1b5436b8c1291cf1b5436b8c1491cb239c25c890291c7238c472890b096a23f2611c277002d2cc61f796d4931f263c2878501122d0f9e1f3860495eb1b5c6114aef95ea18443078aee95eb2cc43098af49b4337f46db46e1aaa21b846d085151b1938165a28b3526fe2ae26feca791b2a30842728bc0860f0c1ca094d938b1e178a6c7d65719b533ce21e847485eb0bd46f44ccf80c2333a432c10910c9326e64d83cd07923a1264dce7d079e42e261ed5d3160e134449e472988324e1c3944abf80660e7a38ec18924c108ee02292450e3a08ea4d8ccf31936114c66b49798c5a5c444bc8fa8930b08f42c78abe92fb18b4276496f92fa25bc229897685eb0bd412f8c3c889f113c4d88451130935fe7028fa89a1f466c4ac96948a3b365428e8d7898b7343c7214b9da38e2d1a4c4c06107391ffe5ce87fe8983316c260444f889e115c4c44c5baa92316a1bac68b06e9355e0b38f729a9b426c84684031dcd35060558f29253934ee7d496950bc5347e67e80951c0a3ddc49b96349a3b381467e4d0fa05a0f148184017802e1802685d25d0b664d6a151c2a304ed33fe2e8832699fb180430180971eed33d602f8cc4944b163c6674307860e09845124307a08e0c1c8304ce399c6391c1e18e4499c70f1c1e7904299c3416482b83c11c9d336665c8d871aba12dc6774ccfab420e7a65bd2e7226224023d8c7b1230a511466c4b9d9cca2e72438c871295932d61e683c7263a098c80e4cab927a131458a4ca3a932399a63ed09b1cce0f2c8464b79a1222de48448e6298b7316c26b84bd1349316e4d984c51ae121de43b94b298af399c84d83c52129312e9ca93d129d12ff630c8d570c4612dc6bf4be79a8604fc5cf4bafad7a2e8e78086f4973b51a467a4b8d8a1e14045334b79a9060ef472e47ff9c5633c22cec7ff0b3928cea7a86c291b334242828a329117363c68b84ff1a3d221644288d911152ca61c8964322a6016405180c501ee0fe48a24a5394a614146a64b09939614445734b05a68e11a4b8994f7234527be9ae846913de53dc8da4ac98aca188ca7d84a70b492a3e5478c5a9567136c261899e9537342c25c8cfc9523324435d91d70c760862547c4b918c9282650485110a06273a504c9c90a0a2baa444c889189614145044a0197fa14445004a0f99221aec2958f651d3e11141f98c4100660682505c6bb1ec92016505850518ad17c63f98805284655b42f849f79922254c8008f091ece03624f7c46907be4d1a4f4d3a31bda3de2269c6bb0de912462488a9b0922134c4ebd0830972133c5bc44d393ae1b4c24884d3170623b48408a0f13cf)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x168c68e485ba60a4522090c85b02423f0c9b894609997568c9b74cad87d24e2263cc58f2bd9216e049801d012202f406393f5041646341928f2116da216a616cc2d1b3a2a0472581931eb930860c98f52983b2bdc3088b4294d7242c6b88d9109023072445c54d111629aa60ecbbb1b4e30746d286af058a5032090c121098118ae317896f0b46310c3158c21219600842f18d1e984319bc8d893cd0842018467e496f8c5e08f42b69695184225bc8204b29a4b610824c2cccb2d5e424ca4086f68c5709ac3b986890c5525aeb218c428243048419282e51886590ca64494f9ba6253a090c12129910fe62488b072a6a1a6c4b54121930a0c94172812116520c9419385e3237e0edc73383f92b46525a594c32505ca08f411f88d682430c941728f57057604842ef91bf2bd9048611e823f19b62ca466890531ec604824c2c985299130863b98be7a1965a44a3d913c94175a748074985864a0b944c2868f0d1215b42bd84a30b463aa24c2c32505ca282c4c28241165701842524985864a0b9411f8cdb094233444c283910d2a0adc8298f632cb1282e19282e51eae0084112823d2d22177c15d80852bd9067e0cf87d493ef3b2450589f70c7a283a593cff713b525ae4b5914512f6253a148c9530d720a424dbc6b92ae223a42e542918a563104148880c933f2cac593491b923626dca3b899e93573c2420e49979ad604fc4d5476597ce265a31cd64719ed0d0e35d834287f34f8c0edc76507f253b406b863903b50706485821d0dba07044204bcb804e165a46ad0072086209c3fb8b3311aa4e446dd48d5a7922ce20e0c7df0f16365c53988d5038231e45e54a7394a2297c25a8a72838323545e581c103264a2c5dd4bcb9ad612d46c848d59a86352c8f68d508d0f242c6dd8d8b185a35846da8bcb184211f4343482594fa25ec48581951d4e209446a837f180e2e7c9c28d4a98432a04616954b17963a3c6ce4013832a3a9c4bd90071216209c36e87f70f16004c53e9391104b30845e093851b291f2e4bf812312f60ddc8048cad121620943e58b072a021262656c69b180e35646a18d4b195a0e9c7688dca9c5b452c5714daf984229e46d78d951af2064c1d38fc897473c241ef496ba14e25aa465d095211a42dc7ee486fa242232c437494f9e3e38b441d894f0ef22e8a8a6d4010af63f3a5accb5915993fde2828b229f873dc42958f470d164abc0eb84f89efb59ec3274b8dae460fccaad80d526be13e259bcb370aa915d634c85748f9b2e347be47c7971a4fb45668b33160e540424c87cd0f8e1fdc8dc8af7279e29f2779d2750b2e024c7ac4e198d161a242cb97232aae3ca2437c62f10de146a6cbcc0d183a12d460345dd832a2e342ee4a7d984a29f46cb9385178917762ee8ef31d4e3f0c0d68ff702fa386464d514b960e12dc58a4bd98daa1b5c5ec4ea794be12dc5284863981250e45f2483d907a1804417864328812186430885b1d4e218a1f5d14b07d53c4e64d81949d7f3afc78980048d0f0b143c58686a14f31a425d8c5e9c333eb44384b59953e38645964ad78bee3d1c295904b15ae310427b8b5926090ade15b826b214e1a24b484ba383e227cc52f915714050fae34586891746128c302839d07d651028a5c68b0d122e8c25196d125123ca413b86450bfd452634596c2a28f1a64a9988270fee2bdca1093cf0ac636e28a2c6d70da630a2890d0eb22521bca401c3451005414e780815703b2414a7b1c1a503ae078c8294c79838231e27afcc1d066e2eea716ce2d24251be613b914901a6035c32295250df13c7e9098ab7066e2a7a0decacd156e24f454f89db037a2c8a5d1c0230d1244845d197b90c02256c37b4ba380460084322864304ee0fc430242fb85f62e8a37ac1a503c2078c37a495ba2920a841a280352951253e4ad8337129d38b67b1893c92df0fac32185fe90df4ae4378415f90de3c7c716815f1ebd113e227896e99e73c1cad88cf3201d450e23a8b78a25b0e3c4a84027a412009a892c6930d1a20f41b28d5b07e25bcc06a87d49e0f3c1c06a92aea2431bacb5785fe9923475c23486bb0c763244bbd92a108320364a1c8209222b59a41fc50fd90e20652878d75902f53a1623086009cfb39f4742437b86f60dfc51c50cd978e2cd21cfc02f073e59821f3cf7707ce00da3b9c62f0ee609ac33786892c665a42865c62f08d2119482096910d12146cb9786f0a08344f48a480d31d6b14e4923477384d61dcc75a4ab38d822acc8204cbb963e1fdc50488269827304c4a84a43948612e42678cbaa0b30b1c09682e502960b3c006818a9f9f3ddc01b94390bfe3f3c3024b37ab62403a0fcc1f920b1161633c858494d3157c757444b889634e2529c60f166d270e529850f14d1196e4e1850f155117c632d844d0be127664ec860f03262c82280c5010a1e141457e50c5a78a32442958a0b06824ce474f50c39ab63d1c7b882e521831a2c98396c297672ecc4f850bb952e2c6e945914d163542e6558860f156942be945819121a52ab636a86d71559429e31796930cd258cc01a87729f2324c4282890c84d718bc1354501939614044e744cd8a5613347c890c6a10727640fb8b2aa0b307c44e84acb9596183c5624ff998422ffc30990829cc31eec58a4bbd8f76297a5b5c79725ed2d565de8b5516d5386655b893d1ff2) (ReplayFast.packedGroup 6 0x4ccba8933d07ce343c2f28d4108d218bc13a8a230cdd076e0098383025a04dc09981db11ce334c1718ef31c323da21fccb9f14a10e0e009838305c64d8447d84eb1f8627bc1fc44eb8ada02ac99e8eaf082217942ae94f7201e18bc978947c8707004c09181db07062b5c266438382460e0c266c4910379076e009856d03b617dc5fd969112b6491cb7982e30155076e00982e32771067e16f8012830b2adc36b84ea82432d0c59c85650c2e2a7c596859d15ed00d610e8b07228a54d434d883b0ff629cc404881c802704840cf82e50026076c01a9007099a300c2d1862f0c56204467e853500a605640c2904f2216453c33744cd846e177c1d7821d1bbe23521f5c5df200e08dc5778a37099a31646cb86d7104e1fdc1f58d61182a36d2266ca3715de2ea46ef8f1c806b168c26680350bc62f64241936f2daa104433891f50ec6443c8a78d54806b332c01a44cd8bbe0aec2d18f572bda467406081591929115e5d48aad13b1114e8e1924b031d076e009936903b6067c172823f047a114c9b888e688a750042b69691094209dc2c7976683b7004c0cf82e50242076c5c183af1ab232b45a18acd2a6a087415d82b51aa2374c40443eb983a28dc15a84531aa10f8615a8dd483b7076c0cf82e5024217941f08b57192a4c5422b96b11efd0f869b881db833e0b9400982bb0bca076c2488acd1a3e2d0a0edd38916ae590c4c24013833e0b9409081db0b46004c1f0846907d6345442d966887d725bc2fa43e18242067c17281db0026310c2d183e10a5617dca6b93412da90f86090819f05ca076c4ff801398863d5c15d85df07c2004c9b895ed238653f48ce846b0841004e11b862900262ea44024013a086004a1f0c38311ce2bbc11b83eb0f5a004a0edc19f05ca048411e823f099a1dcc23491d7180e30a40ed852b0e0259a41f08c0509f1076e5f381da985311a4019836520ca470c9258e38980f5c4c2c793e28ee71dcc764852b0e0217dc27c84f7272e535c019930503420614060919c8ee71dcc4734c058412493418184210b1e47d25f3c56d17cd1dce314823d0c5e15b43b996950066424c51a92470186034ca3d919d02b2154c0c244cd833e0b947ab81210576133460285e5199a57b48e1931b233a02f406180c1018a11ac88a89aa980b133431488e71d9214ac3808cd31efe13da266c6290ada4e24266938905763d5c2f292c72bda43e498d855c899b13347bf4c0389224f5c8a284eb953e2adc4ed8acd09d62cb25fdc62f258a17fc344886e88af4c5427e84fb0a6a5b620cfc12108ae067c9b8936897c7442c4c84a35a27a587c13b447d8bbe0aec51a9371043a2fec63f8c5f16e6320c6348be3191211f416286af0dae4e7a5fdd007043a410c5fd8f1f249e0ad455b89db1e162cb251ad37117521b0c41a87971876353c51a8a7718092fee36b8ddb056a2ad2506d4f9153d20762488b7319063224ac38c86901312448a295351e3e493c0fb8f5f2ced122e9b885e5092215348a2953505762c1c62c869b1a3e493c78f44539a9e307415a8b2d03ee20746828453096a34420cfc4e302b6150c2959371033e17dc248848b08ce11a4620939710123eb41cc87cd0bc642cc7a290bd1f2e10cc0e98df6901311a4669852b05ba164c2cb86612a722022245c52b0aa9067e9b8819f070613340ca837f89222c1c1bf850f13b50dfe2488b3306fe4514a9a8574833f14ac76483830bca0b7449b859309161a240cf468785ba4ee222bc4570d0e28345eccbbf09220c9c2f19737203a350c5b98c8318d20e9c7a44bbf8bc618bcb4986692c5a1d8c08192ad1d6900d6473862f04d61a24b4885ff12b6491c22196af0a7200d453dc0d304ed283622b868713ff239c4b7c62f10d6178ca75486b8bc60ada343c6870242115c43588e789223562435c62f12de15b4055969526b643e4a3d866f229e09dc3b19311006205640c34825904a30a2343c4570d0e3562412cd990fd636e2343c4910c5e15b4343846928f619bc8a7935c8d0f18bc9ad96950ada256c92396f310d5115e60388e71216410c343951514d62b340ca8b432086115c59986991e3e4e0c0fb92ea8e132b34a8a904312162ccc34c86dd1e3e1c243c581f714fa280ca7c89f28d0f239c60385df024227043438acd12f6401c821890b0dba1e2c41249c1893e1a2c24284a506f21f547e892d91e06060c8858cfe91cf301c4738ba9155a2c6c3618833100220b43c2832713822efc78e89ff1766283419b928b269206bc52e910714f52efe26a899e96372b2ca888f1c93832ea436188350f2e20b43c28c031e3a27fc53b89c093b32bbc47eca091e39239e5d481210922301c2ef88fd17f6201640288e718ba12e463348e791ce29943618f1d105a42e43c28b1b13b24a2c54e4b1b96362efa402c6970d8620b46b88bd9100a2b2c3f74d718d8620b43c28c030a022ab478e4c03a172183c85d4bfb8bfa127c34584a506f20c9c5f587d51fa23c0c0c1910b0ba123f62488c0715de0fac3d6cba9146219fe3618f1d105a1b5433f86d711fa1fcc601845b17f50fae24f83eb0d1e1eb4252860525121be26accd43159935465288a0313e61a6cb964d43953e2ce455b89db0fd62c8a68fc47113620ad483b4c0785ba347a5cfcd4b173e35643f58c069a3f4ee42488e2d1a3b127c3478f8c99fb)) (q (ReplayFast.packedGroup 6 0x314649843f0146114e46284a506ee114c2a685750915114e59786971976161c5b6945087c3090401686bb094a568c877845317450b0636b801311de1eb4120802d0d76177c18e82c712d60aec1898341227a08dc1a182cf034233f4160847f0dde065478d84a506ee20fc1f090432a2a242c8978dae87c3130c26a8d6f1aca35b44cf83e1225d1eb600986d7063a0b1c477896b0d760b3c659823d047e2e0c05e80cb181e11d42f2889d221a17423c3c5e32edd1a1670a866a839b18d434281cc8df31be434a478190ce22e23b9c02b005e1232394cf09135637cc2ae47098c6a50ac1d194908df308d466846eb9602065236bd5d70d7332ac571462998862d2a2cec6290b390ae632185390572032c61346b18bc619aa322c06121f5190e06095468c7b1714af8462b911a36c42ae462980aa446cb67461b85763902245c48b1b6517de7a684f11d3917d635d96eb2dee19148ee45f3832a21c49718f128bbb23d4722825d1ca5167615d8eb0833f53040cf45359396273425b89c689db567c56644eb825a04cc01b447fa70e11fa245cd791b2a369428a848a896b17cca52448b9a5235e46da8d95245e369223fd4470c05115e11392f48583191432180d880b3016416044558bc65a4a206c491156d0e0e34d8b0686571794af642919ad6364425a8d4a83c307845338503147d078628885051a3106163488fc48027061400981e10d7221bc7d483f883c3061400981e1052211541c142918d72124431e87ed092215cc19541e1830a004c35c845709224514a9a840d1d9214ac68a8291101a1f5419a81e12d8613ec208847d200e2b3458389db1686143cb3b447d8d1e1c042cb440d88ae12445a18491160e1a6c4bd9535228a2b3454f840d156d0616009818528561e040f4834501ae23a431a86b908fa04dc7f5849e88fb061400986b928561e040f483450536035c06188e92eb63d5431a83251fd6021c5ea8c430b46089c7d7959b006d061623f847d030a23b45ac446b9dfa15ac7dc8b7c830b11fc235847d2a6a122c59986990309122ea9a8b59057645145c18acd16860ad4a8a84711362376223fc0130d72254c23e847f09d604dc1bc8fd1093e12943ea868f1e06082424585e7136d122e324848a89d73b1c37a82bb064a2ebc2f38c2d20be0ad4566447f80261ae44a9856b08fe50a4ab888e90ba60ecc48082d92c8511fe009895308fa192423f813706f212947e88f030412122e45c80d888ff11f423580130d723b1c15d8325168654d48a28b27159a0ad44a7447d892211ae00986b908aa21bc7d44455802618f435c87f908aa179a22bcf4d0a6218f4ab8834505425ce222ad35b24ba13b2207c40f16ba27cc5c98bb503265594ba7440f8ac61a6c01a840f08ae0b1422a880b19061e1c53e44578702158c6128c0d182e091ca4d92650fe2129cad34455858a1a6c2b2881710161dec3ed94f918e211fc50b440f97fe28fc6978c510fd634621fcc4911c590faea628d5287cb0fe462f439583ee1e0a1bfc39506fe2ee21cac395097e319460583b11ae50e5663a8da30762306a1bfc4bf174d00d601a8bab0d5a2f1201ac6af0d623602009c03500261a4c1bf83eb08ae11541f2965f081e0e5222bc0131ab6115647383eb80261a3401a861b0bbe0aec34996a705a20b5c7934395a00e300a1bfc37f072a12442a69145006a2ccc8a38194872b0dfc01a80130d261a34b53861b0576177c1ca845508ae0fac79344578bbe0aec3468f0f1e4d115616a847c872b0dfc009861b006a2bbc22b854d0e1229aa1bfc0131ab6239c0098d5b1ab20e5401a80130c36356c1bf4395872a00d4009861b0bbe0aec1648d5b0d1a1be434996a70d22115416d8f2688ab128c41e896b13110e5601a80130c362bbc2ef8d5b05aa0c944e087ad1ab100d6009803505ae0b2c16486910d1a1a4c2c98597072a0e347948f192262179404980c723ae13f422a403580260b5c235801305961a4434984eb006a165c47396d506ca535a01ac535092200d2090c48b024114d624886910b2e22e47dc41218922048415b44eb8c364ee2235c46b05ae004a235c01308d6356c473446b8d22449405543e7aea23ee4055419f9b0e36a425a8d5c8027004c0cf936887b72ce458a83a715c50e0e566821d160e276c34d88088633095c68783da856f12445e48c87104a29fa009c013033e076e09b84c0833f004c0cf8f4721823dc20cfc3190026067c09b81db02460c9c2f182b708d253ac9f185550c5e1bacac042b7856e12443e3437f95de1eb218cc013033e04dc0ed832706fe004c0ed819f026e0e0c19385df02663d6c1f391c306321ca21f3c013033e04cc09b81db070617f41db8f5b064e177c210846b221a21c21c1c97f2e3a2bbc1cc87ad0bb9067e00982e303b6004c1c185e3033e49bca7593e32c5a4b543179328833f004c09182bb099a004c94a81db0bc6067c1f3976f23365afc300438383b6004c091838310d613321c1c013033e076c15d85df07ce048c26685df064e4a541c193870ba243e446543e78d1e1a24b538f2687070c9c2ef86050bfe19149e882772512232a0edc19f00260e0c0998137025a076c17190c307ce13ac23491d70aaa3d641ef8bcb25aa1bac33744eb87ce1244009838305c6067c86181372a6a1f2ca4f43e78026076c1c182e3025a) (q (ReplayFast.packedGroup 6 0x73631d82c7063a0d0c1ba40b9804e067c31a86d7120a004c35d82c711de0eac09b812d017214cc4fb8901059a211c05e963f073e589a05cc0130dae0c7435d82c7004e067c0e6821d28be24141a188ef026e0eac31a942b0c760ae44a98c9107ea086405e87732c7e443434a85af017108762b9897d0b761c220cfc30700261aec1118309059e06747878237075e08740cf430980261b5c01382cf04460c1c2d186bb058e0c7431d83e108aa0b8c029914f031d0c1e00986bb058e009c16785332afe088c31d86d7063a0d0c184942f060e178c29c430980261b5c18e86bb058e009c16788ef0a6655fc111831702e60c221f0c62f229a20442ff84f10d290b3e111802700261b5c35d82c7059e168c62183e107d612345df845687d71b5c0138223059e0f8400986bb058e0c7431d93eb06260cd489e8343026e127c34796910572129437892df00c25604120802d01b20fac8b997b32a3d0fae2528377163e08dc0c781eb249a5554a6c83eb0a9a44bc59943eb963e1a5c1f59511107644bc3eb8c6518ea51445ee91ed18dd0fae34b888b24250f8662185a3002618ec163831d06861aec548826b08ae12341baccd5026e00741f042cf8446004c013863b058e1b5c18e83430d7623bc229831702e60b3c15c92df2afe0c2618385e321f90c1e00986bb058e1b5c11188ef026e231a167c137002618ec163831d06861aec10c85e3118e00bc2f94223859e004c11186d726d208f411f831d026e127c66880bd0ec246740c742cf84460b8c00982c7004e088c11e823f0d761b5c18e863b27d60b3c6078343060e08640ce80bd0ee6122c34a858b233a21c444e430780261b5c18e8223004e18ec9f58cd5017a58fc8ce8c790949088e00986d711de04dc9b486d700260c7411190c308a5088e00986d7063a0b1c1a188ef026e0eac013863b0d760c5c0b8817304322a442ae8095012e5004b1f88d10cc202e61838cd8804f009c00986d7063a1aec23580b9001a0dd487d813300c2062c87e83092d0a1bca05cc02707d6310c00986d7063a1aec16780b908d6088c1a082bb13ee238caf6918f23810fae00982c70dae0c741a186bb059e068405c846b0626009c11193a10ad61c042e580970dde13ea0cfc19f07d511ae2f3837580261aec36b80b9004e088c1a089f7058e4e844718700868304dc787846b26dd088e01382e308f6009c111800d0172004c36b82c7068217142e385750c52088c05c8013058e1b5c013800d0682171435d831d08f6171c2ba905906e915d624384850aea2cac87d457599b608fc5c1857488f7009c111800d002602e436b85b505c60d0618e91dd0612062a111c22305c6009a111c0130dae0c7435d82cf004e02e4163822306820dd4621848d08f60074943447b80260b1c05c86d7063a1aec1678341004e088c1ba8c43091a0aec8e095ec86eb15ac24585908683088c009802701721aec1a0802d003a09042b58cbf0b210d0600986d7063a0b1c013896b0172088c35d82cf2a521a3c2bb8fa10945088e01380b900260b1c1118341005a00743b993a104810d062f380b900260b1c36b831d0d760c4c1678223004e336c973949526d20a463778fb48447004c36b831d058e009c35d8223005a007405e80cb0482163c5c18901113a44348a1422380261b5c013896b0d7632cc2f340278172004c36b831d11de0eac09682bb004e0a4412782230f96211a111c0130dae0c7416380b9075623bc09b812d0446179a148c0130dae27dc18e88ef025a04dc1d586bb058e0c4c14888e3058e37b43ae82351f8d0a4689485f70be9009e00982c70dae0c7405c83ab11de04dc096822306861aec1a0824f04a21f1c148847b1bda13ac013953d25ce0dd432380d90a7343f407e86ea88f7032c3b985390c7a1bc2148c6d7002623bc09b87c7063a0d0480682c701720eac0968223200e1aec2d785b50d2a5ccc378847b165e144c1d78d9714e63f3414847c780261b5c18e82c701720eac4778137025a088c15d85e70f8e1f2e45a8e9111311f1e36b80b9002623bc09b831d058e0eac09682230682179c4a9825106861aec6f680d9004e06544808b5116010d0600982c70dae0c7405c83ab11de04dc09682230576179c79342238d764e842b58bcb0b2e17dc97289f728be4fec82e8c008173004c05c834122ea088cac243418dae004c477813701720d04229c8ef026e1aec22983090de657c47ce916c88a70c741639205057a3e74b07432b8192092c27542c1845e3d6406482548173004c36b831d05761aec1638317017205cc19540b980260b0405c8341833a4da205cc6d7002623bc05c8c430bbe0b0418e82bb0d760b3c2468341250d02e616080130dae0c7416388ef0d760b3c11e823f08a602e486288e30f5b3d647ec40b980260b1c35d86d7063a0b3c477823d047e303c160848b0bca23bc11f823d01723d64b308575819602f48868f9b1139122e2c6802688a75d447e742c18dae004c47786bb058e0b045be8f0f0b1a4dba160c0130dae0c7415d88ef0f5a177c160834180a657b2160c7ad00261b5c18e82c711de1aec1898341227a08dc1a182cf03420904943822905822cbc58f83e109161bc483a86430a72028c108843d08a5122e00986d7063a0b1c1a186bb06260d0447787ad05820f8458f8b2f046e0b3c0d095810c9e) (ReplayFast.packedGroup 6 0x9220e0c139016a014c2cd8027175a532409984911bda17a440f81c116ca2e2c6248a310d86210c424882d106a144c21b87850f2e3dec1a98217056a196c13894648383532424880270266060c73e8296830702ac99e8d0f2aae3da46a08f290b6219041194139816a014c013813702aa060c0e0821d02722d1c55b93d918620d1c1928bdb1f0237744c5827d0a222a7c2a8883a84fb24845de89f284930d1c19282bb05dd04e609c8053016a060c0e0821d090604dc1928491182604844919133252a0c9c9448b79046b199c5ea413980a602d40c181c1043a04e46f68be5090612446098e2b124608d4a258248843b087413e42ef89da2f6c82a421d826e087213ed33d0b2a0e3c604421da99616e494a832505762f520dec1e1037a29e453389f314be28fc34c833d291506f6adb9683037a1a6441d8779043a2eac5b78bb4843b0b1419e84e5132e0bba0ded6831b422f046ca851d0ce60cf40c987888307014c05a8183026e048c01381bd09222eb41928327043a3ea41348956843b0d1cb418aef0bce3c7482390848307014c05a81391bda04dc0918027030613349bd85b10bfe02ac87c8b37098102d60298027043a02d413e82cfa2960c9a15ccbdb1862401c27682b7a1ea2b3213ecbad092239f413e8fa904d20a5c5c58c490d8620b43c290d30cb50a5e5d68aeb1e3909f65d6818716ca28dc7928b8b147a31244249349056a4f042899344830f2eb43618fcb1c0a20b2090c62d0ae619acbb394dd16fd02d6013834729960aec8408aeb02424fb42768c1d1bae43d405a8c448243009ca658aeb0d2e2eb4361882d106a1e5c09087ef1e4a2e2c51e89e31891048601394cb175a1b0c41687850ad6165c84081210a6a061c30a8843103d061e2489417068e5a54134833127ee061a111d69526b609dc06b9440843b014c9b88027068e5a0c0d3821d03c22f6c11193d916662b3434c822f9076436454f8b47173a448a111d4cb1c060aec2768c1d282e3b847db8dd71e6a06c487a8a16843b009c10e8a0909222eb4b41849f0d16088c5778f1c844725f48829710843b12440138bad2d06532ca518e031a16343c1cb86c31a8220b4134878510ea23f424885730242087486e832d058a2a8210ec6ed09861362090caa70c222ad2029c121004e1afc02981c1043a0e84111802717b60d1c16f87cd20f5088e0138bad068e1afc1d0971d12ba2bac16f907b20223b941118f1d14762e2c624840907622a9a111c58108162a6a10ec0270d7e014c09081c1043a587c3d6802300be11f45c6421d804e1afc090856d1ed202aa0e0c13916fa3ddc4314121804e014c1728121038207361a3839912ba009c35f8703064e178c85483bf2145070602982e502424da402982e50242009c0e08c2b092200d4a9993ed17b62d1c583869b03fe42220e0c02705ca1afc2b686950d0e587c72384f10aae07ac0c38035033f2a7c5668b4721422ada0c3cc37103e420496b412191da0c92029c21d00a6061c0908123004e1afc0cf81c1039a04cca30421d8242061c0ed41c18a6e0d1c248953317b61b846f081c0830f014c09080272d061afc0c3819f299204cc11781cd9eee0c1a0cfc02715de0ae20c3c027068e014c09081a70d7e04dc09c8325030e067c34a8f77059e10342f182fe833f04dc94a802720b62cdc19385e320ad061e09b802719e5014e09080270d7e014c0c1c1391eb22e1c2cb4121834e009c0c18187004e1afc02981212c86380c1cb80372a860c6447341218306069c0138121030f061c2529368830f0d1c1bb9417030e54549ec8bdb1cc5061eb41837f096628243fa4121804e1afc11181830242009c29b82e5064a056c1a381a70d7e380c3819417030e1d8cabb819f17b61b847df8eed1e7e498c834419f84d22eb4361882d105620d43c290d90f2e2e9441f87d921a6307c26a8bf8830f069c0ac8d59282e14dc1a38325175a1b0c41590d9033e061c98891730cde18544b695450dd23af453a419f83d62e9441f895d269104869dc812083070b940139683039a067c10e8183045f124428694d9160e53fc20782b68307009c1a38325034e1afc117857908fe0c9c2f1839912ba3e7c7e090a92146470c0c18ecf06f62872117c6952c46181210ec1cd033e08741728325093e1294347821902b23c0c1048e8511cd0876013827d04ae5afc11786010922078484f419f839a009c35f819f043a014e02988e6843b009c35f849f0d1e11242c986f912b234ec47341cd804e1afc8cd821d04fa0a5c0e682cf060f1a542468f9d2872391a167c2970af617e4b1986b0839b0b94192849f094a1a3c0e64297a1d658e435841cd843205647818209039a118414b86b084fb009c577827d057328c484f8bad0cfd09f6172859d0949087601386bf043a088e029961f04f908761728325033e590c24f8e030d1e112401b88e7043209d40e64219840e5db40f38f02839b0564781914f041218c406c419f804e1afc68e805307f102e649d86091271014e2b68bca804f009c0cf86350dae2414009863b058e0c741a186bb0172310c0e6853306820654a7e83b3059a090400e813300a603640c781011cf1073601386d7033e50ac009863b058e0c741a186bb0572009c0cf86d7120a02e462180130c7644f47d482c7063a0d0c2d186bb039a1234943801d0431)))) (q (q (ReplayFast.packedGroup 6 0xf940c394d8868306bc1a083e58d82009c1be8d070972344a1bec39f1f950d062f481af13921b040138187219a183c0ded0ad23a620d43cb882b21b2061c3608aa715de228444f833925f24c5c8f2884303ea07b415582ad0c2a10dc395878d0c4e166c35841af835e06f428886c1004e277409991d3105a1fcc28882c70c2628241a088690b06157c5be86bd13a90d061be89c6837b06bc09990bf0d82009c3098fcb052d06be1cf86131f960d041f2413387ce0fb409983f90d4a1b0c41688350f0a1e5c360801307ea0cec1f58355035e06f21fcc6c1002627945ca8b8b13ce474c4768835169a2dac4a341338d82009c1f3813307eb236c360803482673f2c8e9882d0f0a061c09943ed87ce2d8c1ba8c5323a60fb44158c4917a622221f6d0ad1f950f9e1f3851107d71b0443d803487cf184c3608fcb002607021f2c6970ebe19e433b8fa687c3474c419870710021584434952b077a1bfa1d8cf4326dd0e86486851112550e7e62a8b08868315fc1a04383890a3bea0ffc6d103fd0e0635e88ea86ff03b4874437b81ae534a1bac6c1004d0d366cf8a831cb230ba1a1c3dd0b0a3c721a0c38106fa32ba099c17502650cc634b8fcb2c8a1fba197cbc31269060e0c18a4a865b3bf42418f788657476cbcd855685830b0425c8cc08633038c8ef43098a520fb49a8430791ee130c46942efac26127216ccd89098633c2167c6d10da63622160c2c10c12184468642c981ae45ba161c8f50bba38ea160ccc10972340a15fd72526e24e2c1b28c08857343cc26d84c7143d0ade4c184db203d0a5e57284db127d09f6a4390c884e34044814825d20a908ce103820908c108be33396371445088e33b9086839b0fa4a448d390ca610fc46241bd951a2be44118aa6830f1b040138187058e06f40e686bd0ad6532c138831d11de0eac096859727424824972821d09d63f6c794975127fe503c2268bcb09f6144c4728a4319b21a7c23c421d849e4174a778c85029a4d520e6c1bd030e1b040138271063a23bc1d5812d0466164c2cb85e526d20734111838d08d24d74117821c84471b0401381bd103e061c16382231ed23f2c70c8a30839b09f40e6947b043909f6aab825a84e306f4ae94249ac5a19ba122d6cd141508ce2b8856f063a23bc1d5812d09d60b04878422fa9ee05c419592ed0621088e56884cf160508762aa935d142a082415f841c839b1044330935a837b061c85f95d6833f198487c935a830f1b040c0803526c2275c3608181006a4d84248856d0156061c8e9882d0f0a009c0cf84cf0996136442186150c0252249ad826921f258445f692f317a1067e8e9882d0f0a12445a788430c2a180413496111551061e3608181006a4d84013881e830712e45554181aea212420bacaef29b2184c5538a8d2c22409c1348fa915e104ce8e9882b0d3e1b440ba8f1d15de53645588a97067a04ca0baca45140229242a88b908267474c4158779105a1e144218849086e195c34f85e9204e0b14b0882ed048a09c2029c6a5154100d60298133030200d40ba93ed004e2f6c9ec8c31200e56dca018615235a144c1a393ed200e4f640138c310dba1e2c16183990f9a422c4ed82d51e762adc19781b103563ba44468fe8830304cc0ba8053006a1a4c013915917b60d1c9ec8c31064a37747fc81bd153e398449e413380a607340c381752b6e00d416582c90d221a343498133004e0d1c5ed93ed03020e0c16494cb04ae56dc61894030306452c85541838d22165c16582c90d1a1a4c732805505a2060a0c0cbdb068e30c40c04133804e2f6c1a39533183a164c2cb8e652996343c0998055033e3cbc6ff825f1e55067ea998a9f16722b344ed8ab7033e06ac7d541cda992061e01a86911f72165a0bac02700a62d1a09cd1d3105a1f2436d8ae7027212e43408ae909320e045874053804e00d40ba81870d260b0c0298e7d039a12441a382cb0592474c7e5882d105620d45b28b8b1892292451887f30ef21e5c59891412b7613ac12e8b090b0e125c79541cd9e4a07065d688b31e39061e02980350d2645620bac03502ea009c16582c90d261244055881f0922420442188490c2a144cb4a8223146a034c0d084f88307592c808417587ce124205ad25d12f9014ea64849100a600d405a82d905921a4472383250d1a20bca27925d12fa095c3c340b580a60c9401383470bce25748424053806a12441f394c8806b02d40ba82cf004e014c00f8175016a4fb4618834717b6060401994cb19f61a3c2b694d7211254cc01393ed168e00d45ed818309ee144c1c191ac830730c41f2869b045d060615d84ed183a375c15b4175816a014c00f8031004e05d40968347092206049208183030e3ea4b88827724ba0c9c0618e7d221a0a5c5b28e6a830f0d1c57782bb030e2d946248a3d056a418c5844183816a060401381cc8303014c24880b5227e02aa0bac0b5299104e636184b9105a1fcc587845b15d102d602981311735014e0138053016a04e40e0821d026637b40c18b4727b24fb415c8bdb068e4fb41cc87cd20f605d40c093d92b6e401c8d68399064e1f347358f8924ba12a4b888b33160e2d9c6c34183804e2f6c1a38c3127da532c0c182bb09da30746eb90f52111087601381550276017c10e93d9200e0d1c1928bdb069a41ec7c0898b07021d9210ec0272996) (ReplayFast.packedGroup 6 0x488c224844b02be0bd4630444ba09243ba0afc2bb02be577c77f8de9056a28ac52e84b7149d1126a5585db081e108491186b30b1e3dc437a944f0afe0e5c24f8fff19a20aec8248217000a08ee17a890c800b057c77f8de91c5208ec00281611bcd1086a55858f0bb611c49b0898c881f45acb5f9154872b25144bb895f12aa0e5448743c59bd20dc41e28ec087eb035429883f4881b01940358e5e881340b4219903287f30e649508f0900b60f7c2ac434f9f5a0ee49e88248850b44340c74131858e1adc1a78131058e0a121facf7d29d10dc61b88fb106e23b0c78b438f9d7e0efc7604135826a33441c7849c87d71d8cb16854084b715b4b0f8cfb0b2e00cc12d43e38ada0f8c05541f5ab6207d200bc56d002d0f9e35494fb10a251621f2c573201a34b21f1d55718450f86236842081af1af406b439fa0ca4b54937437d8bbe13b415d864b1b7e41e21abd0e32c9d0c261848aff0a1e27421a7c2c7069e0a1617285a32c2a45d49f5831501a6054a098c28502623a4c8b69614869f23ec142c2852c1e201cb0a4285862a0c4c1428ef4869b03141f1846311890cce2a08f1b01b10cc631c8dbc82674d641f48132865f203c49c43098a0e3a2a115c50b09fe12fc52a41f5a346231205ac0b52e21072eba382048383470c594417baeb216bc0bd41bd8c1e18642f841b581a6035432a40d781ae0aa4a1f417581fe0c0a09cc3e91d4904ce22585fe80a74c540c540138d82004c09c817500a604ca0bac6c1002604e41a786992d0605d40da86a50d8620b441a87850f2e06f430783310fdd06f66178dc3251506d609c86c100265a0c0ba834f092217a434c8bcd117e27d45af8bb70c1e0ad40c985050dba088c40c835706a64e0c78e83430f160a540fa81c7085619f411c833282eb0d3c360801316ea1a9419741338d82004c1a786c3105a1e143f98133092206d42b9822b04d204e41cf837d2bd22a8456790af140a143c0e0413982ea12440da8573069e15fc0de813921722a547e541bd82ea474c41a8797105a0d3c0de81cb0612473c5d94175892206d42b986c1002604cca4481750c2a120c84088428663411c8e7432f99162864639860f21c106d63608013036a0d3caa786c3106a1e5c416849102661a64567839f15420cbcb41834d212229dc60c432f8d8620b43c290af15710c263608013069e277c19c83e683971a645b48b71169227843078e58837b0d3c0de41b5836a1b443608013069e553c361882d026615fc0e58b1b06120cec9a49083065e0cc2184c34f061206f20e5c3f5092106d61a7857f03960f942a186d10d82004caa786c3106a1e5c41590d90bbe04cc24883470bfa2fac1f0833b2b76448ca508f51269242a4219861505120c940e480eb00d60fac0ad903d07da294c458825d07a6461c80c81b505c23d021f0c3f9069e06f436d8bb307c22a621f2c3f90da21b04009834f2a9e15fc5658a890d8620ac86c84911e3a411c1f243f9826612441a786c100260fd60e6868f26b2144c42486c1002625721a7c657092204cc1a78fa912f209a41fa83f904d212442b9859b0d82004c20480530d8620b43c28aa121a62ae2204c4910bd2474c415883521b21e5c5d295bb02720cec89194a105120d5421b81c90c4e03ac3c6889111261caa1fcc6c100262b3c8e9882d0f0a2e94b088aa287eb15cc3168469045e19ba1a7c6c10026553c361834f18c620ac3bc8ba507ea2cec360801329f22ae21fac34f174a1b04009954f0d86318c41a8797105643642bf85e30cae12442f481330676448ca5095bb25ae10dc0e4861505120aac075864d0cda0fac1fa88b10c4e1e34457872a87eb1b04009834707db42a42d0903c87d72fbc12b434f8afe1b042f18133092211a4a75926f27c6072c5eb8763069e17421f3d68316b62d7c5a9860f0d3e43821f2cacf15462b1c1eec57302710e8626a8a8a873f1b6436d909086fb120c1f48c112daa0ddc0188a690b050d063cc9266861327b42858308865f0cbc27f850513a10cbe58c850b139d0c2627f89ea837b3f2c3078a9c82eb52249ac861527b904e68e9882d0f0a501c847961082671b042bf8013006a08dc099813902ea0d0c6918b8f189a151457641758afe05d209cc035046e0f7424881330d82009c0de8aef06860cbc5ca8a4102721a9428286c31a3620b43f98308865f00d411b81bd15de0d0c24891d3105a1fcc1cf8a09061308dc2c3837718861b04184848311da4dbc69b83b30396179c46541bd826600d411b83dd09221b040138175037a2e5452083d31e1a1414a798d1b1a6253846bf41bd806a08dc8e98fcb105a1fcc2c382e306ee0df49b78a0882eb1b040138bc723a620b43c2817482732e5479283d2826700d4a7286c1004e08dc16e8bad068e184c1a186c30a2220b44ef87f31dca10242c34035830e04cc0d78c4f14721b040138d2b006a474c41a87970272292485f898703e257ac50041af830e04cc09c851113a504e60c381330d82009c09c8fcb1af61a8c0d78f1c827300d43608027030e433434f8133030e2c3c263832f217e23bc0918138806b1b040c38133115a00d20d7c6d115e904ce3608027035e272457c81bd068204cc85f81af1f962af455392f903e20e820dec6c1004e06bc0c389c9219a183c30581bc84471a5c3c8879304461fba1a0c1af0682)) (q (ReplayFast.packedGroup 6 0x1ad410b8245066e04e49b884a5093e1a3c24381a702ba254c4808fa51c1619240c9922303ea5d6c14841f5a2a20aec406904905f506161bd818483274dc415d855d29ee37cc17b838e82bb12949b88347166e5e8491185d30c2a25741bd815d030b3af4486415d83d6412422b8f8b1292269c429896282730c9416f800522a2175c10b8245066e0aec35a815d02723dc44a986f521de24042988e0b03ea112c1b882f30c92174c0c2819300b608ea179c2bb07f2064a0fac1f524120bcc77b4139a2a20cdc35a834702720d141ea8072868b5e84735837707320ca49508411244600841bd83450ba63abc328966511c2068411d43458d1e15ccb6a8993131e203c49a4139868e0cdc15d855503ea157480795b10732482477b88e102724974a3c8345089201ca1a2c5c92bbe26641bd89930c324bcc4a64337832a0cce1a3826b89b20f8a10bcf0125a1064eaef8193056a113c262893a83eb39e41d18554832f083c0af817f126612f4b644193996a114c1df8e50800b001406380c9068a00ac0aa801d010a00b412b80bd0122024c10582df10c238c477f8de910fa21fc19b888082bb02f4063820b01920d140158155003a04ec1b88860800b0b7400240b9841e065426c80b90f620d1c29b81932c523e3c79f815d1fdd02e60ca84d9068e0d22002c197000a4a54a2784a4800b065c16f84a506664dc487c826b042e0c9405c800503ea0e4c766849f0d161a3ca9784870cc2199c0aa85ff078a103c89086f8878b14dc1a383d500e626b480b8e7304c641a20fad6d12aee4a240fa815504ae0f141efc6b30fa90f161a383d500e60e564d68456866709ac0cb8217064a02e400282df094a4dc480485d10d8a0ccc1c9849f090e33440aa83c528aa21bc1ea8537068e0e521e2cfd512b219ba199c4a520124dc4b689289034e095c252820f19c60ccca0b83c4872b01cc5d04333ad96135c210426b832e085c19280b9000a33e4199846708d20e54b68928904ae0b7c76b849f26e2069c36286670d1e585c7238db104d6112c17dc15f047509ae1a383d500e60bec135903887ab0d1c1bd84c50dd90e5616f84a4866702e40cb8cf908b6085ca7b900f0aba030c06280ff04b20b7c9b8833327f227bc1c7ce79167a338c22482fb9c7a09ae498892b07aa24e20fac6432be5065e10b8197131a021c07e944f0729065e4c682df042e0c9405c800508b60b440cb935d08d24d1c82588e125d207741fa85d10cde37cc0fa86c50c5e3dc41ef419788b60c941cc862b08c639e443885ef05f63dc4225826b0dea0dc41c7891b1226244448b8197123d116e9ca83b91f5a329222bd0171ce6097c81d421785be085c00281950172115c1cc832902aa513c0fa820f06e224a20fad35d08d24d1c82588e104da4ba420e94f70cde07d41f4865488af001416f8217093e121c0aa8195068e1364a2783e392520dee782816d02c2385a1a4c20f0a6e3d9a10bc2df094a2b4c56a84bb125104ce0b0816d1c3d02e616e80050172513c2f082df042e04ca194c01f157d085e2f08ed70649073680c8e7504c641aa099c8dd04ae186a05cc00505be0b742528325131a12942f094ab0d8e1a2c344869d0692091415d85e110e23a6c22d832909b2577c4cc81ff05a604cc3e74005864a00142ed82dd26f902ae0609312800b0b7410b856d0156402405c8325267a1b14002898d05a215b434a837b069a073469c90f929ee07d42aa437b87c63c1c85a837a800b513c7dc839707223da4a0b8004842f0b7405580b905be0c9410b944f0576116c1a3864b08da115c26884c515f5115e039845688db2ff44cc4217a012513c1cb8391282e00142c78ed6800b4dc415d857f068e127c6798cd1090e083c2388537042e05540d3800500e62e840c9446b81864aea055c2dd0155118e1a3846287eb326c73c86c50e0502ae16f80b9064a02ac2cc84a50bb60d1c15d83f52d9a3eb422d84639cd601cc2688b4e88b7192c1a387ff09b2115e836901b04c639da1fac3250b32176c15d83470d8a02ac16885970e061a3cb5383f512ba38ba1fac64b068e1ffc26c906d2036097481f43958aaa15748079395247502e616f80b882bf05fc03d81652e0221ccb8140b982be0c9435982fb05ba02e20c9c975121e0e540c98954817352ac2ed80ab01720b56252898c81730aec62586b31ee212941fa8b1f018623840438371131e157422680b92bbe24a465a82d5132a12dc4d142d5856a37149c1415f864a52ac35985890b1e057c16a805f1ed257949b0813a82bf0c9435982fb02bd11561e18e5688a717748054371abbe3bfc63581f11d65057ea5585db02be0dc4359858f1ee21bd4a27840f1896115c2ae81eb08aa577c229892d096e24ba1fac6b307ea200a22bd4ab0b1e176c0af83710d663dc437a944f081e312c1c8855d03d6115422b845312bd115e671845708b6250c123896888b70ad4319892a88af253412389bc88ab0aec224845316c22f4461c95bf140e30fc1238c2088a7114ca3f8793154a2b749db8a8a88a728ac6738b8517ea1fac664444980f6338c4668448889f0ad458944499bf60584b7e4371a956176c2c785890d66263410782bb289e15fc7dc839707222df434a80a919a21bd410b8005089e0dc448c890f084312f448a415fa956163ca2785db081e1acc2108f710dea) (q (ReplayFast.packedGroup 6 0x133c72180fb01f2408c7e98289050640dc810944b0bf60fec89d92a5120e400c7969715044a3bba267c0cf205e13fc81180ff099d13fe1b58289050640dc810944b07f620a2267c01b206210a426580db018a134438987c5099d13467e9803b09964eb2067c01b206210a426580cf0f821efc38787b309a2408c07a80ff01f63b6c7e98e4300764eb2268c01b20620a1c81484d109e301b481544d19212138c273906f1f65033e265801b2062036c22c83ff07fa3b6c81580f520460a242684001803640c481984cb00023b6c07880f501e6390c81184f101de135c81b9035205e033c0c2902a89e3390c7e9801b2062132c06d816f09cb01943e087bd0e1e018c001807c89af132c00d903101de40dc81a85b3270d000600d9031206610a426580db018a02240008f7300ce074c39087bd099f1164201933120550006044801b206240cc21480db018a030c05e80011fa603e491e8e43204601942679203029e3eccbc2902889a340dc0679034899f132c00d903101b61ef422c80ef2b12100c81b80cf20550c66721803b003640c426583188003022400d9031206610a426584cf00c6000492e8319205d133e265801b2062036c3de845907fe133692e902e8997006c81880c507920f0c81584bfa66240b21cecf2d044f06dc81741038bf62054bcb8ebb288503de1b2944b07e60e7481085e90b1e4e74801401b81b603dc07e8edb1c8600ec00d9037044e040c238807c8207006c81b80fd1c8611c408144bba69a3eca246c197206911c61e683c7205640d4067902c820704047e9848d020506de0d694271f65040e08180f71db603f4721801b206e089c8f787110eb204047e98dcf1ba257b41fd844d0cc22b8423886110a86495c0db9404896747f47d94499a6be3eca113c0fd1c8604040b78fd28037006c815810320460a2407e8e4300ca03dc76d803b011204047e980db079a4eb43858227206610dc0e48720844f03f407b8edb02023f4c00d902b1c8600ec1e693ad0e1a1c5c1138fb3035a026a113c70b0206408c14480fd1c86019407b8edb011204047e980db044e3fcc3909029038a08a6bc28f72844f030406180bd086a10c4816902f286a13d478486428037040c811828901fa390c03280f71db600ec04481011fa6036c6f5902d086a0f1c9d6870b1fe61c8481481c9038607148198fb31ee62f5407e81010036063cb18401b822e03f408080c1017a3b7c182830d1f4248241148227003613cc7ce44979dea3cb2246c1c3038a3ecc98a8f7289173f4c721816302d249a479642698f7a1d4c073854f04060ad4711419187d20cf40c88615161a180c28982691036478cb0843218d6e0c8223fc1e72c810646355833d0dca21343c296110322208a23eccdb030d09ae1358dfc80df3f7c037447b8d521864a9344498d5e1a9c5e740b9889202e223cc6970baa0bdc56891d488c7129c231446da1364f2c84c83191dcd118e1df91e90f561f4c270445789ea5aba229d58f0139113e04692bc8897112c1e383c31c69112e7fd83cf1c6511261e783c72149108631283d88833139c3f1440f835a3b9a1fcc137066e127a1fad19b2d290f8e35a953085db1aac17695e710350f56b4786e6878b0ce455243a3a21a0eac0434395832a2b94571839515aa065476e86c3108620cc415880121b20e8c1e2833915750f165f98ac915a90e8e61f833917e10e5656e862315bd09160138245071f0c7c1b8437b8576408a1b9c33d21a10dc61918004869318249e14345a3b256ea19bc68b26e50cce8b18ac4865f38fc1e783c31c750bee07c930e85ef1b0c8e986a119d50b565238a7282eb0b5404b86710cd247d42228d490b22164ca20836507e62dfc0ba82f7270e14b44c897b305c60b7479c8fbb18ae3f9c4258e6682eb13d40ba855885ef453c2ac42d585aa0bcea6395392a410b5621c92c7288215b4bb0937105c64cf2148c2910a361acc01342d1a4b6443c337429185220d941b985910bb6009a148c3f32ab6111437b426f99d233dc3118cee84d7056c48e89af03e631da122d117004d08ee18f936282cf05940b38e36842f49747d69009083107d6201910904dd065e2d993d08327207c6b14185884a0ff48b0416b8f3224220b0c7350f4a12c42199771119d057e020807d2e8203947eb415782ae057c0b0825d0bba12ac70841619c7612ac707415f91ea098c1308f6c82bb3bfc0ae816102d638320aeceff1be237d20abc45309563dbc76c8e1282ab3e2c756413999365e84438400585ba001205cce6d078639c2002c325000a1ad436382d1000a0c942eb82df0d6a04e44ac85af07ca1a540aa81572ae602e404380850186516a05cc98d26e2129405c837707aa05720abd15511d253a20aac325000a1ad409c85af0d2a0b7c1f285bb12b2175c10b824502aa12940ab915511d250a20abc37726e2055c0aecf91065e24d20abc34712ba0dea0aac1551ee245547ce93b082ab0d1c0aa833307aa01cc73583292542488c010825301a623840d0818482ab0d1c2aa9797110e0e6473c826a82730c9400282df02720554a2782d482ab175c8a886b502ba58a4780815502ae046c27c801f250644cc24f80b9254239e20aed15102ba06548a882bb032d057610782bb068e26349b880b902ba057c039415d8a6e0dec1ca413985be0c9400285d722a2) (ReplayFast.packedGroup 6 0x3e472184cb003640c420191ef018203e472180010d221a34036c15b1de2355a01fc4e3121240ba008d3131f65000e11882768003041c815806d1c86004476d80f31fa605bc00d90310a9e03d481180650002132c06d80c1017a06dc816842700f240dc144865901de0c2cbbb87bd1ee6000c01e803f1fe61c8476f8f2d200640a40e1810f061a3ecc9048faf09e6047a03cc01b206206dc816842700223b6c0368e4301e63f4c07a90230002132c03c93ad000608040fa9028840305bc03281c71fe609a203cc01b2062004476d806d1c8603cc7e9816f0a9e03d4811800101b61c443ac81f500f240a20fac0c50dde157411641b789e2041e0368e4300223b6c0798fd302de006c818854f01ea408c00084cb00c6057c38987c5030a135c81740f7899647ba008c01100da390c26580f723dd040e212902e81ef01b472180c102b6355c0b6849680230fec000801b20620ffc817840320560d9405e80c5018603dc7e98e8d204601b40088e4281ef01b4721803b0002132c00d90310a9e4eb40b7870d0e221c4c38b87590f8a45dc7d981032056041c1fd83ff01ed041e265801b2062036c0608907013a11647968425044d040e0368e430076132c9d687130f8a1c3438b801b2062153c00080c108064a440c28907073902ee0db8f2c80db0004265801b2062036c06080f101f23b6c7e9854f00da40ac20180bb036606b47968fb3036e047c81784e3084a0d0448440bb81e23b6c00d903100da40ac20180bb205a03ec81184cb25221c7c3e291a7019f123481b406d817601b481640bb81e23b6c04480f91fa603ec8118001003640c406d81032056033c1fd83ff205e0d94b79845709c63ecc0d681c3017647140cd8f2d020e04347b981732f3502ee213806b0a9e1d2c3a387410f8a02ec3a9922905620802067c01b2062109c07c8fd301e23b6c00084cb01823fc43e087bf0f521ecc38b89071e5a033c00483a909563dcc0b98ef4819f03c476d80f91fa6241c79680db0182027406781cf835a138c0a7c11f1f65040e07c8fd301e23b6c265801b2062100c0238ff10f821ea43cf969f040a26d47b9848f1c363cb207bd6f5205d033e06d80c1120e0274710839c8107163c5ea406381e63f4c07a902301e2390c00d9031205a109c03584cb01b603140618041206a4c8403e859b0e161c4c38787990f8a018c32b8659206e49fc32790290bd2071cbd28ea3204217ec8174063803640c40798fd301ea408c213806b0996036cb5d845f205e150c14c8fb30116070c7f980cd1b8240a481b81032041000600d90312066151c0004011ab124c2c5ea4001a066000481680111db6018c7e980f901060c64817408381f2390c041801b206210a426580db019e11643df87171051033e07f902301f2390c044806b003640c421484cb01b6031406083fb080608a4815902106ca0a0c1f985e9019e1dc48d787750e1e1c8ca1d9201039e3dcc0ad8fb3022e054a067c365273a400c985958880c7020c044806b003640c421484cb01b603140e4814f00c61c9439187bd019e46bc22c8e4307f60ffc20180fb205e40ac811805501ee40d20a7c083003640c421484cb029e390c07d9023050640840fa87c10f7e1ea43d9871704fe40bc1af83ff2d361d9c1eb84b107e33ecc27181a91ee509fe00d9031018617ec11492a504fe400a114c3fb0806512c1b2902a83eb132c00d903101b6116422f83fb07fe195c81a84cf205d053e0e480830c2a006c81884290996036c0628dcf1ba2033c3e087e508b20fec1ff8405080e100c817902b06ca5104a2584e3051a148c29086a92805033e01d84cb0e1e4eb2041c06b003640c421484cb01b640dc067902301fe03ec7e98e43029e40bc1af83ff08b2020c3e087bf07e21ecc210414fa06e033c81180fb1c8603fc7e9806b0996006c81880c1029e07d486f87c10e1e48040ad822902c507d6067902301fe3f4c0e480fb1c86006c81884290996036c062861f0c4207d481583f10f821f9422c852307f6138ca2043f1899603043d4870f11f248047b9815b045305a424b414f9c8600ec7e98089003640c426580630e164eb2067c08900d6006c81884290996036c14480ef0f7a1c840a7920303a640a41148fb280230004816806b2066132c00d903101ea03cc8118fd3002240bc04780cf206e0a2432c837e819f40bc1af80f31fa603d481180f11c8601ac00d9031206610a426580db0c2a033c815941707f6116404187bf050e1ecc814965d267e3eca067c041030a0ff43e087bf0106098c3cf87b305060e1c25a8ea2802303cc7e981c901ea408c035801b206210a426580db019e116422f80ef07f6195c81a9037099e40841418dc100221ea41f844cfa89634cc2d89438802303d4811806b01b60314008835b0e4640ac8d7805b01ed0fc6265801b206203d481180ef206e10a406d845907f6352422f865701e63f4c0e480f11c86031406083a9106212c42cd8f731a66194c81086df24421f9c29184e32c2e0fc434a80330d760562067c0f31fa603c4721806b003640c421484cb01b61ef426884e52406056c0b196311f6500068198001019e40bc2678edb09a303c407a902305120a0c81b90211cfe2f52267d0330002033c81784cf0e321c7c38787c509ae408c07f80fb09a2390a267d0330002033c817836b017a))))) (q (q (q (ReplayFast.packedGroup 6 0x26340839031258614dc27180111c865d043858799121240bc22195e32bee14fa050c0a1206504669618e42821b15249de93ac8143445c36080292056006c0088001131a04347e985490142118c8a8902d076e0ee4365802301aa1adc886945c821b02048ed8e431ee60f342548ad4814300a4815801100021524231902d24ba40bc1ae842f0142390c02083cd01ca01f43d8870b09c61e6479883d720620fec94640a180362634014902b02e644047b9903109520f2456a40298002017c050902d021a40cc2538028821b006c9b4898d014240b4083903107862b5407784ab1ee605c4a5f8fe0820f445c21e96412bc6079c5f440838bca178c333808281e7017c000910c81e31634bb7402995aa0f1c01440a180be006c90e80a1201215acaf286b526d10286050805f243a0d8c1cd8001126e11f48bc97570bae1754276837a81430d8c06583b28037004400d903101e6028407840d18952041a050c0a1205a03441b1801b2062151c083d2852065034607a8e43003640c4050902d20564e2c06880ff80225d0438987c5030a133207ac001258503ce00083c9079e40ac721805f221903c609b89768143006c81883c315aa04dc05040ef895602840b98f7281a3153c2a38fd32066111c88e406d8022480438887130eb21f1403684a7095640cc7b991db1fa6153c8bb8ff11f660ffc22b902e80db004490087110fa61c2c39a807909ba40bc2a785471fa640cc8ed845700da3dca05dc7b9008e100c0e540aba386106a050c4a7095640cc66f8f72813f100c02bc73b1db5006e000801b00ae40ac94695f3206640b41df84a715a9015e00d8001251a40b402f80112aee11acaf98fa3206640bc25393811db601e4014d10d1c85006e1c1801b21ee40b200dc383005240ac9c5801a8053015c7e9848f002210441c8902f06be00a404f8e43078e065442b847f2065027e0b9872680f30f1c03c4029882240bc216841700523b6c1c880571fa601ac1fd848f00023dcc255809f01420f1c4608e4281433f4c7b98011000204bc0c6925f2622400c81192a50e321c5439c8ff3216212ec814409f89560d7c008819510ae5a6c91390330f56138c21e853d226a078c036d0b11f65015e0088057082e10441c88edb205e01b404081711c863dcc04ec3c7095601e6916920080db004400087271c860f1c109819503ae07744c08e01133a40ca02bc01120564e2c88f873d23b640cc7d98f7309524f948f4401ba1ee40b41df8ad50956129c7b9903303ce562a008c00102b6006c7e9801100ae390a031c00124a1015e9288d56808b038cbba809c8077100c3d1401b82de390c008c15b0007021c000c0c1000200ec0228edb01e2015c0228edb01e2390c07a9023002240cc01d8fd3003640c426580db00c6000c810406380ca07242a58429011a0a0c910837f0eb20342001c0010186000a02bc15b058e122a022c011206600ec7e9801b2062152c21484cb01b6015c22c87bf0e2e02840318f2d00763f4c02280c1035a053a02bc01b2062100c02b902a80c7006c8188011206600ec7e9854b0852132c06d8043036600fc81580572b26027202bc045003640c406283fb07fe5104817403b80ae1c6406080c3018a37cc76d80f91c8600ec022801b2062036c98083ad013e40ac81783fb2881015e02b8f2d0182030c0628df31db603e472184cb0e1e05b4900405780020b6c07c80ff17a9011600880010d2613e40558000807f100cac9929080230004265801b2062036c0368fd302c6011481580111c8601e40af80410e161c3438887410e2e1d6401f8fb300ae4a440fd81fd1db6150c07a86432046138c1a8819b2052043408c4057808a40ac265801b00da004403c8e4302be1c4c3e287110eb200047e981632062036c05d8edb01ea408c02b86430a8603bc101903706a21d24814405781763b6c0368fd3007e3ecc0d58f2d00ae0004022902b002201e403184cb0036390c0af870b0f3240c405e84e3121240bc1b58f18807f011481584cb003601b400880791c86057c3858799000240c4060811d22e247f401f40bb808a40ac265801b00da004403c8e4302be1c2c3cc8fd3000240c406081ad01763ecc817811d22e2138c484401180da3f4c00080c101e23b6c00880452056006c81880f11db6100c07d9023000201b47e9816309964a4438a871f0e821f148d3903701e60c1491f87491ee63b4c7d940f381f601b426590231fa6486c814404581e6390c0788edb000201b47e980c1008a00460d68010808b041c0798e4301e23b6c000806d1fa6058c00d9031251e1d6c3e28165008a0d8c1b2902d205e0ffc7f84165803640c4083806d1fa600040b1854f01e6390c07892a31db5058e0e381c5205204661828f72808b03c476d80010d1a1a4c05e80450086400c79681132381041e0368fd300021a4434680c102b605947788f7281e701b47e9801b206203140798f73020e12fa05dc1b30175041e255883681ef349c7d940f38002030408c82c702b101e603680010d221a34060815b1de2058a036c0010d221a3406080f91c8601b403c902b017a03140618e8d204603046f98edb01f2390c000868d0d26132c00d903124021c2c3b680f707f60ffc817836508ae556c7d985e9108a06c4796811300be00dc7d7823120064e748104079818a030c0608df31db6) (ReplayFast.packedGroup 6 0xf3403e870b0f4a47a4077402980525d840788398823b48b403e4029846a006c030858f005211a41cc92fb2512235a014c58f222200a201dc03b1c8600440fa884480770464818902b079240c4815801100363cb400ad2910e321cc4071849524fa005401d411382263eca022c42708060ef4022411980024c3a08ac08900363cb400880010212074c8ca961b05021cdc1818717120e3f4a089c70d0e2e006c79681b10135044678a902c821b006c79681090366010c0088125263d03d600d8f2d0356042c00880f524fa390c083902a819b00047d1843900363cb43a29255019a408c74b829b0e99033600d8f2d0216070c3a2819b09c600047d1810d206e0044068902905420334816836b22764ecc2b992e2819b070c045806b086a0332086c011053a0aa481180d12051041e1b280551c4903d600d8f2d0386372481880e52d321cbc819902b260643e481684e3078e349a079c1c300363cb40858f7301e6390c0728ff50e5e1d14815819b09c643e2079c1eb003606247b98f2d02160044393902b24fa1cb439a970d01df5e7481640d181d648c2055c1090962088446740a1a3d255ac93e409f8ce2443c2c9409980363cb400881e703ba078c7b98fd31f6606ac6f2406da3863b6a02ed741240e061202bce432e821c348c08f84808302ac647401b803601747b9804123b61572020c057205a01b421d80410132127434586931201026602e8f7300da40ac70d8e43079a0262020c057205a10ec1d9870d0f3a1c2c02b902d087601747b9806d20560044000802306b20dac1b6902f093a386c88c8e431fa601941e680e5206a010439d847524ee3b6c3309023080209ec81b8289186607b499a404180da40ac02e8f730036127470d8e4300820f341fd935d070e15fc8894081a62a3eca02ec057205a004402e8033022604540888fb30102027c0509031044e0474385873501a242c2050c09f1c86017402b902d00da40ac097842b0b8640da04fc05d000204b48e54081822a044c0198057205a01b481583c904510176036902b000201741e6811880bb01747d98081013e03d4721409f9fa601b4815801b0a860044000807f0e221d640a7408180da40ac00d800101de40cc2a99031013e02047218231014103be02e8fb300220004a2491350e2202648f88e4281330044083405da60e37bc81981d3095204f4036902b0036150c00880011fa64b0c721818d008201fc086870b0e221cd43e9814709ba0b9c24784910276069c74c805d006901fe02093ac80af01b4815801b0a8600441df807f091e127408a80571ee612acb7187d10f4a1cd40b0969b216240cc259902e80af006c03f806d093a04549c5848f20560d6c1df8543002200048ed81a91fa63ecc42b90332f3605cc721804101ca01f438687110f3a1d64102917707f6015a03fc001014201b481583bf00fe3dcc2558ad480ff01fc036809901e6107a03fc06d20560efc00880010e763b6c03f902f080203bc7b98e1b1c8609ec90080790e16129c3cc91db206638847e981e7039d03be03f902f085a000439d8edb00da40ac20083bf002212ac95892270f56138c89a90b112fe3eca03fc0010e763b6c03f9031074a006c2a1801101e63dcc25580ef0812154c7e9815f2e623eca0afd2c122ed03ce036902b077e004470d8e4324021c2c3d291e920665a5c0d640ef80da40ac1df801b0a86004425592b10f5644d43f390b11f6604448fe903303a6084c290407f80da40ac1df801b0a860004213809f01c604bc22c8e430f8201fc3d4969f1ee501b600d85430022057c816806d2062488c76d80ef205e058c0798e43240201e438884a709561d648198f730aa6079c7e991770931058e0af902d00da40c41e3820081df01b4818815f205a45cc72183c700da40c48b98e4306ca10449118edb02be40b400892010e221d643e980ef091e59c2077c01b0a860044b7184dd1ee6129c08791db206647f40fd406d82be40b40088001084e0f0c03687c10f7a1c3c077902f02c63b6c9008e4300fe472c0be8f731fa612ac0e2814282c7105439d406d82be40b403681630786109c00d854302ca390c074845907f659c20fdcfb322ee3f4a0b2c44d003600048e5817d0ab9058e1e1842700020d9481780ef0f8207ec00d854301d208b40b1845881df0f0c00887a90e1e5a6c0778e43020f48040b2406d800201b41b28383205e4cb476d83ff046209a4721406d891e40b41e18011000209a4721810701d20f0c213801b0a8608b422c8edb07f601b2134d02d078603bc56a415f82be03cc721415f82be37ac818415f82be3b6c1b1823107fe44ac817423180220f3c8f7422da44640c4000873b0036150c07483cf020508a68189035044f10ec1da421389c6069a083c7c10e1e041a097c01b0a8600440974201a2e6390a0fdd30f1c85040e1fd8415020611620fad031079e390a0e5c1c51bca12ac0a18752836f40dc1449022835b3ecc00d854300220f3490087110eb245dc8ed8fd282e3480406e92ce82db1d4c156820282cb057c76d411d9c860044900811c82c70ffc76d41438f4a1cd41d480150285057e0009178825f5d0438987c5025d053e8bb80a0825f027c8b0411d9db657b48d8976e813f00041fd809e820f4804050d1791db500a62f390348037006c9b480292056006c00091170142)) (q (ReplayFast.packedGroup 6 0x44000807720420a34147821b205240dc026925910da1d6404980910a863adc0fe407780763dcc04b90230502026c815800b00363cb4008809500ee40dc14a902903ca20e481680a100363cb40d9806c80ef00a4817800b085e006c796807710da077c2a18fb30356106204bc001050e0a0c1449029204240dc04a92588077006c796931f0076390c086806c807744d438887390eae02bc140801b1e5a026c815804b00160724008800100ea01f4a0a90350876019423b854304060ab401d40658cce19840db403ba5b6408a005c029205e002c216902d0862033a012c01b1e5a12540f58029205e00447b98189021249840778eda801740cc0058025015640c2012c0bb206e002c2388e43004a45cc8154025817640dc00583bf091a40b2005c0bb206e009481481c7206600a4817808f00363cb4000800b1c8600f407293ad00ca1c4414687591caa00ec04c81e31db6153c7d9903103561cbc911902a801702ec81b8025205240cc00080d100160334143828d2046395404b97cf2069025e00d8f2d206602ec81b8001004a40a4068800b019a0a3472a81e31f6606ac08581e71ee6071c00890310a9e1dbc0e58096801740cc014902f00363cb4033800b00d63dcc81680ed20624c0c815849507fa03c2076c06b205a006c796930321ee40aca2684951191034681981eb003603b406f80eb20623b6c811809100ee079c38e40cd817640dc0129029038e00a4817808f00021c843a9803b23523b6a01dc1c700363cb400881b300760344906902280cb019407a40bb81763b6c00d8f2d01be0334815802520520a540e39033005240bc0479303205a01ac3918717227102ee066902b206602ec05580f281eb45ec9d640bb819a40ac0129029052a40cc981902d00d602ec079d223206102ee014902f011e0004076854f01765c2a066c02520520a540e38029205e023c00d8f2d0022125403f8e43019a002c077806c81e300a4817835d00363cb40258011070a1e6c3d087990e660f5c09384e3035606a47d940ef8802381a066c029205e023c0129029038e0a5403f8e4300363cb48e18edb01be1004ba4872280ff01941e680e522f601fa012d033005240bc00d8f2d000207a405b843d1d124084066902b009612541ae80251c8601941e680e500fe1c2c386870f0f321e741c284011db602446769037089e436c0e181c507e1009600d8f2d019a40ac24a9033005240bc0088001004a40dc7138ced1db6024c2008e0702163eca012c01b1e5a0334815804b206607a400080b7087a3a2481081eb005240bc147802519ca024c0488fb316da3b6c42a840123410096014902f204217b4815801b1e5a408c92d900304364e7490b87771db61edc01283fb1c39033605b809b840202dc04d83c71bd640b204dc01b1e5a00f405b93ad0e1a1c5c9118edb0366026a05bc029205e006c7968011000240c401d80ed0a9e3b6c05b8e43007a01741e793ad20561c4c05dc05b0f8a040c05240b7807601b2055c3c90786025e8159303205900ee00d8f2d036600ea02bc79d0f660ff4484838709c615fc0ca8536809f27f429b4043919e12c439f87af256100a600d8f2d00863b6c04b84152056104c81880291f66042c00080a300363cb4008804f00ad025e0218edb0002029a014c0f1012e40c40218edb07a2470c72180e90051025e0218edb082636c2021c01b1e5a010c04b8fd301be06cc077803b206602ac7d984f521f240ac24a96971ee6145c2a182988157025c7e980ef2066006c79681b30076042c0e180f303ce02ac3988dc701ea40ac3aa90f90e863b12055c7570199025e00880ab1c86497481683c72402044c05583d1012e40cc27a911f07a202ac04b903309ea390c92e902d078e110c06e801b1e5a40c401d81b92d2e447407b8f72815702ac1b590f701560464815844100363cb4818803b080606c47d991271ee603c4071842909520452055c01b205a02dc815810720620f0c05540b7a05a000c7b984ab00363cb424a83bf017640b41ad801b1e5a12540f580430022373c6e884ab01fe045ca2980b710c9045e24a80430f4e1eac3ce87d3070a1374284840b22b903fe8fb913723d102ae816801b1e5a0044818803b01c606c40dc8fb3224e3dcc07b80ff2066151c05540ff89ea110c88e40f780363cb40088543015603c681984f50ea102ae255842703a6058405587bd0fa2117c22c84e10c223f2a001c177000503be1e8809700363cb400880df039206cc2a4803b03fa041c3ab902b0f5247a492e902c812f390c06e8029a05e006c7968e43007a0194008802920620f3c2a3842900fa5ddc38587110f4a1f4c0778097205647a407f902c81df1f843d284290a8e40bc00d8f2d00221104222902d206e129cad9859f0c3a3b2c26e84e10c3e1b0c28f83610926480c2774097805240c42a38e43079e10a4008801b1e5a00f403e87130f8a11641fd870b0e6a47dc7b987110fa6025c03280012882138c9b880ef01b20a049018fb3022e0e64aab925d1f3240b40c384a709c103be00d8f2d03b2077c07b8fd28053390c0008439005211cc00d8f2d007a004400083fb0826104476d902b079a05c40d981b11fa64c947d940299c86004401483fb0826104476d902b079a47ba014ce430036000407790f926e200a425740ef80363cb401e80112056) (q (ReplayFast.packedGroup 6 0x1f72025cad5009633da03bd4c72a7215bc2cb406d85e63e4a02ad2e900a9019606480cb0ca9015602a866f11c2010e0c396cd2996195c0328043064901960c3804304b22f5202ad4cb004e012600189b9036a082a001c56d000611a402480550c624fe4032826d083a0fa4924934680cb0124001856d0b2e016e926906480ab0124001856d08d251ec8a74049a6ba000e036823f00da149c032856d2ea2165c1cb80770cde000c11994c880070194791856d0c620ee40368527030e00841458b390b2e015403b804900b6017c0119751020a0bd4001855880ef01b42b6859700b6017c02a852700ca3c8c0c38b3900420a2c2c9801f0c620ee4330969500ee012417a8a7b034101de2b685970b26067c330969500da017c02a852700ca3c8c0c380210516007c31883b90aa64c1403b869309f101de13b82e511c205e40ab8b1480db01b487f969d221901b603685db00ee2b5457184c700da176c03b975115c6061c11e8929026a573a024c049058501de0328f2300da01e42aa866100ee15b431883b90102067c03e4081877256aca0f839b010101e603b806d00ca3c8c2b686310772154c0ee93f91cf215042c7887705be4dc412d407780da01942ab855d0cc201e40f4807680f30194791806d0aba1984b4a93f326b611bc2ab85db0ada18c41dc9751052201e41f7852d01b209d4040858f0736061c09a93711dea3b8c0ab89a4810315b403ec59705ba085203cc6612d2a15b40cf85410b2e034c89e40778ada18c4b4a947d1d1101b699e817527110196032856d045d01960ba856d0c0a4d6c33193cd2679018e579862315e1001e8428fbb1fce413482f80071dcd017655b8b4706722b3202bc22504f255049f0404da2e6027a025cc45200a2fda024ca5f074e28b2021c04322ce362c4df84c515c1010e9c786b880831a8451985a680775a2473440298bb652aa00dc617056a197200cc33b2a5900465ed908480171a84224400383c6115c230935a8003002c7e98001003640c40088003206607749354011807640ac00c83cd1c85000e00180410766008c00c8e4300163f4c00880292402492c76d4029805240bc2178043000601041d98033007640ac1ae800b1fa61c2c3cc83d70ece138cb268fb28087000c02083b3004600ec8158029205e00041fd8401014a3b6a00dc029205e00ec815835d00363cb400c8e43007a004407483cb2e8201741fe94850e161c342a1857f0f32015c0ca8909288a40ca020c03b205600647218003005240bc008843b088e40c481983cb2e82017456a870b0a2a05aa01dc0191c86000c1b18deb076640c4211844720660f3c2a380488033046400d8f2d205600a4817801920620ff424a83c90082006c2524019a2e6000c21d800b1fa600647b981d902ee4aa200cd02b00024674801806d00363cb40848067092a00a4817835d0096023c008804300760062021c029205e0d74200801b1e5a1254025804304720e22021c01b1e5a042424a804b00221e8401dc7330251000e026803b205a002c7e98029205e006c7968011008640c4001820d1c86316c01e80e90239000e0058fd30076150c0018043206200a4817902d085a390c62d80488087013401d902d00163f4c014902f00363cb400880630a86010c0bb8e4300f20f1c76d969b24461eac81587d3275d018e026800b1fa600ec014902f205a0d7c00d8f2d002200041068e43007a01e41e38edb2d3602c491187ab0f3a40ac3e989b5092a0fec26f94d5035d01360058fd3007607640008211205a129c819800b1fa600ec014902f085a150c2a99031078601240018e428093002c7e98029205e006c7968011007a03a402e807d20561c4c3e2845907f60ffc8c18eda8087002c0318fd2807740b47b984ab007600a4817902d00861cdc3d98e2109c6012481984e71f66002c7e981d7034901268168029205e3dcc01d80652d36002c7e9910b078640c2021c029205e40b47b9803b06be10b4021801b1e5a0424035808f002200040a288cf21625d1417390331f6640a48ce9003009201341ec87b50dfa086c9c99020809b00040498ced00520132032c01b1e5a0424014902f06be10b400880010f4e1eac3d9913507b2051446790b12e8a0b9c8198fb32052024c676804da726504a021cf73205a00a4817801b1e5a0044721803d00860134032969a809b390c1e3902c80873dcc255902c8077006c7968f73021200a4817902d085a002c7e9801100020fec01d9031009a40ac2008edb1c3a5054021807f206501963d587af226a1c4c755961a809b3dcc01d903107f640b40058fd30002013476d80771c8601fc81981d300ca0384988902280ff154caf9406580ee390c255801b1e5a0424014902f085a01ac04780110002586c8ca8739206a4c44032902308ea066421f903680ef00a4817801101390136079803b87f600a4817800b1fa60ffc1fe8edb230640aa005c00b016d009620086fa8017006c7968029205e002c04d902b009a3ecc047842f039200ec03f8e43262a0092026c10b0356139c6e39025238900ee000803b009a390c08884a70015013604d8075009900ee04d803b009b390c81581eb00363cb4008818f092a0f342528970807700ec7b9801b1e5a01340858080809b00ec7b980972046443c80180b3015e026c815800b039200a4817801b1e5a) (ReplayFast.packedGroup 6 0x1fcc2c185870abe08dc01a8383026e02847bc84c71375015604f86db012e158c055869f23a64f9c872882d106608dc1bb8707006a4e2c02a81bd1485015601493470a26015442440ab813e00a4360819311da0a5a052c27d00062aca04bc09f0052029440f8c371436025c053c003148502969b8938b026e0ae428882b707222aca050c6db0026439419688691af9027e04f83090d82076c9b8409f84563594261934a813b55bc570409b813624348768926813707e456189c48037182400d40999336141448a4097856a0d22040c68b071e1b2a03fc3912e363a4c252407d820201fa03cc57710b1003e31f800e80db1a4c10e4065821e0caa031c06114490116023804480b7435c2ae85571fc243fc5f4801f03ce056202cd5eb22be455a02bc2bb20a9014e66b8cf717ee28b462281f707a9012e2ea897880930aec839402980523d1a01fc0e3007d00a60ce852b005213ec27b81d70d161f52014c52b005253a401340298a561114014804901820f7c01340499d9214ac1818149218e5b0a014c52b2cf6009a008c3fb035d000e00885db004e018c001804b0022176c2ea83da800700442ed804900964fb400185d5167254cc5a38cd90aca01f4aae86230b4a2c1c3fe869b0fdd004602b80290092014c27b852b005201240298057002200ccb6a40118052015c024805309ee004402d846f00f2597c296852900da34941d9800300c60164032887080b32b54568805315ca1aa402c4079a33a3ae2036ca631df219aa02cc4f70a2618dc57287cf15760164155866b0c2a1b8c7b2884f0d3619d43be8b772bba329a031c0490052000c15f405995ca2aeca398a8a80af523402c4011809200a4029801129960b5c9d04011809200a4029804b0006004417984f70a26015c35b80631671019689f96d480c72cfc5a38ae307ce2c5202bc0290092000c00882bf00ad004601480110006156429491fa80af0124001802900a60bcc03684fd0a5a4c4cb6a9315057a007c650405389064d9a025c0110aae012400180290922283c02b95050096014c36986970a26360c361882d1056436403287ef0c1a2d04031943680cb3c94b598a3a80b3012400880032ab6531c2ac40578092061c2c6858f009600a489f9367236e5b52025c049030e1b040148483004e23b417191bf1f2a4dbc2c7804a80a7000c0248053057e00a2029c0031971012e00882dd05c6399c7f38ee71e7207440b4812a80873eec2078fe6805300a400885568053010c8a880430bb600a400194ab07d6015c0da866a8087009c0018049009654cc021851300220fac0f080590baa4e5459c807d00a601940f481e7036a3a0c0408079090231c2040c081168e378c0ff408186a237347b28b4680cb418490c866e80b356c402483eb014e012c01485130022000c33580570ce2078c0da844d299654141bb805905ba0b8c5b64057ab62486466e404b8d82009c0018049030e012c02b8029002256c41f586710cd64864b8c8ced03c60b74003404b800617541ba83eb00960194337404b8092000c36083752b62061c8ce804a80cb06d483040298196031c2a080270196031c01485408087010c06380cb0a8200a402180cb018e0192021c04300b700442ae40438c2a010c040876300b50206a718f370ec64862032c0270a81016651f8a7f14be09cc53340438c2a19bc33585d50bb651f402480030a2600440138751014e019406981e71f5a020459c826f00a60e9c02c804317d20b7c10c8ec105de3a9a040c059030d019630a866f0cd6176c02dc02708ce150202cc5db05a2012a02acc37103e0ce40c140538102361a024d35d00230154008858f00b6012400880552636023c001804b8b1e175401382dd05c630ac25280531f5a0852024c08f004e0154008808f0096175433780490006019411e823f026a30ac02980110cde015498d858f05ba065c5bc4053812e2b8a025c555011e009c1f5804b00aa4c6cb1f92e90e020b74171805309f9012e00880550006163c98d80592c5a4afc3b182ab011e482c1f98291265200cc24492e911da068461584f91cf2144c02580978f9e11e2008c0110aa62644b1f86708023000c9a38555012e004404c8f61066a023c0f58885114622e444c822306a902660088f1b255a19aa008c0550aaa0044269809b0132081c0019347012e49340ba82e32c564bfc17f8ee7213a3ce47dd8ab9036227ea008c0990006023c04e86f70922004204ec55501323c6c02a8665233a298caf6409b80aa3c6c9388099011e082c0ec802705ae0b8c14992e90cd6012414f80732109026616e8054812f3dd4036408f8bb601de03b86ce80ab015474a85db0d121b2403bd6b706e1015604c94cb030e2ce40138055040e07ac00180770aaa4bb404e808f088e025a047ce2f05f602e203bc055040e532c00184690aa601dc74f809b25c6440c047409b800611a40c3953300aa154c04c94cb1672009c04d8179063a0d1c0aa8d871b1a56f48bf409b830e015445c800303d6532c0138b39013a0264104809b221a4c3c0289374813b09bc67b8c452ed62fda04dc4670412081c06c8027042a026c4b991f9054a020c335409ba0fa0f1c72d4099830e009c02e4097a5b214ec047c36f0b2d02062b2807d1a223634ade860d0c46507203ec6a70d5a363203ccc8718e2323462885650c46)))) (q (q (ReplayFast.packedGroup 6 0xc401dc14b196e01841d5403180460d8c998900924ba43dc01f80c50ad62314b68402f804600c4017803b007f4cc406a815280770d8c74082c7048a0c7499890090592330a017d33106c63a04163824505920c6c12783b6804700fc01982c7005e0db401189e9077203140458fad193600fc0198023058e00bc1b689e9008a4b9c35b803b0bc6000c2604045807e008c163802f00660db44f483b9018a022c7d692e7063a31f41a7803a807f00fc06a83b2807f00fc1229607076500fe01f831d1d020b1c1d983b7117a035409c85bb0b5a3fb201fd0f7007d010e07e808a807f00fc2f5808a807f0b1c1228c7d007e010c89985ad0b76321473d81e501ae0d2a021c8ff04920eea01fd16718fa3a0416382450bca179c2b593a10b7646ac64282bb2eb216f423e84ec80771adc2db85e48073020424e4025a636414200ec01d03e607c4636401d92ca07dc4d44015856a2b02008c03b270e4d6a004d1c30022030406280db01fa03ec07c909b20be005400e815b004a05cc0448fe71f0e0714033854f1dce00e4021811f24ba138c84c842507fe00243aa87bf0e46529c158845c80131ecc38b83d700124a5a01cc1c52546011c998908c804b004400a80f91fce03f48e18f3903a23b9c79c91390e361d6484d854f1b92072484e930324ba42341e4846c803b22f400ac01101f23f9c07d905f01fa426c06d91c31dce42540358427002a021494a944f00723ce48468d4d1fba07440228929007e0abc0f74015802203f484d842701f23f9c07d905f01b6470c0ad854f078600540b98f8709560c2c0e2814302d900567f3854f20be3b9c79c81d122721c6c38f87590f8a02b415a92288023021c886930f00a2423479c8015213a004484a835b02b612541df80ff10ae3e1c0bb8fe68023005484e910d00a2007c987919d010e470c8468f39092a056c773801102ee3e1c8fb87370f6646044618fbb03ae45c492e84e3213210041ae842f07ad00468468f39092a3b9c7f381c90a921bec01283fb0022426488286cf26de2c1a00ad10d00a2007c8e180151e723b9c0e881b103ba06847dd4015a21a008c04680150766425200ad10d00a23ce4987908d0072007c00e8021010e470c773835b002a426c03e8fe701be029c7dd81e322e247f42719099085a100422983d6814f470c7738087221a008400e930f211a014479c8015213601f47f3919d02b6042c24a83bf0d9e381c0088a2c80fb01f41c59706811b111c21e909521360056987908d221a014479c808702b6470c77383bd0029022e8ce83a281130224045882d0d861a8c453408b848a224c3c28897011602349b688ba8113225c45b8089014e435c44740a7916e02241918879014e07ac0fb805b1155029e04587831125022612288bb10f2022c044885d03e2029c44794190f221d3c0df81bb0a0a143c09188a926e22292053d167116d02961978ce304ba097c22a82c281474fcc31e8602813f36dc4d9409582ce027a049c09501260bfc44a40a1ab6e41fc6c6409f9c3e05bc7b540998b1e4f1a02ac5e70bc618b469d40278922027c04b8027048a028404c8055030e04dc64f823d11ad015602a80a31aea183c6c240a38c1618246bb4055813e025c02a8fcb1b1235ec86a94c08133091404c809f004e015400180a31f9636246bd880f29820ddc11b938b160a00d2051c0271622026400180270c162c3a050c09900aa240c47b8fcb0c16182447880031625009e04f8099012e015436084c3004e23b46cd85bf0a4a000c680409f813e286c05084b9013202943518055129632e2050cb1101421b040138055103e182c7e540a1961e027e05180a10132000c16080550d82009c167809e814712e404c80a50006028416080a2814b357c01495528143029425c84c31952029405086090da6028e35180a2814b0264050809700aa1a5c4b088df1a7e1b4c30480a51a8a00a41bc95c910821fbc1e987df105a2e5c35d86c321de19ec35085130a5e34f4274900107a21ca2052c0a112c234fc30486d30d3e028e02a8f1c8143029c04cc6c1004e025c02a83af026e026424882c7063a42fc24f823706ae1a2c252806121f6321418b95ff029a08440518b6d28a234841a14099830e08fc11e813709220c7424f8cd1017a1d8414240978d8213041228297012e026402a8fcb0c12029204cc099012f268404b409f9f963c743518b168133182c02a8fcb048a0a5a04bc929098e2b5202ac09f00aa028404b80af09721a8c04c90e506ee091405786a30d8620b441987070d8228c44e18b05037a299204ccd470a0a293204bc0a10afe015404f80970d46130c361882d10561fcc86c809914524394a528377046e00d45108195145e2c1423d8ae08133130c2828cc70a0a130c263897500261a8c361882d0fe64354a5240978142004c02a86db012e158c055850505d2439c11b8ad509b642fc04c40ab80aa025c05082b90ac6004c36d86c1004e42fc530823727cd028602a80ab015e02c452a8a590a06028446c40b1815e14442828d090142359a057cfe3173102ae02a84c305a61c1456d80a18706502cb8d848708f9025e52d85051ad1015604f86c10052015466c938b05b2025c05084c31aea296c1c885111a19028656d8a290722325a04bc0130d82015466c938b06ee4dc402f8483060e1b6c34f91d3105a) (ReplayFast.packedGroup 6 0x231c5718035073e4da2006c00d0049008e15d8022801b0c74003802d15aa0b8c80e800d192a063c98a924d1e7242547dd8ee7094e06c484e888317c500b63668007024200ae0138ae2804b0aec003831d0047027482f400d8086443c3384007801a001c18e831f05be129461e400d800e008c10a802b058e022c02191bf004a0034017855d005900c62f180030bc900be16382452bfe0c82016c245011600ac8df800d000e00b4aff8c8509464da2016c13726d100ae16393630056010c94a8025217e15748b393688057001c0118214800f008c163802b000e0c74017802d075623bc85f8173006100b60178007063a00ac01182c700c200dc016813700634a8435b86bd0bc6328a016c007005600bc01b80610482333c00390d7005a0c74015802f008a05340118245031e21dc24f8101190a49648f582cd006257b201bc14d063a09140458173001a030c1a58ccf190a127a017c02b000e052c0a6831d058e091401791c3011645cc0bb8173017a030c477834b001a163c98a83211b1e2db42ae82d4805f001c18e8c9f005e0e34054802b058e482435b836906ce4a7c1b28037004610340a589410076364c17193892c56426484a8e671f7642147738f39209a10b406e81b1231500ee0158007058e0c7401792090d6e0c3c01b802326f6020c43b402f8056001c18e8037029600bc47790bf030e59c48b388b90062326201bc31d02960b1c12286bd0ad64e8490483e3005e23bc0c3806d117213aa017c2450b1e00ec66d4007806e00bc01186bd0056001c2b5831f1de2079c96884c0800f15ac35e82c7048a4e84904811b007e0b942c7823d19b64c5440982a3012202f406397592c7e082c003403f893633d201dd759012500de01786bd0056008c1638245006e00ec01f936300be043c463849b0d2a05ec4f4403f805600bc01b831f0bce00fc2d5804701aa58b433784652da2054a023c023005e00dc18f85e7058e1af4904803f0b5615cca27804707e654e433792e926ba026c2254047805e00dc18f85e7058e1af4904804707323bdc2349460808f00fc347953a807f00bc35e802300560bf401b831f0bce00eca2785d30cc2198c052403b85ba01841638381059a090201bd44f0046328c017802300560bf42e68037289e17443329768806f00bc011802b289e1af465182fd0b9e1a3c17e82bb2b323902017c02f006e1784a27802b0076011430d82dd007d011616382fd0c8a0b9201dc02f006e178401d4037805e513c01b802b007e0bf415d80450b1a3902022c02f006e4ddc01fc02f289e008c6518037a2ce1792017c037005e00ee01580652d6e1302017d44f005600dcb5b802f0006083c01d803f01363f9a01fc301047a1634b5b8003058e57343c08fa08077083c16382e5030e0bf404f8ed4805f00dcb5b944f004600bc1cc946108d21742017c02b005e00dcb5b84c12de24b42017c02f006f00dc2f1831f026100de2ed86d6805700aca278037063e00ec01f80450bc617940c38003127a083c16f815c808b00dc16f802b289e008c1638245008a4ba4b17962d2c7e1d8cb9d8ef90896157404d4045807600fc01b831f0056513c122804505f257fc8f98047127a276c56681f102fd011e12295ff23e65d640c380350bce011c04d817e808f53b467691cc808b00ec16386bd007e00dc18f802b289e0914b9d824f201a16d42d783e50d2a01143379539008e00d4234820f28c2019c0ae885e80cf0e4c6684047927a017459f807b1cee39bc2f68e4c808b00ec01f824f006e0c7c01585e7030e22e46588c3c807f00ec01b802b289e008c1638245007e1af403c9209008e0114033802b289e00ec1638037007e008c12280452e760944a6e85d080cf019c03d81331c11019e1228925124e24fc19c81cc808f513c02f814112a202f4063820b012a217a022c2f9008900fe01d8037005600fc17c8245289e0116aff92ad1c8100fe01b82df0056513c01d8037063e00fc16381870b2624f4344857102ba0c6c4708254807f008c015944f0ba20b1c01b831f007e0c6c9f980450d1e53245be90f90c0a025c6554045a4121a5424f916d0afa0e6420880a2807f0c7c3458f4a80770b7401bc02b058e091401d86bd29de0c541279759006e01c4022803f01325ad201bd20905ca017c4a88cc5006e15ac1944045849e1af41638071299200fe65885a2807700aca278023058e00ec18a83110d6e4fcc01f806127d60a9c87d969511c2093404b893c807f513c65185e30bca061c001893d041e093201dc02b289e091401d91670bc6364c0c3893d2bfe47cc126403b805600bea278023194500ae122802f2bfe022c18e802b0d7a1adcb17803100760b8c64a403b863a399c80a826320bd00be01586bd0d6e00bc018c5e30bca364c0c38003217e57e2017c31d001200ac35e831d06221adc344831d048a062c09b82e311ba164c1458c9d2b9e0df2015d205063a0b1c18b82a5048a57fcaf0808b0319008e163824500460d8c74080bf005e00c4015831d240a0c5cbac82a509d65942015c031005e008c01583631d020b1c998928521ee32dc030805f0476412c2ac84c080570d8c74082c7048a00ac00f933120120b2418d83150b820c7c5bd94c8806300bc01183631d020b1c018803b2c0200fa01dc3631d020b1c01d4031805e008c1b18e81058e)) (q (ReplayFast.packedGroup 6 0x286029805903ee013204fc3a7001502768338fb709ce41a2020c24500760104953803081370d1c82a400180022cca04cc0011279025e00080a0812b000404f405d80020172049c001167102460008330811b00040f0408b80024a62044c0011839020e000950681030004821407f80024f5a03ec001186101e600084ec80ef00049ec407580022f6a038c0012ab901b6000951680d70004a8a406980021532033c001172501960008af680c30004688405f80022a0202cc00113b5015e0008b0680ab00045a1405380022cb2026c0011599012e0008b3e808f00045a34045800236aa021c001177501060008c8c807f000469a403d8002363201dc0011b5900e60008bfe806f000454f40358002280a018c001150900b60008b148057000452f4027800227ca012c00116862cfc30c8b468047120c00a401389ee0052008c4b70015003615a9579239d0006003800d030e08f411f802703021b0400580130056343c2c780230096000c5eb80250cc2199c87f9695005a0c94107800119c20f041358261002100b65c1846b04ed009611f823d0942002c1708137252a2de2011c02b004e1b042f280231512091456783dd1545008e005800d004e004c01586c10bca008c68582bb0302061c12282b500621dac41a91d30f1e2a82011c181030e342c2cd82bb048a17a444d86c3106620ac41a876921b21de43cb802d0062008c15682b3153a0cec89194a1283210dc31381c9004900c62c7823d047e08dc133807519c20b8446b402d848a322c5b883dd17c100ae006802700264b1c0c08187047e08f489688d68027004c006800b000630d2009cc37048a2eb4ae886c3106a1e5c5a78e8706a50036009800d152d0076003800480331144005401580562c8c0058015096e2c2a00acafd07f2002c00c82bb126200541c7802d00f6393a00cc38f00ee17641fc800700160064016801d0072116c43b84690cce4a24ad1825717a900760058245041e14dc4e7801d1fca51ac4d6402da37e4a54a27882e802b00545904019805a00ac5908b23158200541228b250032001c00590130062473ca3887950e0e32f432f8d16803300ac591801900fe140200ccac1005a00ac00c8b23048a2c9401a8b2115fa51c41c88df9163900d6003824500622c9200cc245164a001c00c8031867647fa00cc245164a1b44015802d000e1a6c5918b2115260054a3896770d56006458e95370c2a175c35a8030805b00ac0478b228057001c009802b001a2ec2015c02d0cae00aa016cb21000e2a4c00a8245164a1a7c36188350f2e56ec560402b80162c8400184d51631003600682e700262a3c00682e7002609146408c6514262f7454384c712ce23b46378ea10f8500361738013001a091459a400d801a0cec17384910d4a1b0c4218849105620d43bc879706a60a2421b833b0bd250640e480eb004a473c31340258f1a1fa4015802d00d20baa006c33b0d82166c1a282ab001a210c30a86b0801b0d1417380130665002e005800d004a0c8c36586b515b90096005802515aa24a40038245001a00d48a88ceb187e2fc45138b8103e2016201ac007048a0d1c26c809d00ad00961c7800a801b002c006808f15c22aec1228ae5078a51c2006c24515b61a64572800715162b545528561067a0b14353824706e60bb43bd877f102e200425685a88017001c5718491006a2aec5718245000e009457080030016175417b88350f2e0032005c00712f2002a012c02523a60f1484b4035800e0c9a017c6152399003654589c715ca4a4c56c400b8006091401a8037001631ec26a8c46801700dc01a800b0ada5d9c3428615258e01340069737001a2a2400682452a9e4b1c99e82370ada41c401d94e72822091ca1b884310560b8402091e7208a392479981d5067e1de434185670ad201ac219803d01ce0bc4084802e8077501c5ef4037806a002c2b697670d0a185401b95d9001a000c421833907422aba01bc24500164cf4006973716762a8416e9410806b002c2b697670d0a18540069737011e091459c8035168e00340478003165a276c54f96b9252500d699e808f001a2dcc12382dd0001002e047800d09222b34047800d048a124459c800b2e6e0d1c5ed8037006a2d1a01bd01d07d900d6372884f0efa283455b40318ad60fd42e5402f81124622016c089287500ae044872a80472d1415a8ace800f008c015800715aa0c74aea402b80460c7c0038ae2804b09145724023801a001c122916700462b54012900d00560f9402a8031030e014a015d167000e00aa012d167000e08dc012823f005a2b8a012c00d000e2b548b38245005e00c4029802505ed00be0118007001a08dc56a824322ce43ec2ea809d04ca2b8c3b586a31e21008e163800d22ce00bc01894ef0d7a0c4c0f282452c5e0b24aff93550696022c1548bd51f4a4e842f38055239a008a017c00715aa459c12280530d461b0c012c8350f2e0092016c007001a2b5435186c3105a1fcc56d85e30bce529435e80b515bd009655d8ae515b2271c93d8aa48047001c56d8525046e008c1a18ae28047001c3e787051e1e1af41ca400dad6e001c006892915aa131c571400d804a001c18e800d0d9a008c85f80091cce4054bb78263193a417c571889d11ba092c7c1876307c200d2012c007063a003416386cd004623bc85f86bd2946) (q (ReplayFast.packedGroup 5 0x56401982cb07660b9489e80630b46070400a808f07c6005c015896d00063af40028a6f142229b400d8a70800b3af404e89e1056a27c2001c001222e551402186ec800300040028003048a001c023806b0025001612280570002001c03c82bb000a2e0c192805d01350016003808900d201340328055006e0cec00c800c8003003c002824500fa01740148005048a000434c80410c2600fa007c025048a001c02e8347001e026400e907d117a017a007c00f048a001402b8007068e009c03b809700ba0134000869922b25db40ff85550d161a4c7e8803d2f420552007c245000a015c0038347004e01dc04b805d009a00940008699001e12140d192851f7a41f400e81370c5607fc79e8eeb036200c2007c00700ae456404c801d1e023e04036802c800b09140038005001e00ec009c04700b2013402990cf006d003e0008699004e091403e8005001e012c305805d000e010404b806b2359003e122805700ba00140128013004645a410b85e3215100161228007000a009c02b8001026e12941bb800f101e012a007c057026e3ff4122834d076600bc00785e313f100be01280790bce0122012c04f048a011c01280298da201dc01380010d320134016805924261aa495381eb235a594c0294025804e013c0148081048a000434c8057005a011c35494b1235a20842898013004900a60278027048a000434c8067005201fc026802d008e016487a86a9254e0aac410802f00a500a6122802d013e010c0498053001f11a431697110ae6003ca3d91cd00521d8c8a780350ab1019e36886d500e2019c048404f848a0172011c00f004600a402780138052004a036c13f006d01ae02985190059015e02b8011005901a6122804680cf00a4b88405f80be396a01dc06d0076145401e40138046004a005c3c7001501861e6800a80bf01ec0054045898a002a021c4bd001500e6264800a806b138c2a0402b89c60fda00ac4f9002900a61f48014804f010c013851100c20234022802911da001c04c80670f7600e2013c04300520234022802b11da026400380270f7600d2021c043048a001c002c075068e002c04c9279000a01ec72d4043808a23b400a850500b100a6021808d005200c4288803e807300e42888034808b016428780568087017c021804480bf0254035806906120e4410f804b09064dac02f86db1e9e022c5f2809307a245fc19c808280870254184806900d6017c1c8821f0096186402f80070142020c4298042812b000402f8069061201ac04580070106010c30381910aa2025402587f1026e0ec202fc2450076142c01840438146010a022c05f0a160112051c50b004d) (ReplayFast.packedGroup 3 0x41c78003000e09143768005008a01ca002c0010006001c12286ed07f200445a740038002001c12286cb0d6a000c1a38e5b0016018483e900920f5000e0008009000603f40024009871e0002001d1c3000e09141a38003237e4a54042808711e64bf4010801f0186030412981a11cba09c2001c001000600168ce910d00a20b9434686ca8007000407c82450006016c5c44003800203e406083f92386001c12283470ab6000c0a8935f00122d54002925d00dd00260038245068e551401c8b4e800b001c122834716aa05547ef8a56800700041fc80f90ab603ec06280c1018600248e18007048a0d1c19b8189262a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35588 : (runProg 6 (evenMask 217) (s35588,get4 s35588 0) p35588).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1.H3 := by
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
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
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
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
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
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
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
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
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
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
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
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
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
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
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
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
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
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
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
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
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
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
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2422 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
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
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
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
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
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
  have Z2774 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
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
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2937 := (m.upC 56 0 [57, 24] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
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
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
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
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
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
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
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
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3898 := (m.poolC true [13] [2, 4] 0 1 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4209 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4233 := (m.poolC true [21, 50] [2] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4365 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4469 := (m.poolC true [35, 37] [2] 0 0 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4501 := (m.poolC true [35, 55] [2] 0 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4552 := (m.poolC true [37, 62] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4588 := (m.poolC true [41, 62] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4606 := (m.poolC true [42, 52] [2] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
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
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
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
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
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
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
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
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5985 := (m.poolC false [3, 23] [57] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6265 := (m.poolC false [12, 34] [57] 0 0 (by decide))
  have Z6345 := (m.poolC false [15, 54] [57] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6493 := (m.poolC false [23, 27] [57] 0 0 (by decide))
  have Z6495 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6497 := (m.poolC false [23, 30] [57] 0 0 (by decide))
  have Z6513 := (m.poolC false [23, 39] [57] 0 0 (by decide))
  have Z6527 := (m.poolC false [23, 51] [60] 0 0 (by decide))
  have Z6533 := (m.poolC false [27, 30] [57] 0 0 (by decide))
  have Z6563 := (m.poolC false [27, 51] [60] 0 0 (by decide))
  have Z6589 := (m.poolC false [30, 46] [57] 0 0 (by decide))
  have Z6597 := (m.poolC false [30, 54] [57] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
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
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 30, 34] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [36, 39, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  intro h20 h22 h28 h44 h52 h64 h84 h90 h94 h100 h107 h108
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u26 := (R u90 Z1288 90)
  have u30 := (R u94 Z1500 94)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u126 (R u94 Z3199 94) 126)
  have u128 := (R u126 (R u94 Z3203 94) 126)
  have u122 := (R u126 (R u94 Z3206 94) 126)
  have u118 := (R u126 (R u94 Z3208 94) 126)
  have u110 := (R u126 (R u94 Z3209 94) 126)
  have u93 := (R u126 (R u94 (R u90 Z1533 90) 94) 126)
  have u96 := (R u126 (R u94 (R u90 Z1539 90) 94) 126)
  have u86 := (R u126 (R u94 (R u90 Z1544 90) 94) 126)
  have u78 := (R u126 (R u94 (R u90 Z1545 90) 94) 126)
  have good : Claims4 f s35588 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3789,Z7482,(R u1 Z3 1)⟩,⟨Z782,(R (R Z4973 u78 78) u93 93),Z782,Z782⟩,⟨Z1931,(R (R Z5542 u93 93) u107 107),Z1931,Z1931⟩,⟨(R (R Z2767 u118 118) u125 125),Z6740,(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩⟩,⟨⟨(R Z189 u100 100),(R (R Z4072 u78 78) u96 96),(R Z7736 u28 28),(R Z189 u100 100)⟩,⟨Z1129,(R Z5054 u78 78),Z1129,Z1129⟩,⟨(R u57 Z2095 57),(R Z5642 u96 96),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z2945 57),Z6866,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u71 Z369 71),(R Z4619 u107 107),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1377,(R (R Z5271 u22 22) u86 86),Z1377,Z1377⟩,⟨(R u62 Z2354 62),Z5713,(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3326,Z7042,Z3326,Z3326⟩⟩,⟨⟨Z586,(R Z4848 u100 100),Z586,Z586⟩,⟨Z1729,(R Z5449 u100 100),Z1729,Z1729⟩,⟨Z2579,(R Z5809 u107 107),Z2579,Z2579⟩,⟨Z3579,(R Z7248 u28 28),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3835,(R Z7568 u28 28),(R u65 Z22 65)⟩,⟨(R u1 Z827 1),(R (R Z4994 u78 78) u100 100),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R (R Z1976 u110 110) u118 118),(R Z5575 u93 93),(R (R Z1976 u110 110) u118 118),(R (R Z1976 u110 110) u118 118)⟩,⟨Z2834,Z6764,Z2834,Z2834⟩⟩,⟨⟨(R Z271 u22 22),(R (R Z4211 u22 22) u86 86),Z7771,(R Z271 u22 22)⟩,⟨(R u71 Z1169 71),(R (R Z5221 u22 22) u86 86),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R (R Z2186 u108 108) u122 122),(R Z5664 u100 100),(R (R Z2186 u108 108) u122 122),(R (R Z2186 u108 108) u122 122)⟩,⟨(R u57 Z3020 57),Z6898,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z436,(R Z4749 u78 78),Z436,Z436⟩,⟨Z1430,(R (R Z5289 u22 22) u86 86),Z1430,Z1430⟩,⟨Z2423,Z5736,Z2423,Z2423⟩,⟨Z3382,(R Z7072 u28 28),Z3382,Z3382⟩⟩,⟨⟨(R (R Z646 u78 78) u93 93),(R Z4872 u107 107),(R (R Z646 u78 78) u93 93),(R (R Z646 u78 78) u93 93)⟩,⟨Z1763,Z5472,Z1763,Z1763⟩,⟨Z2632,Z5837,Z2632,Z2632⟩,⟨Z3637,Z7286,Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3876,(R Z7610 u52 52),(R u1 Z39 1)⟩,⟨(R (R Z913 u84 84) u86 86),(R Z5011 u78 78),(R (R Z913 u84 84) u86 86),(R (R Z913 u84 84) u86 86)⟩,⟨(R u71 Z2016 71),(R (R Z5594 u96 96) u100 100),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z2864,(R Z6804 u52 52),Z2864,Z2864⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z4386 u93 93) u107 107),Z7818,(R u71 Z320 71)⟩,⟨(R (R (R Z1234 u84 84) u86 86) u96 96),(R (R (R Z5239 u22 22) u86 86) u96 96),(R (R (R Z1234 u84 84) u86 86) u96 96),(R (R (R Z1234 u84 84) u86 86) u96 96)⟩,⟨(R u44 Z2249 44),(R Z5680 u100 100),(R u44 Z2249 44),(R u44 Z2249 44)⟩,⟨Z3071,Z6925,Z3071,Z3071⟩⟩,⟨⟨Z514,(R Z4799 u93 93),Z514,Z514⟩,⟨Z1597,(R (R Z5309 u22 22) u86 86),Z1597,Z1597⟩,⟨(R Z2453 u107 107),(R Z5758 u107 107),(R Z2453 u107 107),(R Z2453 u107 107)⟩,⟨Z3441,(R Z7143 u52 52),Z3441,Z3441⟩⟩,⟨⟨Z705,(R (R (R Z4922 u22 22) u78 78) u86 86),Z705,Z705⟩,⟨Z1822,Z5497,Z1822,Z1822⟩,⟨Z2655,Z5871,Z2655,Z2655⟩,⟨Z3691,(R Z7368 u52 52),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3992,(R Z7696 u28 28),(R u65 Z71 65)⟩,⟨(R u20 Z976 20),(R (R Z5028 u78 78) u107 107),(R u20 Z976 20),(R u20 Z976 20)⟩,⟨Z2056,(R Z5616 u96 96),Z2056,Z2056⟩,⟨Z2910,(R Z6842 u28 28),Z2910,Z2910⟩⟩,⟨⟨(R u7 Z337 7),Z4562,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u90 Z1328 90),(R (R (R Z5255 u22 22) u86 86) u100 100),(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨(R u44 Z2267 44),(R Z5696 u100 100),(R u44 Z2267 44),(R u44 Z2267 44)⟩,⟨Z3231,Z6983,Z3231,Z3231⟩⟩,⟨⟨(R u44 Z550 44),(R Z4828 u96 96),(R u44 Z550 44),(R u44 Z550 44)⟩,⟨(R u1 Z1674 1),(R (R Z5431 u96 96) u100 100),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u57 Z2509 57),Z5786,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3501,(R Z7192 u28 28),Z3501,Z3501⟩⟩,⟨⟨(R u71 Z745 71),(R (R Z4953 u78 78) u96 96),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1899,(R (R Z5518 u93 93) u96 96),Z1899,Z1899⟩,⟨(R (R Z2715 u84 84) u100 100),Z6589,(R (R Z2715 u84 84) u100 100),(R (R Z2715 u84 84) u100 100)⟩,⟨Z3750,(R Z7445 u28 28),Z3750,Z3750⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3806,(R Z7512 u28 28),(R u1 Z7 1)⟩,⟨Z802,(R (R Z4980 u78 78) u96 96),Z802,Z802⟩,⟨Z1942,(R Z5550 u93 93),Z1942,Z1942⟩,⟨(R u62 Z2774 62),(R Z6746 u52 52),(R u62 Z2774 62),(R u62 Z2774 62)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4088 u78 78) u107 107),(R Z7743 u28 28),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u7 Z1139 7),(R (R (R Z5209 u22 22) u86 86) u96 96),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u121 Z2126 121),(R Z5650 u96 96),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z2955 121),Z6885,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u1 Z389 1),Z4666,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1384,(R (R Z5276 u22 22) u86 86),Z1384,Z1384⟩,⟨(R u62 Z2362 62),(R Z5717 u107 107),(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3339,Z7054,Z3339,Z3339⟩⟩,⟨⟨(R Z595 u108 108),Z4856,(R Z595 u108 108),(R Z595 u108 108)⟩,⟨Z1737,(R Z5453 u100 100),Z1737,Z1737⟩,⟨Z2589,(R Z5813 u107 107),Z2589,Z2589⟩,⟨Z3595,Z7257,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3854,(R Z7588 u28 28),(R u65 Z27 65)⟩,⟨(R u65 Z847 65),(R (R Z4998 u78 78) u100 100),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u7 Z1986 7),(R Z5582 u93 93),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z2850,Z6779,Z2850,Z2850⟩⟩,⟨⟨(R (R Z298 u78 78) u86 86),(R (R Z4223 u22 22) u86 86),(R Z7780 u52 52),(R (R Z298 u78 78) u86 86)⟩,⟨(R u71 Z1175 71),(R (R (R Z5225 u22 22) u86 86) u93 93),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u44 Z2196 44),(R Z5668 u100 100),(R u44 Z2196 44),(R u44 Z2196 44)⟩,⟨(R u57 Z3030 57),Z6902,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R Z464 u26 26),(R (R (R Z4772 u22 22) u86 86) u100 100),(R Z464 u26 26),(R Z464 u26 26)⟩,⟨Z1461,(R (R Z5294 u22 22) u86 86),Z1461,Z1461⟩,⟨Z2429,Z5741,Z2429,Z2429⟩,⟨Z3388,Z7077,Z3388,Z3388⟩⟩,⟨⟨(R Z651 u93 93),Z4876,(R Z651 u93 93),(R Z651 u93 93)⟩,⟨Z1787,(R Z5476 u107 107),Z1787,Z1787⟩,⟨(R Z2637 u52 52),Z5848,(R Z2637 u52 52),(R Z2637 u52 52)⟩,⟨Z3645,(R Z7297 u28 28),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3880,Z7634,(R u1 Z43 1)⟩,⟨Z943,(R Z5015 u78 78),Z943,Z943⟩,⟨(R u71 Z2022 71),(R Z5598 u96 96),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z2869,(R Z6816 u52 52),Z2869,Z2869⟩⟩,⟨⟨(R u71 Z325 71),(R Z4473 u100 100),Z7836,(R u71 Z325 71)⟩,⟨(R u121 (R u90 Z1270 90) 121),(R (R (R Z5243 u22 22) u86 86) u96 96),(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨(R u44 Z2253 44),(R Z5684 u100 100),(R u44 Z2253 44),(R u44 Z2253 44)⟩,⟨(R (R Z3119 u122 122) u128 128),Z6934,(R (R Z3119 u122 122) u128 128),(R (R Z3119 u122 122) u128 128)⟩⟩,⟨⟨Z519,(R Z4804 u107 107),Z519,Z519⟩,⟨(R (R Z1602 u93 93) u96 96),(R (R Z5418 u93 93) u96 96),(R (R Z1602 u93 93) u96 96),(R (R Z1602 u93 93) u96 96)⟩,⟨(R u44 Z2461 44),Z5765,(R u44 Z2461 44),(R u44 Z2461 44)⟩,⟨Z3447,Z7155,Z3447,Z3447⟩⟩,⟨⟨(R u7 Z714 7),(R (R (R Z4926 u22 22) u78 78) u86 86),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u44 Z1829 44),Z5504,(R u44 Z1829 44),(R u44 Z1829 44)⟩,⟨Z2660,Z6031,Z2660,Z2660⟩,⟨Z3708,(R Z7381 u52 52),Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4010,Z7702,(R u7 (R u1 Z100 1) 7)⟩,⟨Z1023,(R Z5035 u78 78),Z1023,Z1023⟩,⟨Z2070,(R (R Z5623 u96 96) u107 107),Z2070,Z2070⟩,⟨(R (R Z2925 u118 118) u128 128),(R Z6847 u28 28),(R (R Z2925 u118 118) u128 128),(R (R Z2925 u118 118) u128 128)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4590 u107 107),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1358,(R (R (R Z5259 u22 22) u86 86) u107 107),Z1358,Z1358⟩,⟨Z2316,(R Z5700 u100 100),Z2316,Z2316⟩,⟨(R Z3235 u64 64),Z7001,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z557,(R Z4833 u96 96),Z557,Z557⟩,⟨(R u65 Z1695 65),(R Z5435 u96 96),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u57 Z2522 57),(R Z5792 u107 107),(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3512,Z7197,Z3512,Z3512⟩⟩,⟨⟨(R u71 Z751 71),(R (R Z4957 u78 78) u107 107),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1905,(R (R (R Z5523 u93 93) u100 100) u107 107),Z1905,Z1905⟩,⟨Z2719,Z6715,Z2719,Z2719⟩,⟨Z3756,Z7453,Z3756,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3824,(R Z7522 u28 28),(R u1 Z14 1)⟩,⟨(R (R Z808 u78 78) u96 96),(R (R Z4984 u78 78) u96 96),(R (R Z808 u78 78) u96 96),(R (R Z808 u78 78) u96 96)⟩,⟨Z1951,(R Z5559 u93 93),Z1951,Z1951⟩,⟨(R u62 Z2786 62),Z6751,(R u62 Z2786 62),(R u62 Z2786 62)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R (R Z4197 u22 22) u86 86) u93 93),(R Z7749 u28 28),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u7 Z1146 7),(R (R (R Z5213 u22 22) u86 86) u107 107),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u44 Z2147 44),(R (R Z5654 u100 100) u107 107),(R u44 Z2147 44),(R u44 Z2147 44)⟩,⟨(R u121 Z2962 121),Z6889,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4740 u78 78),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1388,(R (R (R Z5281 u22 22) u86 86) u107 107),Z1388,Z1388⟩,⟨(R u62 Z2368 62),(R Z5723 u107 107),(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨Z3355,Z7059,Z3355,Z3355⟩⟩,⟨⟨Z599,Z4861,Z599,Z599⟩,⟨Z1755,Z5458,Z1755,Z1755⟩,⟨(R (R Z2607 u118 118) u122 122),Z5821,(R (R Z2607 u118 118) u122 122),(R (R Z2607 u118 118) u122 122)⟩,⟨Z3615,Z7265,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3861,(R Z7592 u28 28),(R u65 Z31 65)⟩,⟨(R u65 Z854 65),(R Z5002 u78 78),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u7 Z1993 7),(R Z5586 u93 93),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2854,Z6784,Z2854,Z2854⟩⟩,⟨⟨(R u7 Z306 7),(R (R Z4235 u22 22) u86 86),Z7798,(R u7 Z306 7)⟩,⟨Z1191,(R (R (R Z5229 u22 22) u86 86) u93 93),Z1191,Z1191⟩,⟨Z2207,(R (R Z5672 u100 100) u107 107),Z2207,Z2207⟩,⟨(R u57 Z3034 57),Z6912,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u90 Z476 90),(R (R Z4776 u22 22) u86 86),(R u90 Z476 90),(R u90 Z476 90)⟩,⟨(R Z1471 u30 30),(R (R Z5300 u22 22) u86 86),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨Z2437,Z5746,Z2437,Z2437⟩,⟨Z3415,Z7100,Z3415,Z3415⟩⟩,⟨⟨Z657,Z4886,Z657,Z657⟩,⟨Z1791,Z5482,Z1791,Z1791⟩,⟨Z2644,Z5857,Z2644,Z2644⟩,⟨Z3661,Z7302,Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3884,Z7672,(R u65 Z63 65)⟩,⟨Z961,(R Z5019 u78 78),Z961,Z961⟩,⟨Z2042,(R Z5606 u96 96),Z2042,Z2042⟩,⟨Z2875,Z6831,Z2875,Z2875⟩⟩,⟨⟨(R u71 Z329 71),(R Z4488 u100 100),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u94 (R u90 Z1315 90) 94),(R (R (R Z5247 u22 22) u86 86) u100 100),(R u94 (R u90 Z1315 90) 94),(R u94 (R u90 Z1315 90) 94)⟩,⟨(R u44 Z2257 44),(R Z5688 u100 100),(R u44 Z2257 44),(R u44 Z2257 44)⟩,⟨(R u62 (R u57 Z3125 57) 62),Z6938,(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨Z540,Z4812,Z540,Z540⟩,⟨Z1614,(R (R Z5422 u93 93) u107 107),Z1614,Z1614⟩,⟨(R Z2478 u64 64),Z5772,(R Z2478 u64 64),(R Z2478 u64 64)⟩,⟨Z3456,Z7173,Z3456,Z3456⟩⟩,⟨⟨(R u7 Z722 7),(R (R (R Z4930 u22 22) u78 78) u86 86),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1871,(R (R (R Z5509 u93 93) u96 96) u100 100),Z1871,Z1871⟩,⟨Z2664,(R Z6411 u28 28),Z2664,Z2664⟩,⟨Z3725,Z7412,Z3725,Z3725⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4030,Z7713,(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z1046 u22 22),(R Z5039 u78 78),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨(R Z2077 u100 100),(R Z5630 u96 96),(R Z2077 u100 100),(R Z2077 u100 100)⟩,⟨(R (R Z2930 u118 118) u128 128),Z6851,(R (R Z2930 u118 118) u128 128),(R (R Z2930 u118 118) u128 128)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4600 u107 107),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R Z1365 u28 28),(R (R Z5263 u22 22) u86 86),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2332,(R Z5704 u100 100),Z2332,Z2332⟩,⟨(R (R Z3258 u125 125) u128 128),Z7009,(R (R Z3258 u125 125) u128 128),(R (R Z3258 u125 125) u128 128)⟩⟩,⟨⟨Z573,(R Z4839 u100 100),Z573,Z573⟩,⟨(R u65 Z1703 65),(R Z5440 u96 96),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u121 Z2542 121),(R Z5800 u107 107),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3521,Z7216,Z3521,Z3521⟩⟩,⟨⟨Z770,(R Z4963 u78 78),Z770,Z770⟩,⟨Z1919,(R (R Z5527 u93 93) u100 100),Z1919,Z1919⟩,⟨Z2740,Z6731,Z2740,Z2740⟩,⟨Z3775,Z7461,Z3775,Z3775⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3829,(R Z7537 u52 52),(R u1 Z18 1)⟩,⟨(R u1 Z814 1),(R (R Z4990 u78 78) u96 96),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R (R Z1971 u110 110) u118 118),(R Z5565 u93 93),(R (R Z1971 u110 110) u118 118),(R (R Z1971 u110 110) u118 118)⟩,⟨Z2827,Z6756,Z2827,Z2827⟩⟩,⟨⟨Z247,(R (R (R Z4204 u22 22) u86 86) u96 96),(R (R Z7757 u28 28) u52 52),Z247⟩,⟨(R u71 Z1161 71),(R (R Z5217 u22 22) u86 86),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2161,(R Z5660 u100 100),Z2161,Z2161⟩,⟨(R u62 (R u57 Z2970 57) 62),Z6893,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4744 u78 78),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1392,(R (R Z5285 u22 22) u86 86),Z1392,Z1392⟩,⟨Z2407,Z5730,Z2407,Z2407⟩,⟨Z3375,Z7068,Z3375,Z3375⟩⟩,⟨⟨Z620,Z4867,Z620,Z620⟩,⟨(R Z1759 u100 100),Z5465,(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨(R (R Z2612 u118 118) u122 122),Z5833,(R (R Z2612 u118 118) u122 122),(R (R Z2612 u118 118) u122 122)⟩,⟨Z3620,Z7271,Z3620,Z3620⟩⟩⟩,⟨⟨⟨Z35,Z3868,Z7599,Z35⟩,⟨(R u20 Z868 20),(R Z5006 u78 78),(R u20 Z868 20),(R u20 Z868 20)⟩,⟨(R u71 Z2007 71),(R (R Z5590 u96 96) u100 100),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z2859,(R Z6796 u28 28),Z2859,Z2859⟩⟩,⟨⟨(R u7 Z316 7),(R (R Z4248 u22 22) u86 86),(R Z7810 u52 52),(R u7 Z316 7)⟩,⟨(R (R (R Z1229 u84 84) u86 86) u96 96),(R (R (R Z5234 u22 22) u86 86) u93 93),(R (R (R Z1229 u84 84) u86 86) u96 96),(R (R (R Z1229 u84 84) u86 86) u96 96)⟩,⟨(R u44 Z2245 44),(R (R Z5676 u100 100) u107 107),(R u44 Z2245 44),(R u44 Z2245 44)⟩,⟨(R u121 Z3055 121),Z6920,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R u90 Z486 90),(R (R Z4780 u22 22) u86 86),(R u90 Z486 90),(R u90 Z486 90)⟩,⟨Z1557,(R (R Z5305 u22 22) u86 86),Z1557,Z1557⟩,⟨(R Z2449 u107 107),(R Z5754 u107 107),(R Z2449 u107 107),(R Z2449 u107 107)⟩,⟨Z3425,(R (R Z7135 u28 28) u52 52),Z3425,Z3425⟩⟩,⟨⟨Z670,Z4892,Z670,Z670⟩,⟨(R (R Z1816 u100 100) u107 107),Z5488,(R (R Z1816 u100 100) u107 107),(R (R Z1816 u100 100) u107 107)⟩,⟨Z2648,Z5864,Z2648,Z2648⟩,⟨Z3675,(R Z7353 u28 28),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z3974 u78 78),(R Z7690 u28 28),(R u65 Z67 65)⟩,⟨(R Z968 u84 84),(R (R Z5023 u78 78) u107 107),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z2052,(R Z5610 u96 96),Z2052,Z2052⟩,⟨Z2888,(R Z6837 u52 52),Z2888,Z2888⟩⟩,⟨⟨(R u71 Z333 71),Z4524,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u94 (R u90 Z1320 90) 94),(R (R (R Z5251 u22 22) u86 86) u100 100),(R u94 (R u90 Z1320 90) 94),(R u94 (R u90 Z1320 90) 94)⟩,⟨(R u44 Z2261 44),(R Z5692 u100 100),(R u44 Z2261 44),(R u44 Z2261 44)⟩,⟨(R u62 Z3181 62),Z6945,(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R Z545 u107 107),(R Z4821 u93 93),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨Z1659,(R Z5426 u93 93),Z1659,Z1659⟩,⟨(R (R Z2504 u110 110) u128 128),Z5781,(R (R Z2504 u110 110) u128 128),(R (R Z2504 u110 110) u128 128)⟩,⟨Z3472,Z7183,Z3472,Z3472⟩⟩,⟨⟨(R u71 Z736 71),(R (R (R Z4934 u22 22) u78 78) u86 86),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1894,(R (R Z5513 u93 93) u96 96),Z1894,Z1894⟩,⟨Z2697,Z6513,Z2697,Z2697⟩,⟨Z3735,(R Z7421 u52 52),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u20 Z160 20),(R (R (R Z4055 u22 22) u78 78) u86 86),(R Z7732 u52 52),(R u20 Z160 20)⟩,⟨(R Z1072 u86 86),(R Z5045 u78 78),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R Z2082 u100 100),(R Z5636 u96 96),(R Z2082 u100 100),(R Z2082 u100 100)⟩,⟨(R u57 Z2939 57),Z6856,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u71 Z365 71),(R Z4610 u107 107),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1372,(R (R Z5267 u22 22) u86 86),Z1372,Z1372⟩,⟨(R (R Z2344 u110 110) u125 125),Z5709,(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,⟨(R Z3263 u125 125),Z7021,(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩,⟨⟨Z578,(R Z4843 u100 100),Z578,Z578⟩,⟨Z1718,(R (R Z5445 u100 100) u107 107),Z1718,Z1718⟩,⟨(R u121 Z2550 121),(R Z5805 u107 107),(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3572,Z7237,Z3572,Z3572⟩⟩,⟨⟨Z777,(R (R (R Z4967 u78 78) u93 93) u100 100),Z777,Z777⟩,⟨Z1923,(R (R Z5531 u93 93) u100 100),Z1923,Z1923⟩,⟨Z2758,Z6735,Z2758,Z2758⟩,⟨Z3782,Z7467,Z3782,Z3782⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3801,(R Z7491 u28 28),(R u1 Z4 1)⟩,⟨Z783,(R (R Z4977 u78 78) u93 93),Z783,Z783⟩,⟨Z1937,(R Z5543 u93 93),Z1937,Z1937⟩,⟨(R (R Z2769 u118 118) u125 125),Z6741,(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩⟩,⟨⟨(R (R Z190 u84 84) u100 100),(R (R Z4076 u78 78) u100 100),(R Z7738 u28 28),(R (R Z190 u84 84) u100 100)⟩,⟨(R u7 Z1132 7),(R Z5055 u78 78),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u121 Z2115 121),(R Z5645 u96 96),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u57 Z2946 57),(R Z6867 u52 52),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u71 Z370 71),(R Z4620 u107 107),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1378,(R (R Z5273 u22 22) u86 86),Z1378,Z1378⟩,⟨(R u62 Z2356 62),Z5714,(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3328,(R Z7043 u28 28),Z3328,Z3328⟩⟩,⟨⟨Z589,(R Z4850 u107 107),Z589,Z589⟩,⟨Z1731,(R Z5450 u100 100),Z1731,Z1731⟩,⟨(R Z2581 u52 52),(R Z5810 u107 107),(R Z2581 u52 52),(R Z2581 u52 52)⟩,⟨Z3589,(R Z7250 u28 28),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3837,(R Z7578 u28 28),(R u65 Z23 65)⟩,⟨(R u65 Z840 65),(R (R Z4995 u78 78) u100 100),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1977,(R Z5576 u93 93),Z1977,Z1977⟩,⟨Z2836,(R Z6769 u28 28),Z2836,Z2836⟩⟩,⟨⟨(R (R Z294 u78 78) u86 86),(R (R Z4212 u22 22) u86 86),(R Z7774 u52 52),(R (R Z294 u78 78) u86 86)⟩,⟨(R u71 Z1171 71),(R (R (R (R Z5222 u22 22) u86 86) u93 93) u96 96),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R (R Z2187 u110 110) u122 122),(R Z5665 u100 100),(R (R Z2187 u110 110) u122 122),(R (R Z2187 u110 110) u122 122)⟩,⟨(R u57 Z3021 57),(R Z6899 u52 52),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z440,(R Z4750 u78 78),Z440,Z440⟩,⟨(R u90 Z1436 90),(R (R Z5290 u22 22) u86 86),(R u90 Z1436 90),(R u90 Z1436 90)⟩,⟨Z2425,Z5737,Z2425,Z2425⟩,⟨Z3384,Z7073,Z3384,Z3384⟩⟩,⟨⟨(R Z647 u78 78),(R Z4873 u107 107),(R Z647 u78 78),(R Z647 u78 78)⟩,⟨(R Z1764 u100 100),(R Z5473 u107 107),(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨Z2633,Z5838,Z2633,Z2633⟩,⟨Z3641,Z7293,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3877,Z7613,(R u1 Z40 1)⟩,⟨Z917,(R (R Z5012 u78 78) u107 107),Z917,Z917⟩,⟨(R u71 Z2018 71),(R (R Z5595 u96 96) u100 100),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z2865,(R Z6808 u28 28),Z2865,Z2865⟩⟩,⟨⟨(R u71 Z321 71),(R Z4414 u93 93),Z7824,(R u71 Z321 71)⟩,⟨Z1235,(R (R (R Z5240 u22 22) u86 86) u96 96),Z1235,Z1235⟩,⟨(R u44 Z2250 44),(R Z5681 u100 100),(R u44 Z2250 44),(R u44 Z2250 44)⟩,⟨(R (R (R Z3093 u28 28) u52 52) u64 64),Z6927,(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R (R Z3093 u28 28) u52 52) u64 64)⟩⟩,⟨⟨Z515,(R Z4800 u96 96),Z515,Z515⟩,⟨Z1598,(R (R Z5310 u22 22) u86 86),Z1598,Z1598⟩,⟨Z2454,(R Z5759 u107 107),Z2454,Z2454⟩,⟨Z3443,Z7145,Z3443,Z3443⟩⟩,⟨⟨(R u7 Z707 7),(R (R (R (R Z4923 u22 22) u78 78) u86 86) u93 93),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u44 Z1823 44),Z5498,(R u44 Z1823 44),(R u44 Z1823 44)⟩,⟨Z2656,Z5872,Z2656,Z2656⟩,⟨Z3694,(R Z7375 u52 52),Z3694,Z3694⟩⟩⟩,⟨⟨⟨Z88,(R Z3996 u93 93),Z7697,Z88⟩,⟨(R u20 Z982 20),(R Z5030 u78 78),(R u20 Z982 20),(R u20 Z982 20)⟩,⟨Z2058,(R (R Z5618 u96 96) u107 107),Z2058,Z2058⟩,⟨Z2911,(R Z6843 u28 28),Z2911,Z2911⟩⟩,⟨⟨(R u7 Z338 7),Z4564,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u94 (R u90 Z1331 90) 94),(R (R (R Z5256 u22 22) u86 86) u100 100),(R u94 (R u90 Z1331 90) 94),(R u94 (R u90 Z1331 90) 94)⟩,⟨Z2295,(R Z5697 u100 100),Z2295,Z2295⟩,⟨(R Z3232 u64 64),Z6985,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z551,(R (R Z4829 u96 96) u107 107),Z551,Z551⟩,⟨(R u65 Z1689 65),(R Z5432 u96 96),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u57 Z2512 57),Z5788,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3503,Z7193,Z3503,Z3503⟩⟩,⟨⟨(R u71 Z746 71),(R (R Z4954 u78 78) u100 100),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1900,(R (R Z5519 u93 93) u96 96),Z1900,Z1900⟩,⟨(R (R Z2716 u84 84) u100 100),Z6597,(R (R Z2716 u84 84) u100 100),(R (R Z2716 u84 84) u100 100)⟩,⟨Z3752,(R Z7446 u28 28),Z3752,Z3752⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3818,Z7515,(R u1 Z9 1)⟩,⟨(R (R Z805 u78 78) u96 96),(R (R Z4981 u78 78) u96 96),(R (R Z805 u78 78) u96 96),(R (R Z805 u78 78) u96 96)⟩,⟨Z1943,(R (R Z5553 u93 93) u107 107),Z1943,Z1943⟩,⟨(R u62 Z2777 62),Z6747,(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4092 u78 78),(R Z7745 u28 28),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u7 Z1141 7),(R (R (R Z5210 u22 22) u86 86) u100 100),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u121 Z2128 121),(R Z5651 u96 96),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z2956 121),Z6886,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u1 Z392 1),Z4668,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1385,(R (R (R Z5277 u22 22) u86 86) u107 107),Z1385,Z1385⟩,⟨(R u62 Z2364 62),(R Z5719 u107 107),(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3351,Z7055,Z3351,Z3351⟩⟩,⟨⟨(R Z596 u108 108),Z4857,(R Z596 u108 108),(R Z596 u108 108)⟩,⟨Z1743,Z5454,Z1743,Z1743⟩,⟨Z2590,(R Z5814 u107 107),Z2590,Z2590⟩,⟨Z3596,Z7258,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3858,(R Z7589 u28 28),(R u65 Z28 65)⟩,⟨(R u65 Z849 65),(R (R Z4999 u78 78) u100 100),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u7 Z1987 7),(R Z5583 u93 93),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z2851,Z6780,Z2851,Z2851⟩⟩,⟨⟨(R u7 Z302 7),(R (R Z4227 u22 22) u86 86),Z7781,(R u7 Z302 7)⟩,⟨Z1182,(R (R (R (R Z5226 u22 22) u86 86) u93 93) u107 107),Z1182,Z1182⟩,⟨(R u44 Z2198 44),(R Z5669 u100 100),(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨(R u57 Z3031 57),Z6906,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R Z466 u26 26),(R (R Z4773 u22 22) u86 86),(R Z466 u26 26),(R Z466 u26 26)⟩,⟨Z1464,(R (R Z5295 u22 22) u86 86),Z1464,Z1464⟩,⟨Z2430,Z5742,Z2430,Z2430⟩,⟨Z3390,Z7086,Z3390,Z3390⟩⟩,⟨⟨Z653,Z4881,Z653,Z653⟩,⟨Z1788,(R Z5479 u107 107),Z1788,Z1788⟩,⟨Z2640,Z5850,Z2640,Z2640⟩,⟨Z3647,Z7298,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3881,Z7636,(R u1 Z44 1)⟩,⟨Z954,(R Z5016 u78 78),Z954,Z954⟩,⟨(R u71 Z2023 71),(R Z5600 u96 96),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z2872,(R Z6819 u28 28),Z2872,Z2872⟩⟩,⟨⟨(R u71 Z326 71),(R Z4475 u100 100),Z7847,(R u71 Z326 71)⟩,⟨(R u121 (R u90 Z1271 90) 121),(R (R (R Z5244 u22 22) u86 86) u96 96),(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨(R u44 Z2254 44),(R Z5685 u100 100),(R u44 Z2254 44),(R u44 Z2254 44)⟩,⟨(R (R (R Z3120 u108 108) u122 122) u128 128),Z6935,(R (R (R Z3120 u108 108) u122 122) u128 128),(R (R (R Z3120 u108 108) u122 122) u128 128)⟩⟩,⟨⟨Z522,Z4809,Z522,Z522⟩,⟨(R (R Z1603 u93 93) u96 96),(R (R Z5419 u93 93) u100 100),(R (R Z1603 u93 93) u96 96),(R (R Z1603 u93 93) u96 96)⟩,⟨Z2463,Z5766,Z2463,Z2463⟩,⟨Z3449,(R Z7156 u52 52),Z3449,Z3449⟩⟩,⟨⟨(R u7 Z716 7),(R (R (R Z4927 u22 22) u78 78) u86 86),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1831,Z5506,Z1831,Z1831⟩,⟨Z2661,Z6265,Z2661,Z2661⟩,⟨Z3710,Z7398,Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4014 u107 107),(R Z7703 u52 52),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1038,(R Z5036 u78 78),Z1038,Z1038⟩,⟨Z2071,(R (R Z5624 u96 96) u107 107),Z2071,Z2071⟩,⟨(R (R Z2926 u118 118) u128 128),Z6848,(R (R Z2926 u118 118) u128 128),(R (R Z2926 u118 118) u128 128)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4594 u107 107),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R Z1362 u28 28),(R (R Z5260 u22 22) u86 86),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨Z2318,(R Z5701 u100 100),Z2318,Z2318⟩,⟨Z3254,Z7002,Z3254,Z3254⟩⟩,⟨⟨(R u44 Z559 44),(R Z4836 u96 96),(R u44 Z559 44),(R u44 Z559 44)⟩,⟨(R u65 Z1698 65),(R Z5436 u96 96),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u121 Z2535 121),(R Z5794 u107 107),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3515,(R Z7200 u52 52),Z3515,Z3515⟩⟩,⟨⟨Z758,(R Z4958 u78 78),Z758,Z758⟩,⟨Z1909,(R (R Z5524 u93 93) u100 100),Z1909,Z1909⟩,⟨Z2729,Z6716,Z2729,Z2729⟩,⟨Z3757,Z7454,Z3757,Z3757⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3825,(R Z7526 u28 28),(R u1 Z15 1)⟩,⟨(R Z809 u96 96),(R (R Z4985 u78 78) u96 96),(R Z809 u96 96),(R Z809 u96 96)⟩,⟨Z1954,(R Z5560 u93 93),Z1954,Z1954⟩,⟨(R u62 Z2789 62),Z6753,(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R (R Z4199 u22 22) u86 86) u93 93),(R Z7751 u28 28),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u7 Z1148 7),(R (R Z5214 u22 22) u86 86),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u44 Z2149 44),(R Z5655 u100 100),(R u44 Z2149 44),(R u44 Z2149 44)⟩,⟨(R u121 Z2963 121),Z6890,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4741 u78 78),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1389,(R (R (R Z5282 u22 22) u86 86) u107 107),Z1389,Z1389⟩,⟨Z2401,(R Z5724 u107 107),Z2401,Z2401⟩,⟨Z3359,Z7060,Z3359,Z3359⟩⟩,⟨⟨Z609,Z4864,Z609,Z609⟩,⟨Z1756,Z5462,Z1756,Z1756⟩,⟨(R (R Z2608 u118 118) u122 122),Z5825,(R (R Z2608 u118 118) u122 122),(R (R Z2608 u118 118) u122 122)⟩,⟨Z3616,Z7267,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3862,(R Z7594 u28 28),(R u65 Z32 65)⟩,⟨(R u65 Z856 65),(R (R Z5003 u78 78) u107 107),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u7 Z1995 7),(R (R Z5587 u96 96) u100 100),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z2855,Z6786,Z2855,Z2855⟩⟩,⟨⟨(R u7 Z312 7),(R (R Z4240 u22 22) u86 86),(R Z7801 u52 52),(R u7 Z312 7)⟩,⟨(R u20 Z1199 20),(R (R (R Z5231 u22 22) u86 86) u93 93),(R u20 Z1199 20),(R u20 Z1199 20)⟩,⟨Z2209,(R (R Z5673 u100 100) u107 107),Z2209,Z2209⟩,⟨(R u121 Z3045 121),Z6916,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R u90 Z480 90),(R (R Z4777 u22 22) u86 86),(R u90 Z480 90),(R u90 Z480 90)⟩,⟨(R Z1472 u30 30),(R (R Z5301 u22 22) u86 86),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2441,Z5747,Z2441,Z2441⟩,⟨Z3417,(R Z7105 u52 52),Z3417,Z3417⟩⟩,⟨⟨Z663,Z4887,Z663,Z663⟩,⟨(R (R Z1813 u100 100) u107 107),Z5485,(R (R Z1813 u100 100) u107 107),(R (R Z1813 u100 100) u107 107)⟩,⟨Z2645,Z5858,Z2645,Z2645⟩,⟨Z3663,(R Z7322 u28 28),Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3886,Z7673,(R u65 Z64 65)⟩,⟨(R Z964 u84 84),(R Z5020 u78 78),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z2044,(R Z5607 u96 96),Z2044,Z2044⟩,⟨Z2876,Z6832,Z2876,Z2876⟩⟩,⟨⟨(R u71 Z330 71),(R Z4500 u100 100),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u90 Z1316 90),(R (R (R Z5248 u22 22) u86 86) u100 100),(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨(R u44 Z2258 44),(R Z5689 u100 100),(R u44 Z2258 44),(R u44 Z2258 44)⟩,⟨(R u62 (R u57 Z3129 57) 62),Z6939,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R Z541 u107 107),(R (R Z4813 u93 93) u96 96),(R Z541 u107 107),(R Z541 u107 107)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5423 u93 93),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2489,Z5777,Z2489,Z2489⟩,⟨Z3469,Z7175,Z3469,Z3469⟩⟩,⟨⟨(R u7 Z723 7),(R (R (R Z4931 u22 22) u78 78) u86 86),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1873,(R (R Z5510 u93 93) u96 96),Z1873,Z1873⟩,⟨Z2665,(R Z6493 u28 28),Z2665,Z2665⟩,⟨Z3729,(R Z7413 u28 28),Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4038,(R Z7716 u52 52),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1049,(R Z5040 u78 78),Z1049,Z1049⟩,⟨(R Z2078 u100 100),(R Z5631 u96 96),(R Z2078 u100 100),(R Z2078 u100 100)⟩,⟨(R u57 Z2936 57),Z6853,(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨(R u71 Z362 71),(R Z4602 u107 107),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R Z1366 u28 28),(R (R Z5264 u22 22) u86 86),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨Z2334,(R Z5705 u100 100),Z2334,Z2334⟩,⟨(R (R Z3259 u125 125) u128 128),(R Z7014 u52 52),(R (R Z3259 u125 125) u128 128),(R (R Z3259 u125 125) u128 128)⟩⟩,⟨⟨Z574,(R (R Z4840 u100 100) u107 107),Z574,Z574⟩,⟨(R u65 Z1704 65),(R Z5441 u96 96),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u121 Z2544 121),(R Z5802 u107 107),(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3522,(R Z7217 u28 28),Z3522,Z3522⟩⟩,⟨⟨Z771,(R Z4964 u78 78),Z771,Z771⟩,⟨Z1920,(R (R Z5528 u93 93) u100 100),Z1920,Z1920⟩,⟨Z2741,Z6732,Z2741,Z2741⟩,⟨Z3776,Z7463,Z3776,Z3776⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3830,Z7538,(R u65 Z19 65)⟩,⟨(R u1 Z817 1),(R (R Z4991 u78 78) u100 100),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1973 u118 118),(R Z5566 u93 93),(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨Z2828,Z6757,Z2828,Z2828⟩⟩,⟨⟨(R Z268 u22 22),(R (R (R Z4206 u22 22) u86 86) u100 100),(R (R Z7761 u28 28) u52 52),(R Z268 u22 22)⟩,⟨(R u71 Z1163 71),(R (R Z5218 u22 22) u86 86),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2171,(R Z5661 u100 100),Z2171,Z2171⟩,⟨(R u62 (R u57 Z2971 57) 62),Z6894,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4745 u78 78),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1393,(R (R Z5286 u22 22) u86 86),Z1393,Z1393⟩,⟨Z2408,Z5731,Z2408,Z2408⟩,⟨Z3376,Z7069,Z3376,Z3376⟩⟩,⟨⟨Z621,(R Z4868 u107 107),Z621,Z621⟩,⟨(R Z1760 u100 100),Z5466,(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨Z2613,Z5834,Z2613,Z2613⟩,⟨Z3632,Z7273,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3873,Z7602,(R u1 Z36 1)⟩,⟨(R (R Z889 u22 22) u26 26),(R Z5007 u78 78),(R (R Z889 u22 22) u26 26),(R (R Z889 u22 22) u26 26)⟩,⟨(R u71 Z2010 71),(R (R Z5591 u96 96) u100 100),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z2860,Z6799,Z2860,Z2860⟩⟩,⟨⟨(R u7 Z317 7),(R (R Z4251 u22 22) u86 86),Z7811,(R u7 Z317 7)⟩,⟨(R (R (R Z1230 u84 84) u86 86) u96 96),(R (R (R (R Z5235 u22 22) u86 86) u96 96) u100 100),(R (R (R Z1230 u84 84) u86 86) u96 96),(R (R (R Z1230 u84 84) u86 86) u96 96)⟩,⟨(R u44 Z2246 44),(R (R Z5677 u100 100) u107 107),(R u44 Z2246 44),(R u44 Z2246 44)⟩,⟨(R u121 Z3057 121),(R Z6922 u28 28),(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨(R Z488 u78 78),(R (R Z4781 u22 22) u86 86),(R Z488 u78 78),(R Z488 u78 78)⟩,⟨Z1560,(R (R Z5306 u22 22) u86 86),Z1560,Z1560⟩,⟨(R Z2450 u107 107),(R Z5755 u107 107),(R Z2450 u107 107),(R Z2450 u107 107)⟩,⟨Z3427,Z7137,Z3427,Z3427⟩⟩,⟨⟨(R Z673 u30 30),Z4894,(R Z673 u30 30),(R Z673 u30 30)⟩,⟨(R Z1817 u107 107),Z5492,(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨Z2649,Z5866,Z2649,Z2649⟩,⟨Z3677,(R (R Z7360 u28 28) u52 52),Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z3976 u78 78),(R Z7691 u28 28),(R u65 Z68 65)⟩,⟨Z969,(R (R Z5025 u78 78) u107 107),Z969,Z969⟩,⟨Z2053,(R Z5611 u96 96),Z2053,Z2053⟩,⟨(R (R Z2899 u52 52) u64 64),(R Z6839 u28 28),(R (R Z2899 u52 52) u64 64),(R (R Z2899 u52 52) u64 64)⟩⟩,⟨⟨Z334,Z4552,Z334,Z334⟩,⟨(R u90 Z1322 90),(R (R (R Z5252 u22 22) u86 86) u100 100),(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨(R u44 Z2262 44),(R Z5693 u100 100),(R u44 Z2262 44),(R u44 Z2262 44)⟩,⟨(R u62 Z3191 62),(R Z6961 u28 28),(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨Z546,(R Z4824 u93 93),Z546,Z546⟩,⟨(R u1 Z1663 1),(R Z5428 u93 93),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R Z2505 u108 108) u128 128),Z5783,(R (R Z2505 u108 108) u128 128),(R (R Z2505 u108 108) u128 128)⟩,⟨Z3475,Z7185,Z3475,Z3475⟩⟩,⟨⟨(R u71 Z739 71),(R (R (R Z4935 u22 22) u78 78) u86 86),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1895,(R (R Z5514 u93 93) u96 96),Z1895,Z1895⟩,⟨Z2703,(R Z6527 u52 52),Z2703,Z2703⟩,⟨Z3737,Z7436,Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u20 Z161 20),(R (R (R Z4056 u22 22) u78 78) u86 86),(R Z7733 u28 28),(R u20 Z161 20)⟩,⟨(R (R Z1073 u86 86) u93 93),(R Z5048 u78 78),(R (R Z1073 u86 86) u93 93),(R (R Z1073 u86 86) u93 93)⟩,⟨Z2083,(R Z5637 u96 96),Z2083,Z2083⟩,⟨(R u57 Z2940 57),Z6858,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4614 u107 107),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1373,(R (R (R Z5268 u22 22) u86 86) u107 107),Z1373,Z1373⟩,⟨(R (R Z2345 u110 110) u125 125),Z5710,(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,⟨Z3319,Z7028,Z3319,Z3319⟩⟩,⟨⟨Z580,(R Z4845 u100 100),Z580,Z580⟩,⟨Z1723,(R Z5446 u100 100),Z1723,Z1723⟩,⟨(R u121 Z2551 121),(R Z5806 u107 107),(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3574,Z7240,Z3574,Z3574⟩⟩,⟨⟨Z779,(R (R (R Z4970 u78 78) u93 93) u107 107),Z779,Z779⟩,⟨Z1924,(R Z5534 u93 93),Z1924,Z1924⟩,⟨Z2761,Z6737,Z2761,Z2761⟩,⟨Z3784,Z7469,Z3784,Z3784⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3803,Z7494,(R u1 Z5 1)⟩,⟨Z784,(R (R Z4978 u78 78) u93 93),Z784,Z784⟩,⟨Z1939,(R Z5544 u93 93),Z1939,Z1939⟩,⟨(R (R Z2770 u118 118) u125 125),Z6743,(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩⟩,⟨⟨(R (R Z191 u84 84) u100 100),(R Z4080 u78 78),(R (R Z7739 u28 28) u52 52),(R (R Z191 u84 84) u100 100)⟩,⟨(R u7 Z1135 7),(R Z5056 u78 78),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u121 Z2117 121),(R Z5646 u96 96),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u57 Z2947 57),(R Z6876 u52 52),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z386,Z4624,Z386,Z386⟩,⟨Z1379,(R (R Z5274 u22 22) u86 86),Z1379,Z1379⟩,⟨(R u62 Z2358 62),Z5715,(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3333,Z7044,Z3333,Z3333⟩⟩,⟨⟨Z593,Z4852,Z593,Z593⟩,⟨Z1734,(R Z5451 u100 100),Z1734,Z1734⟩,⟨(R Z2582 u52 52),(R Z5811 u107 107),(R Z2582 u52 52),(R Z2582 u52 52)⟩,⟨Z3591,(R Z7254 u28 28),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3839,Z7581,(R u65 Z25 65)⟩,⟨(R u65 Z843 65),(R (R Z4996 u78 78) u100 100),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u7 Z1981 7),(R Z5579 u93 93),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2838,Z6772,Z2838,Z2838⟩⟩,⟨⟨(R Z295 u78 78),(R (R Z4215 u22 22) u86 86),Z7777,(R Z295 u78 78)⟩,⟨(R u71 Z1172 71),(R (R (R (R Z5223 u22 22) u86 86) u93 93) u100 100),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R (R (R Z2188 u108 108) u110 110) u122 122),(R Z5666 u100 100),(R (R (R Z2188 u108 108) u110 110) u122 122),(R (R (R Z2188 u108 108) u110 110) u122 122)⟩,⟨(R u57 Z3022 57),Z6900,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R Z461 u26 26),(R (R (R Z4770 u22 22) u86 86) u93 93),(R Z461 u26 26),(R Z461 u26 26)⟩,⟨(R (R Z1445 u84 84) u96 96),(R (R Z5291 u22 22) u86 86),(R (R Z1445 u84 84) u96 96),(R (R Z1445 u84 84) u96 96)⟩,⟨Z2426,Z5739,Z2426,Z2426⟩,⟨Z3385,Z7074,Z3385,Z3385⟩⟩,⟨⟨(R (R Z649 u78 78) u93 93),(R Z4874 u107 107),(R (R Z649 u78 78) u93 93),(R (R Z649 u78 78) u93 93)⟩,⟨Z1765,(R Z5474 u107 107),Z1765,Z1765⟩,⟨(R Z2634 u52 52),Z5841,(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3642,Z7294,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3878,(R Z7616 u52 52),(R u1 Z41 1)⟩,⟨(R u20 Z919 20),(R Z5013 u78 78),(R u20 Z919 20),(R u20 Z919 20)⟩,⟨(R u71 Z2019 71),(R (R Z5596 u96 96) u100 100),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z2866,Z6811,Z2866,Z2866⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z4434 u96 96) u107 107),(R Z7825 u52 52),(R u71 Z322 71)⟩,⟨(R u57 Z1248 57),(R (R (R Z5241 u22 22) u86 86) u96 96),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u44 Z2251 44),(R Z5682 u100 100),(R u44 Z2251 44),(R u44 Z2251 44)⟩,⟨Z3106,Z6932,Z3106,Z3106⟩⟩,⟨⟨Z517,(R Z4801 u100 100),Z517,Z517⟩,⟨(R (R Z1600 u93 93) u96 96),(R (R Z5311 u22 22) u86 86),(R (R Z1600 u93 93) u96 96),(R (R Z1600 u93 93) u96 96)⟩,⟨(R u44 Z2455 44),(R Z5760 u107 107),(R u44 Z2455 44),(R u44 Z2455 44)⟩,⟨Z3445,(R Z7150 u52 52),Z3445,Z3445⟩⟩,⟨⟨(R u7 Z710 7),(R (R (R (R Z4924 u22 22) u78 78) u86 86) u96 96),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1825,Z5501,Z1825,Z1825⟩,⟨Z2657,Z5985,Z2657,Z2657⟩,⟨Z3696,Z7377,Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4002 u100 100),Z7698,(R u7 (R u1 Z89 1) 7)⟩,⟨(R (R (R u20 Z992 20) u28 28) u52 52),(R Z5033 u78 78),(R (R (R u20 Z992 20) u28 28) u52 52),(R (R (R u20 Z992 20) u28 28) u52 52)⟩,⟨Z2059,(R (R Z5619 u96 96) u107 107),Z2059,Z2059⟩,⟨Z2914,(R Z6845 u28 28),Z2914,Z2914⟩⟩,⟨⟨(R u7 Z339 7),Z4584,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R (R u90 Z1338 90) u122 122),(R (R (R Z5257 u22 22) u86 86) u100 100),(R (R u90 Z1338 90) u122 122),(R (R u90 Z1338 90) u122 122)⟩,⟨Z2299,(R Z5698 u100 100),Z2299,Z2299⟩,⟨(R Z3233 u64 64),(R Z6992 u28 28),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u44 Z553 44),(R Z4830 u96 96),(R u44 Z553 44),(R u44 Z553 44)⟩,⟨(R u65 Z1692 65),(R Z5433 u96 96),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u57 Z2518 57),(R Z5789 u107 107),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3505,Z7194,Z3505,Z3505⟩⟩,⟨⟨(R u71 Z748 71),(R Z4955 u78 78),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1902,(R (R Z5521 u93 93) u100 100),Z1902,Z1902⟩,⟨(R (R Z2717 u84 84) u100 100),Z6713,(R (R Z2717 u84 84) u100 100),(R (R Z2717 u84 84) u100 100)⟩,⟨Z3753,(R Z7450 u28 28),Z3753,Z3753⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3821,Z7516,(R u1 Z12 1)⟩,⟨(R Z806 u78 78),(R (R (R Z4982 u78 78) u96 96) u107 107),(R Z806 u78 78),(R Z806 u78 78)⟩,⟨Z1945,(R (R Z5557 u93 93) u107 107),Z1945,Z1945⟩,⟨(R u62 Z2780 62),Z6749,(R u62 Z2780 62),(R u62 Z2780 62)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4114 u78 78),(R (R Z7746 u28 28) u52 52),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u7 Z1143 7),(R (R Z5211 u22 22) u86 86),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R Z2131 u107 107),(R Z5652 u96 96),(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨(R u121 Z2957 121),Z6887,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u1 Z398 1),(R (R (R Z4734 u22 22) u78 78) u86 86),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1386,(R (R (R Z5278 u22 22) u86 86) u107 107),Z1386,Z1386⟩,⟨(R u62 Z2365 62),(R Z5721 u107 107),(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3352,Z7056,Z3352,Z3352⟩⟩,⟨⟨(R Z597 u108 108),(R Z4859 u107 107),(R Z597 u108 108),(R Z597 u108 108)⟩,⟨Z1744,Z5456,Z1744,Z1744⟩,⟨Z2596,(R Z5816 u107 107),Z2596,Z2596⟩,⟨Z3613,Z7260,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3859,(R Z7590 u28 28),(R u65 Z29 65)⟩,⟨(R u65 Z851 65),(R (R Z5000 u78 78) u100 100),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u7 Z1990 7),(R Z5584 u93 93),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2852,Z6782,Z2852,Z2852⟩⟩,⟨⟨(R u7 Z304 7),(R (R Z4232 u22 22) u86 86),Z7788,(R u7 Z304 7)⟩,⟨(R u20 Z1187 20),(R (R (R Z5227 u22 22) u86 86) u93 93),(R u20 Z1187 20),(R u20 Z1187 20)⟩,⟨Z2200,(R Z5670 u100 100),Z2200,Z2200⟩,⟨(R u57 Z3032 57),Z6909,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u90 Z469 90),(R (R Z4774 u22 22) u86 86),(R u90 Z469 90),(R u90 Z469 90)⟩,⟨(R Z1469 u30 30),(R (R Z5296 u22 22) u86 86),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2431,Z5744,Z2431,Z2431⟩,⟨Z3412,(R Z7097 u28 28),Z3412,Z3412⟩⟩,⟨⟨Z654,Z4882,Z654,Z654⟩,⟨Z1789,(R Z5480 u107 107),Z1789,Z1789⟩,⟨Z2642,Z5852,Z2642,Z2642⟩,⟨Z3649,Z7299,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3882,(R (R Z7650 u28 28) u52 52),(R u1 Z45 1)⟩,⟨Z956,(R Z5017 u78 78),Z956,Z956⟩,⟨Z2030,(R Z5601 u96 96),Z2030,Z2030⟩,⟨Z2873,Z6820,Z2873,Z2873⟩⟩,⟨⟨(R u71 Z327 71),(R (R Z4478 u100 100) u107 107),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u121 Z1276 121),(R (R (R Z5245 u22 22) u86 86) u96 96),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u44 Z2255 44),(R Z5686 u100 100),(R u44 Z2255 44),(R u44 Z2255 44)⟩,⟨(R (R Z3121 u108 108) u122 122),(R Z6936 u28 28),(R (R Z3121 u108 108) u122 122),(R (R Z3121 u108 108) u122 122)⟩⟩,⟨⟨Z525,Z4810,Z525,Z525⟩,⟨(R Z1604 u96 96),(R Z5420 u93 93),(R Z1604 u96 96),(R Z1604 u96 96)⟩,⟨(R u44 Z2467 44),Z5767,(R u44 Z2467 44),(R u44 Z2467 44)⟩,⟨Z3451,Z7157,Z3451,Z3451⟩⟩,⟨⟨(R u7 Z719 7),(R (R (R (R Z4928 u22 22) u78 78) u86 86) u107 107),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u44 Z1833 44),Z5507,(R u44 Z1833 44),(R u44 Z1833 44)⟩,⟨Z2662,Z6345,Z2662,Z2662⟩,⟨Z3712,Z7400,Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4022,Z7704,(R u71 (R u65 Z115 65) 71)⟩,⟨Z1041,(R Z5037 u78 78),Z1041,Z1041⟩,⟨Z2072,(R Z5625 u96 96),Z2072,Z2072⟩,⟨(R Z2927 u118 118),Z6849,(R Z2927 u118 118),(R Z2927 u118 118)⟩⟩,⟨⟨(R u7 Z343 7),(R Z4595 u107 107),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R Z1363 u28 28),(R (R Z5261 u22 22) u86 86),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2319,(R Z5702 u100 100),Z2319,Z2319⟩,⟨Z3255,Z7006,Z3255,Z3255⟩⟩,⟨⟨(R u44 Z561 44),(R Z4837 u96 96),(R u44 Z561 44),(R u44 Z561 44)⟩,⟨(R u65 Z1700 65),(R Z5437 u96 96),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u121 Z2538 121),(R Z5796 u107 107),(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3517,Z7202,Z3517,Z3517⟩⟩,⟨⟨Z761,(R Z4959 u78 78),Z761,Z761⟩,⟨Z1911,(R (R Z5525 u93 93) u100 100),Z1911,Z1911⟩,⟨Z2735,(R Z6721 u28 28),Z2735,Z2735⟩,⟨Z3759,Z7456,Z3759,Z3759⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3826,(R (R Z7529 u28 28) u52 52),(R u1 Z16 1)⟩,⟨(R (R Z810 u78 78) u96 96),(R (R Z4986 u78 78) u96 96),(R (R Z810 u78 78) u96 96),(R (R Z810 u78 78) u96 96)⟩,⟨Z1957,(R Z5563 u93 93),Z1957,Z1957⟩,⟨Z2825,(R Z6754 u28 28),Z2825,Z2825⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R (R Z4200 u22 22) u86 86) u93 93),(R (R Z7752 u28 28) u52 52),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u7 Z1149 7),(R (R Z5215 u22 22) u86 86),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u44 Z2151 44),(R Z5656 u100 100),(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),(R Z6891 u28 28),(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4742 u78 78) u107 107),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1390,(R (R (R Z5283 u22 22) u86 86) u107 107),Z1390,Z1390⟩,⟨Z2402,Z5726,Z2402,Z2402⟩,⟨Z3372,Z7061,Z3372,Z3372⟩⟩,⟨⟨Z615,Z4865,Z615,Z615⟩,⟨Z1757,Z5463,Z1757,Z1757⟩,⟨(R Z2610 u122 122),Z5826,(R Z2610 u122 122),(R Z2610 u122 122)⟩,⟨Z3617,Z7269,Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3864,(R (R Z7595 u28 28) u52 52),(R u65 Z33 65)⟩,⟨Z859,(R Z5004 u78 78),Z859,Z859⟩,⟨(R u7 Z1996 7),(R (R Z5588 u96 96) u100 100),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z2856,Z6788,Z2856,Z2856⟩⟩,⟨⟨(R u7 Z314 7),(R (R Z4244 u22 22) u86 86),Z7802,(R u7 Z314 7)⟩,⟨(R u20 Z1200 20),(R (R (R Z5232 u22 22) u86 86) u93 93),(R u20 Z1200 20),(R u20 Z1200 20)⟩,⟨(R u44 Z2243 44),(R (R Z5674 u100 100) u107 107),(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨(R u121 Z3046 121),Z6918,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z481,(R (R Z4778 u22 22) u86 86),Z481,Z481⟩,⟨Z1553,(R (R Z5302 u22 22) u86 86),Z1553,Z1553⟩,⟨Z2443,Z5752,Z2443,Z2443⟩,⟨Z3422,Z7119,Z3422,Z3422⟩⟩,⟨⟨Z665,Z4888,Z665,Z665⟩,⟨(R Z1814 u100 100),Z5486,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2646,Z5860,Z2646,Z2646⟩,⟨Z3665,Z7336,Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z3898 u78 78),(R Z7688 u28 28),(R u65 Z65 65)⟩,⟨(R Z966 u84 84),(R (R Z5021 u78 78) u107 107),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z2046,(R (R Z5608 u96 96) u107 107),Z2046,Z2046⟩,⟨Z2877,Z6833,Z2877,Z2877⟩⟩,⟨⟨(R u71 Z331 71),(R Z4501 u100 100),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u90 Z1317 90),(R (R (R (R Z5249 u22 22) u86 86) u100 100) u107 107),(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨(R u44 Z2259 44),(R Z5690 u100 100),(R u44 Z2259 44),(R u44 Z2259 44)⟩,⟨(R u62 (R u57 Z3130 57) 62),Z6941,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R Z543 u107 107),(R (R Z4814 u93 93) u100 100),(R Z543 u107 107),(R Z543 u107 107)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5424 u93 93),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R (R (R Z2501 u108 108) u110 110) u128 128),Z5779,(R (R (R Z2501 u108 108) u110 110) u128 128),(R (R (R Z2501 u108 108) u110 110) u128 128)⟩,⟨Z3470,Z7179,Z3470,Z3470⟩⟩,⟨⟨(R u7 Z725 7),(R (R (R Z4932 u22 22) u78 78) u86 86),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1879,(R (R Z5511 u93 93) u96 96),Z1879,Z1879⟩,⟨Z2693,(R Z6495 u28 28),Z2693,Z2693⟩,⟨Z3732,Z7416,Z3732,Z3732⟩⟩⟩,⟨⟨⟨Z141,Z4042,Z7717,Z141⟩,⟨Z1062,(R Z5041 u78 78),Z1062,Z1062⟩,⟨(R Z2079 u100 100),(R Z5632 u96 96),(R Z2079 u100 100),(R Z2079 u100 100)⟩,⟨(R u57 Z2937 57),(R Z6854 u52 52),(R u57 Z2937 57),(R u57 Z2937 57)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4606 u107 107),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1369,(R (R Z5265 u22 22) u86 86),Z1369,Z1369⟩,⟨Z2336,(R Z5706 u100 100),Z2336,Z2336⟩,⟨(R (R Z3260 u125 125) u128 128),Z7017,(R (R Z3260 u125 125) u128 128),(R (R Z3260 u125 125) u128 128)⟩⟩,⟨⟨Z575,(R Z4841 u100 100),Z575,Z575⟩,⟨Z1706,(R Z5442 u96 96),Z1706,Z1706⟩,⟨(R u121 Z2547 121),(R Z5803 u107 107),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3524,Z7220,Z3524,Z3524⟩⟩,⟨⟨Z772,(R Z4965 u78 78),Z772,Z772⟩,⟨Z1921,(R (R Z5529 u93 93) u100 100),Z1921,Z1921⟩,⟨Z2744,Z6733,Z2744,Z2744⟩,⟨Z3778,Z7465,Z3778,Z3778⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3832,Z7539,(R u65 Z20 65)⟩,⟨(R u1 Z823 1),(R (R Z4992 u78 78) u100 100),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R (R Z1974 u110 110) u118 118),(R Z5570 u93 93),(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,⟨Z2830,Z6759,Z2830,Z2830⟩⟩,⟨⟨Z269,(R (R (R Z4208 u22 22) u86 86) u100 100),(R (R Z7766 u28 28) u52 52),Z269⟩,⟨(R u71 Z1165 71),(R (R Z5219 u22 22) u86 86),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R (R (R Z2183 u108 108) u110 110) u122 122),(R Z5662 u100 100),(R (R (R Z2183 u108 108) u110 110) u122 122),(R (R (R Z2183 u108 108) u110 110) u122 122)⟩,⟨Z3018,Z6895,Z3018,Z3018⟩⟩,⟨⟨(R u65 Z430 65),(R Z4746 u78 78),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u90 Z1423 90),(R (R Z5287 u22 22) u86 86),(R u90 Z1423 90),(R u90 Z1423 90)⟩,⟨Z2413,Z5732,Z2413,Z2413⟩,⟨Z3378,Z7070,Z3378,Z3378⟩⟩,⟨⟨Z625,(R Z4869 u107 107),Z625,Z625⟩,⟨(R Z1761 u100 100),Z5467,(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨Z2629,Z5835,Z2629,Z2629⟩,⟨Z3633,Z7277,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3874,(R Z7603 u52 52),(R u1 Z37 1)⟩,⟨(R u90 Z899 90),(R Z5009 u78 78),(R u90 Z899 90),(R u90 Z899 90)⟩,⟨(R u71 Z2012 71),(R (R Z5592 u96 96) u100 100),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z2862,Z6800,Z2862,Z2862⟩⟩,⟨⟨(R u71 Z318 71),(R Z4334 u107 107),(R Z7815 u52 52),(R u71 Z318 71)⟩,⟨(R (R Z1231 u84 84) u86 86),(R (R (R Z5236 u22 22) u86 86) u96 96),(R (R Z1231 u84 84) u86 86),(R (R Z1231 u84 84) u86 86)⟩,⟨(R u44 Z2247 44),(R (R Z5678 u100 100) u107 107),(R u44 Z2247 44),(R u44 Z2247 44)⟩,⟨(R u121 Z3059 121),Z6923,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z493,(R (R Z4782 u22 22) u86 86),Z493,Z493⟩,⟨Z1566,(R (R Z5307 u22 22) u86 86),Z1566,Z1566⟩,⟨Z2451,(R Z5756 u107 107),Z2451,Z2451⟩,⟨Z3428,Z7138,Z3428,Z3428⟩⟩,⟨⟨(R Z675 u30 30),Z4895,(R Z675 u30 30),(R Z675 u30 30)⟩,⟨Z1819,Z5493,Z1819,Z1819⟩,⟨Z2651,Z5868,Z2651,Z2651⟩,⟨Z3689,Z7363,Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z3983 u22 22) u86 86),(R Z7692 u28 28),(R u65 Z69 65)⟩,⟨(R u20 Z971 20),(R (R Z5026 u78 78) u107 107),(R u20 Z971 20),(R u20 Z971 20)⟩,⟨Z2054,(R Z5614 u96 96),Z2054,Z2054⟩,⟨(R (R Z2900 u52 52) u64 64),(R Z6840 u28 28),(R (R Z2900 u52 52) u64 64),(R (R Z2900 u52 52) u64 64)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4554 u107 107),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u94 (R u90 Z1325 90) 94),(R (R (R Z5253 u22 22) u86 86) u100 100),(R u94 (R u90 Z1325 90) 94),(R u94 (R u90 Z1325 90) 94)⟩,⟨(R u44 Z2264 44),(R Z5694 u100 100),(R u44 Z2264 44),(R u44 Z2264 44)⟩,⟨(R (R u62 (R Z3194 u30 30) 62) u64 64),Z6964,(R (R u62 (R Z3194 u30 30) 62) u64 64),(R (R u62 (R Z3194 u30 30) 62) u64 64)⟩⟩,⟨⟨Z547,(R Z4825 u93 93),Z547,Z547⟩,⟨(R u1 Z1666 1),(R Z5429 u93 93),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R (R (R Z2506 u108 108) u110 110) u128 128),Z5784,(R (R (R Z2506 u108 108) u110 110) u128 128),(R (R (R Z2506 u108 108) u110 110) u128 128)⟩,⟨Z3495,(R Z7186 u52 52),Z3495,Z3495⟩⟩,⟨⟨(R u71 Z740 71),(R (R (R Z4936 u22 22) u78 78) u86 86),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1897,(R (R Z5515 u93 93) u96 96),Z1897,Z1897⟩,⟨(R Z2713 u100 100),(R Z6533 u28 28),(R Z2713 u100 100),(R Z2713 u100 100)⟩,⟨Z3738,Z7437,Z3738,Z3738⟩⟩⟩,⟨⟨⟨Z163,(R Z4064 u78 78),(R Z7734 u28 28),Z163⟩,⟨(R (R Z1074 u86 86) u93 93),(R Z5049 u78 78),(R (R Z1074 u86 86) u93 93),(R (R Z1074 u86 86) u93 93)⟩,⟨(R u57 Z2086 57),(R Z5639 u96 96),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z2941 57),(R Z6861 u52 52),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u71 Z367 71),(R Z4616 u107 107),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1375,(R (R Z5269 u22 22) u86 86),Z1375,Z1375⟩,⟨(R (R Z2346 u110 110) u125 125),Z5711,(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,⟨Z3321,Z7037,Z3321,Z3321⟩⟩,⟨⟨Z583,(R Z4846 u100 100),Z583,Z583⟩,⟨Z1724,(R Z5447 u100 100),Z1724,Z1724⟩,⟨Z2556,(R Z5807 u107 107),Z2556,Z2556⟩,⟨Z3575,Z7241,Z3575,Z3575⟩⟩,⟨⟨Z780,(R (R Z4971 u78 78) u93 93),Z780,Z780⟩,⟨Z1925,(R Z5536 u93 93),Z1925,Z1925⟩,⟨Z2764,(R Z6738 u28 28),Z2764,Z2764⟩,⟨Z3786,Z7473,Z3786,Z3786⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3805,(R Z7499 u52 52),(R u1 Z6 1)⟩,⟨Z791,(R (R (R Z4979 u78 78) u96 96) u100 100),Z791,Z791⟩,⟨Z1940,(R Z5549 u93 93),Z1940,Z1940⟩,⟨(R Z2771 u125 125),Z6745,(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨(R (R Z192 u84 84) u100 100),(R (R Z4086 u78 78) u107 107),(R Z7741 u28 28),(R (R Z192 u84 84) u100 100)⟩,⟨(R u7 Z1137 7),(R (R (R Z5208 u22 22) u86 86) u93 93),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u121 Z2119 121),(R Z5648 u96 96),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u57 Z2948 57),Z6884,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z387,Z4642,Z387,Z387⟩,⟨Z1381,(R (R Z5275 u22 22) u86 86),Z1381,Z1381⟩,⟨(R u62 Z2360 62),Z5716,(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3335,Z7046,Z3335,Z3335⟩⟩,⟨⟨(R Z594 u108 108),Z4853,(R Z594 u108 108),(R Z594 u108 108)⟩,⟨Z1735,(R Z5452 u100 100),Z1735,Z1735⟩,⟨(R Z2586 u52 52),(R Z5812 u107 107),(R Z2586 u52 52),(R Z2586 u52 52)⟩,⟨Z3593,(R (R Z7255 u28 28) u52 52),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3841,(R Z7586 u52 52),(R u65 Z26 65)⟩,⟨(R u65 Z845 65),(R (R Z4997 u78 78) u100 100),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u7 Z1984 7),(R Z5580 u93 93),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z2848,Z6774,Z2848,Z2848⟩⟩,⟨⟨(R (R Z297 u78 78) u86 86),(R (R (R Z4219 u22 22) u86 86) u107 107),Z7779,(R (R Z297 u78 78) u86 86)⟩,⟨(R u71 Z1174 71),(R (R (R Z5224 u22 22) u86 86) u93 93),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u44 Z2194 44),(R Z5667 u100 100),(R u44 Z2194 44),(R u44 Z2194 44)⟩,⟨(R u57 Z3029 57),Z6901,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z462,(R (R (R Z4771 u22 22) u86 86) u96 96),Z462,Z462⟩,⟨Z1459,(R (R Z5292 u22 22) u86 86),Z1459,Z1459⟩,⟨Z2427,Z5740,Z2427,Z2427⟩,⟨Z3386,Z7075,Z3386,Z3386⟩⟩,⟨⟨(R (R Z650 u78 78) u93 93),(R Z4875 u107 107),(R (R Z650 u78 78) u93 93),(R (R Z650 u78 78) u93 93)⟩,⟨Z1773,(R Z5475 u107 107),Z1773,Z1773⟩,⟨(R Z2635 u52 52),Z5845,(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3644,Z7295,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3879,(R Z7633 u28 28),(R u1 Z42 1)⟩,⟨(R u20 Z926 20),(R Z5014 u78 78),(R u20 Z926 20),(R u20 Z926 20)⟩,⟨(R u71 Z2021 71),(R (R Z5597 u96 96) u100 100),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z2868,Z6813,Z2868,Z2868⟩⟩,⟨⟨(R u71 Z324 71),(R Z4469 u100 100),Z7826,(R u71 Z324 71)⟩,⟨(R u121 (R u90 Z1265 90) 121),(R (R (R Z5242 u22 22) u86 86) u96 96),(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨(R u44 Z2252 44),(R Z5683 u100 100),(R u44 Z2252 44),(R u44 Z2252 44)⟩,⟨(R (R (R Z3118 u108 108) u122 122) u128 128),Z6933,(R (R (R Z3118 u108 108) u122 122) u128 128),(R (R (R Z3118 u108 108) u122 122) u128 128)⟩⟩,⟨⟨Z518,Z4802,Z518,Z518⟩,⟨(R (R Z1601 u93 93) u96 96),(R (R Z5312 u22 22) u86 86),(R (R Z1601 u93 93) u96 96),(R (R Z1601 u93 93) u96 96)⟩,⟨(R u44 Z2459 44),Z5764,(R u44 Z2459 44),(R u44 Z2459 44)⟩,⟨Z3446,Z7153,Z3446,Z3446⟩⟩,⟨⟨(R u7 Z713 7),(R (R (R (R Z4925 u22 22) u78 78) u86 86) u100 100),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u44 Z1827 44),Z5502,(R u44 Z1827 44),(R u44 Z1827 44)⟩,⟨Z2658,Z6029,Z2658,Z2658⟩,⟨Z3707,Z7378,Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4004 u100 100),Z7699,(R u7 (R u1 Z99 1) 7)⟩,⟨(R (R (R u20 Z996 20) u28 28) u52 52),(R Z5034 u78 78),(R (R (R u20 Z996 20) u28 28) u52 52),(R (R (R u20 Z996 20) u28 28) u52 52)⟩,⟨Z2064,(R (R Z5622 u96 96) u107 107),Z2064,Z2064⟩,⟨Z2923,(R (R Z6846 u28 28) u52 52),Z2923,Z2923⟩⟩,⟨⟨(R u7 Z340 7),Z4588,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1341,(R (R Z5258 u22 22) u86 86),Z1341,Z1341⟩,⟨Z2310,(R Z5699 u100 100),Z2310,Z2310⟩,⟨(R Z3234 u64 64),(R (R Z6999 u28 28) u52 52),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u44 Z555 44),(R Z4832 u96 96),(R u44 Z555 44),(R u44 Z555 44)⟩,⟨(R u65 Z1694 65),(R (R Z5434 u96 96) u107 107),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u57 Z2521 57),(R Z5790 u107 107),(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3508,Z7195,Z3508,Z3508⟩⟩,⟨⟨(R u71 Z749 71),(R Z4956 u78 78),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1903,(R (R Z5522 u93 93) u100 100),Z1903,Z1903⟩,⟨(R (R Z2718 u84 84) u100 100),Z6714,(R (R Z2718 u84 84) u100 100),(R (R Z2718 u84 84) u100 100)⟩,⟨Z3754,(R (R Z7451 u28 28) u52 52),Z3754,Z3754⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3823,(R Z7520 u52 52),(R u1 Z13 1)⟩,⟨(R (R Z807 u78 78) u96 96),(R (R Z4983 u78 78) u96 96),(R (R Z807 u78 78) u96 96),(R (R Z807 u78 78) u96 96)⟩,⟨Z1949,(R (R Z5558 u93 93) u107 107),Z1949,Z1949⟩,⟨(R u62 Z2783 62),Z6750,(R u62 Z2783 62),(R u62 Z2783 62)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4195 u22 22) u86 86),(R Z7747 u28 28),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u7 Z1145 7),(R (R Z5212 u22 22) u86 86),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2136,(R Z5653 u100 100),Z2136,Z2136⟩,⟨(R u121 Z2961 121),Z6888,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4739 u78 78) u100 100),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1387,(R (R (R Z5279 u22 22) u86 86) u107 107),Z1387,Z1387⟩,⟨(R u62 Z2367 62),(R Z5722 u107 107),(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3353,(R Z7058 u28 28),Z3353,Z3353⟩⟩,⟨⟨(R Z598 u108 108),Z4860,(R Z598 u108 108),(R Z598 u108 108)⟩,⟨Z1746,Z5457,Z1746,Z1746⟩,⟨Z2602,Z5818,Z2602,Z2602⟩,⟨Z3614,Z7262,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3860,(R Z7591 u28 28),(R u65 Z30 65)⟩,⟨(R u65 Z853 65),(R (R Z5001 u78 78) u100 100),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u7 Z1992 7),(R Z5585 u93 93),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2853,(R Z6783 u28 28),Z2853,Z2853⟩⟩,⟨⟨(R u7 Z305 7),(R (R Z4233 u22 22) u86 86),Z7790,(R u7 Z305 7)⟩,⟨(R u20 Z1189 20),(R (R (R Z5228 u22 22) u86 86) u93 93),(R u20 Z1189 20),(R u20 Z1189 20)⟩,⟨Z2206,(R Z5671 u100 100),Z2206,Z2206⟩,⟨(R u57 Z3033 57),Z6910,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z470,(R (R (R Z4775 u22 22) u86 86) u107 107),Z470,Z470⟩,⟨(R Z1470 u30 30),(R (R Z5299 u22 22) u86 86),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2435,Z5745,Z2435,Z2435⟩,⟨Z3413,Z7098,Z3413,Z3413⟩⟩,⟨⟨Z656,Z4884,Z656,Z656⟩,⟨Z1790,Z5481,Z1790,Z1790⟩,⟨Z2643,Z5855,Z2643,Z2643⟩,⟨Z3651,Z7300,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3883,(R Z7665 u52 52),(R u65 Z62 65)⟩,⟨Z958,(R Z5018 u78 78),Z958,Z958⟩,⟨Z2041,(R Z5602 u96 96),Z2041,Z2041⟩,⟨Z2874,(R Z6829 u28 28),Z2874,Z2874⟩⟩,⟨⟨(R u71 Z328 71),(R Z4486 u100 100),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u121 Z1277 121),(R (R (R Z5246 u22 22) u86 86) u96 96),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u44 Z2256 44),(R Z5687 u100 100),(R u44 Z2256 44),(R u44 Z2256 44)⟩,⟨(R (R (R Z3123 u108 108) u122 122) u128 128),Z6937,(R (R (R Z3123 u108 108) u122 122) u128 128),(R (R (R Z3123 u108 108) u122 122) u128 128)⟩⟩,⟨⟨Z531,Z4811,Z531,Z531⟩,⟨(R Z1605 u93 93),(R Z5421 u93 93),(R Z1605 u93 93),(R Z1605 u93 93)⟩,⟨(R u44 Z2472 44),Z5771,(R u44 Z2472 44),(R u44 Z2472 44)⟩,⟨Z3452,Z7158,Z3452,Z3452⟩⟩,⟨⟨(R u7 Z720 7),(R (R (R Z4929 u22 22) u78 78) u86 86),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u44 Z1836 44),Z5508,(R u44 Z1836 44),(R u44 Z1836 44)⟩,⟨Z2663,(R Z6409 u28 28),Z2663,Z2663⟩,⟨Z3713,(R Z7409 u52 52),Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4024,Z7705,(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z1044 u22 22),(R Z5038 u78 78),(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨Z2076,(R Z5626 u96 96),Z2076,Z2076⟩,⟨(R (R Z2928 u118 118) u128 128),Z6850,(R (R Z2928 u118 118) u128 128),(R (R Z2928 u118 118) u128 128)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4596 u107 107),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R Z1364 u28 28),(R (R Z5262 u22 22) u86 86),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2320,(R Z5703 u100 100),Z2320,Z2320⟩,⟨Z3257,(R Z7007 u52 52),Z3257,Z3257⟩⟩,⟨⟨(R u44 Z564 44),(R Z4838 u100 100),(R u44 Z564 44),(R u44 Z564 44)⟩,⟨(R u65 Z1701 65),(R Z5438 u96 96),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u121 Z2541 121),(R Z5799 u107 107),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3519,Z7204,Z3519,Z3519⟩⟩,⟨⟨Z765,(R Z4960 u78 78),Z765,Z765⟩,⟨Z1914,(R (R Z5526 u93 93) u100 100),Z1914,Z1914⟩,⟨Z2738,Z6724,Z2738,Z2738⟩,⟨Z3763,Z7458,Z3763,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3828,Z7536,(R u1 Z17 1)⟩,⟨Z811,(R (R Z4989 u78 78) u96 96),Z811,Z811⟩,⟨Z1963,(R Z5564 u93 93),Z1963,Z1963⟩,⟨Z2826,Z6755,Z2826,Z2826⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R (R Z4203 u22 22) u86 86) u96 96),(R Z7753 u28 28),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u71 Z1158 71),(R (R Z5216 u22 22) u86 86),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2154,(R Z5659 u100 100),Z2154,Z2154⟩,⟨(R u62 (R u57 Z2966 57) 62),Z6892,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4743 u78 78),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1391,(R (R (R Z5284 u22 22) u86 86) u107 107),Z1391,Z1391⟩,⟨Z2404,Z5727,Z2404,Z2404⟩,⟨Z3373,Z7063,Z3373,Z3373⟩⟩,⟨⟨Z618,Z4866,Z618,Z618⟩,⟨Z1758,(R Z5464 u107 107),Z1758,Z1758⟩,⟨(R (R Z2611 u118 118) u122 122),Z5830,(R (R Z2611 u118 118) u122 122),(R (R Z2611 u118 118) u122 122)⟩,⟨Z3619,(R Z7270 u52 52),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3866,(R Z7596 u28 28),(R u65 Z34 65)⟩,⟨Z864,(R Z5005 u78 78),Z864,Z864⟩,⟨(R u7 Z1997 7),(R (R (R Z5589 u96 96) u100 100) u107 107),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z2858,(R Z6791 u52 52),Z2858,Z2858⟩⟩,⟨⟨(R u7 Z315 7),(R (R Z4247 u22 22) u86 86),(R Z7806 u52 52),(R u7 Z315 7)⟩,⟨Z1202,(R (R (R Z5233 u22 22) u86 86) u93 93),Z1202,Z1202⟩,⟨(R u44 Z2244 44),(R (R Z5675 u100 100) u107 107),(R u44 Z2244 44),(R u44 Z2244 44)⟩,⟨(R u121 Z3048 121),Z6919,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u90 Z482 90),(R (R Z4779 u22 22) u86 86),(R u90 Z482 90),(R u90 Z482 90)⟩,⟨Z1554,(R (R Z5304 u22 22) u86 86),Z1554,Z1554⟩,⟨(R Z2448 u107 107),(R Z5753 u107 107),(R Z2448 u107 107),(R Z2448 u107 107)⟩,⟨Z3424,Z7121,Z3424,Z3424⟩⟩,⟨⟨Z667,Z4889,Z667,Z667⟩,⟨(R (R Z1815 u100 100) u107 107),Z5487,(R (R Z1815 u100 100) u107 107),(R (R Z1815 u100 100) u107 107)⟩,⟨Z2647,Z5862,Z2647,Z2647⟩,⟨Z3670,Z7344,Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z3939 u107 107),(R Z7689 u28 28),(R u65 Z66 65)⟩,⟨(R Z967 u84 84),(R (R Z5022 u78 78) u107 107),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z2047,(R Z5609 u96 96),Z2047,Z2047⟩,⟨Z2878,Z6834,Z2878,Z2878⟩⟩,⟨⟨(R u71 Z332 71),(R Z4508 u100 100),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u94 (R u90 Z1319 90) 94),(R (R (R Z5250 u22 22) u86 86) u100 100),(R u94 (R u90 Z1319 90) 94),(R u94 (R u90 Z1319 90) 94)⟩,⟨(R u44 Z2260 44),(R Z5691 u100 100),(R u44 Z2260 44),(R u44 Z2260 44)⟩,⟨(R u62 (R u57 Z3131 57) 62),Z6943,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R Z544 u107 107),(R (R Z4817 u93 93) u107 107),(R Z544 u107 107),(R Z544 u107 107)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5425 u93 93),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R (R (R Z2503 u108 108) u110 110) u128 128),Z5780,(R (R (R Z2503 u108 108) u110 110) u128 128),(R (R (R Z2503 u108 108) u110 110) u128 128)⟩,⟨Z3471,Z7181,Z3471,Z3471⟩⟩,⟨⟨(R u71 Z733 71),(R (R (R Z4933 u22 22) u78 78) u86 86),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1893,(R (R (R Z5512 u93 93) u96 96) u107 107),Z1893,Z1893⟩,⟨Z2694,Z6497,Z2694,Z2694⟩,⟨Z3733,Z7418,Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u20 Z158 20),Z4046,(R Z7725 u52 52),(R u20 Z158 20)⟩,⟨(R (R Z1070 u86 86) u93 93),(R Z5044 u78 78),(R (R Z1070 u86 86) u93 93),(R (R Z1070 u86 86) u93 93)⟩,⟨(R Z2081 u100 100),(R Z5633 u96 96),(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨(R u57 Z2938 57),Z6855,(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R u71 Z364 71),(R Z4608 u107 107),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1370,(R (R Z5266 u22 22) u86 86),Z1370,Z1370⟩,⟨(R (R Z2342 u110 110) u125 125),(R Z5707 u100 100),(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,⟨(R (R Z3261 u125 125) u128 128),(R Z7020 u52 52),(R (R Z3261 u125 125) u128 128),(R (R Z3261 u125 125) u128 128)⟩⟩,⟨⟨Z577,(R Z4842 u100 100),Z577,Z577⟩,⟨Z1712,(R Z5444 u100 100),Z1712,Z1712⟩,⟨(R u121 Z2548 121),(R Z5804 u107 107),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3525,Z7227,Z3525,Z3525⟩⟩,⟨⟨Z774,(R (R (R Z4966 u78 78) u93 93) u96 96),Z774,Z774⟩,⟨Z1922,(R (R Z5530 u93 93) u100 100),Z1922,Z1922⟩,⟨Z2757,Z6734,Z2757,Z2757⟩,⟨Z3780,(R Z7466 u52 52),Z3780,Z3780⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3833,Z7547,(R u65 Z21 65)⟩,⟨(R u1 Z825 1),(R (R (R Z4993 u78 78) u100 100) u107 107),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R (R Z1975 u110 110) u118 118),(R Z5571 u93 93),(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,⟨Z2832,(R Z6762 u52 52),Z2832,Z2832⟩⟩,⟨⟨(R Z270 u22 22),(R (R Z4209 u22 22) u86 86),Z7769,(R Z270 u22 22)⟩,⟨(R u71 Z1167 71),(R (R Z5220 u22 22) u86 86),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R (R (R Z2185 u108 108) u110 110) u122 122),(R (R Z5663 u100 100) u107 107),(R (R (R Z2185 u108 108) u110 110) u122 122),(R (R (R Z2185 u108 108) u110 110) u122 122)⟩,⟨(R u57 Z3019 57),Z6896,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4747 u78 78),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u90 Z1424 90),(R (R Z5288 u22 22) u86 86),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨Z2422,Z5733,Z2422,Z2422⟩,⟨Z3380,Z7071,Z3380,Z3380⟩⟩,⟨⟨Z638,(R Z4870 u107 107),Z638,Z638⟩,⟨(R Z1762 u100 100),Z5471,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨Z2630,Z5836,Z2630,Z2630⟩,⟨Z3635,Z7284,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3875,Z7604,(R u1 Z38 1)⟩,⟨(R u90 Z910 90),(R Z5010 u78 78),(R u90 Z910 90),(R u90 Z910 90)⟩,⟨(R u71 Z2013 71),(R (R Z5593 u96 96) u100 100),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z2863,Z6801,Z2863,Z2863⟩⟩,⟨⟨(R u71 Z319 71),Z4365,(R Z7817 u52 52),(R u71 Z319 71)⟩,⟨(R (R Z1233 u84 84) u96 96),(R (R (R Z5237 u22 22) u86 86) u96 96),(R (R Z1233 u84 84) u96 96),(R (R Z1233 u84 84) u96 96)⟩,⟨(R u44 Z2248 44),(R (R Z5679 u100 100) u107 107),(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨(R Z3069 u107 107),Z6924,(R Z3069 u107 107),(R Z3069 u107 107)⟩⟩,⟨⟨Z503,(R (R Z4783 u22 22) u86 86),Z503,Z503⟩,⟨Z1571,(R (R Z5308 u22 22) u86 86),Z1571,Z1571⟩,⟨(R Z2452 u107 107),(R Z5757 u107 107),(R Z2452 u107 107),(R Z2452 u107 107)⟩,⟨Z3430,Z7142,Z3430,Z3430⟩⟩,⟨⟨(R Z676 u30 30),Z4901,(R Z676 u30 30),(R Z676 u30 30)⟩,⟨(R u44 Z1820 44),Z5496,(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨Z2652,Z5869,Z2652,Z2652⟩,⟨Z3690,Z7367,Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z3984 u22 22) u86 86),(R (R Z7695 u28 28) u52 52),(R u65 Z70 65)⟩,⟨(R u20 Z973 20),(R (R Z5027 u78 78) u107 107),(R u20 Z973 20),(R u20 Z973 20)⟩,⟨Z2055,(R Z5615 u96 96),Z2055,Z2055⟩,⟨(R (R Z2904 u52 52) u64 64),(R Z6841 u28 28),(R (R Z2904 u52 52) u64 64),(R (R Z2904 u52 52) u64 64)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4556 u107 107),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u94 (R u90 Z1326 90) 94),(R (R (R Z5254 u22 22) u86 86) u100 100),(R u94 (R u90 Z1326 90) 94),(R u94 (R u90 Z1326 90) 94)⟩,⟨(R u44 Z2266 44),(R Z5695 u100 100),(R u44 Z2266 44),(R u44 Z2266 44)⟩,⟨Z3211,Z6965,Z3211,Z3211⟩⟩,⟨⟨Z548,(R (R Z4826 u96 96) u100 100),Z548,Z548⟩,⟨(R u1 Z1672 1),(R Z5430 u93 93),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2507,Z5785,Z2507,Z2507⟩,⟨Z3498,Z7191,Z3498,Z3498⟩⟩,⟨⟨(R u71 Z742 71),(R (R Z4952 u78 78) u93 93),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1898,(R (R Z5516 u93 93) u96 96),Z1898,Z1898⟩,⟨(R Z2714 u84 84),(R (R Z6563 u28 28) u52 52),(R Z2714 u84 84),(R Z2714 u84 84)⟩,⟨Z3739,(R Z7444 u28 28),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R Z188 u84 84),(R (R Z4068 u78 78) u93 93),(R Z7735 u28 28),(R Z188 u84 84)⟩,⟨(R Z1075 u93 93),(R Z5052 u78 78),(R Z1075 u93 93),(R Z1075 u93 93)⟩,⟨(R u57 Z2089 57),(R Z5641 u96 96),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z2942 57),Z6864,(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R u71 Z368 71),(R Z4618 u107 107),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1376,(R (R Z5270 u22 22) u86 86),Z1376,Z1376⟩,⟨(R u62 Z2351 62),Z5712,(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3323,Z7038,Z3323,Z3323⟩⟩,⟨⟨Z584,(R Z4847 u100 100),Z584,Z584⟩,⟨Z1726,(R Z5448 u100 100),Z1726,Z1726⟩,⟨Z2560,(R Z5808 u107 107),Z2560,Z2560⟩,⟨Z3577,Z7247,Z3577,Z3577⟩⟩,⟨⟨Z781,(R (R Z4972 u78 78) u93 93),Z781,Z781⟩,⟨Z1928,(R Z5540 u93 93),Z1928,Z1928⟩,⟨(R (R Z2766 u118 118) u125 125),Z6739,(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩,⟨Z3787,Z7480,Z3787,Z3787⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35588 ok35588)
