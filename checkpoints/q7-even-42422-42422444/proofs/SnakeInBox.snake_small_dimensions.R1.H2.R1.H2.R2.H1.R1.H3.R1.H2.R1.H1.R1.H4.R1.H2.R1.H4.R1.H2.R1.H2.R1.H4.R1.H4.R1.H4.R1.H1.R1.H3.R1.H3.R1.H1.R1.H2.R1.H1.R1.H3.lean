import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1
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
private def s25570 : Store4 := (node (node (node (node (node (node (lf 548899) (lf 9150422815860589019164) (lf 548899) (lf 548899)) (node (lf 103915728511141) (lf 8486421110491804434490) (lf 103915728511141) (lf 103915728511141)) (node (lf 6107619411) (lf 1130525563267301412) (lf 6107619411) (lf 6107619411)) (node (lf 1728691) (lf 8560081968405024210970) (lf 1728691) (lf 1728691))) (node (node (lf 1543675923) (lf 116560447045686) (lf 1543675923) (lf 1543675923)) (node (lf 93696104730989123407855654) (lf 9150548940839411433544) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 9224371956933029609626) (lf 134705073340504) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3162391) (lf 828755795830571050) (lf 3162391) (lf 3162391))) (node (node (lf 1270046982634954770) (lf 136354877866086) (lf 1270046982634954770) (lf 1270046982634954770)) (node (lf 35738356228129) (lf 1053967665586847844) (lf 35738356228129) (lf 35738356228129)) (node (lf 57731139018789) (lf 6124985642184786214924) (lf 57731139018789) (lf 57731139018789)) (node (lf 3539285) (lf 130849266401360) (lf 3539285) (lf 3539285))) (node (node (lf 11476983971) (lf 1008905281033994292) (lf 11476983971) (lf 11476983971)) (node (lf 44535120437257) (lf 1103473178103300116) (lf 44535120437257) (lf 44535120437257)) (node (lf 9224444023324234498250) (lf 792714904183635988) (lf 9224444023324234498250) (lf 9224444023324234498250)) (lf 981884783653765174))) (node (node (node (lf 4630683653) (lf 9150503880653881835548) (lf 4630683653) (lf 4630683653)) (node (lf 12819226795) (lf 1035930177333149754) (lf 12819226795) (lf 12819226795)) (node (lf 1531272257522516036) (lf 1130507971483648042) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 16577781975) (lf 8560081971703559094304) (lf 16577781975) (lf 16577781975))) (node (node (lf 10182981046450943836164) (lf 14227767360) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 1515577) (lf 8486529206778466173004) (lf 1515577) (lf 1515577)) (node (lf 69825498701915) (lf 630578719991365640) (lf 69825498701915) (lf 69825498701915)) (node (lf 3227943) (lf 882802289893998640) (lf 3227943) (lf 3227943))) (node (node (lf 18143888236557) (lf 1116987273641459756) (lf 18143888236557) (lf 18143888236557)) (node (lf 1859779) (lf 1103469878763061256) (lf 1859779) (lf 1859779)) (node (lf 13208400242012188368994) (lf 6789095450437302304780) (lf 13208400242012188368994) (lf 13208400242012188368994)) (lf 3375461)) (node (node (lf 125905692565637) (lf 8855274924974350483510) (lf 125905692565637) (lf 125905692565637)) (node (lf 58829979623499) (lf 1103473178237517846) (lf 58829979623499) (lf 58829979623499)) (node (lf 1957999) (lf 720658409657204758) (lf 1957999) (lf 1957999)) (lf 9329164352))) (node (node (node (lf 1269899) (lf 98967589650476) (lf 1269899) (lf 1269899)) (node (lf 3959873587) (lf 116556688949312) (lf 3959873587) (lf 3959873587)) (node (lf 14967038103) (lf 1130534360165761072) (lf 14967038103) (lf 14967038103)) (node (lf 2056429) (lf 765702101975515172) (lf 2056429) (lf 2056429))) (node (node (lf 152835740327954) (lf 13422805064) (lf 152835740327954) (lf 152835740327954)) (node (lf 103916399648923) (lf 9150593983432754987092) (lf 103916399648923) (lf 103916399648923)) (node (lf 1008928926440472734) (lf 6493992579054663139336) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3359031) (lf 7453367412465659838520) (lf 3359031) (lf 3359031))) (node (node (lf 6936696433977169445004) (lf 6863008549512073887796) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 117111747322053) (lf 134699301863432) (lf 117111747322053) (lf 117111747322053)) (node (lf 62129454243941) (lf 8781442889593360089100) (lf 62129454243941) (lf 62129454243941)) (lf 3309935)) (node (node (lf 100067236438178) (lf 8043699250522946633782) (lf 100067236438178) (lf 100067236438178)) (node (lf 8634058124478159274122) (lf 1130496975293464602) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1076488969238724782) (lf 8560081966206000955414) (lf 1076488969238724782) (lf 1076488969238724782)) (lf 136348771008632))) (node (node (node (lf 1695883) (lf 102266661453876) (lf 1695883) (lf 1695883)) (node (lf 1387139475112755220) (lf 1117019159478976576) (lf 1387139475112755220) (lf 1387139475112755220)) (node (lf 12691900407449987481672) (lf 138001460691006) (lf 12691900407449987481672) (lf 12691900407449987481672)) (node (lf 1040481) (lf 6789194543922755797030) (lf 1040481) (lf 1040481))) (node (node (lf 10134659209) (lf 136353804124246) (lf 10134659209) (lf 10134659209)) (node (lf 1564735) (lf 9150612001129799385178) (lf 1564735) (lf 1564735)) (node (lf 15101296800) (lf 7231979435594699227144) (lf 15101296800) (lf 15101296800)) (node (lf 3227973) (lf 1071961172301512766) (lf 3227973) (lf 3227973))) (node (node (lf 8191210140627843104918) (lf 1116991671687970868) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 14430052547) (lf 1103473177566429196) (lf 14430052547) (lf 14430052547)) (node (lf 136905372803301) (lf 8781695091172493295628) (lf 136905372803301) (lf 136905372803301)) (lf 1116978478823964700)) (node (node (lf 6862972516324592599178) (lf 8855491097756464660534) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 1062970472097464460) (lf 1130507970812559392) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 679987) (lf 82469278318614) (lf 679987) (lf 679987)) (lf 6715425576528734748700)))) (node (node (node (node (lf 1335429) (lf 981870486714056732) (lf 1335429) (lf 1335429)) (node (lf 130303739076749) (lf 954865384040333370) (lf 130303739076749) (lf 130303739076749)) (node (lf 14698586323) (lf 1130504672680280102) (lf 14698586323) (lf 14698586323)) (node (lf 2007253) (lf 855768596964950042) (lf 2007253) (lf 2007253))) (node (node (lf 10403094675) (lf 125356540198966) (lf 10403094675) (lf 10403094675)) (node (lf 105015777091751) (lf 9150611991234194735176) (lf 105015777091751) (lf 105015777091751)) (node (lf 14832853205) (lf 1130531064717836382) (lf 14832853205) (lf 14832853205)) (node (lf 3293463) (lf 93464394596394) (lf 3293463) (lf 3293463))) (node (node (lf 120407060603027) (lf 15704506474) (lf 120407060603027) (lf 120407060603027)) (node (lf 4362592289) (lf 1080990362862747750) (lf 4362592289) (lf 4362592289)) (node (lf 1603338648727093284) (lf 7010429357724455305228) (lf 1603338648727093284) (lf 1603338648727093284)) (node (lf 3277145) (lf 1071978764487606360) (lf 3277145) (lf 3277145))) (node (node (lf 15235113123) (lf 1053941277307781172) (lf 15235113123) (lf 15235113123)) (node (lf 57730333810761) (lf 1103483073708097556) (lf 57730333810761) (lf 57730333810761)) (node (lf 9224444022773874507946) (lf 7453367392674450538516) (lf 9224444022773874507946) (lf 9224444022773874507946)) (lf 102263910039610))) (node (node (node (lf 11074084997) (lf 8265105201110486532124) (lf 11074084997) (lf 11074084997)) (node (lf 16040583343) (lf 954873077803057216) (lf 16040583343) (lf 16040583343)) (node (lf 117112149942421) (lf 1130525563669954602) (lf 117112149942421) (lf 117112149942421)) (node (lf 2039929) (lf 8781478929385495396384) (lf 2039929) (lf 2039929))) (node (node (lf 14295408787) (lf 15301640256) (lf 14295408787) (lf 14295408787)) (node (lf 66524816023605) (lf 9150621000632472748108) (lf 66524816023605) (lf 66524816023605)) (node (lf 1576329145255452758) (lf 7010429355525432049672) (lf 1576329145255452758) (lf 1576329145255452758)) (node (lf 3162411) (lf 1044931877553176624) (lf 3162411) (lf 3162411))) (node (node (lf 1279039888305635340) (lf 9150539918246993887276) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 55530236715075) (lf 1130494775062216712) (lf 55530236715075) (lf 55530236715075)) (node (lf 135805726957799) (lf 6789122472035066576908) (lf 135805726957799) (lf 135805726957799)) (lf 3506533)) (node (node (lf 1026915284114751620) (lf 954863182198341686) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 120410416455883) (lf 1103483073842315286) (lf 120410416455883) (lf 120410416455883)) (node (lf 69826438324327) (lf 747680007421476886) (lf 69826438324327) (lf 69826438324327)) (lf 1008918476045942860))) (node (node (node (lf 3020005381) (lf 112161729380396) (lf 3020005381) (lf 3020005381)) (node (lf 12148170899) (lf 1008926169741606976) (lf 12148170899) (lf 12148170899)) (node (lf 48934106603593) (lf 1130514569493037112) (lf 48934106603593) (lf 48934106603593)) (node (lf 2007261) (lf 792723699739787300) (lf 2007261) (lf 2007261))) (node (node (lf 1252047979033059346) (lf 136353133035596) (lf 1252047979033059346) (lf 1252047979033059346)) (node (lf 9224227824150620029098) (lf 1035944470984310868) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 53332690018337) (lf 747672310303211528) (lf 53332690018337) (lf 53332690018337)) (node (lf 3359035) (lf 101160975990840) (lf 3359035) (lf 3359035))) (node (node (lf 8117414155484147122316) (lf 819754096684089396) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 117111478853765) (lf 1103503963624030216) (lf 117111478853765) (lf 117111478853765)) (node (lf 62129454243913) (lf 828739302619283468) (lf 62129454243913) (lf 62129454243913)) (lf 3424627)) (node (node (lf 1400875) (lf 9150539923744552026166) (lf 1400875) (lf 1400875)) (node (lf 42336231399437) (lf 1130514567479771162) (lf 42336231399437) (lf 42336231399437)) (node (lf 62129856716849) (lf 8560117995003019984918) (lf 62129856716849) (lf 62129856716849)) (lf 10469507100))) (node (node (node (lf 113261375897738) (lf 116560312827956) (lf 113261375897738) (lf 113261375897738)) (node (lf 101716973625493) (lf 1117024657037197376) (lf 101716973625493) (lf 101716973625493)) (node (lf 1558297154224275482) (lf 134703328395332) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 991297) (lf 828753596270444582) (lf 991297) (lf 991297))) (node (node (lf 12416376969) (lf 14630764634) (lf 12416376969) (lf 12416376969)) (node (lf 69823216705591) (lf 1117012562812010586) (lf 69823216705591) (lf 69823216705591)) (node (lf 7181492323) (lf 882780299124572168) (lf 7181492323) (lf 7181492323)) (node (lf 3195211) (lf 909834882774548548) (lf 3195211) (lf 3195211))) (node (node (lf 123705863954589) (lf 8412616116499787612212) (lf 123705863954589) (lf 123705863954589)) (node (lf 15503909065) (lf 1130507969470382092) (lf 15503909065) (lf 15503909065)) (node (lf 1080992019110461640) (lf 675621313334919188) (lf 1080992019110461640) (lf 1080992019110461640)) (lf 12214951990)) (node (node (lf 8633913991695749628042) (lf 900822184887844922) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 14966972619) (lf 137999447359520) (lf 14966972619) (lf 14966972619)) (node (lf 2007267) (lf 1071939182068957206) (lf 2007267) (lf 2007267)) (lf 6863008536317934354460)))) (node (node (node (node (lf 1597579) (lf 1080949679992602652) (lf 1597579) (lf 1597579)) (node (lf 8707709976289488486540) (lf 8265123232001670463546) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 14430134467) (lf 134701315194918) (lf 14430134467) (lf 14430134467)) (node (lf 8523800663) (lf 1071941381092212762) (lf 8523800663) (lf 8523800663))) (node (node (lf 12013723795) (lf 136351656640566) (lf 12013723795) (lf 12013723795)) (node (lf 105015642841239) (lf 1117002667207360584) (lf 105015642841239) (lf 105015642841239)) (node (lf 15101305037) (lf 5460866824533992112136) (lf 15101305037) (lf 15101305037)) (node (lf 3375389) (lf 7231952435987167510576) (lf 3375389) (lf 3375389))) (node (node (lf 120409073868947) (lf 9150395803058917769260) (lf 120409073868947) (lf 120409073868947)) (node (lf 5033730115) (lf 1117024657439916144) (lf 5033730115) (lf 5033730115)) (node (lf 128108474179749) (lf 666609716570521612) (lf 128108474179749) (lf 128108474179749)) (lf 3473755)) (node (node (lf 55528894275589) (lf 7379535399074901999670) (lf 55528894275589) (lf 55528894275589)) (node (lf 12101532535098593321028) (lf 134700107169812) (lf 12101532535098593321028) (lf 12101532535098593321028)) (node (lf 15906726061) (lf 1071938082557263892) (lf 15906726061) (lf 15906726061)) (lf 1053944576715079738))) (node (node (node (lf 13221601413) (lf 9150611967044938924060) (lf 13221601413) (lf 13221601413)) (node (lf 1369155863667154988) (lf 109959619084352) (lf 1369155863667154988) (lf 1369155863667154988)) (node (lf 1098995421161226388) (lf 1130507971886301232) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 136905775456441) (lf 882793493264105504) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 12147990677) (lf 16643981376) (lf 12147990677) (lf 12147990677)) (node (lf 16711622839) (lf 9150666036628746534988) (lf 16711622839) (lf 16711622839)) (node (lf 123710025162959) (lf 7231799291609604079624) (lf 123710025162959) (lf 123710025162959)) (node (lf 3457325) (lf 8560289146082511536176) (lf 3457325) (lf 3457325))) (node (node (lf 88521223397517) (lf 1008900882987483180) (lf 88521223397517) (lf 88521223397517)) (node (lf 55531042086981) (lf 1130500272620437512) (lf 55531042086981) (lf 55531042086981)) (node (lf 15638257831) (lf 6789140486433576091660) (lf 15638257831) (lf 15638257831)) (lf 3342697)) (node (node (lf 1368103) (lf 1035927976698970166) (lf 1368103) (lf 1368103)) (node (lf 129207314784459) (lf 134700241387542) (lf 129207314784459) (lf 129207314784459)) (node (lf 132507192090831) (lf 8560054944608236683286) (lf 132507192090831) (lf 132507192090831)) (lf 1117012563684425818))) (node (node (node (lf 112711552966797) (lf 123156845821996) (lf 112711552966797) (lf 112711552966797)) (node (lf 12550824099) (lf 1035951066443415616) (lf 12550824099) (lf 12550824099)) (node (lf 66526426882121) (lf 1103503966845255736) (lf 66526426882121) (lf 66526426882121)) (node (lf 1810621) (lf 7231952429390097743908) (lf 1810621) (lf 1810621))) (node (node (lf 12282224791) (lf 125358553464916) (lf 12282224791) (lf 12282224791)) (node (lf 9224227823600260169882) (lf 9150666041026793046100) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 53332287299617) (lf 765686709349597192) (lf 53332287299617) (lf 53332287299617)) (node (lf 3211583) (lf 882809985938522174) (lf 3211583) (lf 3211583))) (node (node (lf 12819112095) (lf 9150422829054728552500) (lf 12819112095) (lf 12819112095)) (node (lf 125907840311429) (lf 1130534357481406472) (lf 125907840311429) (lf 125907840311429)) (node (lf 66528037642313) (lf 855760900920426508) (lf 66528037642313) (lf 66528037642313)) (lf 3449251)) (node (node (lf 102816082665643) (lf 8486484158687564480566) (lf 102816082665643) (lf 102816082665643)) (node (lf 121509793849541) (lf 1130531060154433562) (lf 121509793849541) (lf 121509793849541)) (node (lf 132507192074417) (lf 855766398478565398) (lf 132507192074417) (lf 132507192074417)) (lf 123155772080156))) (node (node (node (lf 663565) (lf 126455917625396) (lf 663565) (lf 663565)) (node (lf 9002839869819446395028) (lf 8412634141893413404744) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 122610379350171) (lf 138002265931850) (lf 122610379350171) (lf 122610379350171)) (node (lf 3162371) (lf 855775194571587622) (lf 3162371) (lf 3162371))) (node (node (lf 12416458889) (lf 136354475212896) (lf 12416458889) (lf 12416458889)) (node (lf 105015911309471) (lf 1035951068054077536) (lf 105015911309471) (lf 105015911309471)) (node (lf 15369789603) (lf 909801896888844296) (lf 15369789603) (lf 15369789603)) (node (lf 3490125) (lf 1044942872669519940) (lf 3490125) (lf 3490125))) (node (node (lf 1335331) (lf 9150539922645040398388) (lf 1335331) (lf 1335331)) (node (lf 117661570236610) (lf 1130525561656688652) (lf 117661570236610) (lf 117661570236610)) (node (lf 61030076604459) (lf 7010456383720266088468) (lf 61030076604459) (lf 61030076604459)) (lf 1138814)) (node (node (lf 24741897609229) (lf 981886979388473402) (lf 24741897609229) (lf 24741897609229)) (node (lf 16040845519) (lf 1103509462792863776) (lf 16040845519) (lf 16040845519)) (node (lf 2023651) (lf 7010483408616565243930) (lf 2023651) (lf 2023651)) (lf 8633895967397272535068)))) (node (node (node (node (lf 873787397950750852) (lf 8412616103305648078876) (lf 873787397950750852) (lf 873787397950750852)) (node (lf 11879702695) (lf 1008908579568877626) (lf 11879702695) (lf 11879702695)) (node (lf 1744981) (lf 1130534359494672422) (lf 1744981) (lf 1744981)) (node (lf 7986667575) (lf 6789149504627947126816) (lf 7986667575) (lf 7986667575))) (node (node (lf 7748434236364146507923) (lf 136351925076026) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 9076653869361651925142) (lf 981896877409255500) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 14832738461) (lf 6272523563778688778248) (lf 14832738461) (lf 14832738461)) (node (lf 3178789) (lf 8560118009296671146032) (lf 3178789) (lf 3178789))) (node (node (lf 8043618171440365453450) (lf 8633913990591875072044) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 14161584323) (lf 1103464381204840456) (lf 14161584323) (lf 14161584323)) (node (lf 9003074083391570215076) (lf 7231799293808627335180) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3293535)) (node (node (lf 125905692565667) (lf 8043618185729653817398) (lf 125905692565667) (lf 125905692565667)) (node (lf 15638012041) (lf 1130488178931875862) (lf 15638012041) (lf 15638012041)) (node (lf 15906676941) (lf 693636811356061718) (lf 15906676941) (lf 15906676941)) (lf 116557561364544))) (node (node (node (lf 1122313) (lf 1053928083168247836) (lf 1122313) (lf 1122313)) (node (lf 16107577516) (lf 112158642372672) (lf 16107577516) (lf 16107577516)) (node (lf 52232775720983) (lf 138000521101360) (lf 52232775720983) (lf 52232775720983)) (node (lf 136905574121656) (lf 1071944679627096096) (lf 136905574121656) (lf 136905574121656))) (node (node (lf 14295670933) (lf 123158724870216) (lf 14295670933) (lf 14295670933)) (node (lf 34638576050203) (lf 9150548947436481200212) (lf 34638576050203) (lf 34638576050203)) (node (lf 1008928926708973774) (lf 693629114774667272) (lf 1008928926708973774) (lf 1008928926708973774)) (node (lf 3424565) (lf 855785089639366712) (lf 3424565) (lf 3424565))) (node (node (lf 88521223348365) (lf 8855473077860397006892) (lf 88521223348365) (lf 88521223348365)) (node (lf 125907571876035) (lf 1103489669972656136) (lf 125907571876035) (lf 125907571876035)) (node (lf 16040911015) (lf 765688908372852748) (lf 16040911015) (lf 16040911015)) (lf 3506539)) (node (node (lf 161635054829607) (lf 100064014368822) (lf 161635054829607) (lf 161635054829607)) (node (lf 8043708269824413548682) (lf 1103509462121775126) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 131407411994831) (lf 7453277321781414592534) (lf 131407411994831) (lf 131407411994831)) (lf 1117019160754192486))) (node (node (node (lf 918828892453707914) (lf 131952938975276) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 31339638464533) (lf 123153758814272) (lf 31339638464533) (lf 31339638464533)) (node (lf 66526963769417) (lf 1130511271360757822) (lf 66526963769417) (lf 66526963769417)) (node (lf 8523604031) (lf 7453367401470543560740) (lf 8523604031) (lf 8523604031))) (node (node (lf 118209782145171) (lf 14228111444) (lf 118209782145171) (lf 118209782145171)) (node (lf 12685058221) (lf 1008923972731666518) (lf 12685058221) (lf 12685058221)) (node (lf 15101313244) (lf 7010591485112017682440) (lf 15101313244) (lf 15101313244)) (node (lf 3547567) (lf 104459510874174) (lf 3547567) (lf 3547567))) (node (node (lf 14966579355) (lf 981883680853590068) (lf 14966579355) (lf 14966579355)) (node (lf 8412634141899923931268) (lf 1130488178260787212) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 128108608659657) (lf 1044912086343876620) (lf 128108608659657) (lf 128108608659657)) (lf 3383707)) (node (node (lf 129205167038635) (lf 9150593966940080570422) (lf 129205167038635) (lf 129205167038635)) (node (lf 121509793800333) (lf 1130496975696117792) (lf 121509793800333) (lf 121509793800333)) (node (lf 132507124957360) (lf 882787995705966614) (lf 132507124957360) (lf 132507124957360)) (lf 10470015004))) (node (node (node (lf 401441) (lf 102266795671606) (lf 401441) (lf 401441)) (node (lf 34638441930791) (lf 8412670170690432434248) (lf 34638441930791) (lf 34638441930791)) (node (lf 122610245066907) (lf 16442392656) (lf 122610245066907) (lf 122610245066907)) (node (lf 3178773) (lf 91265371340838) (lf 3178773) (lf 3178773))) (node (node (lf 101165808402568) (lf 136354743648356) (lf 101165808402568) (lf 101165808402568)) (node (lf 105015844126878) (lf 9150666047623862812768) (lf 105015844126878) (lf 105015844126878)) (node (lf 15772442819) (lf 5534689831825006821388) (lf 15772442819) (lf 15772442819)) (node (lf 3391829) (lf 999910174259609674) (lf 3391829) (lf 3391829))) (node (node (lf 11208532131) (lf 9150566944242804670516) (lf 11208532131) (lf 11208532131)) (node (lf 126458200178882) (lf 1130488178797658132) (lf 126458200178882) (lf 126458200178882)) (node (lf 1630361895557480490) (lf 7010483405318030360596) (lf 1630361895557480490) (lf 1630361895557480490)) (lf 98965375664180)) (node (node (lf 103915728511147) (lf 1080966172667019322) (lf 103915728511147) (lf 103915728511147)) (node (lf 12396716473473078755400) (lf 1103483074781839396) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 2056403) (lf 7231871359099246788634) (lf 2056403) (lf 2056403)) (lf 7527109337371195686940))))) (node (node (node (node (node (lf 1161964990027153412) (lf 837755301054070812) (lf 1161964990027153412) (lf 1161964990027153412)) (node (lf 97318390243469) (lf 8633995063081749282874) (lf 97318390243469) (lf 97318390243469)) (node (lf 6107586627) (lf 1130496976098770982) (lf 6107586627) (lf 6107586627)) (node (lf 9224480056518695862450) (lf 7010591495007622332442) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 1812111379) (lf 117659958689846) (lf 1812111379) (lf 1812111379)) (node (lf 93696104730989123407855638) (lf 9150566955237920948296) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 9224362949183415074970) (lf 134705744511064) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3211543) (lf 855777393594843178) (lf 3211543) (lf 3211543))) (node (node (lf 1270064574820999186) (lf 15436071014) (lf 1270064574820999186) (lf 1270064574820999186)) (node (lf 4362592313) (lf 9150666049822886068324) (lf 4362592313) (lf 4362592313)) (node (lf 1603338648727339076) (lf 6272559594774731063308) (lf 1603338648727339076) (lf 1603338648727339076)) (node (lf 3408215) (lf 1044957166320730192) (lf 3408215) (lf 3408215))) (node (node (lf 12013854883) (lf 9150611980239078457396) (lf 12013854883) (lf 12013854883)) (node (lf 57730333745221) (lf 1103475377126588436) (lf 57730333745221) (lf 57730333745221)) (node (lf 9224444023324234498218) (lf 828743701202665492) (lf 9224444023324234498218) (lf 9224444023324234498218)) (lf 1053942377691824182))) (node (node (node (lf 4630814725) (lf 7896161312436369653788) (lf 4630814725) (lf 4630814725)) (node (lf 16040452267) (lf 8855491099955487916090) (lf 16040452267) (lf 16040452267)) (node (lf 1531272257522515988) (lf 1130514568553513002) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 16577781943) (lf 8781442900588476366880) (lf 16577781943) (lf 16577781943))) (node (node (lf 10182981059645083369476) (lf 14362001472) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 35737953558581) (lf 8855464088253328293964) (lf 35737953558581) (lf 35737953558581)) (node (lf 69825498701911) (lf 8559919828922833928200) (lf 69825498701911) (lf 69825498701911)) (node (lf 3260711) (lf 8560172052492199690288) (lf 3260711) (lf 3260711))) (node (node (lf 15944730714125) (lf 94566456229932) (lf 15944730714125) (lf 15944730714125)) (node (lf 14161633475) (lf 1130491476527284232) (lf 14161633475) (lf 14161633475)) (node (lf 13208400238713586335782) (lf 7010456379322219577356) (lf 13208400238713586335782) (lf 13208400238713586335782)) (lf 3391845)) (node (node (lf 125906229436549) (lf 9150422830154240180278) (lf 125906229436549) (lf 125906229436549)) (node (lf 58829979607107) (lf 1130494776001740822) (lf 58829979607107) (lf 58829979607107)) (node (lf 62129856929895) (lf 8560009908611962896406) (lf 62129856929895) (lf 62129856929895)) (lf 918844284475113544))) (node (node (node (lf 1400971) (lf 100067101294636) (lf 1400971) (lf 1400971)) (node (lf 12282405043) (lf 1008923970718318656) (lf 12282405043) (lf 12282405043)) (node (lf 16577650839) (lf 1103486374658949176) (lf 16577650839) (lf 16577650839)) (node (lf 2056413) (lf 765702102512386084) (lf 2056413) (lf 2056413))) (node (node (lf 152837887811602) (lf 116561923440716) (lf 152837887811602) (lf 152837887811602)) (node (lf 103916399583387) (lf 1008922873220038740) (lf 103916399583387) (lf 103916399583387)) (node (lf 1004422578034032798) (lf 6789140484234552836104) (lf 1004422578034032798) (lf 1004422578034032798)) (node (lf 3408183) (lf 882806687403638840) (lf 3408183) (lf 3408183))) (node (node (lf 8117288054694580748428) (lf 819754092523339828) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 125907840344261) (lf 137997836746760) (lf 125907840344261) (lf 125907840344261)) (node (lf 66527500755045) (lf 7010591487311040937996) (lf 66527500755045) (lf 66527500755045)) (lf 3482023)) (node (node (lf 126455515504802) (lf 8486421108292781178934) (lf 126455515504802) (lf 126455515504802)) (node (lf 1679437) (lf 1130500273828397082) (lf 1679437) (lf 1679437)) (node (lf 1974385) (lf 8781442895090918227990) (lf 1974385) (lf 1974385)) (lf 94568469331996))) (node (node (node (lf 1433759) (lf 12080119860) (lf 1433759) (lf 1433759)) (node (lf 101716973740181) (lf 1080992560946430016) (lf 101716973740181) (lf 101716973740181)) (node (lf 1794139) (lf 1130525565012131902) (lf 1794139) (lf 1794139)) (node (lf 1040449) (lf 792724799788285990) (lf 1040449) (lf 1040449))) (node (node (lf 12416376981) (lf 14362329174) (lf 12416376981) (lf 12416376981)) (node (lf 35738356244535) (lf 8855473103149164445786) (lf 35738356244535) (lf 35738356244535)) (node (lf 1859683) (lf 855758701897170952) (lf 1859683) (lf 1859683)) (node (lf 3260741) (lf 8781650082664010203198) (lf 3260741) (lf 3260741))) (node (node (lf 1318945) (lf 98964502741044) (lf 1318945) (lf 1318945)) (node (lf 15503794371) (lf 1130494775330652172) (lf 15503794371) (lf 15503794371)) (node (lf 132506789388489) (lf 5903633724897170210836) (lf 132506789388489) (lf 132506789388489)) (lf 85771236130844)) (node (node (lf 8633859947400709554314) (lf 1053942376819408950) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 8707854107422429315212) (lf 1103489671583268896) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1666396739890462770) (lf 999881586957221910) (lf 1666396739890462770) (lf 1666396739890462770)) (lf 810733699129049116)))) (node (node (node (node (lf 1597573) (lf 1008892084880932892) (lf 1597573) (lf 1597573)) (node (lf 6936768500368374268044) (lf 8043744288718243676218) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 14295916739) (lf 1130507971215212582) (lf 14295916739) (lf 14295916739)) (node (lf 2007221) (lf 855768597501820954) (lf 2007221) (lf 2007221))) (node (node (lf 12013707411) (lf 126456051843126) (lf 12013707411) (lf 12013707411)) (node (lf 101717107859607) (lf 9150620998433449492552) (lf 101717107859607) (lf 101717107859607)) (node (lf 14832853197) (lf 1130534363252768862) (lf 14832853197) (lf 14832853197)) (node (lf 3326231) (lf 1044928579018358826) (lf 3326231) (lf 3326231))) (node (node (lf 120409073885339) (lf 136355548954736) (lf 120409073885339) (lf 120409073885339)) (node (lf 35737953509409) (lf 1117019159881777254) (lf 35737953509409) (lf 35737953509409)) (node (lf 128108474425509) (lf 7231790286609372577804) (lf 128108474425509) (lf 128108474425509)) (node (lf 3342681) (lf 1071984262045827160) (lf 3342681) (lf 3342681))) (node (node (lf 8338730055520019054755) (lf 9150666023434607001652) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 48933703852041) (lf 1103486372243030036) (lf 48933703852041) (lf 48933703852041)) (node (lf 16175177963) (lf 882786896194338836) (lf 16175177963) (lf 16175177963)) (lf 918836587893719098))) (node (node (node (lf 13221568645) (lf 9150548916650155622428) (lf 13221568645) (lf 13221568645)) (node (lf 8781505959783715651750) (lf 1008916274136809536) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 121510330671253) (lf 1130534359763107882) (lf 121510330671253) (lf 121510330671253)) (node (lf 8121032761) (lf 855771895499833376) (lf 8121032761) (lf 8121032761))) (node (node (lf 99516339626131) (lf 15435874368) (lf 99516339626131) (lf 99516339626131)) (node (lf 1405189058732695606) (lf 1035940072937799756) (lf 1405189058732695606) (lf 1405189058732695606)) (node (lf 123710025195735) (lf 666607517547266056) (lf 123710025195735) (lf 123710025195735)) (node (lf 3195179) (lf 1071953475720052784) (lf 3195179) (lf 3195179))) (node (node (lf 1279038238836817932) (lf 8412724198492798189612) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 46734412161093) (lf 1103475376321282056) (lf 46734412161093) (lf 46734412161093)) (node (lf 16040927463) (lf 7010483400919983849484) (lf 16040927463) (lf 16040927463)) (lf 3539301)) (node (node (lf 1026919682161262724) (lf 963870381587300406) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 129206509478091) (lf 1130504671606538262) (lf 129206509478091) (lf 129206509478091)) (node (lf 1648386740367253610) (lf 8560036930209727168534) (lf 1648386740367253610) (lf 1648386740367253610)) (lf 1117004867103031372))) (node (node (node (lf 42334217805837) (lf 116559775957036) (lf 42334217805837) (lf 42334217805837)) (node (lf 12550856883) (lf 1117012562409111616) (lf 12550856883) (lf 12550856883)) (node (lf 66526426882133) (lf 134702523088952) (lf 66526426882133) (lf 66526426882133)) (node (lf 2007229) (lf 792723700276658212) (lf 2007229) (lf 2007229))) (node (node (lf 10671546515) (lf 13691240524) (lf 10671546515) (lf 10671546515)) (node (lf 9224227824150620029082) (lf 8855491114249139077204) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 53332689952801) (lf 747672310840082440) (lf 53332689952801) (lf 53332689952801)) (node (lf 3440955) (lf 1044936275599687736) (lf 3440955) (lf 3440955))) (node (node (lf 8117414157133615890572) (lf 837768491032854580) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 125907571875973) (lf 1130525561388253192) (lf 125907571875973) (lf 125907571875973)) (node (lf 66528037642341) (lf 828739303156154380) (lf 66528037642341) (lf 66528037642341)) (lf 3473779)) (node (node (lf 1342104577746755618) (lf 954863185017077814) (lf 1342104577746755618) (lf 1342104577746755618)) (node (lf 44535388872717) (lf 137999044706330) (lf 44535388872717) (lf 44535388872717)) (node (lf 7584161873) (lf 8781478923887937257494) (lf 7584161873) (lf 7584161873)) (lf 109961632350236))) (node (node (node (lf 106505) (lf 117659824472116) (lf 106505) (lf 106505)) (node (lf 103915996881045) (lf 131949851967552) (lf 103915996881045) (lf 103915996881045)) (node (lf 1558297154224209946) (lf 134703328460868) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 925793) (lf 828753596807315494) (lf 925793) (lf 925793))) (node (node (lf 10805747849) (lf 125359358771296) (lf 10805747849) (lf 10805747849)) (node (lf 1432179870104240182) (lf 8634103170363527299168) (lf 1432179870104240182) (lf 1432179870104240182)) (node (lf 15504023779) (lf 882780299661443080) (lf 15504023779) (lf 15504023779)) (node (lf 3244363) (lf 107758045757508) (lf 3244363) (lf 3244363))) (node (node (lf 15100813471) (lf 9150485879449511854132) (lf 15100813471) (lf 15100813471)) (node (lf 14430101699) (lf 1130514566540247052) (lf 14430101699) (lf 14430101699)) (node (lf 1117020816129425608) (lf 8781325800401094754324) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 1138752)) (node (node (lf 1417261) (lf 918836583665762362) (lf 1417261) (lf 1417261)) (node (lf 16040714443) (lf 134700912541728) (lf 16040714443) (lf 16040714443)) (node (lf 2007251) (lf 8781650060673777647638) (lf 2007251) (lf 2007251)) (lf 819740898383806492)))) (node (node (node (node (lf 1335443) (lf 1116978477548437532) (lf 1335443) (lf 1335443)) (node (lf 8707709974640019669132) (lf 8634058113476532584506) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 14430134419) (lf 1103503965637296166) (lf 14430134419) (lf 14430134419)) (node (lf 8523800631) (lf 8781695098869074690074) (lf 8523800631) (lf 8523800631))) (node (node (lf 14161207443) (lf 12214845494) (lf 14161207443) (lf 14161207443)) (node (lf 105015642742935) (lf 9150539935839179931724) (lf 105015642742935) (lf 105015642742935)) (node (lf 15101304989) (lf 5682227753418909384712) (lf 15101304989) (lf 15101304989)) (node (lf 3440925) (lf 828759093828583472) (lf 3440925) (lf 3440925))) (node (node (lf 6862900449933387776138) (lf 837764092986343468) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 11880144581317376901187) (lf 1103458883646619656) (lf 11880144581317376901187) (lf 11880144581317376901187)) (node (lf 9003074085041039229124) (lf 8191020978444014092300) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3490139)) (node (node (lf 10773132750418740527108) (lf 7527109351664846848054) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 12101532535098123517960) (lf 134700107235348) (lf 12101532535098123517960) (lf 12101532535098123517960)) (node (lf 16175177957) (lf 8781695095570539806740) (lf 16175177957) (lf 16175177957)) (lf 1116994971498381370))) (node (node (node (lf 11074183301) (lf 1026906485403975708) (lf 11074183301) (lf 11074183301)) (node (lf 132503030849709) (lf 1008918473160097856) (lf 132503030849709) (lf 132503030849709)) (node (lf 1098999269653250196) (lf 1103489672657010736) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 136905708437736) (lf 1044923081460154400) (lf 136905708437736) (lf 136905708437736))) (node (node (lf 14295474325) (lf 1032256) (lf 14295474325) (lf 14295474325)) (node (lf 16711622837) (lf 1117004866230616140) (lf 16711622837) (lf 16711622837)) (node (lf 123710025162911) (lf 675614716802023432) (lf 123710025162911) (lf 123710025162911)) (node (lf 3309873) (lf 8781650074967428808752) (lf 3309873) (lf 3309873))) (node (node (lf 86322065875085) (lf 9150611975841031946284) (lf 86322065875085) (lf 86322065875085)) (node (lf 97926090784102505085681668) (lf 1103483072902791176) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 16040911075) (lf 738667310071709708) (lf 16040911075) (lf 16040911075)) (lf 3359083)) (node (node (lf 56628540137507) (lf 1053942375476887606) (lf 56628540137507) (lf 56628540137507)) (node (lf 120410416439491) (lf 137998776270870) (lf 120410416439491) (lf 120410416439491)) (node (lf 132507192090799) (lf 6789194535126662774806) (lf 132507192090799) (lf 132507192090799)) (lf 119856096591962))) (node (node (node (lf 774704907278172292) (lf 125355869110316) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 12550824083) (lf 1053965465221333056) (lf 12550824083) (lf 12550824083)) (node (lf 53332287332425) (lf 1130525564609478712) (lf 53332287332425) (lf 53332287332425)) (node (lf 1126034063100707004) (lf 828752496758816804) (lf 1126034063100707004) (lf 1126034063100707004))) (node (node (lf 14429708439) (lf 126458065109076) (lf 14429708439) (lf 14429708439)) (node (lf 12685107381) (lf 1117009264277127252) (lf 12685107381) (lf 12685107381)) (node (lf 6510288929) (lf 7231916385199915925512) (lf 6510288929) (lf 6510288929)) (node (lf 3244351) (lf 882809986475393086) (lf 3244351) (lf 3244351))) (node (node (lf 14966595743) (lf 837768495193604148) (lf 14966595743) (lf 14966595743)) (node (lf 125908377182341) (lf 1103463281961631756) (lf 125908377182341) (lf 125908377182341)) (node (lf 13282196226605860044872) (lf 882782498684698636) (lf 13282196226605860044872) (lf 13282196226605860044872)) (lf 3187075)) (node (node (lf 129204361732267) (lf 8634058111277509328950) (lf 129204361732267) (lf 129204361732267)) (node (lf 112713566560397) (lf 1130534358689366042) (lf 112713566560397) (lf 112713566560397)) (node (lf 132507124990184) (lf 8560145016600784257046) (lf 132507124990184) (lf 132507124990184)) (lf 125354795368476))) (node (node (node (lf 270345) (lf 131953475846196) (lf 270345) (lf 270345)) (node (lf 9002857884217955877012) (lf 9150503904843137646664) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 121510733439179) (lf 1130525565817438282) (lf 121510733439179) (lf 121510733439179)) (node (lf 3227907) (lf 8560145025396877279270) (lf 3227907) (lf 3227907))) (node (node (lf 87970997764232) (lf 15033417824) (lf 87970997764232) (lf 87970997764232)) (node (lf 860289795624386718) (lf 8855491120846208843872) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 15772475619) (lf 74772696924168) (lf 15772475619) (lf 15772475619)) (node (lf 3539277) (lf 1071964470836396100) (lf 3539277) (lf 3539277))) (node (node (lf 2617548835) (lf 8265105214304626065460) (lf 2617548835) (lf 2617548835)) (node (lf 126457663258818) (lf 1130534357749841932) (lf 126457663258818) (lf 126457663258818)) (node (lf 1630363545429098570) (lf 693635711844433940) (lf 1630363545429098570) (lf 1630363545429098570)) (lf 1116987274916986924)) (node (node (lf 26941055082509) (lf 1008908577555349562) (lf 26941055082509) (lf 26941055082509)) (node (lf 53331750395977) (lf 1130534359092019232) (lf 53331750395977) (lf 53331750395977)) (node (lf 2023635) (lf 720660608143589402) (lf 2023635) (lf 2023635)) (lf 9150404801462079504412)))) (node (node (node (node (lf 1089541) (lf 8633977032190565351452) (lf 1089541) (lf 1089541)) (node (lf 12819243183) (lf 9150611983537613340730) (lf 12819243183) (lf 12819243183)) (node (lf 48933972369429) (lf 1130500274902138922) (lf 48933972369429) (lf 48933972369429)) (node (lf 16712130791) (lf 6789167519026456641568) (lf 16712130791) (lf 16712130791))) (node (node (lf 1220629) (lf 12483280954) (lf 1220629) (lf 1220629)) (node (lf 9076626847213796245654) (lf 8634085144969901506636) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 8265136760400524181660) (lf 6493884492663606050824) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 3195173) (lf 855780692129726512) (lf 3195173) (lf 3195173))) (node (node (lf 8043618172539877081226) (lf 1008900880973955116) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 15235326147) (lf 1130485978969063432) (lf 15235326147) (lf 15235326147)) (node (lf 9003074085041038983332) (lf 7453160222693544607756) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3318163)) (node (node (lf 125906229436579) (lf 8264979114614571089974) (lf 125906229436579) (lf 125906229436579)) (node (lf 128106595131529) (lf 1103469879702585366) (lf 128106595131529) (lf 128106595131529)) (node (lf 15906676909) (lf 8559982887014198624278) (lf 15906676909) (lf 15906676909)) (lf 119856096297024))) (node (node (node (lf 13490004101) (lf 9150666010240467468316) (lf 13490004101) (lf 13490004101)) (node (lf 1466419) (lf 981901273039798336) (lf 1466419) (lf 1466419)) (node (lf 12618104422856315822162) (lf 134701986283568) (lf 12618104422856315822162) (lf 12618104422856315822162)) (node (lf 2056427) (lf 8781650066171335786528) (lf 2056427) (lf 2056427))) (node (node (lf 99516339626117) (lf 125357748158536) (lf 99516339626117) (lf 99516339626117)) (node (lf 1414164371814629418) (lf 9150566961834990714964) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 8265145767599913156766) (lf 6051252706886319079432) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 3473717) (lf 855785090176237624) (lf 3473717) (lf 3473717))) (node (node (lf 103914654638221) (lf 8855491092258906521644) (lf 103914654638221) (lf 103914654638221)) (node (lf 117111747289283) (lf 1130511267736879112) (lf 117111747289283) (lf 117111747289283)) (node (lf 16577781927) (lf 792710505600253964) (lf 16577781927) (lf 16577781927)) (lf 3539307)) (node (node (lf 1324114369164140578) (lf 7822320307239519846454) (lf 1324114369164140578) (lf 1324114369164140578)) (node (lf 8634004080183119200394) (lf 1130534358420930582) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 131407411994799) (lf 792716003158392854) (lf 131407411994799) (lf 131407411994799)) (lf 1117021359777448042))) (node (node (node (lf 7527046286980775231620) (lf 136350985551916) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 1387139475112869924) (lf 125352782102592) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 12691792317210438565960) (lf 1130514569895690302) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 69826438225983) (lf 8191264186018032074788) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 118209782210711) (lf 123159664394326) (lf 118209782210711) (lf 118209782210711)) (node (lf 12685058205) (lf 8634085152666482901082) (lf 12685058205) (lf 12685058205)) (node (lf 123709958095008) (lf 7231952413996934955016) (lf 123709958095008) (lf 123709958095008)) (node (lf 3457347) (lf 999903577189777470) (lf 3457347) (lf 3457347))) (node (node (lf 12819095703) (lf 1008905279020466228) (lf 12819095703) (lf 12819095703)) (node (lf 8412670170696942895236) (lf 1103469879031496716) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 136905372803303) (lf 999876089399148556) (lf 136905372803303) (lf 136905372803303)) (lf 10470121500)) (node (node (lf 102816082649251) (lf 1008906380545622070) (lf 102816082649251) (lf 102816082649251)) (node (lf 1062970472097464516) (lf 1130500274231050272) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 132506990739632) (lf 882787996242837526) (lf 132506990739632) (lf 132506990739632)) (lf 8486276978811053899804))) (node (node (node (lf 663585) (lf 12214337590) (lf 663585) (lf 663585)) (node (lf 34638441930775) (lf 8634031099575349706824) (lf 34638441930775) (lf 34638441930775)) (node (lf 122610245001371) (lf 138003608223824) (lf 122610245001371) (lf 122610245001371)) (node (lf 3195157) (lf 1071947978161979430) (lf 3195157) (lf 3195157))) (node (node (lf 101165808386184) (lf 15301853284) (lf 101165808386184) (lf 101165808386184)) (node (lf 105015575691422) (lf 1080987064327864416) (lf 105015575691422) (lf 105015575691422)) (node (lf 15772442787) (lf 5682263784414951669772) (lf 15772442787) (lf 15772442787)) (node (lf 3424597) (lf 1044946171204403274) (lf 3424597) (lf 3424597))) (node (node (lf 11476967587) (lf 8412724202890844700724) (lf 11476967587) (lf 11476967587)) (node (lf 1646665) (lf 1103469879568367636) (lf 1646665) (lf 1646665)) (node (lf 131407411962059) (lf 720657309608706068) (lf 131407411962059) (lf 131407411962059)) (lf 837769595577647158)) (node (node (lf 97318390292621) (lf 1116994970222854202) (lf 97318390292621) (lf 97318390292621)) (node (lf 1728595) (lf 1130507971080994852) (lf 1728595) (lf 1728595)) (node (lf 2056371) (lf 7231889373497756303386) (lf 2056371) (lf 2056371)) (lf 8043618171436002656284))))) (node (node (node (node (node (lf 1138821) (lf 900805692213428252) (lf 1138821) (lf 1138821)) (node (lf 103915728511117) (lf 918836587021303866) (lf 103915728511117) (lf 103915728511117)) (node (lf 6107586579) (lf 1130500274633703462) (lf 6107586579) (lf 6107586579)) (node (lf 2040053) (lf 828746999737548826) (lf 2040053) (lf 2040053))) (node (node (lf 1812127763) (lf 119858981978166) (lf 1812127763) (lf 1812127763)) (node (lf 101717107957927) (lf 9150593976835685220424) (lf 101717107957927) (lf 101717107957927)) (node (lf 9224371956382669815962) (lf 134706147213400) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3227927) (lf 882798990822244394) (lf 3227927) (lf 3227927))) (node (node (lf 120407194837147) (lf 131957099724906) (lf 120407194837147) (lf 120407194837147)) (node (lf 35738356162593) (lf 9150639029324633423974) (lf 35738356162593) (lf 35738356162593)) (node (lf 1603338648727339044) (lf 6493920523659648335884) (lf 1603338648727339044) (lf 1603338648727339044)) (node (lf 3178841) (lf 1071984262045827152) (lf 3178841) (lf 3178841))) (node (node (lf 15235080355) (lf 1026919679543509044) (lf 15235080355) (lf 15235080355)) (node (lf 48933166948361) (lf 1130496974890811412) (lf 48933166948361) (lf 48933166948361)) (node (lf 9224444023324234301610) (lf 855765298430066708) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 1116992772475125814))) (node (node (node (lf 9463472261) (lf 8265096193911231774748) (lf 9463472261) (lf 9463472261)) (node (lf 12819226791) (lf 1053944575842664506) (lf 12819226791) (lf 12819226791)) (node (lf 1531270608053633044) (lf 138000118448170) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 16577650871) (lf 7010591498306157215776) (lf 16577650871) (lf 16577650871))) (node (node (lf 10537312403) (lf 14630469696) (lf 10537312403) (lf 10537312403)) (node (lf 66524279136309) (lf 9150611993433217990732) (lf 66524279136309) (lf 66524279136309)) (node (lf 69825364451415) (lf 5682263782215928414216) (lf 69825364451415) (lf 69825364451415)) (node (lf 3309863) (lf 8560199074089963962416) (lf 3309863) (lf 3309863))) (node (node (lf 18143888187405) (lf 8265060173910305767468) (lf 18143888187405) (lf 18143888187405)) (node (lf 15235375299) (lf 1103472077786349576) (lf 15235375299) (lf 15235375299)) (node (lf 131407277777123) (lf 693631313797922828) (lf 131407277777123) (lf 131407277777123)) (lf 3424613)) (node (node (lf 810742502000967812) (lf 837769594705231926) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 1486237360156401730) (lf 1130496975025029142) (lf 1486237360156401730) (lf 1486237360156401730)) (node (lf 69826572574827) (lf 8781370837496880168982) (lf 69826572574827) (lf 69826572574827)) (lf 1117002668079775816))) (node (node (node (lf 1663115) (lf 11543248940) (lf 1663115) (lf 1663115)) (node (lf 12550840499) (lf 1117010363385823296) (lf 12550840499) (lf 12550840499)) (node (lf 1108007568553951382) (lf 1130507972423172152) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 2056381) (lf 6789194542823244169252) (lf 2056381) (lf 2056381))) (node (node (lf 1252047979033059346) (lf 123158993305676) (lf 1252047979033059346) (lf 1252047979033059346)) (node (lf 105015911211163) (lf 9150611997831264501844) (lf 105015911211163) (lf 105015911211163)) (node (lf 1843297) (lf 6789149491433807593480) (lf 1843297) (lf 1843297)) (node (lf 3424567) (lf 882806687940509752) (lf 3424567) (lf 3424567))) (node (node (lf 8117414157133615939732) (lf 8043600170231632674868) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 112713432342661) (lf 134699301928968) (lf 112713432342661) (lf 112713432342661)) (node (lf 57731273498697) (lf 7231952416195958210572) (lf 57731273498697) (lf 57731273498697)) (lf 3359091)) (node (node (lf 126456052375714) (lf 918834387998048310) (lf 126456052375714) (lf 126456052375714)) (node (lf 44535388921925) (lf 1103483074110750746) (lf 44535388921925) (lf 44535388921925)) (node (lf 62129856913489) (lf 7010591492808599076886) (lf 62129856913489) (lf 62129856913489)) (lf 98966515908636))) (node (node (node (lf 1695903) (lf 109963242962996) (lf 1695903) (lf 1695903)) (node (lf 103915996995749) (lf 1117021358502264896) (lf 103915996995749) (lf 103915996995749)) (node (lf 52232909840411) (lf 1130531062570352702) (lf 52232909840411) (lf 52232909840411)) (node (lf 991345) (lf 7231952430489609371686) (lf 991345) (lf 991345))) (node (node (lf 10805764233) (lf 123159932829786) (lf 10805764233) (lf 10805764233)) (node (lf 69823350956091) (lf 8855491117547673960538) (lf 69823350956091) (lf 69823350956091)) (node (lf 6913040483) (lf 8781505937789120135176) (lf 6913040483) (lf 6913040483)) (node (lf 3342661) (lf 8781695118660283990078) (lf 3342661) (lf 3342661))) (node (node (lf 53330676293661) (lf 7822320306140008218676) (lf 53330676293661) (lf 53330676293661)) (node (lf 14430101705) (lf 1130496974353940492) (lf 14430101705) (lf 14430101705)) (node (lf 136904835899593) (lf 6493929535256949604372) (lf 136904835899593) (lf 136904835899593)) (lf 11543863340)) (node (node (lf 8633913991695816810634) (lf 1080963974583681078) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 1062970472097415308) (lf 1130514567882424352) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 2023669) (lf 1071939182068891670) (lf 2023669) (lf 2023669)) (lf 8264952078723155656732)))) (node (node (node (node (lf 1204363) (lf 1026906483658850332) (lf 1204363) (lf 1204363)) (node (lf 8707709976289488486564) (lf 8265105217603160948794) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 14295916691) (lf 1130514568285077542) (lf 14295916691) (lf 14295916691)) (node (lf 8121147447) (lf 999883785980543002) (lf 8121147447) (lf 8121147447))) (node (node (lf 14161191059) (lf 128655075131446) (lf 14161191059) (lf 14161191059)) (node (lf 135802102669479) (lf 9150639012831959007304) (lf 135802102669479) (lf 135802102669479)) (node (lf 14832853149) (lf 1103512766159634536) (lf 14832853149) (lf 14832853149)) (node (lf 3162395) (lf 1071950177185234986) (lf 3162395) (lf 3162395))) (node (node (lf 102815008776339) (lf 16107159664) (lf 102815008776339) (lf 102815008776339)) (node (lf 4362543153) (lf 9150666053121420951658) (lf 4362543153) (lf 4362543153)) (node (lf 125909316706469) (lf 7453151215494289850380) (lf 125909316706469) (lf 125909316706469)) (node (lf 3359067) (lf 8781695136252470034526) (lf 3359067) (lf 3359067))) (node (node (lf 1351717) (lf 1116991672091082804) (lf 1351717) (lf 1351717)) (node (lf 57729796874249) (lf 1130507970007253012) (lf 57729796874249) (lf 57729796874249)) (node (lf 15906726117) (lf 909808493958610964) (lf 15906726117) (lf 15906726117)) (lf 981886982677020730))) (node (node (node (lf 10000375941) (lf 9150593952646429409308) (lf 10000375941) (lf 10000375941)) (node (lf 1450033) (lf 1080973869248479296) (lf 1450033) (lf 1450033)) (node (lf 1098999269653364932) (lf 1103483075587145776) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 8120901689) (lf 855771896036704288) (lf 8120901689) (lf 8120901689))) (node (node (lf 117110136283283) (lf 15704342592) (lf 117110136283283) (lf 117110136283283)) (node (lf 12416639157) (lf 9150639015030982262860) (lf 12416639157) (lf 12416639157)) (node (lf 123710025195727) (lf 8191020976244990836744) (lf 123710025195727) (lf 123710025195727)) (node (lf 3244331) (lf 1044931877553242160) (lf 3244331) (lf 3244331))) (node (node (lf 1279039888305586188) (lf 8486511174787770613804) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 55530505183301) (lf 1130496974085505032) (lf 55530505183301) (lf 55530505183301)) (node (lf 131407277777063) (lf 720652911562194956) (lf 131407277777063) (lf 131407277777063)) (lf 3408231)) (node (node (lf 8412526040113556504708) (lf 981884780365217846) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 120410282221763) (lf 1130507970141470742) (lf 120410282221763) (lf 120410282221763)) (node (lf 1648386740367253606) (lf 6494019608349008805910) (lf 1648386740367253606) (lf 1648386740367253606)) (lf 116557561708628))) (node (node (node (lf 112710479093893) (lf 117659287601196) (lf 112710479093893) (lf 112710479093893)) (node (lf 12282388643) (lf 119855223881792) (lf 12282388643) (lf 12282388643)) (node (lf 53332287348809) (lf 138001057972280) (lf 53332287348809) (lf 53332287348809)) (node (lf 1941725) (lf 8191147092427720228900) (lf 1941725) (lf 1941725))) (node (node (lf 12282159251) (lf 117661971955796) (lf 12282159251) (lf 12282159251)) (node (lf 9224227824150619963546) (lf 9150639019429028773972) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 6510338081) (lf 6494019600652427411464) (lf 6510338081) (lf 6510338081)) (node (lf 3506491) (lf 1044936275599753272) (lf 3506491) (lf 3506491))) (node (node (lf 10805829787) (lf 8264979113515059462196) (lf 10805829787) (lf 10805829787)) (node (lf 125908377247941) (lf 1103509461182251016) (lf 125908377247941) (lf 125908377247941)) (node (lf 62129454227529) (lf 8560117989505461846028) (lf 62129454227529) (lf 62129454227529)) (lf 3506547)) (node (node (lf 1342130966025822242) (lf 963870384271835190) (lf 1342130966025822242) (lf 1342130966025822242)) (node (lf 1495239061920104516) (lf 134700509888538) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 62129454063665) (lf 7231979443291280621590) (lf 62129454063665) (lf 62129454063665)) (lf 116558702215196))) (node (node (node (lf 270349) (lf 123157382692916) (lf 270349) (lf 270349)) (node (lf 9002857885867424759972) (lf 136347898544192) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1558295504352788506) (lf 1130525565414785092) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 925761) (lf 8191183122324250886182) (lf 925761) (lf 925761))) (node (node (lf 12416458901) (lf 126458870415456) (lf 12416458901) (lf 12416458901)) (node (lf 1432213955031851062) (lf 1026943868799320160) (lf 1432213955031851062) (lf 1432213955031851062)) (node (lf 15772459235) (lf 8560172030501967134728) (lf 15772459235) (lf 15772459235)) (node (lf 3440973) (lf 1044942872669454404) (lf 3440973) (lf 3440973))) (node (node (lf 15100813469) (lf 7896161325630509187124) (lf 15100813469) (lf 15100813469)) (node (lf 15503909059) (lf 134699570298892) (lf 15503909059) (lf 15503909059)) (node (lf 1117024664621449416) (lf 6493947549655459119124) (lf 1117024664621449416) (lf 1117024664621449416)) (lf 14362435670)) (node (node (lf 26941055131685) (lf 954865381221597242) (lf 26941055131685) (lf 26941055131685)) (node (lf 1827023) (lf 1103503965234642976) (lf 1827023) (lf 1827023)) (node (lf 2007219) (lf 8781695096670051434518) (lf 2007219) (lf 2007219)) (lf 7527091322972686172188)))) (node (node (node (node (lf 1597587) (lf 85770363207708) (lf 1597587) (lf 1597587)) (node (lf 8707709976289488437388) (lf 981886981804605498) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 14698569923) (lf 1130525563401519142) (lf 14698569923) (lf 14698569923)) (node (lf 7986798679) (lf 6789140497428692369440) (lf 7986798679) (lf 7986798679))) (node (node (lf 12013756563) (lf 12482773050) (lf 12013756563) (lf 12013756563)) (node (lf 7010591510958326464662) (lf 954875279644983372) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 14832804045) (lf 5903588682303826657288) (lf 14832804045) (lf 14832804045)) (node (lf 3490077) (lf 828759094365454384) (lf 3490077) (lf 3490077))) (node (node (lf 8043492070650799079562) (lf 7527109346167288709164) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 1614019) (lf 1130480481410842632) (lf 1614019) (lf 1614019)) (node (lf 9003074085041039229092) (lf 8559955859918876213260) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3539291)) (node (node (lf 10773348923200854310916) (lf 7822257256844736544822) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 15638012101) (lf 1103509461987557396) (lf 15638012101) (lf 15638012101)) (node (lf 16175177933) (lf 7010456384819777716246) (lf 16175177933) (lf 16175177933)) (lf 102263910547514))) (node (node (node (lf 13221666949) (lf 1035913684658733084) (lf 13221666949) (lf 13221666949)) (node (lf 11879694508) (lf 1053954470104891456) (lf 11879694508) (lf 11879694508)) (node (lf 1761367) (lf 1130514568956166192) (lf 1761367) (lf 1761367)) (node (lf 136905708437688) (lf 999887084515426336) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 12147925125) (lf 112163608428616) (lf 12147925125) (lf 12147925125)) (node (lf 136351858475188) (lf 8265105231896812109908) (lf 136351858475188) (lf 136351858475188)) (node (lf 122610245099727) (lf 5903651732698609958920) (lf 122610245099727) (lf 122610245099727)) (node (lf 3375413) (lf 8781695110963702595632) (lf 3375413) (lf 3375413))) (node (node (lf 121506572230805) (lf 1026915281496997932) (lf 121506572230805) (lf 121506572230805)) (node (lf 97926681115941660810297348) (lf 1103486371437723656) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15504007335) (lf 738667310608580620) (lf 15504007335) (lf 15504007335)) (lf 3441003)) (node (node (lf 161631833481250) (lf 1080963973643763766) (lf 161631833481250) (lf 161631833481250)) (node (lf 129207314800843) (lf 134700241453078) (lf 129207314800843) (lf 129207314800843)) (node (lf 132507192058063) (lf 7010555464011580047382) (lf 132507192058063) (lf 132507192058063)) (lf 1117015862219309152))) (node (node (node (lf 918820095354028164) (lf 126455380754476) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 6863008549520194945170) (lf 1080987063388209216) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 66526963769429) (lf 1103509464403476536) (lf 66526963769429) (lf 66526963769429)) (node (lf 8523735135) (lf 828752497295687716) (lf 8523735135) (lf 8523735135))) (node (node (lf 14429905047) (lf 131955623329876) (lf 14429905047) (lf 14429905047)) (node (lf 12685107373) (lf 8855446079352376918102) (lf 12685107373) (lf 12685107373)) (node (lf 6510223393) (lf 792708306576998408) (lf 6510223393) (lf 6510223393)) (node (lf 3309887) (lf 8781532989073698357310) (lf 3309887) (lf 3309887))) (node (node (lf 10671579287) (lf 900818886352961588) (lf 10671579287) (lf 10671579287)) (node (lf 8412670172896167502018) (lf 1130484879725854732) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 132506789404901) (lf 8560199054298754662412) (lf 132506789404901) (lf 132506789404901)) (lf 3219847)) (node (node (lf 102815948431523) (lf 9150566945342316298294) (lf 102815948431523) (lf 102815948431523)) (node (lf 121509793849485) (lf 1103472079396962336) (lf 121509793849485) (lf 121509793849485)) (node (lf 1085498367919587504) (lf 8781505945485701529622) (lf 1085498367919587504) (lf 1085498367919587504)) (lf 126454307012636))) (node (node (node (lf 401417) (lf 136351522422836) (lf 401417) (lf 401417)) (node (lf 9002857885867424645268) (lf 7896161336625625464904) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 121510733373595) (lf 1130531063375659082) (lf 121510733373595) (lf 121510733373595)) (node (lf 3260675) (lf 882796791798988838) (lf 3260675) (lf 3260675))) (node (node (lf 101165808402580) (lf 126459138850916) (lf 101165808402580) (lf 101165808402580)) (node (lf 105015844192430) (lf 9150639026026098540640) (lf 105015844192430) (lf 105015844192430)) (node (lf 15504007363) (lf 1044909887320621064) (lf 15504007363) (lf 15504007363)) (node (lf 3342673) (lf 8781695121958818873412) (lf 3342673) (lf 3342673))) (node (node (lf 2885984291) (lf 9150548929844295155764) (lf 2885984291) (lf 2885984291)) (node (lf 126458200129730) (lf 1103464382010146836) (lf 126458200129730) (lf 126458200129730)) (node (lf 1630363545429098538) (lf 693635712381304852) (lf 1630363545429098538) (lf 1630363545429098538)) (lf 819754097556504628)) (node (node (lf 1351104630041640972) (lf 1035930175722225722) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 62127843418185) (lf 1130496975964553252) (lf 62127843418185) (lf 62127843418185)) (node (lf 2023603) (lf 720660608680460314) (lf 2023603) (lf 2023603)) (lf 819740902544556060)))) (node (node (node (node (lf 1409392645) (lf 9150485866255372320796) (lf 1409392645) (lf 1409392645)) (node (lf 16040468655) (lf 8634112156672061128762) (lf 16040468655) (lf 16040468655)) (node (lf 46734814781461) (lf 1103483075184492586) (lf 46734814781461) (lf 46734814781461)) (node (lf 16712130775) (lf 6789194540624220913696) (lf 16712130775) (lf 16712130775))) (node (node (lf 46732801187861) (lf 13422362688) (lf 46732801187861) (lf 46732801187861)) (node (lf 9076653869361651826838) (lf 9150593979034708475980) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1826911) (lf 7231754255613330292744) (lf 1826911) (lf 1826911)) (node (lf 3260709) (lf 8560145030894435418160) (lf 3260709) (lf 3260709))) (node (node (lf 1286173) (lf 1053936877918748716) (lf 1286173) (lf 1286173)) (node (lf 1663171) (lf 1103466580228128776) (lf 1663171) (lf 1663171)) (node (lf 1892455) (lf 675616915288408076) (lf 1892455) (lf 1892455)) (lf 3342687)) (node (node (lf 99517413499013) (lf 8486340043499488362550) (lf 99517413499013) (lf 99517413499013)) (node (lf 127556839309448) (lf 1130491477466808342) (lf 127556839309448) (lf 127556839309448)) (node (lf 15906480301) (lf 6789122477532624715798) (lf 15906480301) (lf 15906480301)) (lf 123154631229504))) (node (node (node (lf 13422895236) (lf 1080949680932519964) (lf 13422895236) (lf 13422895236)) (node (lf 3691421747) (lf 1008922871206674496) (lf 3691421747) (lf 3691421747)) (node (lf 14967038163) (lf 138000521166896) (lf 14967038163) (lf 14967038163)) (node (lf 2056411) (lf 8781695102167609573408) (lf 2056411) (lf 2056411))) (node (node (lf 7822230220957683957892) (lf 131954818023496) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1414164371814629402) (lf 981901275455766612) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 1008928926708973726) (lf 720650713075810312) (lf 1008928926708973726) (lf 1008928926708973726)) (node (lf 3506485) (lf 8560145035292481929272) (lf 3506485) (lf 3506485))) (node (node (lf 121506840682637) (lf 1053936879261270060) (lf 121506840682637) (lf 121506840682637)) (node (lf 125907840311491) (lf 1103492968507588616) (lf 125907840311491) (lf 125907840311491)) (node (lf 9076870068535266394278) (lf 792710506137124876) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3260783)) (node (node (lf 127005875298467) (lf 8265042165009354391606) (lf 127005875298467) (lf 127005875298467)) (node (lf 8634058124478226456714) (lf 1130491477735243802) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 1080995317913600174) (lf 792716003695263766) (lf 1080995317913600174) (lf 1080995317913600174)) (lf 1117024658312331376))) (node (node (node (lf 1302667) (lf 11543756844) (lf 1302667) (lf 1302667)) (node (lf 1387139475112869908) (lf 1053968763756265536) (lf 1387139475112869908) (lf 1387139475112869908)) (node (lf 12691900403601495457864) (lf 138001460625470) (lf 12691900403601495457864) (lf 12691900403601495457864)) (node (lf 1040505) (lf 90165859713060) (lf 1040505) (lf 1040505))) (node (node (lf 963870386419851410) (lf 125358687682646) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 12684992669) (lf 9150593986731289870426) (lf 12684992669) (lf 12684992669)) (node (lf 123709958095008) (lf 828737103596027912) (lf 123709958095008) (lf 123709958095008)) (node (lf 3178821) (lf 999903577189843006) (lf 3178821) (lf 3178821))) (node (node (lf 14966579351) (lf 1053941275965259828) (lf 14966579351) (lf 14966579351)) (node (lf 8412670172895966150788) (lf 1130491476795719692) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 132506789404873) (lf 1044912086343942156) (lf 132506789404873) (lf 132506789404873)) (lf 85771235622940)) (node (node (lf 129205167055019) (lf 9150611981338590085174) (lf 129205167055019) (lf 129205167055019)) (node (lf 990904631520952460) (lf 1103483074513403936) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 811091) (lf 8781532967083465801750) (lf 811091) (lf 811091)) (lf 9150359765465805717532))) (node (node (node (lf 663601) (lf 109963377180726) (lf 663601) (lf 663601)) (node (lf 31339772698647) (lf 9150539933640156676168) (lf 31339772698647) (lf 31339772698647)) (node (lf 9224371956933029675210) (lf 134705744511056) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3277077) (lf 792726998811541546) (lf 3277077) (lf 3277077))) (node (node (lf 1269787) (lf 128658296356966) (lf 1269787) (lf 1269787)) (node (lf 860289795624386718) (lf 1117015861346893920) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 8634112179769926238370) (lf 5903624713299868942348) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3473749) (lf 1071967769371279434) (lf 3473749) (lf 3473749))) (node (node (lf 12013838499) (lf 8855446060660679245876) (lf 12013838499) (lf 12013838499)) (node (lf 48933703852101) (lf 1130491477332590612) (lf 48933703852101) (lf 48933703852101)) (node (lf 131407411962027) (lf 720657310145576980) (lf 131407411962027) (lf 131407411962027)) (lf 100064886784054)) (node (node (lf 95119232770189) (lf 102263037624378) (lf 95119232770189) (lf 95119232770189)) (node (lf 5839167571) (lf 134701180911652) (lf 5839167571) (lf 5839167571)) (node (lf 1859795) (lf 7010555466210603302938) (lf 1859795) (lf 1859795)) (lf 8412553052910864777244))))) (node (node (node (node (node (lf 1204357) (lf 954848888547180572) (lf 1204357) (lf 1204357)) (node (lf 103915460010125) (lf 9150539925943575281722) (lf 103915460010125) (lf 103915460010125)) (node (lf 14430150867) (lf 1103483074916057126) (lf 14430150867) (lf 14430150867)) (node (lf 2007269) (lf 7453340374375221149722) (lf 2007269) (lf 2007269))) (node (node (lf 10134659219) (lf 123157516910646) (lf 10134659219) (lf 10134659219)) (node (lf 101717107957911) (lf 1008916276150272072) (lf 101717107957911) (lf 101717107957911)) (node (lf 15101305051) (lf 1103509466953613406) (lf 15101305051) (lf 15101305051)) (node (lf 3277079) (lf 882798991359115306) (lf 3277079) (lf 3277079))) (node (node (lf 102814874558611) (lf 136355146301546) (lf 102814874558611) (lf 102814874558611)) (node (lf 4362592305) (lf 9150666050922397696102) (lf 4362592305) (lf 4362592305)) (node (lf 1603336999258325028) (lf 6789068428839538032652) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3211609) (lf 1044957166320730200) (lf 3211609) (lf 3211609))) (node (node (lf 12013887651) (lf 8855473082258443518004) (lf 12013887651) (lf 12013887651)) (node (lf 57729259970569) (lf 1103478675661520916) (lf 57729259970569) (lf 57729259970569)) (node (lf 9224435015574619766954) (lf 855765298966937620) (lf 9224435015574619766954) (lf 9224435015574619766954)) (lf 100064887291958))) (node (node (node (lf 10000343173) (lf 9150539909450900865052) (lf 10000343173) (lf 10000343173)) (node (lf 16040452263) (lf 1116994970625966138) (lf 16040452263) (lf 16040452263)) (node (lf 1531272257522401300) (lf 134701583630378) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 1117028512710705334) (lf 828750298272432160) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 12147925139) (lf 15033172032) (lf 12147925139) (lf 12147925139)) (node (lf 66524816023607) (lf 8855473095452583051340) (lf 66524816023607) (lf 66524816023607)) (node (lf 1576312652513886294) (lf 5903624711100845686792) (lf 1576312652513886294) (lf 1576312652513886294)) (node (lf 3326247) (lf 96762929479728) (lf 3326247) (lf 3326247))) (node (node (lf 1279039888305635348) (lf 918828890439909420) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 1613893) (lf 1103473177297993736) (lf 1613893) (lf 1613893)) (node (lf 15638257891) (lf 693631314334793740) (lf 15638257891) (lf 15638257891)) (lf 3457381)) (node (node (lf 1026919682631049378) (lf 918834384642506806) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 1486246156249423938) (lf 1130500273559961622) (lf 1486246156249423938) (lf 1486246156249423938)) (node (lf 69826572574823) (lf 6789149499130388987926) (lf 69826572574823) (lf 69826572574823)) (lf 981896878281670732))) (node (node (node (lf 1155085) (lf 109962706092076) (lf 1155085) (lf 1155085)) (node (lf 12148170915) (lf 117656200593472) (lf 12148170915) (lf 12148170915)) (node (lf 53332287348821) (lf 1103489673193881656) (lf 53332287348821) (lf 53332287348821)) (node (lf 2007277) (lf 7010555471708161441828) (lf 2007277) (lf 2007277))) (node (node (lf 152837888065559) (lf 125358016593996) (lf 152837888065559) (lf 152837888065559)) (node (lf 102816351084699) (lf 9150621005030519259220) (lf 102816351084699) (lf 102816351084699)) (node (lf 53332690018385) (lf 7231871349203642138632) (lf 53332690018385) (lf 53332690018385)) (node (lf 3277113) (lf 909828285167910968) (lf 3277113) (lf 3277113))) (node (node (lf 8117414157133615939724) (lf 8264961099116549947444) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 125908377215173) (lf 137997836812296) (lf 125908377215173) (lf 125908377215173)) (node (lf 66528037642343) (lf 7453313345080875483148) (lf 66528037642343) (lf 66528037642343)) (lf 3391859)) (node (node (lf 126456052433063) (lf 8265096208204882935862) (lf 126456052433063) (lf 126456052433063)) (node (lf 44535388921869) (lf 1130507970409906202) (lf 44535388921869) (lf 44535388921869)) (node (lf 62129856913457) (lf 828744800714293270) (lf 62129856913457) (lf 62129856913457)) (lf 100066027552796))) (node (node (node (lf 1695919) (lf 112162266251316) (lf 1695919) (lf 1695919)) (node (lf 99517816152213) (lf 128651317035072) (lf 99517816152213) (lf 99517816152213)) (node (lf 1558297154224275530) (lf 1130534361105285182) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 991329) (lf 7453313359374526644262) (lf 991329) (lf 991329))) (node (node (lf 12416458903) (lf 136354072559706) (lf 12416458903) (lf 12416458903)) (node (lf 69823350956087) (lf 1080983765792981082) (lf 69823350956087) (lf 69823350956087)) (node (lf 7181475939) (lf 7453367386077380771848) (lf 7181475939) (lf 7181475939)) (node (lf 3490121) (lf 909834882237677636) (lf 3490121) (lf 3490121))) (node (node (lf 10805829789) (lf 8265042163909842763828) (lf 10805829789) (lf 10805829789)) (node (lf 15503843529) (lf 1130500272888872972) (lf 15503843529) (lf 15503843529)) (node (lf 136905372803273) (lf 7010438369321756573716) (lf 136905372803273) (lf 136905372803273)) (lf 12080734260)) (node (node (lf 8633913990596238000266) (lf 1116992771602710582) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 1695947) (lf 134700912476192) (lf 1695947) (lf 1695947)) (node (lf 2056437) (lf 999881586957287446) (lf 2056437) (lf 2056437)) (lf 9150395794262824747036)))) (node (node (node (node (lf 1335435) (lf 1053928081825726492) (lf 1335435) (lf 1335435)) (node (lf 8707655931444491223180) (lf 963872583295090746) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 14698602707) (lf 137999850012710) (lf 14698602707) (lf 14698602707)) (node (lf 8523800679) (lf 1044919782925336602) (lf 8523800679) (lf 8523800679))) (node (node (lf 10403111059) (lf 131953610063926) (lf 10403111059) (lf 10403111059)) (node (lf 105015642841255) (lf 1080973870188331080) (lf 105015642841255) (lf 105015642841255)) (node (lf 15101305045) (lf 1130534363923857512) (lf 15101305045) (lf 15101305045)) (node (lf 3244315) (lf 7010591507102250238000) (lf 3244315) (lf 3244315))) (node (node (lf 120409073901723) (lf 16644030584) (lf 120409073901723) (lf 120409073901723)) (node (lf 4362477601) (lf 1117021358905032810) (lf 4362477601) (lf 4362477601)) (node (lf 130307766132901) (lf 666609716033650700) (lf 130307766132901) (lf 130307766132901)) (lf 3440987)) (node (node (lf 55528894341157) (lf 837769590544482358) (lf 55528894341157) (lf 55528894341157)) (node (lf 57730333745161) (lf 1103489670777962516) (lf 57730333745161) (lf 57730333745161)) (node (lf 15906726093) (lf 81369766690836) (lf 15906726093) (lf 15906726093)) (lf 1008908580441292858))) (node (node (node (lf 11074117765) (lf 1008892086894460956) (lf 11074117765) (lf 11074117765)) (node (lf 62126769446957) (lf 1117002666804314176) (lf 62126769446957) (lf 62126769446957)) (node (lf 1098999269653364884) (lf 1130504673351368752) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 66527500640313) (lf 8191210140623480274976) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 10537312389) (lf 16107044928) (lf 10537312389) (lf 10537312389)) (node (lf 136901614297269) (lf 1053954471447314508) (lf 136901614297269) (lf 136901614297269)) (node (lf 123710025195679) (lf 8781316786604770230280) (lf 123710025195679) (lf 123710025195679)) (node (lf 3260715) (lf 1071953475720118320) (lf 3260715) (lf 3260715))) (node (node (lf 88521223397525) (lf 9150593961442522431532) (lf 88521223397525) (lf 88521223397525)) (node (lf 55531042054213) (lf 1103478674856214536) (lf 55531042054213) (lf 55531042054213)) (node (lf 16577798375) (lf 720652912099065868) (lf 16577798375) (lf 16577798375)) (lf 3539303)) (node (node (lf 1026919682631049348) (lf 1008906378532094006) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 129206375243971) (lf 1130514567211335702) (lf 129206375243971) (lf 129206375243971)) (node (lf 132507192090855) (lf 765694405394120726) (lf 132507192090855) (lf 132507192090855)) (lf 1008926172627337306))) (node (node (node (lf 112711552835717) (lf 119858310889516) (lf 112711552835717) (lf 112711552835717)) (node (lf 12282388627) (lf 1026943867054456896) (lf 12282388627) (lf 12282388627)) (node (lf 66526963769431) (lf 134702523154488) (lf 66526963769431) (lf 66526963769431)) (node (lf 1941693) (lf 8781442902787499622436) (lf 1941693) (lf 1941693))) (node (node (lf 14429642899) (lf 123159530176596) (lf 14429642899) (lf 14429642899)) (node (lf 9224218816401005428890) (lf 1053958869493825620) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 6510288977) (lf 7231889363602151653384) (lf 6510288977) (lf 6510288977)) (node (lf 3522875) (lf 8781695115361749106744) (lf 3522875) (lf 3522875))) (node (node (lf 10805829783) (lf 8633913994989921583156) (lf 10805829783) (lf 10805829783)) (node (lf 117111747289221) (lf 1103512759717183496) (lf 117111747289221) (lf 117111747289221)) (node (lf 66527500738633) (lf 8781478918390379118604) (lf 66527500738633) (lf 66527500738633)) (lf 3252619)) (node (node (lf 1342130966965346338) (lf 8265123229802647207990) (lf 1342130966965346338) (lf 1342130966965346338)) (node (lf 1495237412451287052) (lf 1130525562596212762) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 132507192107185) (lf 855766397941694486) (lf 132507192107185) (lf 132507192107185)) (lf 117658213859356))) (node (node (node (lf 401421) (lf 125356405981236) (lf 401421) (lf 401421)) (node (lf 9002857885867424759956) (lf 7822338331533634011208) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 122610379350219) (lf 1103509465208782916) (lf 122610379350219) (lf 122610379350219)) (node (lf 794689) (lf 8560118003799113007142) (lf 794689) (lf 794689))) (node (node (lf 12416360585) (lf 128657893703776) (lf 12416360585) (lf 12416360585)) (node (lf 105015911309487) (lf 8855473106447699329120) (lf 105015911309487) (lf 105015911309487)) (node (lf 15369789635) (lf 8781532959386884407304) (lf 15369789635) (lf 15369789635)) (node (lf 3457357) (lf 1071964470836330564) (lf 3457357) (lf 3457357))) (node (node (lf 123156108132508) (lf 8265096207105371308084) (lf 123156108132508) (lf 123156108132508)) (node (lf 15503909071) (lf 137998105182220) (lf 15503909071) (lf 15503909071)) (node (lf 1925227) (lf 6789095454835348815892) (lf 1925227) (lf 1925227)) (lf 16644137080)) (node (node (lf 26941055131661) (lf 963872580610555962) (lf 26941055131661) (lf 26941055131661)) (node (lf 1958095) (lf 1130525562998865952) (lf 1958095) (lf 1958095)) (node (lf 2056439) (lf 6789122479731647971354) (lf 2056439) (lf 2056439)) (lf 8264961085922410414108)))) (node (node (node (node (lf 1597603) (lf 8265042150715703230492) (lf 1597603) (lf 1597603)) (node (lf 11879702699) (lf 9150593969139103825978) (lf 11879702699) (lf 11879702699)) (node (lf 14698569875) (lf 1130531060959739942) (lf 14698569875) (lf 14698569875)) (node (lf 7986798647) (lf 738678305187987488) (lf 7986798647) (lf 7986798647))) (node (node (lf 14161240211) (lf 123157785346106) (lf 14161240211) (lf 14161240211)) (node (lf 9076653869361651925158) (lf 9150566957436944203852) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 14832803997) (lf 6051162634893771505672) (lf 14832803997) (lf 14832803997)) (node (lf 3522845) (lf 8191183127821809025072) (lf 3522845) (lf 3522845))) (node (node (lf 8043618172539944263818) (lf 8043618180232095678508) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 13624713411) (lf 1103463281693196296) (lf 13624713411) (lf 13624713411)) (node (lf 9003056068993060733092) (lf 8781316788803793485836) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 3277151)) (node (node (lf 99517413499043) (lf 7896044233139708969014) (lf 99517413499043) (lf 99517413499043)) (node (lf 13490495625) (lf 1130531059751780372) (lf 13490495625) (lf 13490495625)) (node (lf 16175177901) (lf 7231817313704694988822) (lf 16175177901) (lf 16175177901)) (lf 112159514787904))) (node (node (node (lf 13221798021) (lf 8855491083462813499420) (lf 13221798021) (lf 13221798021)) (node (lf 16107577518) (lf 1117004865827602496) (lf 16107577518) (lf 16107577518)) (node (lf 48934106587159) (lf 134701986218032) (lf 48934106587159) (lf 48934106587159)) (node (lf 1121531563521933496) (lf 1044923081460219936) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 14295408773) (lf 116561655005256) (lf 14295408773) (lf 14295408773)) (node (lf 1531963) (lf 8855401042256591503444) (lf 1531963) (lf 1531963)) (node (lf 122610245099679) (lf 7010456377123196321800) (lf 122610245099679) (lf 122610245099679)) (node (lf 3391797) (lf 7453340390867895566392) (lf 3391797) (lf 3391797))) (node (node (lf 103914386186381) (lf 8634112148975479734316) (lf 103914386186381) (lf 103914386186381)) (node (lf 117111478853827) (lf 1130507969201946632) (lf 117111478853827) (lf 117111478853827)) (node (lf 16577847527) (lf 6789149493632830849036) (lf 16577847527) (lf 16577847527)) (lf 3457387)) (node (node (lf 161635054706722) (lf 1116992771199598646) (lf 161635054706722) (lf 161635054706722)) (node (lf 129207314768067) (lf 1130525562327777302) (lf 129207314768067) (lf 129207314768067)) (node (lf 132507192058031) (lf 7231916392896497319958) (lf 132507192058031) (lf 132507192058031)) (lf 1117018061242564708))) (node (node (node (lf 918828891447050372) (lf 128654404042796) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 1482805) (lf 1117015860944044096) (lf 1482805) (lf 1482805)) (node (lf 66526426865737) (lf 1130534360702631992) (lf 66526426865737) (lf 66526426865737)) (node (lf 8523735103) (lf 855774095059959844) (lf 8523735103) (lf 8523735103))) (node (node (lf 118208171532435) (lf 136353669906516) (lf 118208171532435) (lf 118208171532435)) (node (lf 12685107357) (lf 9150593984532266614870) (lf 12685107357) (lf 12685107357)) (node (lf 123710025212065) (lf 792708307113869320) (lf 123710025212065) (lf 123710025212065)) (node (lf 3350935) (lf 909831584239665214) (lf 3350935) (lf 3350935))) (node (node (lf 12819095707) (lf 954862082686713908) (lf 12819095707) (lf 12819095707)) (node (lf 7822338331541218279556) (lf 1130485979237498892) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 136904835916005) (lf 76971720179724) (lf 136904835916005) (lf 136904835916005)) (lf 3416479)) (node (node (lf 129204227498147) (lf 981884782781349942) (lf 129204227498147) (lf 129204227498147)) (node (lf 130305886871693) (lf 1130494776672829472) (lf 130305886871693) (lf 130305886871693)) (node (lf 132507124990128) (lf 7453367393773962166294) (lf 132507124990128) (lf 132507124990128)) (lf 136349911810076))) (node (node (node (lf 663561) (lf 12080627764) (lf 663561) (lf 663561)) (node (lf 1499191) (lf 8265096218100487585864) (lf 1499191) (lf 1499191)) (node (lf 122610245066955) (lf 1130534361910591562) (lf 122610245066955) (lf 122610245066955)) (node (lf 3318163) (lf 882796792335859750) (lf 3318163) (lf 3318163))) (node (node (lf 101165137297544) (lf 131956697071716) (lf 101165137297544) (lf 101165137297544)) (node (lf 105015844192414) (lf 1053965466563592288) (lf 105015844192414) (lf 105015844192414)) (node (lf 15504007331) (lf 1044909887320686600) (lf 15504007331) (lf 15504007331)) (node (lf 3375445) (lf 1071967769371213898) (lf 3375445) (lf 3375445))) (node (node (lf 2886000675) (lf 8265123228703135580212) (lf 2886000675) (lf 2886000675)) (node (lf 126458200178888) (lf 1103466581033435156) (lf 126458200178888) (lf 126458200178888)) (node (lf 1630363545428901930) (lf 6789122476433113088020) (lf 1630363545428901930) (lf 1630363545428901930)) (lf 98965375156276)) (node (node (lf 97318390292645) (lf 1053944574500143162) (lf 97318390292645) (lf 97318390292645)) (node (lf 62128917192777) (lf 1103478676735262756) (lf 62128917192777) (lf 62128917192777)) (node (lf 2056419) (lf 6789149501329412243482) (lf 2056419) (lf 2056419)) (lf 837755296893321244)))) (node (node (node (node (lf 2483200005) (lf 8633995046589074866204) (lf 2483200005) (lf 2483200005)) (node (lf 11745452199) (lf 8855473085556978401338) (lf 11745452199) (lf 11745452199)) (node (lf 48933972254741) (lf 1130504672948715562) (lf 48933972254741) (lf 48933972254741)) (node (lf 16712130743) (lf 792721501253402656) (lf 16712130743) (lf 16712130743))) (node (node (lf 10182836931262867980292) (lf 13690830912) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 9076653868811560468630) (lf 1008918475173527628) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 53332690034775) (lf 7453115184498247565320) (lf 53332690034775) (lf 53332690034775)) (node (lf 3211559) (lf 882802289357127728) (lf 3211559) (lf 3211559))) (node (node (lf 18143888236565) (lf 1080958476085624876) (lf 18143888236565) (lf 18143888236565)) (node (lf 1728707) (lf 1130488177992351752) (lf 1728707) (lf 1728707)) (node (lf 61029942616103) (lf 8559964867118130970636) (lf 61029942616103) (lf 61029942616103)) (lf 3514795)) (node (node (lf 125906229502117) (lf 8633913996089433210934) (lf 125906229502117) (lf 125906229502117)) (node (lf 1663051) (lf 1103472078725873686) (lf 1663051) (lf 1663051)) (node (lf 8855504637150434525356) (lf 7231844335302459260950) (lf 8855504637150434525356) (lf 8855504637150434525356)) (lf 136348770959424))) (node (node (node (lf 1155211) (lf 1116978477951549468) (lf 1155211) (lf 1155211)) (node (lf 3959857203) (lf 1117009263874179136) (lf 3959857203) (lf 3959857203)) (node (lf 16577716439) (lf 1130525564072607792) (lf 16577716439) (lf 16577716439)) (node (lf 2056379) (lf 6789149506826970382372) (lf 2056379) (lf 2056379))) (node (node (lf 1237015) (lf 136352864600136) (lf 1237015) (lf 1237015)) (node (lf 103916399648939) (lf 8855446078252865290324) (lf 103916399648939) (lf 103916399648939)) (node (lf 1008928926708908190) (lf 6272631650169745866760) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3522869) (lf 8781505964177399201848) (lf 3522869) (lf 3522869))) (node (node (lf 121506572181645) (lf 1116987274044571692) (lf 121506572181645) (lf 121506572181645)) (node (lf 125908377182403) (lf 1130514566271811592) (lf 125908377182403) (lf 125908377182403)) (node (lf 1908841) (lf 8560081960708442816524) (lf 1908841) (lf 1908841)) (lf 3285391)) (node (node (lf 127005875364007) (lf 9150485880549023481910) (lf 127005875364007) (lf 127005875364007)) (node (lf 8634058123378647646346) (lf 1130494776270176282) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 1080995317645164718) (lf 8191147084731138834454) (lf 1080995317645164718) (lf 1080995317645164718)) (lf 131950724497520))) (node (node (node (lf 1433739) (lf 100067638165556) (lf 1433739) (lf 1433739)) (node (lf 1387137825643986964) (lf 1080990361923141696) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 12691900407449987498056) (lf 134702925807678) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 1040497) (lf 6789167522324991524902) (lf 1040497) (lf 1040497))) (node (node (lf 10805764245) (lf 131955757547606) (lf 10805764245) (lf 10805764245)) (node (lf 851282596235411612) (lf 1008926171754922074) (lf 851282596235411612) (lf 851282596235411612)) (node (lf 15101313184) (lf 828737104132898824) (lf 15101313184) (lf 15101313184)) (node (lf 3195205) (lf 1044939574134636606) (lf 3195205) (lf 3195205))) (node (node (lf 14966841503) (lf 1080962874132135988) (lf 14966841503) (lf 14966841503)) (node (lf 8412670172896167501956) (lf 1103472078054785036) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 136904835915977) (lf 1071933684510818316) (lf 136904835915977) (lf 136904835915977)) (lf 918820095219302428)) (node (node (lf 129205167022243) (lf 8634112154473037873206) (lf 129205167022243) (lf 129205167022243)) (node (lf 1062962225558880396) (lf 1130504672277626912) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 811059) (lf 909809593470238742) (lf 811059) (lf 811059)) (lf 774704906270769180))) (node (node (node (lf 1204243) (lf 112162400469046) (lf 1204243) (lf 1204243)) (node (lf 34638307581975) (lf 8265105225299742343240) (lf 34638307581975) (lf 34638307581975)) (node (lf 9224371956933029675162) (lf 138004682096720) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3326229) (lf 8560081977201117233194) (lf 3326229) (lf 3326229))) (node (node (lf 50031738724379) (lf 131956831289446) (lf 50031738724379) (lf 50031738724379)) (node (lf 35738356228145) (lf 9150639028225121796196) (lf 35738356228145) (lf 35738356228145)) (node (lf 1876069) (lf 6051198665889813790732) (lf 1876069) (lf 1876069)) (node (lf 3490133) (lf 127550328864848) (lf 3490133) (lf 3490133))) (node (node (lf 15235063971) (lf 9150593965840568942644) (lf 15235063971) (lf 15235063971)) (node (lf 57729796874309) (lf 1103472078591655956) (lf 57729796874309) (lf 57729796874309)) (node (lf 131407411765419) (lf 6789149498030877360148) (lf 131407411765419) (lf 131407411765419)) (lf 918834388870463542)) (node (node (lf 130303739125925) (lf 8043699252721969889338) (lf 130303739125925) (lf 130303739125925)) (node (lf 6107603027) (lf 134701180977188) (lf 6107603027) (lf 6107603027)) (node (lf 1859763) (lf 792718202718519322) (lf 1859763) (lf 1859763)) (lf 8633913981795782049820))))))
set_option maxRecDepth 524288 in
private def p25570 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x24ea370c74f0dc140fe0bd8210a07b174411b503b807e18ec31f81fb03c940e62e885bca06f05ec0d25035843a174a819cc1b057230c2810c043204140c619c8f18927718ec31f804303ee079a419c179127520360bc81a48ffb18fc419880d05ca1ff2817c085018140b615c81caa05718fc0ab8fc6a05305347cb80131f5201042fd85ef1f960a7c10c81c300d208dc2da86410ba5409e7cb8089029524f610c8234923b24f4331891c9313085c0f4495d9312198c4ae50218c7618fc8105025840608d2811c4e109713fee01f82031ff53dd61728f74a043060410f81e8a03f08640e0501d800e00940a58118a03708647cf501982da138257bc66f15ed405e7f286aca02718ec8098908a02b2f1c7d48baca027198c45646f98eae1be27f7c23f04b93c8e11f82bc93c718ec31f89e31fde3c8a807c63b0c7e403a808c5c91445403e4fb89e38c76278c17182e914cd278e31d89e305ca26ca7f7c2e7133d3f6e11f825a9fb3022408d4fa982aa3ea27d2c0410c7a18fc04481330231216612082e9057908b61168fa51f4e3f6c42e88591fb12f065e0857117913fa60148fd69f4b18fc1148fa505f112f625e8b1e9fb3197442d4fbf8c8218ec1f885db0b793e961148fbf0c7601940ad85c10a723fba5bec3f1097d2de602e8fa496ab2df45bc8b55023e2d625bcc12502422de25becb7d177a048c5ae4fbf8c8a190c7ec82291f86403c0778fbf02ae05145108fe8a01f3f641148fc320093dd611f8f74a00701e45f44fd99f4e18f431d885715463f64801807901e215c45f246a98ea61aa2806c63d0c762a8c611500b8e9e1a82804c07500de2c527ecc075200615c459f48598c7617dc2f7885d1fb2215c29e855b0b4a2162803caa318193dd612d8f7505791b263ac86c8a00b01e403a8b22a0073ebc03c807517b240060788b2c9fff18ec4f189e10b4e277a7fecfed18f53ee62f18fb90e413fee01780529fe305dc7f881cd1ff31a7c7fbc7550d553fb61f68fec944300fc0128052943b18fc31d8a210b4a28727fac6450c86009401381489273169449c4ff382e207a27f8c177036d3fbe31f85fb0bde0a6c17a4fed8c7a11042614fa980823ea27f5cb6500de306a7f4c06f00f22d727f3c07917c93f963a786848d6719042ae85d48cef19dc3594fe380fa01d45a14fdb844a18fc7ed82f89fc300fc09c8fa49fbf1d4c3404fdd86c600627edc1511fb62f6c03d8c389fb7054403c807d17d124ee1128289038124de49d85a7126d3f6631d885710ba16a442a4fd7873200f27eac22105f13f4e112829a9fa304c47e24fcf8c8a190431f863b04220854021822102f607a27e6c63d0c762a8a7d3cfa71f9606be0d78c409f9705447e4c63f1f8f086c17c4fa79f4e2fca7e2c63f0c7a045e02081169f8718fc7e0c15105f13ef60bb8fbc9f7f18fc17c4fbd81823eee0da86870e7e1a8a33dc7550cf53ee63ac87449f5f18fc31d80431f5d3cf60228f3c8327096400f81929f6f1a240bb81b51f6b19dc3524fb390ba3ec633188449f5318fc31e8fa89f5f08840f241af80fa31fa0d3c1a7001206ba7d6c0411f513eae0bb81b49f53023c08d4fa780f631fa7d2c02d00a53e8e5518c76909f216c32e885c909b18f42fc85ef10ba213c252844510993e861128f9f82f207027cec17903853e6e015803c9f33002c00b81a49f2f18fc31e8f958082046a7c9c3ed09853e461f6844485ef0fb426c42f585ee018c17a4f8f8c7e18ec11485c100ca0be27c6c609068212542164f759eea1b227c5c6090c693e260c181850c053e1e302855f0c653e1606a829a9f0703fc09346b78eae1ada7c0c60b048609ba7bfcf4300313df601781a89ef70b5c0588f7a8d831d643604f7b8c0a0914159826e9ef3159c2e94f778c12101c24b80b3085d3dd63ac86b49ee7182412280b904dd3dc61ff84228e931d242f14f6f8d261bee3a886fa8e1b1c343ac86909edb11a415e8f6b8e261c7c3664f698eb21c327b3c6050ab618ca7b2c6050ace18ca7b1c63f05960b3412881e29ec31a4c35cc7510d713d7e2e886329ebb004c00a84fc8dbb08840f04671843e078a202c3ff080a0ccc00186dd0ea619c27adc58f09160ec41ed4f598c0e144c326842c9eaf0ff42104f55800e00541ab4f1b82fa05ec7a94ab185963d4c021817b0442078a553c31d1e352a8e02283e7063a0f02550caa1154615042a58aa895472ac42a18aa695432a94551854715410b3e31f82d5059d3d4e31f82ce9ea30fb40ae844109753d3e22286030a6a0de27a6c73f0d0d3d2e1f383730a5f149c29786029e930b4c122826c9e8f054c25f4f4580c200627a1c17d02fe180a7a0c62107ce0dca79fc3e706e13cf61f483c09e7718cc30d861d06f13ce62e985db1e6f087479ac3f100d13cce24883e09e6317c42fe84449e5f054c25d4f2d8c3618da795c49107c93ca649182d513f93c9e49082d513f518e630286389e4b018c0b74f238c7618fc5124f218ada15a430d86349e3f0e6c01e4f1d814e065c00c4f1b808a0f9c1dc44bd967e11945a544b9897a019425c4f198346066c00c4f1789320b743294f158932194a789c22303c915de1d085768e471d5c3914ad58922194a55fc3a108d92ade55b8abf08962b5255bc44f08aa2ada206c40b081a0062788c49f0802119a787c2a7111d) (q (ReplayFast.packedGroup 6 0x2e8c13c8baa8f0717ec2f7829f0eae18f431f8b2916362cdc25e90068f0308742fd85ef053e190c31e86410c7630846118c03174a09fc1f78069007e1e0c3c0877f87c20e843bf4659a10619645e0878f01ca420c32c8bc11fda2fcc62d9063107a15c456dcc6317c2190c31e863b09ba31742658ada97e73fb45e082b920d2415c5f9904ea0d33fb47d187a99916190c3d4504589c212fa3d4c4dd0f5231fa501c5711405282e5058c5b18e631dc15c8bf38cb641a2505c64309ba282c6318a13a0ae322a505c63d0c76119450587a917c220f4265857115b51ea631e863f0572285450884cb17e51e3e3ab863d0c7618fc59b8b3f16a20ae42b88a131fda12f232cd0830eae08743c7865900d23fb40728b1f0eae18f431f84bd208a2cda32cc78f0eae19640728b1e8cb30fc43c787570f5219640728b4a8f531d5c0728b3e8cb31e3c84180e508ca1d5c31e863f0cb22cda3c7c21d0c8619043c7901317922f2c5de83ef00d23fb401f8a2509ba2f3c1f083a109961ea23c7d08307de3fb43c787af97de01ec63d478f8c863fb426e821d0c7e1ebc8318465057231c45f2878f00d11ebe3218fed09ba087431e908b057231745f084cb0f5e01a2845c21d0c7a18fc3c68068a11331c403d8be4a10f317403d8be0a10b1d5c591807b1685420e3ab8b2d01ca4206612807b17b141ee6068279189119f639f867ca0ef0fc450e4fa79f4e2eea620cc35183615c46204fa78ae22e92512c6430c7a1904020803f008a2d641f087a717911d5e512875700e601ac03b8be916de3f445e54a2580ea01dc61c8fa7144a01d40358077210218f431d863f1872317463f90770572284c2b8907aa10301dc03580750eae30e45b7821d007e41fe1f78068a0fb0c144f85059a08e416283dcaa318e1401e15c827f13312b9e29087470e592b8e31e863b15ce2b942d48ae294170fb41f78c25200e31745058a158c7a18fc15c865b1429401e1f78c7e941718f431d863f1852322c55182b9200e31ca3d3c3c70f4d128e31e863f142a28442518a0aa0e314c42e946598572196450a46e98eaa1ba2836c043042e01a21dec0450779411615c878c9e6f010c0344c6798063f245b14a259e6e319a50ec6410c7641b2502c63d0c760f0602283c0920b23fc48285a91219280e5018a250b4e288a501c63f143a287a500c6430c82011c1e383e10c7618fc5018a050b52280279bd0450eae01d40358077187241dc15c8b6f007e0fb483c8fcd1e6d3ff613f8571133d3cde170849d0bf617bc31d863f18e23ff48388c0f053e09fc79b899f0ae231fa83cc21900d141de5b78fc9184941d66158fc916e541ce18289f6a0e33ff45d9506f80ce08d2836c2270b7a170429685daa0930fb4034503b844e41227e4c21720753e9e3ab8fc898cf01cc03a807718ba30e47e58be8907b3e9c63348358c7620f441c85a3106941ae14f80e7052d41a663886430c7e13745f284cb14314116822807718f51e3e265878ea0c32dac108891383de244a822c63d0c762a8c2329044a0a308a417c504580ee31c23abd05100ee2f2c3ab806500c618f431d863f208a05440a98fcd20d24124835906118c631cc64582b9200d418683590691f9a41140a8863d0c7618fc8368a13142a41bc32d9060a0df018c032875700ee412463f506da08a054403b906b05723172835c75700ee4084612506980ee3f34638904508ca01dc0a98c7aa0cf19bc5265057857218ec31f9056976f2edc2328bae9f47322c232863d0c763e8a831c63d0c76318c551846518b540368068465185141862b88c5aa0b7018c11a4bc1a0262f045e950578ae2195c512504f8c7a18ec82750398a62070a489c3050572244a803c57114251d5e3ab814f20893f0e26588e48eaf1d5c03b8bb29f6f0194031863b20711d5e2fd85ef017e01cc80387571f860b8414f906100ea01ac82d827f05c202fc828806302c2415c61f8b71207640bc7db8c28a0af021413f806500c6017431d863f20ae0ae417681b9036a14740b885c103d230ac32d89b885db1a94350871b0e9e1a2436980c905da129482c505ba0b6418682880771795415e31e863f20ae26627e1d0511f862f1c039806320ce418c3ab863d0c762a8c62d8ff388ca22927e1c06300e641447e18ff317791d5e039905100c641843ab8bc71f862ef2833c15302be2f823abd0611fe601dc62e47478eae1d1c2f15065878e21fa7f9d00700e6018c31f8fc305ea09dc7f9506398c63f0c5f75061a00e02fc2fd85ef05c209fc14f905f8c7e224c82ec2e510f1416e13f81531fe740bc343873f0d463fca82bc63f134a12840b5899aa00f01cc05f905100c618f42fd85ef0c762efc5eb8fc302a60a7c6058c1520ae401c823c63d0c7e411c17182e71429415e0398bd702a6305403180bf1f86302c2fd85ef053e41445df806500ba18f431d863f20ae300c0f480170782303423290598c7a18fc4d68a4d05d227c282bc07317ae054c60a80631f86302c8288bbf0c7a18ec31f82b913e2401e2329006a0ab0ae41755053862a0dc2828c14d2089413e5518c72a09b308413d8c1ea097316c13d8c48a09318ec29c85c09fe7018c02e863b0c7e3eac0da8ff317b13ef60408fbca08f18f431f89d705ca2662822c07300ee2fa2821cfe50d1d278e4f189f6a08308742e0493b82f6) (ReplayFast.packedGroup 6 0x400c61c468780fa01ec5ed46758c86137431e8c1b17b230a4612830508ca132c5244659853e1e2a1d1c757168601f4598416187e24112024c04902c22f2c3ab8b1f00e201ec5ac865917790d9e62e8c5b0c8a190c320863b16d20f840a383c70242207a0b0c367009205840a9908682c30d9c1d1804918ba1d5c59b816100e22da432cc1670947009402e86430c821e421d1c3670092053c84343678bf617bc1b38c0d0f1a0e8c1b38c770eae2cfc02486450c86053c0ae80d117ca31cc32d84a30572308c7e48b6b028e03a4090907b0ef5128e3ab8b3f0c7e2694074907a86cf18fc02480630c7601741b381e90c8a190c33a81531f92051c49d81c90bf617bc251829f0746179c2fb86410cb20f843f485d30a7a145431985490efe1a1c3d7827f181e280463346878c8a190c0a382e9106a03fc82c45498c82174c63f8b73191e0f1c5504367809219d42fd85ef09460a7c1d1836702a617dc2f786410c7618fc3c580251fae174c29e87a70572280c2fb85ef0a7a19042e986430c7e30645dd8c8f04fe26743d189a107b615241cb89908ceb17ec2f784a3053e0e8c024806300ba18ec31f867503923f240f485f70bde19643f4853d0d0d19d63c082b90cea1fc23c0cc2b18062e9413f87808fe318f431d863f133e26643f6c5711f45128e024815d029e0e8c031805d0c8218ec31f84a301a21fb40f487e90ba608da3f6c7f114261ea62328a150f51128e32184dd0eae18f45a884bd16962d0c591865b09962b7a1d1c0490bf617bc1d18c0d09461e3614f8baf04fe1a9682f887a8d1f09fc042863d0c7e0ae40bb8999134a06ec252868f0d49128e0a7908887470124032863b00c6170402e87570c8a190c31e85fb0bde190431f84a3053e0e8c7e481e907c2002482c878d02a6051c3fe89930fda2ca24c9c27f173a2d5c3d7812105c61f223fed0590f4603fc3bd478d88ca2dc40388c7a874717ec2f784a3053e01241d181530f161e9c15c878d181e01ec5eb47918f2201523c6c15300c6019431d85c10eae190c31e878d04fe2c6c01287ed807a0da4811478d8c8619043d183db00621e3484247a782a642023c5c6450c86190431f83e1028e1e2c15c87a30f5e09fc6078bd70f4e2d8a3d7c63f173a2ecc3d38b568f1730945ec8c0316ca2e941e3812104fe1fb21d1c5fb0bde128c14f804900ca1d5c32186410bf2416425e900d07460ae43d183db072e0c5422283708947012431d80631f6e017432286430bce17ec2fb85ef0c8218fc0a7815d094624ec7e481e90a2a051c004908501d200f414b80e1072e41645aa84650ffa3224600850118d9128e024815d0c86053c26e878b0fe20ae4251815d029e1eba3f8c64309ba18f431f8c2517b2403461484cb139e2b7c1748a108947119406984a28f4f04841e387f88f4718f431d863f133e26641d089928f17034402446af81de05121b3c757165a0ae43d140498eae190c320863b0c7e01240218fc9042e07a400486af0f162f1c5e48b1f177e2f4c5ac806920921fa41b38bcb179e0f845e883c70cb6147c555478b8d5e18fc024863b0086085c0f480090eae19043c58b37107a01a482487e906ce418c62e85d318ca1714571478b8d5e18fc024863b0086085c0f480091f9207242fd85ef0c82412432c878b00d20a7c1b387e90ba61a1c63a8c0d18ee31c482785c50a3e196c58446878c82174c32183e10d0e1e9c3bf83a304fe2b8c60785c5182d1dfe3bf8fff0b52168c4f247a7983209fc3d347e980123f5a1b3c36700791e9e31e8c7f20ea3e8c1e389c08f170124021863f0c76085c0f48013001217ec2f780e900d20a5c06e836500791dfe31e863b13a2277c1d089c28ef718fc3fa87e905ca1faa357c04907de41b2343c6410c860f8431e863f176e2ecc5ab83c713fe2a6417489c08cb31d5c5a18071162901263ab86430c7a17ec2f78659053e1dfc5e0878b00922cdc62d8c0b107a2eb42b8868704fa311407886af208a418c56d46af87da282a343c08502ee1d5c59b863d0c7618fc4cf89d301fe418c3f883ed09863fd421a80c90d0e1cfc35181bb0a3e00f41cc8c64809317ec2f7829f0c7a18ec31f82b9009230345d78c7702ee021413f89a5133e196c2d48c7303760fb426186a5086a1a3e38d8689019101262fd85ef053e01243d3827f20ae2eea33ad059074711945db827f1829012615c863d0c7618fc3bd8999133e11947d385710746021460c8c8b07da05dc261843501921a1c342873f0e9e19d4357868f0006072c080801b009207ac08e805316e52e663f482e70fed28962b889e28f4f415c60c47a38eae18ec31f8b2916363ff45a8478b8efe2f042fd85ef0cb20a7c6108c03174a30ac13f87810c7a0fb425f8757165a190c3208c2509c201c45b280250f161e461ed878d872e00f23c5c025007e05b402a47818c7a30a4806865b13ad1dfe2fd85ef0cb20a7c3218641043a1e048098bc717922efc5cc8bcb04fe0fbc034803f0efe28923c0c21d0bf617bc32c829f0c8618f4320863b0f020fbc2e0852b0f164124261803f06d20f843c68c5b18ba31945b48c61078e0e243d1478d8c7e0ae43bd879505ce1e223c5c21d0bf617bc14f86430c7a1904034803f07c21e2c62d906318ba1e9c5b4478b8c7a18ec31f82b90ef61e343c8878b176e0e8413f8c0c8f1f))) (q (q (ReplayFast.packedGroup 6 0xa64340883d0ae21a845fd820d03da215a350c83d188a30c43ab8b370bce17bc31d802902f200f40e286b318ba18d42e48a631e1e2c32340cc31204230843228641044e07040e381790a5a2fec1068fbf03da213463144bd88ca12f40db43678eae2cdc81086450bce17ec2f7864104320d9c49e8bfb0426009407280f101d6318431a8c4504da0a645c681c704b208dc1d18c650c5e21d2232c6a105721a040db8049204217ec2f7863f0efe03c4072829908ca1aac3c187a70f022eba3c1c63f18ae2eec17f827b131d119611385fb0bde18fc14c9059038e14b47df8bb708ca30d43c0cc4920961eba232c63f08ca21e23bfc681009240840b0875716622cfc3208b510bae1e0a350c1b70eae01248108b2d0d02306c2fd85ef0f02307c17f80e5174a0a64826887a8d0306dc02485fb0bde1dfc34086a1127a07ac07280f10532407c0b8902d0d5a1d3c342878d0f4e2ebc825902e8f1b315c5dd827b205d1a863ab8b3f20ae2d42340c1b7009240843ab86450bce18f42fd85ef0c7e2cb41b38bf501ca2e9407880eb010a41348178c1f04da0a645c28681003e09643a98941128a19e407f809e86cf03c41b3446588ca2edc13d8c528d1f053c03443678bf617bc80d80e5053106de0db8c5b0092408461083670d1e20f42b88be118621d5c59b86450c8618f4320863b0c7e175c62e85c914c6288c572830b01fe311435788368d1f2f84321863d18ba28741f884dd18c611947e1467595be198c52441b786ce012481087570c8218ec31f81b7167e30d45f28c230f1a0c1415c802513fa27dc3c8907718ee16942d489f913ea0e8c2ea454982f206a20dbc04906ce19140db90210efe1a3c15c86a10cea190c2f3863d0bf617dc2f786410c7618fc01e83ed07320e5c270863307b6144c25c84bf1ea20da402e80630386071c0bc8299041a03bc02b814516aa15242b887fe8d1f19042eb8c1b18562f6461283050b92195c53546758cea1ea415c8c3f17de0c1434746a18c8618f4320863b0c7e009c0128ff500562d541f187fb0ffe0e843fc41b7a0421d5c59886a120ee06da1b3c7ed18b601248108c210efe20f42b88757166e2f8432186410c761fc462e83670ba6009401e839b18c213841ed8c5909a20f1454d47eda11201243bf87ed043219043f885d30fd240e23f8c219046d1fb6810875716a2415c596478b8f162fa40388b5c8f1701ec0368b6e8eff01240b0c3ef207501260248161178601f45e5477b80863c4a0b0c04902c230c403e8c5c897b1d5c0788b36860f088c2e04303805200f20d7cc3100f22f820b0c161009219043bd85d70bf617bc0d78303097a0a5c183878b0b921dfc607478b8c7e27e453582e913691dfe80785c90b4a313413c89b8897b01240b0877b035e1e2c181c5fb0bde30143bf8297185e09e418184bc8f471e8c17289c48f4f18ec31f82b914491e2e0788fe28f071d5c31d863f165a2d0c15c857120211dfe3ab80f116611aae31d863f188240cc4f1468f8c7a18ec31f89f10fda27da25ec65713710bb63308814836f1d5c31d863f16a22cb45918571057241ca0b0c1610086088c83f86410c8a012431d81610086088c31f81e503d205ec10a868f02e217ec2f78065029e17042de829f0a3a1ff40a9814f0eae2ca425e8b4b1636411c0db808504fe0bb2347c0490c8218ec0b08043044618fc0f480090d1e01942e085bd0d561fc480246ab80121d5c32087f116611a3e0218659844641fa0b0c0490bf617bc31d816100c601942e0851d0cb2303461186ab029e054c14f8baf0d1e31ca355cfe71869196631d816100ca018c2de85c1009217ec2f786410cb2053c0a9829f0d561dfc3fe87828eff054c0a7851d180630a45d28465010a09fc82382ed03711aae024878b0efe1e0a32cc63b02c2019403185bd0b8201242fd85ef0c821aac0ae829f0cb21e9c15c87fd0eae18fc5948b3116462c6c182827f131d202601283a28cb317ec2f7816100ca18ec03185c10b7a1aac0ae86588d57012432086a10d561ff601287f18bb60e8e2ae803c82c301243ab85fb0bde18fc1d18b3f186a308c15c816101e20a5c624907b0f5f0bfc4c7416198460ae461a86430c7a2f9418281610f2318f431f89f113fa190c63984a109b627ca3c6cc23186a1914320863f20c11e2e61484650f161e063ab90008da303a414f46ab8c8a190c320863f0422051c35582b90da21e042328bef12262dc23c0c63d0c7e27c448b830503de2d72368c63d0c7e2f6c5b38c3f024211943fd46ab8c7a306c5b28bd918520484182846510111a863ab863d0c7e2cb45988b23097a0ae483e43a380920e8c607807d18090e8e02483a30c7a1dec3c083f1097e1e343c882b902ee1ebc0f586a1039603c435587550da201f462682ff04f241523d7c16d14411a860bb82b903d6072c07886ad185e1d3c13c86a11f551e4660d807d18491e3631e86450c86190431d863f04220f847f582b90f1a30e45b781ef1232245c1d089148f1b01c403e8b668f031e3463d807d187d1dfe32286430c7a190431f821107c21dfc15c87910f0230e463d81ef08ca245a3c8cb710f1b1194078878b8bf617bc14b90588f0318f431f83c7122a27fc0f78465187d1dfe31e85fb0bde18fc5b28c29184a11941e389ff15320ba4078829713811dee02486878d0e) (ReplayFast.packedGroup 6 0x26662c78586932713b4289498985f20bec16b89889323087411a498984963d4a49dc2dd0b2e084a48cc15f1099245e2798586922b101c7c649138b6201a2442c08701b9027e00f8259013d21e61f88758909b08a479a483d89da161a41bc58b0b0d20d60b08102903f0d6c2cc8f328fff0c541ab47fd9e8606a23fdc6050ca51fe620f80a08fdb3c6c0d24759845216fa3aac31506f1110622080dc8ea31254329474f87de0c541b9420f8ce61ad2105c20f0c9e082a3a6c315072a0d6a09dc13b00a51d2e11482fa8e9309f414e4745862a0d6a357c13b027a194a18dc31b0632180a104c2090d5d1016356900b1f550a767d586a31e9a40ba14ac2950bea0a72155c62f0555100e20184048e873d042224741863a3d2a39fc0b51e391cde3028f3a8e4b18fc55845e78c0a179a38fc7510e911b163a886c48db31d4439240038e9e000a367c6d90d9d1afe36c86be8d2f1b6434b47138e3e1c4a37fc71f0dfd1bc638f86f08dcf1c7c37346958e3e1a52189c74306251cce3a187368ddf1d0c37747278e861c9a339c7590ce51cc63ac87328daf1b5c398471d8dae1c72385c6d70e151bd636b86f48dcb1b5c372471b8e361d0238bc73f0e2d1c2639f87088d8f1cfc36346df8eaa1b7a34dc7550d35178e3a685e28db71d2c2f146738e8a178a189c6db0625000e33980028fd3186c7c347af8c3a3e2a3d4c2d31ee519c602186708dbb010c36e47a78c0a3cb21dcc0450771016e01f805a80af00fc02b45158c0e1452138c60b04e109ce3058272877701141dd43bf808a0efa2c1c63b0b0507a602181e883c3010c0f041e38086078a0f2c04303c9079e02181e6859718fc16546338c0a18ca217c609085d11fe31e847e8b0f18ec2c344818c7a1202241c63d090511f631e847c80ab00fc02a4053807e014a02cc03f00b1144e30385128a37181c28d45178c0e145a28cc6070a3110ce304843288631824218442d8c1210b22c2c63b0b09162631d85888b0318ec2c0426f8c1609ba13ac60b04e909b6305826c8c6f181431b46358c0a18d2168c63f05a10b3631f82cc859318fc164411580820452089c041022504660208118890b18f4242411b873e046a340c0430d011e8e30d8f668f23182c7a4478f863a3cfa3abc757168d1e363ab8b428f171d5c59f47838eae2cea3c0c75716611d4e3ab8b2c8dab1d5c58a46b3862a1ac61f683708d5f081c32946ab89f20062352c58f0ca51a3635d87430d61050e2cc86528283050c32881408d0f0b64342c59d0419179e30e8632897b1ab43a7868508c9128e2ce83da88cb09fc81741b7897e13042078482835f1c6c36a411b809240ac024863f05ea18fc024821b0bde17ec08d829b02b60be20b0c7530d19046e0248fcb210a1e2c31f804904360be47e586450c861abc25140498bf617bc0248fa9036e1a1c14c811b18b630d46248baf20960bfc43d411ba026046c0d7902102c230820d7c11b18161a1c08d8c45009203f480a827d0c7a06bc0a68fd10bf617bc7d4829920261acc44283a110fd046e0248fa9036e1a1c0d7814d1fa217ec2f782992026119481084bd0c7a18fc020811b00261acc0e085e7044e09ec826857118ad12f65d3806f16ad119602485fb0bde3ea43438299202606bc0a68fd10c86190423283e10bcd06be0db84bd035d1a8613e887a897b01240db86870d5617ec2f78fa90532404c2f386a51f2e056425e827b0d422f7a352cfa90d491aae02486871f521aac359c6430c820f82352c08901e91a1e0db80490d0e03c40a68fd10eae402459846a18bde3ea42fc84450c86136c03c863f187a30fc21c84c9148628341728ad8897b06dc25e80488d0f06dc34344bd9f522e7403c8ba6836f06dc10c8049008218f431f84bd029a046c009901f038614c481441618ae2058441e44bd836e08648428049097a08dc32086a502c206da1b3c01506b906de02480410c7a18fc0db814d0236004c1b386818c7618fc4c44367809206dc0a68fd101fa3ea42fd85ef053e1d5c321864106ce405459b8c5b18162da40788c4504fa31741f0906486cf05347e890131f521a04321864107c20d9c638807116d51a06020821d20fd179e350905888cb1a043c741b7a10e012484281b7008218ec31f8465042e07a411b86410fd2174a232c0491f5217ec2f7829f210a06dc2f384650f0219042e986b28f033f5c25ec02709791ace7d486450c821acc11c4465a10a1904014803d08ca1dfe1cc85d288cb010431e863f046e11940318fd8897b010432286430c7a18fc80e4367a0b23e9c1d083670979179e84280ef0c8a179c2fd85ef0efe09cc3c58025056a3f5c319477fa10a03bc320802908ca1a967eb85d288cb191432182370472018c101814b1f890d9e13f8c030ae230620dbc21d00923ea42fd85ef053e421480980410c8a190c31e86410c7618fc0db8fc903d20f840098119029603bc82c846507420d9c34084bc88cb41ec35241b7843a01247d485fb0bde0a7c3228641036e119411a86b384261aae7d280f48d430e8425e468184f609fc60444bd8f46269a232c21d210a19142f385fb0bde03bc13982371ebe0ad21b3cba3173a2eac1808279134d06de10e90250f1501260249021036e05845e041b788ca01240db8367186240846108c5b0eae2cdc32285fb0bde190431d84bd01ca)) (q (ReplayFast.packedGroup 6 0x12343294f358d8a3fba796c1e903c6092c78fc2d505953c76246814a8dd7125c21646e18016004400b840d08610e961e283a506661b843754f139e8a0dca787c3ef06e5381e1e98e03862e0ee223cc4791f2937c67c481c09b53014c02b8d7985ae3c52064c085019128060408a009aef11ec5534d6f89160ea4505457b87d615ec19283ba8e1b1ccc38841298e1a04a26a1c04b18e934ee2038d2b8c4a180a692c5690c65348e1978d1d89ce140a68cc2ad17ad322e0a88bf499130ec41f14c6789d6319a5c2c5150a2600dc5c24c7f89da074c2c14b9d89ce2e742b940ad849202b41394c7b85ba1674028821098ef0ce41a5801898eb04b47b7842486cf001c1b34c738062016a48bc0450086245a5b9cb730e5531c630d855f0c6d31b601f80430b36067c109481f808a00fc0088005103e0f72633c5590a2531966328d1d078a3462632c3c707923762631c5e318bb1bfc2104c538b26194a624c49907c131162d785d4987335dc6b781211a0d30c60b1812693cb319435e47bf8e4e1aea3dac23d04b91e862478b4a8f3b011401f83e08f37139c282477d80be017402282fd009118360228041091218323adc25d0d8b1afc380460d8812120a179c77d0c1a1ed4006805d01ba017c1798c490d8a1d6a3ccc5610c65149629286028f2f1e7c33187c08d8b039c07186c48f13165c10847878e4e140a306c60d0efb1e243d0878705ca1df23bac6650cba1efa306c60d18c51da661c8e028c1b1ed462e805d00be0bcc3b487b50f12003406e8045007e18343cd89e5091205bc36280e30eea30e415387768eeb01047058e03054e314a362c03f008230c4622460d8c1a090405f8045007e010407f8d231c0e0af436586c50df60a0c15387750f3a123c2488c6d0f321e5c04d83ff079210923cec03f0082348c02e816f0f3a37c40928d710172319c3cc476980ba003406e8c590ed21e6a620cd8702463542618cc411af2048c695479b8cd21e6a3b4c05d18621ed43c4805f05e61da4636cc6d0f430b8c17487a098db317407f803f008235c469181251be203940358cb6988b31146f84c67807e01041ff8455084637d40928d269863017402f82fd1861319637f84229863037c07187b51862318e334877c986330c462ec6690eb930c6618877698b7382c71681211aa13166022804118af103c24147b5989a1ed2629c79908aa1e72626c6690eef19743d047758eee1df415487748eef0a9c15287768f6b003402e80dd189a039c0b68c350f3e19bc3da4c4d801a017406e803f008205040718c49986a1dba3cac125023e34923c4c7950f1131166b881251a45310608f81211a1130fe3348788987b048c69747958cc61e5261ac61d0c6930c601f82a7186a30c461ccd430242389261ac0411c0630c617182e70f2930be10f8181038530ae10c8f9c985300c402b48c391a2230c19688b6984b061c0c486029847180c0c48f5293430c544d044a9898e12a2610c15100d1307e0a9806898370fbc1bb4c19842e07dc0bd81e0982f176460acc15182e197c3318a68982f2c443368a6c982b1994607c65d0cd229aa190c411087e0c843014c0d881e2ca2605c4e70a0d30165fa806900823d4a601c3c7078a342a600c38b0702376a5fdc17703991fe601087f88b5715c42d54bf5808608840344bf38b1e160a5f7c081010a33ea5f4c21b05f5040608090430185072e0f7817703952f9601b801897c3188c3014bdf80ce070c004803c97b7055404780dc97b30fb41bb4ba387ce2e8a5ebc24305b609ba36ec2c50db90abe30f82af0c692f4e24c805102952f4643988750a9621ba5e7c21b05f92f2e159826e9793123c2704bc79cd609ec6d44bc389ca14125e0c3fd088e108a5dfc0b104dd2ef624786529777123c2164bb78c3e158431b4bb3881e11fa5d7c08902252eb62048f8c9757088417d4ba7881210b25d2c58b0ca52e8e18e8372973b140c36c8734971b097c2ef850686bf164c2ed435586aa002c1af4b85862e0d5a550c56115412dce35f825a96e312ac26c4b6f856618d25b5c5610a262da62f8863296cf15842894b65891210242174b63848a3d4a37cc6f90e46140c2ee842096bb158c2894b598c4a0a625abc40708612d5626c8b5182a63ce218cc5fd0a2a144c01b831906ad2d2e203842e968f0d3428c4b438c4a035414c4b3f83b20b3a59dc4ed0b012cde24583b108f92cc62468b28965b189406a84449653042c23f4b23868e3d6258fc4f100312c6e27884ef00312c56204847c95cb08cc0344ae385aa194a56dc0b3085d04ae04e812a95631b243484aab83b2160a550c4ed0a292a6e0ec82c8953305ec0f1457989ce15e2524c64f0ca20f6a512c48b0905288e018805484d309a401981aa943b01dc03580751a75285630586070355284e27985809423121c2488115000e0152506c02500a9282e25a840f08f9280e0aa808f0225280613d80c093ff0254122811293ef00ac78f41ad8c063d0c00c84ef035927962078487095611f22a9c3890c5e154a41ec58d1079278e0898117012e11f2355c439019114de27d86aa8a6714cc29b860293bf13f430149d38c9e174a4e8c4970ca5273e190831f0c05271624883da88cb09fc7dd8464938709fc7de49c18e1e119a04fc083013d269e1f6837893430e541b9499f82b601a24cec21b0469) (ReplayFast.packedGroup 6 0x1a5c212812b07f603f423f4f9d802e002c7ce501180ce41f27a2c4e90b5215ca594d09b0ae50ece8089013203a19c40228b2905ae042c0a3806700ca0ecc7a2847f02923d8c0c385f301be03b486e50e188fe437e2f58652a1bb0a6c17d50c78f8a30f254ec23d04bd261654e8661156525ee4c2866112f542e610b9068a0fb08d48445011802600548084f9d864a0c5c7ce4b67805e015239cc2d50c7e42e483e873921ae1fec23a82cd1ea617fc128824b16ce431c17d4b6780ca0eec005831700aa084c5b381aaa1b7027486cd0cf211b19a484650d7a1a2435648790d38cc622c2868c6690cba22ca866c7290e561afc37f90c304bd431e0338233077608440058054a1871784212509b8b42417e29f85d29e5b1bfc21347398e722be430290c715851ce685c907d05aa18fc86186050ff6431c2398475219a299c0e4839f20fe293c2bc87350e721bec37884cf1e5a20bc331880a9e5b1e8c04e839f0392293c2bc87350d72075482f8f2d114e41ee331907b13b53cb60ea81d104963cb4178909aa0bf0c9427e44cf8cde198440a8a39013a0cc42674a6594ca199c82f44cf884e133c1e650c3a18642d2867c83f0cc6204a51bca370cc62aca866c5610bb607dc865c5150af6174a864c4eb0aaa1452863c48715c5431620b811108fd430e24384d8a1830fcc1e64f5786623d5a807c31d201d41f6246810b20f942e616a863f091642e2788ca4d1e22291a414c44b105142fe11485d695c718fc57150bd80ca0bea85dc015078142e63298605209b136485a503ba076198c32e8a4aa07729343348ae895f32be4331904c95f329043348ad294d3413c81d4a5594aa19b4334866f15f1295653486670cca2952534ca690cd6295a85bc49109b142d657a90b38cce19a432e8a5895eb2bd4331866f15f92bd6536866114ad2996532866f15e940968598669204942ce4c6866312c142c610b81e8a15f004c00a81e900ce0f02856c00b035542ae0b38068a15312443fd50a78782429619283170a25412610b9048a14706240bd8514a1430d0c633509f82aa427604781148e3b155c38e509b8c0a18fc3018f1f0c3e0bea84cc6b904c1425e45782a3111d425615188929d2f3a4c70e84cb1d2d2bbe2d285a915dd424e227845914e9424600c8253211f104c301508d8cba2052845c5e50ca542261f585d6a10f181460a4aed9a4e03e2527ca4f0cc619bc5764a4f94b6198452750858cc619a45135083a052412e825866313012b0e84186630cde2b0a841ca3d0cc2290282cd0830cda19bc82c5083a106198432f8a54a10729ac3358a58a103291c3308a42a0ff412c4c0866312b525f6336866f12f9257e4ad866b12bd2bde29e855f06e1299e533866315ed299e5338a52a0fb11fc2f5863d15c541ee15187b4a0ef00dc1f24a678cc2299a83ac2a50f6941ce0d08518907720ec04e8ad0a0d3088c2eb5065829a01a2831c35107c9418650c866313e5417e3348a52a0b32bec3318a54a0af114c22a881c9ecf3d9c213505582ca049a827c66f1482413632e8a3ea09719bc3308962a093088c2ea50478cd619843378a6a9503114c22a84471501411615a80f4a087175c2ae8306a0772b0432e8ac29903320426384d117d940e60ab806892eb11542238974a06705340b74c8197d6132c640502b88a611544b5502992c2409632e89629b5318fc6d440a38042028a1d2c3110749213601f884c9f7716447dd481f8922207a644c48b191134ee3048d3a9843086c6104101810a0402508c4931421408e2ca85daa01b1234806428583060a127d1c1591f452efe16d8bbe992b126464a4c7f8b2231fa3a5c15f0e9530362468c0c9543164c5505001848a400259dc58d167511e60ac847898db0b646364d1981623462810c02500791df631f877ca03b404c02b501583c6088c10b85d896530ef41dd801706462ca40f350138012002c808c1e300ce0eea807c3e7077540360858480a017193c3269009821611fc3008f52a00f193426c500587e2088c03450038be618ca800c2d305913ffe10c81c68147107c0514ffd8026001c0d54285850a07127fac17903893fb6276858d0a293fae300829a901b00a44064df5848a0b4c1654d27910a03ea0ddc1770375310601980bc987b0cc46054a799882382a4b4cd27187a37d22a8c48f085d15362a68550903325a453c809d10313f9e45d85518aa223e27f1c331065e22d27c9c43d1f2511e604b84789fb305ec0d44fd1881211fa7e5c159175d3f26301831b09ef13dc00c4fc58a563c3a338c1810ce13f0e2c784f9075e16023e2c7c30fa6063c3e24fbf846a165c11b478b89260b743c54fbd82b60bea7ddc1d904193ede10c81c29f5300c40294fa7826201527d2c3ff08413e8e23d81149f3b069428c4d27824a047c6934f9796ca0d5a7c5c48b07c13e1e312829e8e3b13ac28944a7894e1c743454f7382e606d27b7c2d702293d9e38086bf04c133c607684e08f17165c329411b82361e2a650ccf1079232827a0c4eb0a2932d63058f40994f12545a54ca58762160264ac59d00a20f92649cc93194e32440908ca49927324c64a81231969324e092811f192514260c785089ebf164c2894f5989ca140a7a8c59b0ca53d3630f82b10c693d2e30f863497a70b745e94f4985a6194a7a0c2db1e293cfe0fb82349e77)))) (q (q (ReplayFast.packedGroup 6 0xcac1f98421079a1bbe37786fca0c70ffc234502b80ae05227c3c0d51f0d38be06a845097c325ac3928514947b181c2758be0945313c42778e2e93b3217c153886292ff12642cc804d20c525c64ec8453137d25ae2ff84f11651259e5148a3c92cb25944b5897f08a625c24b2c967205611644b2496792ce115c4b74a2988b228a24e3c9c708ae26f2846d07520f7224415188b0a0eb0aa4152887a9e5b0174796505f8552228271bc2a911e12a161f484c095030104820445188a22a04849905e89973bfc71b84cb1e0d29fe81a82c883b7062c0ed806888a3114453f8a8488a32ad4560845114ed29fe225845714fd419e020800f16512a16542844915ad417e55c844d14f941360a88144a0830b2c166804320693b6e0208043059938be16b90350032041c5944e2b9c563b6c2688e2e9c5713242638e2a9dbb38b476c84cb1db940d6128825300314076020803f0291404e10b81e298a7181c629500b892e0b5c303863f0ca6164c82c500995662a441d090c09603125c58050078b261fea271c51309c6146a7e4c40708593e7629e8f6387de0dc2796c06302be3d8a794c59921413c4630385990dd9178e2469009076616642f14d798c7e00641288fc89a470c5c1df4b01816610ca160c59715c506b6551900f035a2c04204848908fe182431f85950ca60b0486280451a46186c216834f1f91348e0d684091f1a2e8a5d3c489174d29463318f4514a131760c78850987b0d342164c3195ba19845744bc1805a014a594cf53059608840f14b1f9ed23c42580c1ad216a2bae24784d8955f17fc1644a5b855222ca51ac66f105924fe2c984eb0aaa144a49aca390096248a497c6210c05108e2118c0a925b092c17782c89257164c7ce46f38b261bca493c24b05a1247648e8d1c924b0cbc691891d98ba1ca242ac651092604547a946d98b261b62407c18f10891ce633386690896290a378d06715bd1bb631f8d788db33e7480883c0899f187430141ad835a2a8a1e7c3eb0ba506b60d683cf200e2b0a1e7c1ad0b2a165c1cf8b1f099e203c2ca864d12ba1b6437683cf155e198c51a46ed8b262c04330900715d51b662cb891c899f06b42cb8595163e0e7c39c86d910aa1bb40c78331187a1f7c39486f10dfe133c3318661200e202a267c595200e133c41749218ace18e23adc75b084d1bb60d685930c9a1bb242ac1ad10aa198c3308595200e28ca42ac595200e2a7c3378a388fbf02748668c0a8fb719a451c47359e5a1ca236cc1ad0b2e165458f87390db21cd432e86630b2e1e8c4904735835a1ce42cb8595163e1b6449185970cd21e8c49f46d98b26165c1cf892b124a1cd43ed86d90fbd1cd62cb864d073e0274493865d0cc224bc39a87210e623d1426c892c8e6b0cc427385970a0614fc49a87351e8a215249ac6b90df610942f0863905420972497c4d9125d249e2cb89230b2e19343378a5a924b16542cb89270cc2401c492492b8b26165c49a8661200e24aa36ccf450e6a1b648634b1f8c9a0ecc8054739835a401c83f4673847a185c33945058a3614541a88b1e835b06b4807848b09b22b0a12dc23d04b5108e3df8260835b403c39c8505035a178c8468423219d279681a85da8c2341042ed45e385ae122c1d4810b201211fc2fe86010e4a0b2c28c83d31916051a271c5ff0e4906b6807848b09b206b2211c5610de626442ed41ad808a18fc39c900f0916431428281ad0c0e0eb41cf907f216a299c329809d0ac227942f186610846103c30e8bb30c6e0b04150860309e213ac00c8a5106a23d1428d8735031a4262211c661145642d42b090810f320ff43088449135e108c11e86f70e0219cc35f84e28bc7279485a856120fe02742f38a59216a1584840879907fa2f044dc87010dfe08f430c86bf0bc6138e12f84e3031a14524f2d0b50ac241fc2f386630cde2a1c04e8ad90f320ff422489e520f51e661588bb68af318743cc41ad8686158c28985ff0c0e0d0c2b183e50a26146c2fe85f1005e06b2282d00f091614142bc84d905db2ca4176880a9653198c337882e8af318fc16b810b21c1141680785050af118ae34a8c308af3122c26c8a668a0b1ce4807901d09160e7c2bc862b0a0a2ca4794818f09b202741cf904d2026097c11e89b90cc226ba826c48b20992ca6331866f14b6063c26c866f0cc6139c04e90b520f61aec3938733181615cc19785a11ef22a1a282c4e7013a0e7c82f8f29031e413430f90dd0d761c9c3998b290a09404e27386bb0e6615cc2d0872718160cbc83a86611e8a29448098a2aa1bb09841508634a0eb296427386bb0d7a1c9c37f8505178214fc2f390809e5318fc15b89210ff63ca433084d91235417e331866f09b223ca52dc4d9126118ae24586ec8af302741cf86690cba296c27385791246063c82f85a10ae618ac39a505f89ce027483a86bb0e4e417c2825075a0ea224a2bcc4e70cba19a4314848b0752248c0c785790c571ae436c82610c5614122bcc24b09ce01141cf86930e6a15e42b981c90b4242d426e85d702c6308409380fd05a1426e2ad8636a0fb0ac431b501d8916136483f50138aba174a5b9c23d0546096a41cc18f09ca08f41518b730a0d0f3e198804b079d203e41c8663101d402624682d7201124be49f8661125d1bce2b085d28ddb136452743cf813a0f3c37686f30df6) (q (ReplayFast.packedGroup 6 0x392a69acd3503da07cc69c4d359a6a07bc72150e980be08d2873c2e3129114f629e878ea19314f41b850278ca6409c0a3500b842e08742c14e9589da164c86485af1832160a6a5ce551a9607cc74a4faf89da14548058c45806e144a3a9c5930aaa3112116cfaf045a07bc3a950e582f6079a210c5ff02fa1082871c24504dd43860ab8f94a1430c5c00c509b8b26174a618c08101852b665028048938f0c8c1dc49bb89da2b6222cc9c708b226ea5f0c6071862181c8188be0a12b03547748b59210308940e14a85950a120a83ec131026603ea83dc2290b8141d61f68372a0cf0a7c15a4a27944e0b8c4f34d2b89da164c59d858702f640aa618c2431a5526fe1538892937b1c7c85a4105820a11fa4ddc9bb137a11544df49b3986226ca82ec89311360b8c4594f7d9efa417443d505f8b26079c8158b3aa06f417c4344e579d36395c0f68e82a0631894847502b8b0e16cc0f040ab81560062805c4ed0b0e40dc28a4fa5848e092400c4f8f849a3e3a783c4b309b92b6656c85829dbf3c2c76f865b1e0d3e3e12780189efb0b9c17488949e5b089c0e14e0f9f1e01224fdce8b1dbe0ae470749b393f60ba44db486185522182056c0ad04e6091c00c49b1936616a44d84afb95f621b252dc87714b6243a78ac6250826093c3014ef98cc2229a774c6251f09396e0288c489cb3035414a4a57816209d24cbc2e505ce265a4b8c971139128be22a899492cf259c5178a3f08a6295a4b3c96708ae11545154e279d763a541828e269c6f0bfc1808e1e9c2b27b417489a898630b9c17289a29847292c2508a56811b022c0468602981b164431d865296e7054c2604b1f8c3e41f256fc877212a22ca56cc2dd09da181c2c8863b0b0e0fac56c8513062e2b7c79d83b895bf0b742c8863b1e292b662c882dd15be08342e88ad895bf2b7c2c88511163e1c7485a4b1f95be13b42c8858707d62c7c2df8b318ac242d258fcadf0b66416257dce37114d2b6616e820d043a08da4ecc9d915b12b7e303859105ba18ec55f4ad9a0f621d255fc4930ca5276683a89d88a7b188429e4a438216120a516c49309c12706331898c9303063c42d4939862a0dd2491ccc300e6385245ec54f0a9622f2386c3310e1923b6547866314591c7e24990188e1b0cbc5394675892e10ba2b9c17b1ef911ae2b9870d08d513de310860309eb13d427b4619802e06a22f0c5e108d1184e52582a313a9167e7df85d889cf08f4309871e815f02bc85a44b58b2a0f92211cf6920c50f362a188ec87671654376420f8c36426a0dbc6c50849068e0c7885c815f068c52781a3079a18647bd81b7015e299c82c867520fe294462e820f092e108a107c6f120b2299c561835507fe0cc41d08c0b0e423da4233849d035a0cc41d081a71cb106de7bd8619079a18140d182d70c7e06dc24b86530b3e0ecc53386f10cea12e483f83a1035a069c10784a58cc623ca107ca4314b2203c2528e5a836f3dec30c83cd0766299c56186f10cea0ffc1d08f4d09ce41fc33a81b70cc6290c4d784a5041d06de0db8a58879b18140d182d70c7e198433783cd092e194c25a859f0766293451c8a6712460e847bd8963031e24e4211c7af0542108a49cc6610cde248c4b1818f149a420425c849f035a069c72d44b5879a125c16b863f09690f3633786610c322b0c49c8f7b149a28e44b18a6720b2248c1e683310742139c0c78a310a0e294458f872092730ecc30cc2d70c7e126425ac93920b10ece05783b2841f2cc44e041b795be24c427389db15b226040c7823d080218641078b72815f303408584b5091a12dc31f81b705ae1814207810b0c3a2afc2468c59201e123408582d7075a02bc81a4aef95de428457d4b31847a186438f4a518c3a3d92211cfc916960c9c04d8422927316543fd457589ce15d2346c5a9127107d60c781f50d1a09821d9c48d02160b5c52885f30c022ca47a980090ce240ac1d98f2d17560ac402b829b01be051a55fc63f18462ca21d9c48d02160ecc2404a51891a042c16b8b3109063cb454240af815e01340a4498596e61efc3cd47ed865e1fb24b5c3e909751fb67d2906284b7063c12d4711939e0de20d1c1a32169138e22283ed097d068e0d18f1120160b5c31f8a6720b22b0c803848d0cea0ffc37883a10e223dec82c85610b260b5c4b584e28e2303f455f87110e661e8c52888f28de328cc3318a9e8db30cac7758ee9078e354a2f1c2a3114d068e8058ac303463c442f190b50cde198453390590de228e436c83a1079a28c451490810972111c24f8ef88843144c01b81a48347402c0d18f7b14d1068e3f6866b0cce19847888f7b130a2c4461881a308411fb616b824502161c9405882728bc70b5c085848d0bc63cb43f68bab0c02403c2414be188223c62514c5650bcd068e2b182d7048a419c0d18a290b262f845ae90310a2943761f483bca063041c81850c78822180a0d1c0bb034609ca7d2c70f0df63e92862cc770a25430611a85da97573d4c5d582ca8fdb42d41588f4b2169138e27187ed0a293d161d08f44a143168c578509990a208bc453509387d20eea2f1c10b091a178c2404b5d8b262d725f0c5630b262f84271825104a631da804c17b202529962c990c88ddf164c28d442187fe19843338a651522114c19590090dde10823f6c0370fd90f361ff83a108a6) (ReplayFast.packedGroup 6 0x7c4b6454f80ee01d461b40a18142153a0b4c5e50bda18143058c2120f2419a050c0a10c0a182457c40a1814200740b6860521b5028630586052049007e4ba8972803b026c00e80fb0c0a182c00f82b480573174475401f8136007407980d5003e181401584550cde2912015c09b003a03cc06a801f0c921384302873915ad007e04d801d01e6181407d876d003e1824827401f8c0a182430588d31569007600e876d10c9007604d86490c96107c01581690cce007432486050c16138405086050c16007a333cbf107362f8a00fc39b003e31a2050cc7d003f134457d401d82d2007420f801f014201ec63e40a1803a0e6404d86490c9600ae810814b09c21814304860b12ca027482b882d08ae205a00fc6070c122fc45f1802b0e9900760b486490c12191c00e8bf1073240845ad89f717c62f9c1f2837d079629ba00ec76d003a29dc268801f01d2312a00fca7709a205a400f839918f9007e53b84d11762408453b84d1003e020461886830cf602840928b6c803b05a45aa866717f203a45cf808118621a0c345867b0e1630148108b5f003a04940504c0586f6116c2688bfc8ccf05a4181837b1fd231540748bb918621a2c385866696ab2fc47f48bd494ef18244674a699f72140a40bca77013a205a333c45b0cce1172339c4e50ce5237e0b58f06917322e42f285ed0c9617ac5968f850962089460282f8917319240b5815f09b522de84e8baa90cb18143048a688fab039c22247d380561d123e7d0ab00d205648b347cb8bca17ac0a9814f08891db632484e08a9f181485a454b8bca17ac069844502a603ca1e6c3ef0ba505a629f86490c0e1814323860b079a461c43588e10eda237404e84550a961f3c46d816911bd150e5aa84e0879b153c45b845708aa0f342a786070c161f2c3e9809d10de0da42a188708fa7181c3e9854306d21f523e5c865013a1f2a1e6c6492032181c45c88eb06d20f3245bc54f0a7e026c30386050c1621d43b788f9013a1f5c8c480c31202151445f88b706ca18143b7864713ca01a28c4c6050a9e182c43a809d0fae026c1b488bf08a623c40b69188916f17942f580d302ce22dc22251898c92192c302860b0296408407d80f311a7035415a48b78c8e459c0ac8f388a9f181c302860911a2235c2a78543116e0da446951878c1223328c2c623053d11ae1d0846aa30716442798582a30307640ef81a89b9339bc6e4827f1d790c8e1918477078145fe0468018a2fb3f2c23e517b83aa0b3a7a0c59b033e3d028bcc59b0a2945de1c08ea0987b125461e5031a0620062883c3f1220d40361d8900c9a73056469c5175802e003c00482d714fd09a60bc8268a2e7182431e84890ca545c62438493022945be0128056a2db2b6418b8048a2d7038c5a551658f42123c6f7c03508590aee1748241057515068b28541024637ba8b4c5990a35284e2d78a12a2cf192c3248144a2cb04942a05163844a07028b0c22303d135f624a84329a430cb42814981801600f247fcd111aea04846be45419a52047c69040c3818623e44858541120123d647c898110e9030e06188f70a8e23d2061c5430a9623fa042c0850185457e7a1826893c7055c16289e2a2bb0fa4701515b88c604524cfc99f01f1456604980dca2a7001c8a9515784820af28aac1590225454e00a8358a2a3005c00a82550635453e01481ab034a3b762cd85129c5738ac76e514d89d6155c28a421f8302087c0e0514b87ce0c741bc4325864a120c23f851722930c5c84951238b1a448a8a3c64f0bb545161d88a24a287089c0e35141895a136289fc09d0f6944f606a80f8a2773e9400c80a704dd44e61698272a1d70ab412190eb226144de05c8430864b17f423f8483064a424a89ac3e9077144ce30085f50889422684485b10b0144c615690949ed73dac234512fa082023c00c4cb980ea01f465c512d8b2a167411c4765808600fc1058764a25714c44d04711850a0de43888017051a0712894c4391861449e021821f00d107960f281e103121602892c08f1f45448e27685829fa312247e8512184fe3aea88fc2e31e4544762bf83baa2370d1c5ae5119891211f288bc1c90ae92a6e16a8a9aa22b2aac0ec8aae9557164455551138a723cb2888c1ab03520b6412182ad04dd295e16d8a56a1f312442704a43891a290a56dc49715b52d1e2cc8b46909b057c4264fbb85aa3eea644c58f19111b5624386d4a1c7166c87c4f4f85a6438a1efc9cf1e9d0f761ef864d07b9443e85080aea21b02747f7510b85b2194a884c03506ad441e10e8c1e8c2318442e9510580c601942de416989b213840b48f38a20700fc02283e2a20301040228482a1fb41d422250319f1e40c24a2d0fd13720a944b142a7854e256415289ac854f0aa41538944950317cc2fa809893130b5c020804300ba017c4c48a80931b279c53682a3131943fe277833f0a2538de71b8e9b061638b287ec2a70552252287dc5ff0be20a624b8c3ff0849116622c8970a1f313c40cc8514a147428c0f450f78b5e16dc0f450f5829a3e52879ca2714d943c600c81072081431e31290c6a1df084c10a823303d143b66fa8151175543ae0bc8ee88f0316cc80585d68dab12ac5d9422d8f0208b436a50a18c7e0b5c55f508f8c42423a721c04100863d4a69ec045214134e60af82ca9a6b34d473e8d3d03e2))) (q (q (ReplayFast.packedGroup 6 0x21343bf401d813e2c9c60885e50bda18143058c0713b20a6c070876d1702007457d40c7818e05a40c9c09f02c618143058b450eda2d042688afb1666038c37a8b1682d3031c0b186050c160384074876d02d22e4c5c48afb09a22e420b4c163018e1db407486050c1605a457d86050c16198452d401d8c0a1824050801d0317111c46b41698dea313a063c0c700f601b45b640c782c619242f285ed0c0a182c0638169053627642708c4f110e134462541698bda17a410181fb03161794302860b0b2e0ad414f85d30b2e027c0fd836707de29dc0ab816916322cac14e8b1c82d300fc3248025204203bc1cb801922ce0c741ed8a0c8203165c2e940c7813e031c03d8b40818f00947eb409f80e6027c5f340c1832640ba04fc60b0c0a027c15a8c8103f600fc1b386490bca17b411980e7018205ac0b680c7059e3f0414f82f720f1031e3248115228205a2060c09f0c16181407380ed056a09dc64081fb169a07ac0608b9317062dd43a68175018e04740988b77205e040434482b91f6a2e2c1448fab1701031e0b7903302a22ddc0638b8b03271a0c7fb902c8183027c305860501ce0ad413b8c8103f62d340f586f5184e2ed40ba808101821a0c7fb819302de40cc0a88bcd205a317a0c9c1fb184e17b411981eb02620b3c5e6902d1f82317a04fc60b0c120d9c64090ab22ba07ec01f8b4d0c0a08cc0f588dd13b24604347814f01aa462408e813102da007c6138b93179a05d40c9809f0cfa1a728c4c64905ee05ba8c0c60b0c12457401c80f6a2bb04e45a950ab8eda42ac0398bdc97cf01dc5f350ab8c1618144ec803901f2035400f87cf80e62faa00fc6050e9a1f3c00f4f9198420a62640c07719012d3603b8b4c86bb00dc1ae4b4d969a32060358b6c96a700b405e4b4d840601dc5fe4b39806a02f253bc6070c96182c2cb8ae520da0fe601f8ccd04250d9e1fc8a7701da0d9c03b807317cd29de1fc80870c16004c2f285ed0c0a08cc2cb8a7713b20a6c46881c294ef0d9c46ec07718952346889907087f30fe41b3807718f1152e302860b056a276462743f986ce00e400685e50bd60fe42a580cf1f222b921fcc3670466003432483f909c213641f68c1e87f30fe430585ed0c0a17ac4688099019a039c4ec88db8dea2e22468d033026201ac5a986f58e9a02821fcc74d0de90d9e00383671fae0fe23a6c6050e9a29dc22588f08e9b18143048447089e235a37ac0a117222dec26888da87f3001c1b3803d0c16181c7fe800d0c0a182411985970ba60fe42da806901961d3458986f5072e0da415a89d917f2311c627850111a223e422588dc962714e42e947cb8c0a182c63c8c4f19022bea3a6d0ab0a721bd62f285ed0bd6461414d815701de0262232c43901410fe611985970ba6182c3038ffd002a00341fc8bfd07de0de403487cb00f62f521fcc2330b2e0d9c00981c30ba6005400685e50bda181430585eb07de0de403480d3088a057c8ae81591f0e03bc4ec8ba9180e310c5e2817308c90d9e5a080070c0e1824589874d0c12181c5898367078646248c09187019a2c6413b807f001a165c2e185d3220e2d24060868b0dea0fe42638b44962746048c380cd163209dc30586071ffa2c9403f823303d62ce4011918b169a140406086830d3601c458981fb165605d40ca518ba30e033458c800d002617942f6918b0aba070c14f829b184203b45a28b1707da028421c8b48a317461c30386050ad6033400686490bca17b430286090a620a7c610836f07da2d1426c8450a313001c00a86070c120dec1ad8b3906fa2d128c3c6050c160ad44ec8b32a30301ec590515d801a17b42f58f3902ba056404c5103985e30ac10950ab8c0a182c15a89d918a942761678157059141ce0b584dea0cf05642388116884310840d3505785ca0b9c4cd504f8cde19844594a47894a229a507c9cb14120b8c52049cd941e27341718a46901f218c40788a8a073198c4544f6d81fe3db2543d039146219bc54350398cc619845154fb98b16174c2d78fb8a03b38cc0368d589f732f6421f8632989b0f44237915c8f2f31343cb4f85808a010c41b4f1780c2017c2e049698b323c5a47fc96911fd3c5e24a834d22053c1e1a38fc8927700fc021893a999b001400781aa8f2f0184008853f0e6e1e5a65fc59d1e2d1e2601f80430f11326e1258e429933010c020824b059d325e02f82369763017417d41f1976207c464b81ed193507c60f781f11981317667f85011a1530de2438482980b017c2ec8fbf0ba52fc630d863297c7010c02082d505992d8e021804105a62d8a5d8cc99197e07cc66645bd80c2017c2de87a30b8114162cc8504973f194432783430ac60f9428d8ffb20452d6e5d183e096ab005c00a8254968f16642894b438b2e1fea512c015082a28948aa847c95af0b540fd821b20723d4a55ac2d5148a075453f4a4580320444820497589da00540ec8253155620f416783eb02220ee24b9c043008a20f21a9c59b06a641ca4b6c1d905aa259602a821289e313c40cc8b4691d71e447a7803323010076227801c91a718143eb48b983f62882432c6070c0a15b240bc09d0f8d1f3e47082a91145199e302860b0bda0a844ec8b431172199c3e5816e8ccf0a8432485e50bda192c302860b0bd640744ec8b431f0a2cb411283ed0f9d007e30286090c16) (ReplayFast.packedGroup 6 0x1c6e2b0858b154200dc4c947198c762e9238bc5b312251c2e16c8fa504e51b5e19885028da7194446f46c7806600a407b46ab8032029c88846a79ede0b22351c5c50b923ac234fc62305311a6e0ac896a8d3317cc30082988d1f181c7a846898c7a122c33ec60b221519de2cd8518864b3fb419245c38b1a077c63b89928b57186c85a455382be13022a0c59103b2161a28bc3b1133112a616b863f0c122742246c59d1cb511c61229138878311c408a43a7842e08da175c2171e7d0aae276851885370c5424642318536070a0f4c095012e06d20dcc3c10776122c23f41b58a6a14ec30141af9e3e19c4168401b9a1e01dc03d801a832b30940f4401b99fa006c6484185912e19bc44a417387de0de2064c15b01b9008e18883a68037039400d8d1307da03240a981b4803733e401181af0a3a03240c28d091a2e196c24e8d11087205cc00d87190329006e0648c2f1a06008c68b81851a12196c00d8d150e3606e41f38d0f1a1a17142d541b9819206d600d8d150f2e41e433e8d04804703241f78023222506be68b80c9030a342432d8cf90036345468884391a1e17142a041958952343a0b9c0c9030a018c03280230382238c89980f116b1032668080c91a2e006c68a851f01ca03c46888cf91a0e09f40dc86a70dae06bc68740c99a0203246828d1107de06546818177003634543cb80e501e233e4683827d02e606d403486a304521b1c68482ff055503266808d11003634543cb91071a2608740728cf9087208d40f583ef032a30840348d031a1205340bb827f019233ea0f6c21d2079006e1cc801b1a0206c64c081808037006c68481b1073227dc6888d0b01ca03c467c829504fe21f41be8d0e830b07b401e8185073234520f6c009044a070c0c285311a290616687851702a21e5c112806907de14fc7df85d30fe1006e1cc8185003506be2e2855282e7054c0a8814d029e344c6848cfb19f20bfc15c827b17de0bac3698fe502e506561f780431916088c68480690d1e054c0a68cf91a2609fc5f781730d1206bc33b8fb51ee633fc078817b1a0e3cfc68282ff03720bac28e82b70b7e07842e181eb046105ce3558d108037322c681830319fe05cc4fb803d01ca03c468580050016006c67c8d07184209f4682820b036a07b434f88470d360dc40ca8b57065e212a0c2c3e71a1a343c1cc89f70309145e03e8d04830b342c1ee8c031a220df445a4181873214c45ef837282e30c6c5f24023801e05e467f8181001200f41cc8d15030a0e5c28b8c5d0e1641e468580231a0605c438b81eb032a1a64354873d02a20534684902d19f51cf6687807b19f91c5e0bc8181001200f41cc8d15030a0e5c28b8c5d127a1c2e6818cff1a0a082c0f6885288bf1c2c22f432387d20c8a34ec3971f3519f603e8d0e8ccf11ec55145ad956e242a2a0c5ad09521c5c39e452992321362292c5290a4912361ca8fc488b3137c85a445180a60f921b3c40708890a762a08c38853710f421f8f88852726cc879428b93660a2c172905705ce28ba145ce1508aa0a264d782e913e509a65208a5908aa29b2064d02d202e032212cc2d5213906f600e905a832728fc409809d12c104ce7c78b5881b7036c082c625088903462468104818338dc713409f9806362a00fc01f1b1a0f24687401f87960f14686401d813e00740608b21003e03b40738b17168a2c64050843902662d2200fc09f0182461c00e8b210bca17b4599801f0536053c53b83ed16822d1432486050c1613645a484c715f5007e00e809f01822c848c383670466165c0de8b451666461c32485e90bda192c304860b220630bc615803f22ba2cac59280f7162e199c00f8259029e1a3c14984d902da450459a82c907e20fa408a8b4f0b062cf458e85710572253a060c0d10a96182c30280d113b20ad400e8bdd01ca2ea40608b89014210e4628813382a604ca068c0c1003a17942f680d101e203a45bd8beb17360a740508439053e2fb40af813281a3034413b801d032603943b6828917d5064e068803d001240842f285ed0c96165c14d911320e2440a068c0c10bca17b42cb83990ba60fbc53b805d01a23e4407a40c1803a19242f285ed0c0a182c2f580ef004e03ac070803d09c22f745f589d90532007c222836502be29da00ec6050c16007413b82b513b201ec625401d82c6192427080c10326007407082690c0a182c46d89d901aa007a144c6050c1238bc22c426982c61924270854b0f960344099c3ed14ed00760b1864909c203040c9801d06ce17942f686050c12182c119859701ea009c05e8169127609a40fd8133059e0a2414c89d90a96312c60e8bc51886134415c899a8513058c07a8027007a17ac14481c70efe246459680c685132024589426982d219242f285ed0c96165c8818213028e0e8c0c0821f0ba60a6416290f68327058c0c980f8818300740b1809f06ce181c32586050c16165c15a828b0512114458c80f3166a09a459280c1220606f60de88d08183182430581eb03f62d4c595813302ea030458e445181de114403d8b9088a300740b1829d00f631e214ec597014210d432486050c121384228877f018f0fbc06341698c0e182c0bc81aa818f444c29c801706f100760b1809f0bca17b4302860b0b2e031c5938c11003a0ad407780e9053e2e045d080a100da10e45b08c132042)) (q (ReplayFast.packedGroup 6 0x1a4112c7770f3d06fe369865109b212c4152899b037e01a433186690f8106fe152899b0c9e08940fc8223037d0896152899b054e0b540c282dd030208941198c14844b017c32884e101e21b4c08b82250a52250434c8cb90572334403b8e888d3337fc15c8e7c844b266c32781bf8bae30520c0c6d30ca2136427084b1054a0b540c282dd022e0bfc12780d501ee00ec0c041338d32089459e403b8076002c1b0803c8077035416a81330d8e00ec0129075037e0a545c188b483030be40348e59008600443cb818113f50bfe06a8b770f421784076831502660be40348e5900861e5c89589fa854f0a9406a899b0ca2138426c84b10da60b5415380ed049e2ddc2f08315026601a461f87928267017c7c78132849f0b5407682dd05b20bfc5c182f91faa0894774824f16a6310410542ff81da035416e82d90c96191487d8e591e2a449c05e8b53188200145a6820a854f0a944cd82d50ca2138426c84b105ba0b643d082a712a6200432e8951013a281a153cd8f054e2e0c03e8d80854f361c03b8cab01e2360c72c82ff1b022d344308792854b194427082d5030a0b74369811705b207ac17a82a5054e30d407680f10f421fac49b87f30cc6254e4a98803013a282249bc9370cc6268c1718940934725243fa809d139524de6ba8d87084e0b9417180ff13ad1fae49b869113461fac4a189ad1352027451549a385d2250676c807719c524de4f687f7129602743f9ccab00ee363a153c6d305ea194427084d9093a045c15390850fc33c9c32e89fc854f0a9c3f082e30cd2382c3f3c663126d1f8615381630fc2275c4a487f501fe382c702812701da02743d08a0e8fc3197417287f313aa03fc70542a7854e26e432e89b6854f0a9c07687a10d220ba432e81931b0d1a46526896314822c6451542a79c0a3aec21382e901fe2932152c18505ba0b6416a81eb054230d41538691128203fc3f087eb0fc60a9440947e18fc219a415187e68fc31f8415487f292832bc459c89410552268a59cc66905462542578c98f12960a947934693884e2e62348c2d50da60bd40c282dd022e382c16c82a1186a1a4a213c4270d222052543ccbd01d2368251ccf55167104ce3128fd302651a4e4a2865d13651a4617487ea8bc3101c5dd4127824e1a4c34886b91ed2178412e48018cba2002519c527134128ae79a8f70830b19445b8818521692896873895293e7064c7f78960916b3f54105474385c6455a213c2e505c61fd20c2c2dd05aa061430e840f0daa12ac5d241858ca20b5416c82dd144a1d0c30e8ac320b241fc1768185013a294454389f3186a0a847f786bb0d7a1c9c37f88b5084e109422985dd0c6615e4378853f0dae293a45aca87065622d43308a3893e7198c3378a9f1752027482c861d1fde1aec31985790f461c9c29f8a4f13e62bc245aca33065628aa402c80508a6202a3a1c40f1f922d2c2f38743116a00d41f38369134128962f382d505ba1944512855b16e24162512c651178a35bc5128372978b19445b88a5120b12ef62ff824f218906d63258645036a0a7a5dac3051b992ea61508c34974b280c22247439e0e103c7e48b4b0bce1ebc19f88b501c6155c83a874297430b947914b9b81220322489c91309052e4605480b7003128961d68a249717162c8444023878a008a59ac5e916691a262ce8688897b164c25e457383fa15ca5c4c0290a9108b67e7822c938b16544e24b8384363f024bcc01112f12e062ca8f78962b122458a4b7b8272212a426c12f1099264e2c689929427162c5094b77880e45925bac1551f59076e12881da96db0b5c8784b618b1640aa57bc59721dd262630d8af690ab121c42a4979800a26223c0c58b0f01129e2538c308cb3160432c85868c2701940b742a7854e184c4bc4b59880e3ddc88c81148d3711ec34d4b4f80663dfa5a6c219183d0f06018831707a60d6209ac159011204d41e04b4988f63cf259ec5f31fd52cd62f885ff0bee211a599c225038d2cb605c8b4a96573e342f98f648ddb16743764b078b262c1a593c75507392c9605b834908612c862478f4d22b222142174b11866e10b2571c59d15c51e1e19887871ead2c363048bbc960f158c2ed47878f0e1bf2213c09d084d2c1604e812694bb3ee4308493795d203fc41f468d8d1a16942d3822f14b91a363468936931b263458385a9161926362d285a7160925164a2898c961f2c2c58885a3161d0f8e2458599075a0cf41f14b1d855a44ec05a8f809633290404e88149627024412a434386862d7255bc495085924be275892e95472d544e74aa1856630d253bc26d145f17d431a49f389ca1b5a01ac407169610b401a831506b127461218be08557163415549af8a2e17f48a249ab947e266e1588c349303179c15a496b981e242a2e7c5cf0ca5253e2ff824f049a31dc7af493d89da145c2cc82ab191200bc0fe80528a5b14b48a1493b868645a2489c1130232056423e48df99d20f1c67348c798ca375a45dc8df1176231a461c9cf06e122ee46188df065622ea46fcfe31185237604e8f6691b7158c7f644bd8ac614520bbc177097a40b2468c30720f60b2245ad17d18ad21f60448114909b02240a68114909700b402a4847939e0dd2404c60b1f4a2b6430147f1932e26aa3e5c58f19491dfe009800703511d362c881d905aa084a39ec59515a9) (ReplayFast.packedGroup 6 0x192c32882d505b211ac112803b158503560da824f00760b7416c82d503d603541768651013a3dc437b87011ed21a5c0c981811e4d064e07f8f83099a418a06ac66b036a00ec16e82d508a6035430e8c350c660a84153819313d2159c4fc42a7900a159c408419381fe1a2c88684c908461ad206ac419036a093c01d818505ba0b640f58f271026259c07f81930c56418c38787150d721a5c4f98b050542058c06a4193849e07ac79381b505ba204c07f841905b2064c2948f2300760b544d982688303266c5d487f703021a643628f70836b00ec16c81b512be0b640da803b12f908962f3899b0c3a3f2415e9151072a41d20dac03b030a0b6416e82d5036a0a9c112866f0fc9089616c82dd05aa06140da82a700760894337894c844b0b6416e82d5030a06d4153803b01fe0892234ca510af21a42153c9590fc603fc4a541b58076061416c81b510da412c1538958857b187420382bc836b06d4528803b030a0b6423582d50ca215e4348897b0d9a256c4a6846912ed1b36337895912aa255c22987ec8d2318742038fc90f5e45ac01a833b21f911a64b783ff08d21c5436787431336251a316c159022d18ae6118a6c8a531b2c36686fb0d2a1c4c7b88b050992418a235c46b09b700ec85a44b19742415457e44a196962b02235c03b075f1e8c82c42bd8f5e45ac22242a78942258a112c66f12ed035606a80f5044a004c04583692129093e01d90b284830c5483a41b580760b64841418181361fdc4a5809d169627b2093c80b08aa201a01dc2dd05b200ec09381810cd206d211fc3eb077106d604d87a1204a198c569809d107d06060c0803b036a0b8c1208127030a0b7416c823f13820a8c12e86b50d921f9c8ab423f8cd200ea0c0c03b0302049c331866913cd049e0c0803b030a0b7416c82d50ca20ebc12789a5186a0a844eb87f5129203fc11f8fef024e1af431584da847f026c3d089a2824f12744a4823f0fea275c07f8c3505423fbc09386b50d920c2415e424f875e00ec0c282dd05b206d443b8241186a0a843ec88e901fe447c36586b904ba443404d87a111b106d61d782d51135060616c82dd030a00ec29483af0ca213840b1862d03021e8c26c849d0c9e0b5425981bf049e06d43bb84b10da601a20dac1630c4a101c5bb87a10136037c1b681b51f1e1d8c3d986910ef1093e32781bf05423964298853913a5060606a899b030214a40c282dd207603fc86c423185fe03ca0dfc2f9043642fa0c0c2310302194427082f70c5a0b5432787a10bc226842ed8b8301da39620c0c24f0c5a1e7c25982f705aa193c3d685d720a2060417b864f0c5a176c4d085d70b421944270899b0136058c11882d5030a0b74312879f0966045c24e852900760b6414f87e105ca1ddc03481bf054e088c4e2846b083e365c6fd89c31bf111ae5678abd152a2b24274846a8fc3382403e8dfc8f5b0b644cd865109c2058c0c282dd096618b4294803b15ca198c3bb424f8ca213840b182d5030a0b74316879f0966045c17b852900760b644cd824f0f5a2e0c5728d7105ca1dda3d6cd7300fa35b2118c62d0c9e08c411982270bad08c6322864b04621e7e32884d885ef194417b47778ec61f043d687b30ef20aa4345446788ce144a316c99b182914a64cd862c875f198c01d42ff802a002c05e42a58bfe17f406c8098837f0b7406a806905aa061408b86510c9e074c1528aa7075e0bfc2c185bb054e14a40df42a7954e0c745d182a71f1d1b4e3278ae50b6e175a316c2d5210a00ea112c0d501ea44f401380bc80771f8411287770c8a194401d86d30fc218b40c046d38da617845bb879f0fd642323f0c64505aa00ec3bb82251002194416e81850da61e8404d85e116ee07ac12e86b50d921f8440a881314961e7c3f9481584ba1af434a865d102a29347c1816309c1200611d823d047e34ec4c747f394da03fc79189b30fd734ec18a8f8e844b194401d86d3044a00ec32886d3182a1e8432887eb01be13823f5c5f10bc2101c3278445096612c4519879395ca176a3bbc2d90ca200ec81486d38f4233c461a403b8ca200ec26c46c781ce136a345c0ff221a3d8458244679636068428d4085a1c6431201dc49d030a0b7416c82d50ca213840b1803b010a1b1c1508c351289021616a803b0ca213840b1849d030a0b7416c864f03d619743698c35054203b407380f1010a1fdc4a589f113da1a6404e83ff0d6a1af47b486950dfe119c0968425073e011c1e48f3313d502160f582d905ba06140c0865109c2058c3698c3505420b5425982f5022e12742628435010a1f2222fcf6b22ad02160428e15147603fc7048077196d02160428943135a0274348408584820ba4042841b013a3db44ac40859ae236146b38ca9010a0e2c22f868a8da73c9c4098961149628fc4db80ff160a2ac442c4699931e44fc4a5403b8ca213840b1818505aa127416e82d903d6266c01d82a10d321974363c81513fa258c5268b190d211a66793881312c2292c0c9869181fe049a17fc5fd0bfe13cc27d809906e60064153c04f068a3caa152c5870b0a17fc0dfc2271f0d00ee4cd84b309620a9c259865109c212c412780d5007603da0c0c2d503d60a944cd81bf0fc20b5416e81850da6194426c84e109620a944cd81bf022e0b6417f818105421a4432e89ab12c2292c0c98a2a854f))))) (q (q (q (ReplayFast.packedGroup 6 0x1a34482402383d23fd4014817922220a3c011407f85aa0b22011c02303d23fd40148179038644440339081019a02fc1cb81690531008e146817903d23cb46178ff50052070c888912309fe017c13b90811f6e033405f839706f6063421a90eb034a166c7f486c7163e0d8c8a784670fce0a8407882a51e6201fc07e8667018a1a0c37486df00460ab403e807b1c450ab67778d911dee008420f83110669008e20c82ad004624142e480791c65008e73f8ea91d4a3a8c2b88022855b12ec2a38904851b0a340f48ff5005205e48888f2d185e448c8408fb7019a02fc1cb8fe906c61f9c07882b9055a3a9c03d8e1e85731b4c77f42ad8b8e2412146c1e902f23cb47db828c85330d8c156914f0bee1c42147c5650ac63052146cf0100fa3aba142c5d90d463acc71d8f0d0ebe3b8a0f4c1e902f20e5c0d88763050a0a340e082270566305a146c1e902f20e5c0d887631066033405f8298850b0ab480d426580e201ec697424385d227e2103d0c7206107a601481e918e20e8c60a41e9872e05e401487630c9e090c0e0805f051d03361cb8179005206c40f480e101d203343b1864f1e9e0244121826503820bcc89d806306da0372066c0e901c205e40148ff503860334888805f1636081a0f4c1b1072e05e43f281e91f6e3fd461781c321023cb43638b1f00c60a1407580ef21f6453c68c8baf051a37a46f68dcb1b4a1c546e1428d860a374c6d88d9b051a0ae44fa89f90b4e27f2182c0c31326106418285a31b7a18bc6d943058f6603043178d9c850b06c40f48ff502f23cb48408fb70fca0e5c014911113260d8c07882ad229e17f421885390a760a341428d651ace0c146b1428d9b46374c1828dc0850b00e41cb81b10fca07a40bc8fb71fea00a4888899321020d8c156914f0bfa10c479680f10a7214ec14281c300be06942cd8467013213bc2fb828d00ce30bc0b483df0b8e2354364841f176a367a364c75d150d0f7e6de8db7083e0f7c6dd8b490b8a1eb456545a38b8e22ba29dc8ab115e168c45645399bd237746d28dd51b8635ac182841f114114d62d189088977199452f8b09143e3dd44c34363a1f6081e364914e83d306c41cb817900521d8c10382990382017c0f480f101d6193c147c3631f4907a60bc839703621d8c1038299203600a40e0805f06d21b5c0338063043e400429c87e502d200e429d853506c607a47d28ad9082e12c426180f509be0acc3bb84bb0ef21e7c5438dbd060a1f82103c179072e06c43b1802910663e84147864f1a3203ac13583632276010401f80450f2e0f743a18d1f1b46081c6cd47e782f23edc79685d88533188c14c47e583621aae1cb81790052444c2ec8c2b20361d8c49f8363180a1aaa3f1cb9108610a6612182ad05311f866f08de91ba2379c6de85c90cb629aa3e8c0151f451ece3d98301060a36ca3d9cdc5061636d23d6cdad1b8615c46dc44178c7a105a3cfc4c70516283c4e6844b15f91de66f28de11b3237646d78d690cb6107c15c8a088daf103489b44178c06105620b8414897712ec6f38de31b7e1b5c6f547779b9e36d46e886d71ba9105620a80188ec700a40d584eb229d07a61b18ad906c607a400c474398ca231c68d83cb1bbd193e3a1826f0c9e319a3afc5cd060a22ba363c179210230bc01490010d8e06923aec3051ba11d4626f8c3709851d0e0bc854903560b6413747358f4e2c7c7fa47158c5e0c2c45847139216216c11788b08e1f3a9c755862f08311bee1f884c28def3a647678ecd0daf17242d646d380fa3ab2103c1210ebd028e0518833040d028e40680a301e238f41568b89005200f47fa8f2922de1b3a051cee501461b3671e807b1e09028e767880d04ae039418180eb1bda364c785808114021a0c33d80a3072e3bd2103c80d171205e47d0908109d6081c71e830301d60e5c364cf810c9e144a103cfa1191e32341478b8902f24204767880d0d9a1b2410386cf80da3582366c041007e43a47098d611d6a048468c830b0eb91b2631184eb139e12c234fcc2b01c21a7a363c17900522f8c16a900114fe06ac00a84ef0b36021401e44698f4611a2255c487081e30d430e84ab0d8e1112362c4e102a613621ecc3d914451ae62a083eb15551a9e2c884fb03ae160a350c6a705a11a665778af28d270fac88e46918222105c04c41b1873206c2345c0432009109e3498427100519ae7208d3303de3922315c6090ea114a683a8f3089b73b7c6ae84cb126220bc0258a9e8943128471984c70995133618586a0899309f46e944b1804e45fa250c4c90995068e0d1887688f3162c2eb446b85ea40d45d5445388a60502103cf8117ae081c51044539e3a2dd2211c64d203110664c68b0e861312440da42bd8b36158c23390e318ed0a9e19887350dad093e23c8fcb20ce10ba0dac3e11f520f6a0c9c64f14ca15540c2c2010bb50606328864f0a8504ae1f58e0281ab15142728d2080770b7401d824f01aa04ac51a803b049e061409580d5036a0b6416a8181142e2bec3288193054e026c25042a795ba03fc7f786b50d7a1b2434a8f2306123e0a0c9cadd01fe027488686b50d7a1b2434a84b0830319bc06a412b81aa19bc0c2803b05ba0b5416c846b036a2394322864b0ca2089444b87d1119e03fc5d4868b221a1af434a806d0255035601d88a7030a229426d80d50c8a) (q (ReplayFast.packedGroup 6 0x623f2c043007e017c11b82108fc3010c01f821287f3165c02183f88f7b0bd402447b38b36181c79d449796da125c00c44f181660b5472187b317210d3e4b484f1069e30f2124cc6d04911ece12881d51ea6096443e47ad8ac624ea3cfc1d50d3d112e7d2826c85330a641d3844a8f27084c85882148ef33cf40d64497820e125c23547778c7a121c13345b98c1616e23bac375063f0c7c21644198c7e1062180c2dd0601141634085048a8f18342a342ab85aa0aaa374c4b320e505a62b281688d0313bc374429185222e6a322c6450c82085434082128ec718fc848475f807e2b5a0edc00f03b5170e02185c28ebb16444b6475b9db644ba3a8c58d1f5d1d0e2c889ba8e7f158c4a746cf97c62ad234fcedb14fd113e3678455089e208a34cceeb1d42172477944298d320eec0328baf0d3d0c6e301831b08524422146c05f05191ce631e8c59081e13da39ac0b90f41080e1018056810f03e404380c8886f10dc141408781f6021c07c453b885e2c445c84483821e120c24086011a71120e087848288272b940fb825884930af416c824884e706b42404249833e09240538272821b091429d8f4e81af094c20980d7021a0262124c5ff048e0924398cc7716b91a46129869085b70b6c0558fa504dd1c564df88b28d931b241064711813a1d6a387c69916c918ae2ce862a8e1b2e445a5422d845a45b237bc2dd0d1d1ba619e8b468dbf13ac18a8f9c810b166c04246d780ce0de2178c73905e116e616d8abe8b6b1034102cb910aa106fe2c986070b72408c24881bf040a0fac3088fed04021c62102cf331c1e081439e41bf8b72181c49f8a650b6a064c19e873d037e2b62369c665009104866ad8e0d024238d2368c5b11c051b3e41488248d9b424c0d646c996ce0842363d04903c506fe2c9863f0c8628140df835f07c2080c82d454796ca151c5d34415882a1212355c4870ca51a8e3cb853f0b2e1e4a350c017001606a234fcfd107d21a620f2c1e50b091a66204848912260224241468d8bfa11f2341c58b0b5e174a33ec6090c06190c2174665823608b2327c6d1052d0bc6466844f119d0bbe17782f100d118be01d82128b8b191c2ed40c7818e4612184c59506110cee24a834f085e10b419d8b90869f1254205840d17220d3c21944bb841a12ec10845b98b2a174a2d6cdef085d168e3cb853f0b2a42dc2c4cb5121f10d665bb83590bc115d604481188a9b03bc1ce4547866e2e4229dc73f04d914e616a91148a2f104427b43b7876e150226dc3ff036e3fba0a3c0510932051a265c5b90b7601a2264c2111e8612ee01781aa88db30940f34129825211b21e5c7210e6215d21e4c4010ce50f1e1e483cb078e0f146a243cb9d820f2c6a342f985f232841e283cb193d0f266a48ec707923b0a250c2370415112e16e844a892f055c826448d892e406223bc11510fa1dfc238446787fa18542728c6288971674028821286a30e845ce43358c0e0d442f9833486a30ec4276899903be45141628f5b05860d4419e8a44858b451459b83b10b160b1448c858485570764557854080b7016c639802f0555101620282c5228910162c783b10a2e1614279887887bf2cdc80685fd08090cd62c6841912e613b419a83df1279106616b8f3a880b122c1d8851713c612021efc51706a2077c15f8416874729f43868a8886c714dc301433589161a92182c16f15d9072e2cc8f2a817710140e540ab817602aa180c59700a2084c14c823309322f4c0a48133091a0eac1f483a906022bdc23881ac8603004c0ea90f485f3237c64e42b9890e1c62156c6330be61542152d0c304b90a6616e80510b3a0852142c56d04f715a4135c61b0c69099e2cb867c84cb09ec13c8daa83d3132473941b18aca18ca0b4c5f10be62c8a015c02b10d9048e0b48123024235ea0b4c01b023e34b2099c04120c9049e09388bd1fce23da093c90b0a9a22fa011c029004600f2066c5950bad008e0d88022818b31c460a40bf88ee0fa44e340a38d423e52036c5970bad008e01180ef01d6033405f839702f21cd40f48fb71fea30bc0e190811e5a1b1c0318067026643ec8a780b9014e02c4133913102261aac8a585890ea213040368a21033e030c36680a3099612842d682851e05028e20c86650d3101b601180ef03d23fd406680bf02f2070c0998397210243ec8a780a700c61b1c058811304ce44c48a5806701d61d4426084851e5a30bc2c486ab01723edc39a81270146031414c806d0e2618bc0608efd1e123fcc708406d9a9e01b471440c5818a05a47498e970b8a1a620b4c4190e1e18bc13240a3819a008c07580ef0e6a07a40bc8fb721023cb40e183971fea02fc87d914f017202c41339131014e018c36381130d5630bc8a585890266019c3a8812707ba1304051901d09b616b435184c715de23ba093c19f018609ac80e84190dee01f474e8ead1c4205a418081268533388c0368d40818b106406285c70b46235422580c084d71b3c71e41e980460e5c0bc80290ec6029c0f4805d1fb907a6014802302f20e5c3b180a71fba008c01481e90a9203bc14c8179072e1d8c135826700be2d8c3c48f9f1f8e1a7a14cc029004605e41cb8763014e03bc39a8fdd0532197c3ba87bc85331dd43e0428d80ba2d8c17c41e9872e24fc01180ef0e6a30520b4ce211a7e048470040c591c6) (ReplayFast.packedGroup 6 0x1a8402180ab0bae1c5c374817281571dfc350817b008602ac60c41e78c9a0bac2ed414182f611dc87240ab848a2c7482d88b4809b05ec1d980ab0b2a01347ec83430ac613b480a40ab876602ac38f8567216902ae0558fd9005200dc1ce83b281570ecc30385930ac602ac85085b281570ecc2b18479132605ec02180ab069630640f385d8815711e41d985630b26010c0bd8993067200dc36e85d30b62176c1018c21028202ac0d243b3876626f238dcf0f0ba511e605790e48767181423c85930ac216cc1d9910f0952264c38d83571ef63e6223cc479034d16ce0bd81e1183243942d9858b0ba911e60bd82eb1ef6078487285b308f1266e59f85ff0a8116663038598887f10fc21e8f42933314ac60d49979eee329c511499580c608da4c7cf7d20b9230e33788b2907f20fc46149138cda2432426c4871226137c42690ec927b019c11b452991f614a446c48c591ee086c800489d913a198c4604879800e21e2428c93d11511dbe801843084c7182c13145998b322b52025c85100962312154c2a90edd250e1bb8c1b128526365db90b48f2b40dc46b4123824637cc09187951ae5261e6179081059125f6216833f172114168718019034214121a9c5fd06a610324bdcf4307551dee82d906f098515f6017805283cf1dec2be81e720bd25de59a89390a2519661f38658840f144c28a8037040d25be24c8599204d0f3e8688f4d21a90ede27c83b7079d25b686890d292d343448698a5a8ebf162c3af47dd925202743ee4429975a10a24b0c96112cf243433188ae92c3197c484c66d116514a647189030a52242249ec8a1065e2272492c66f005514a62a283fd08922492211c4f90a510eae612896485e3165449e871703ba0eac2c042e389220b8c211914b09b20f74178805292bf07548ba495b9ffa31024acc06300ca17023afc7170ba5013624c804d20ed163e2c784990c760b5c86f875e92af42ec7ca49558eba2d3a4a9c5ef21151d7e1d88a428ebb005c85641df83be2db21a0c1d911ed077e0ef869e858b0d043f142ab8762150415585fd05891a3612281d9167e239412c801502290ae61a4843282af3eec0ab801d0571055e0ab875d0bfe002c47244cf80760b7a202c84b0f250ed6198842482af1d343ae8b3f15363eec3af800702ae04548b886b9095a0ed434643df8b16018c110893c8743012c1d08d54866b25cc19a41b18c0a133a086cb63021905a60b481b0844b181411243358c760cd2086c2d502190b16162840507bd09361268bbc91cb150435c83b88f7f34e426045098f7e14223f5c0ef08651f8e5d387ea8903010402284808ecf121c5b842a98ed60aa43b346d1880e1f8a2c6c4ed0b1a161c36891228e1f236c47244298e1e2d945d383170851254626083f10bad0d2e1a5833916d91ece16e87b2836f02740db913e929f194410a494d8c421d8a4a5c5d7129305ac38b494781f603dc0a780dc91a3234457285d8928b07544b24943a0de175a498ca93009624a21b1c63b06c51286021803f00be1282478c00f002213f23fec60b0ff923867fc8bfa90b71f5c464804b10b51e6e5068fa701e5050e245814287570eac03443cb87961e6a23bc24505a611dc594482d84b2045223bc93108ed20467a189de840700bc10147318aba17622acc55910210bc600589a68337066c398418b85e223c40c588e08e632c6c398482b905a209c223882a879f076443e43a387da2c9a18dc3cf0745098e131831a9283160c2c284f9077124f638b8582927701140da49379f0a17f488042e3a2960f6a144c2e320ae0a2243ecf5311de21f2498c06303c623ba489cd39026a2eaa485ca9911ef0b2417d88ef8592055c7a948e597461d3c2c048df9836174a2bfc449104d07965d181e5002e15fa45fc2f706ed1fc603390bc899f104426742e39432296417189da8aff13e445f42e985d227320f3c57f03cd0ba63f882e9132e27ba46aca610cc62c2a182c0650609233e0a88086879f0f3c4678ac485cb283c70a82e505ce2652467c32b065e2a921e7c32d065e2a4a0dcc47f090a19341e781b8919b19b43318a8e918f3b5c74185711dc11a9631d86a48d5718f435541e586e63c3c5d1806703c922fe2c58b610b0122d608a8baa90472a1423f4807876a282a0cac20b042a16440ca43598bc20c541ac43e58c8618f4320863b009245b41f2480590462012400c801100e0e141c58e9e900f33541be8cd29003201c66b47ed9df62004745438f8fda241a1c4c7ff070f22d41c3838f07060e2467448bd9232175a28bd08f0a2e006204fcba31e1e2cea00fc01f013e362244bc36f112d22d61c388b5070a0df467a48b599da0e2c7764897845601a243cc01506b521860a98b7c90b310b43268518871b37846008cb2870f0e341c3837f070233da1c3ccf3070e3bfa41fc3ed09b920be691804916ce3f3a414c78f18362cea411c82319920e1473a482387160df4663481580160dd2409c58b0ba520463c7852b167520362c18585008a14da1c6cef11dd60e34675480ba2e21382403d1771d4d20166658e77070239e2401c803100a44846e3480584fa09e46e84803978e39c230cc61906b50f961f283bc900315c478547f783ee40223facfe11a691fce6678cef0ae2339a3f6c8c90742239a3d9c63d0f651fae2478bbb15d61b147c947e78212))) (q (q (ReplayFast.packedGroup 6 0x5261518868828f034c45b412d9076262a084c0490cca02961e78fa080a3181c16e8051014a2f4c0a380890dda32fc3d9896f21c201941f240a589320b7430386a500a2126416e859b02ce25fc64a8c490f3a0cf4052814902c606640658107021204b4857806707d631ec11b81e98de626f20b1c3010531029664a833d0b3612643ce80a50a0a058c2b089bc82c7166c64a833d09321e7405280cb053104b64ab83e30fcd035648b84ca808f011c44e80d5003e04b42e8821d046a0e741f7831509b2124c85b8a230ca219345759073049241b41ae8212825b434426c864d0bb6159c86a40d5a1a2007c26c84930ca2190c32690b709be03ac09680d5004600a407880e51f0209bc7a790730c0217d412382f51eca058c4f285db13220fbc03486a303d21e120b1c5d10ac61ff43c481630d91035626f84d90ca2088c00f4047803e13643288aeb216e137c1bd80d5008e04b61818222808f0dec1aa812d008d088e07580f104e903561bd84d90c9a035453282a905360dec2ae40d586f6434426f830301aa4352023c37b008e0d541c34163929245820abc2451189011e1bd85ce803f434411184d9092619443268aeb216e137c2d08157031a011c18180d502c614fc2b085d1199a069c36481c9003e20641e5868304be252453d425f813a252440d40d58f461d3c096401f89b219341118157008e124c3288aeb216e03540b185610ba20d547fe875d034e1b2462085730d26007a0b1c7a309b219342d940d589be1364326822302ae0c0c02387a3216e03543a7812d16d629c2096c411070d035627f87a30eba3c3a023c157031a088c26c849315d642dc26f804709fe0c6c81280d50f56208454987df12922ab206ad02515d642dc111804709fe0c6c0ab818d09b2124c2bb812d01aa0ed42ee90cd0a0d035653e80d50e561afc12f83cf047a272206acc0b01aa2b342d78ac6825b1bf438087270d7e2e32023d02515d6055c0c6822309b2121c24990b7084a14340238af9013a2084195881c808f14341938157031a088c26c848709262bac85b84df02c60e0c4138a7d15261e5413086bd0d2a04b4023893103420c0c1c48fc5154e0bfc00f4383a16e2bac26c8487044614342bd8327127e055c1c18a8b09b61cec85b8a730f4a137c4a48a8d1e8a2a421c1d0b715d6136424382230a1a15ec193893f02ae137c2d0832b0f562aa426d87010e5e3dc41c18949155a2acc274860f0a4115ee55d8a9706562a0a286c4d9090e1434525866315d11436575815709b2124c2868577a1b62be2286c4db0e0225c446b44db831a1afc4b48260884b0c6c4188ae1158a0ffc04e84250e021afc12f83cf047a27720abc22309b2121c24986510c9a2bac85b84df02c61684286857b0636136c4188aa513062b8456283ff013a31d42128d43008e1bf4380893304261ccc34b81c91f0615dc50d815715fd136e2bd84db10e91a0e4a4895c89b7137c85b8aeb09b2124c111850d0af60c6c24386510c9a058c2d0896909b5173e295856a89b7232446b87d711ce027426d83ff18ea0ed444c804710b61bf43a682130e66445c483457b8446136432687a30af616ce2f388de8af7088c26f841193323f1461a861d08221f52286ca6504461d3c26c864d044614342aec51909de3f12286ca6505531d3c377422389b2088c32682a913220a6c2ed42a989b2124c85b8223144641cc15486510c9a1f8410a83ef15c9088e83984d9092642dc15484870ca2193486883ef0a1a1f84572806904461b22286caa700b226442ed8567073228dc50e82f8855341cc154850d09b2124c7fd821d0ba208d41f783970d4615746ac807719451576038806b19e90aa628684d909263fec10e85d109be0e741f780f120e618e411a80690d460aa476580711a99143626c84930ca2193485b84df160e176c66681a70aba1b241f78949060d099623d9134813317f42ff809883d3372413281e889bb118c25c44758fba2442239c63f1f9a1ef2227c8cd089e23b2237c61b0c1618fc12289ce88ab0b6453b444f8cbe28c21dfc28b11650c9619283ae87772494407432588122bac0b58f928517197c457428983421b3a134c92b0772164c80842018ba207dc89140db817e158c2aa8ba2817f01142c990a5017e0efc1dc80650ebd02fe05f835e819706840cc8018817f032c05f8475030218f42c980db04021fec85a40db8196164c85280db132641bc1dd40db8a1a164c852906f0776402c11a40cb8b26432a05fc59301b6145406d8593214a032c32889d3017e0fac5d983bb0d06452a0bbc44f1055036e2c990a50bfa13b484981b88197426c2c990a507d60eec3418c2b22e62e1431e86070b9e11cc0c080bf1ebe00dc8208c19008a0c940f58085033e2b94065839702ee1d5406d8a511302276466c80771d7105de3aa80db14a2260414482e513b205dc1458455144e09a20bbce051cd63a040bb8dc6864b264484d40bf8c7a11ec05f846f064a164c4f28c53040208d223cd03505a111de243847b026613720c0c5930ba615ec1f58f5f1c06011430381810d550ece16f842105a10d2e0be8b1283cf28944b141e18b26158452e41418c36155c31940ab806e00c43c9404d809a05ec055814121ca404c58384768283182c0bd858b0e320b4c0f08c1920d102ae326865103ce158c2ae804d0282) (ReplayFast.packedGroup 6 0x2fd40af811f21a241cc57a411f85420bd401287910fe2322c07c83031e9e029c0288c710eb2047c03d88eb0aca170a08fc02f1cf638e46f484cd1d5d01ee03d890480af39ec13e8de880a30b4c1758156804b0a844b48051004a015c081c639186a159c01e8007004e032407a40bd90e222ac151888a804b014415089690fe2322c0a882fb0436009401e86390ace015e56f80570cbe21ca02bc65f212d00960128029023d01464b482a105ea040c110821b017a04dc0978051000e30d44a34051826e02f4081821b0442018c4b482a105ea18fc02b82d5026206ac2cd813900a242a479241398206086c02b82a105ea0b5411080bd12d2018c09b81310356166c108863f00aa04f437b413185aa082c34286351f4e17d45d5405785ea040c110821b017a04dc097805f045206940988d3500a6015c09d813d02da125c7e180ae825f04bc09c81a50fea04c209cc63f05aa04e40d5820b0d0a2dea09cc59b042204e45bd85991e4904de081806312d20a8461a8aec825f00cc016811f841605d205ec013001200bc081806305422b7c4b482f50fe2152c0978137010e251c08f86350c723c9405e85f30be2123c21681db0a22069c160828a826f0a8461a8968825f198c56f411f802e003c00482f505ae04bc235411d9d5e0c2c71c410385420bec7de82a8805f0a840178103166614c43d34103854200bc08f821f02060474800898f1cae115442280c102c2295c67187c3026e288407581c104e229e403189fe823b040c150802f023e087c56f811d1cae04c431a86390c3614b40e28ee10d4e01ec0368904823b263c0b5811c82eb34d4098416b82060a84017811f043e060c8ba807f026200240298d348263210442182a310890476150802f04d60712081c02f05420472017c21f054227640819001131e04c47cf81791fea017c113802f05b206748c1913b21a2241c18e88c6805f0a8410f89d9020640044c7813120363a6c7cf805f02f23a0c630884f03de3544017805300ae152416d86810a1e32d20b0c0751d3504c615089d914ae087c0819001131e04c472b884f05b2082c343884b04e904de3b282a10012005c0c1844b04e20b640758e37108904c680f82190012003c00b823505b2112a094d0d10525047e1358ffe823b09ac7fa410385ea3e843c840fd879e0a8446740378e3a453401b87fe81f70e5449c403180621d12072c06100be0da42e04095811e3fb4532859306ca1842047c5e71829020e1e388c880f7169c2d288fc80e3107c46b404f80ba056404c8018804339a4123869d1cd639a40008e6704de35fc732802106220df41e2841f06660e9437184630e124344230845d098a10d4124400184de01c469b825f004a000473283d3072e088a000c08f023a097c0008df7009e39b41378d7f010639ac3fc86791fbe44a46d38e6900f605aa047c0711a6e097c012804f1cda00046fb8e6b04de35fc02a83d31afa39a4732837d098e107c047845b08c210d421c862901f6369c0bb80e5023e3862047c26f1afe020c38387050cf63f7c3fc9129023e023a027ce69009e091a047c16b1b4d013e04780711a6e025402783d307ae03f47eb826f1afe38fc7358e65083e35f4737851b0c7214048688ac481fb023c0388d37012a0f54104409580e234dc0478e6907ae301c604809500a609843578e18812b0094123408f87d209bc6bf80011bee020c0388d371cd6023c732809500b2015c08e800b0ff20ee433c8463106902560388d37012a009412f4095811e39941f4826f1afe00046fb808300e234dc7358055023a1fe433c816104c2386409e8095077a118c081409585ba301c606408f80e234dc6038c29189a452451182dd181900060388d37008a09bc07e8e6d07d211ec0ac8069000204747d181170026001c00a80951e9e01540298b4915360f5c0e882d51232086c63f84ba800339a473580711a6e03f473683e908f6381c732837d04de35fc20f802102b20114034808f1b4e02043fc86790cfe1aa43728aa70cce0f0c1998001026204a431641318ade0adc0ee81cf1cbd023e07e8e6d00e234dc892907d00e234dc07e8e6d224a04dc23d8b75011e0fa40ac804500d2009409883d7063a2d240ee81df12322032098c0fd1aee39b207ece6900e234dc07e812982620a6207ec0fd00e234dc73482471cd6131c24e826f1afe28341e983d51cca35f420f84d9104903f67348e6b00e234dc08e839f048e28341e98e6506fa09bc6bf80210786288426380fd00f601f470c8e6101ca07ec7fd8da71cbe38fc21c8175094e100c0944223862e3e5c553416b81ca3862038c0711cd103ee07d869d04bd03ee734829902d609bc07d80f702da0c6c07d8da71cca39a4735837d04de35fc20f878f14ea399c21c83c51cda29bc26b8222863705b407d8da71cca39a4735826f1afe107c1cc8e6f0c72434455c84391cda0fb418d85cb15a10c6e41385a30d4628344988d3681f703ec072825e81f728b426f8e191cca39ac1378d7f083e03ec3e6815d04de35fc092811f1a6e37dc01280551422449411143019e3202f2104cc0718120822154c15101f10a6603d8e1884df098470c80eb04bd098603d8e6884bf331403b8e68849313442638e191cda0fb4797424780ee3312111c3dd0946288210ecccd12a9059e5cb8b950ca5058e30287391311)) (q (ReplayFast.packedGroup 6 0x165408680bb901e198c037c1a311f500062ca848b0c7a030407e8103021a06b41d68b49019a0c8c1d48001049601bc2e985330c2101be245806f096a0e54245863d0b2a043406080fd00b2040c1d681ad16920c8c0668001124e3d34125856b0a4a26742eb400180de00042458595018203f4081863d021a06b402c80eb023a12d405d829b1e7102ee2ca85d700b226742ca848b00de12d431e80c101fa040c08681ad075a2d2402c80eb023a0b4423c83450bea16542e9848b096a27dc05d82a10c6a25a205dc5950176394c03b8cc281770ad42ad8b5a80df00042ca848b0c7a030407e8103021a06b41d68b49019a016405d806f1b52001c22040bb82061654245863d018203f408681ad075a2d241d4805901d60474177892680df01642ca80c101fa03ac51081030002122c31e810d035a04740378bc11e7207b434880f314420eb45a4816f0daa251c15a8b810f1d01be02c8595018203f40758a2102060f4c000848b0c7a04340d683ad16920ea408e85d70e9611e401680690b6e03cc0b786d505c500062458595018203f4081863d021a06b41d68b49019a194c19183a900b203ac08e82b700c612bc0af815d02a6416c49382d121a217d42ff82511be2451c2eb85c10ab625a415a88f5000228844914001800202ec08787c51c8a01bc698410f853a043c25889228177389470d8d9d1c3a34a413f80ba823b1654245893a821f00ac0b2880e8207165424580c100b203f407581b481fb165424583b1126e26bc2c2810f0e2d03ae085910f019b192c2f68f528183047415f864b01820ec42458595020603ac19180fd00b20ea4021863d025e2eb406682172026307c82d8c25023e43e426040cd8c7a0ec41d48323019a1494183412f823a0b5c06083b10916165408180fd00b20eb41d4812f00c6416c0f1800900a6410c004848b06b612d2097c59501820ea485c8f36823f188430e856a823b18f4245859501820ec408186530bda03ac69c83a917ea0b2a086c60b1e9103ae31e80eb08fd040e31e82c308f6194c30581ac81fb165406083b1075a010c24580fd0b12016406083b1091616541d680fd06461b1c0c383a90c7a176c308810306d2208c69c864b0b563092081c18900b219c483684b70b563e7207ec63d037203ae0d685eb1e91030624580590b2a030420c81b4818b2c5c37a8b44818317ac5218059091602c62ca81b480b31654245863d05aa016405884830ca60074060820d0d16175a060c0b10b2a122c16a863d0ca6314c3448059018207f47c540c1803a17b416a83f90b2a22f403f40b180b20b542ca848b0c7a11ec1d4865305aa17b469c8f1f17ea3d4a02cc48b09020164245863d05aa165486f847c80b30aac34481ac80af019403380611f7e3ce411b402f8fa20992012c0b1004a00bc1508057131e39c40608ce301d6038402c8e2d1006374443d87c702ca029c44380c5022615d44ca877720b503167058c5b0e9222e474140c18542009401780c101be200c43d86631125030602b898f004a01cc7164059804a00bc15080eb01c238dc401887a80af009415090010f220bac1508f4f004a00bc02b8e9b1cc609e443d80c101d6335c03b8ea680af0c341508f4f004a37d401788b310f6200c0aa88850cba30d44584025804a0a8417a87a90f220a3402b88b312260a8438a890f186a1e8c31c86350ace15842f88303118203f429483df05f5015e01282a105ea3d3c0538245177e1e44028803305a60a3431f854b00ae03847de815b01be349c1148147081e13dc02c8c35018a434448388b1120216a408e40c58a6e0f7a02cc2a105ea0094122863f051a3d3c053805701c2037c0ad8d270f2200cc2a582d3177e051c20784f71f7a08a40288059026e3aba02cc2a100ae3ef411482f5004a3d3c06f80591c720c2c1df405985420bd401282450c7e0a347a780a700ae038406f815b1a4e1e44019854b05a62efc0a3840f09ee01ec221836280af0a8401282f5048a2efc7a782d3005e047c47b822900b2040c098810d076e04bc02b80c500f504c6081805905420bd4012824505a6047c47b8229177e3d3c3c88051056e00bc5e081310272434438988911cc609f46de4139854231c409bc663115e169c45541319cf63a3475780570176357a081c05905420bd401282d3048a047c47b8bbf1e9e21f447780a70f521e440288033051a18fc181844f01f23c9442a8103033e0c04868857d07c60e24288850f10021fec389410385420bd4012879100b20914169811f11ee08a45df8f4f014e00cc146802f0a96040c08683b721a204bc02b807b09ea11bc7908907024e14f43f641038542009417a87a9048a0b4c08f88ef1e9e029c47b8bbf0f220c0c07c8f2510aa0164227822910fa014401987f1005e06a4350861902fe040c3e5812f00ae01ec0b1856d219104be43d866d111d040e45d838d100a1a6413e888e80b30a8417a8025048a2efc1698f4f023e21f447b88ef014e1ea43c880510c7e0adc017854b02060c0c07c8f250eee215439e805918a622ec1aa8e871d42376c73b8d5304fa02ea081c2a105ea00941698245023e23dc1148bbf1e9e21f4053879100a200cc14687f10336040c07c8f250eee1cc43b386a106f1040e150802505ea3d3c075810312d9047e15087f117ea322c0af80f9023e040c22c411f8fe2) (ReplayFast.packedGroup 6 0xfe48a84291a4643441e7861d02f1001e48a811721a2046c19b8347064e0f3c01d84070c12151c00387a1040a1cd40548edb04aa0da4058803e800f045c19b83470076001c596870d07f21282003c11702360cdc1a38407164a3ddc1e7803b0c12193421587e1030202b4067836902a2001c06b861d0c2641120a8c64d07b21e4a06bc0cf00761f842038b251eee24544b2904103a2035c3cd821515ca08da08bc11b066e0d1c2038b251eee043c1e7803b0c1205d408b869f206a1b3c0bd815106d216d4003814d8c3a42d208bc03b079e043c08d8175066e0d1c2038b250c12045c7a1836906ca13f440481aa822f3ddc2148183019e02a45408117029a061e1cb80f28307187448a8f770852348c01d83cf021e046c0ba8337080e2c9400c819721a205e61498969056a0e3c75b4175866e0d1c1938915001e003402e860d1db60bcc1b4817521a202c20bac4070c122044271873504a902c63cb861d01621eac3db87b106a21eea0adc019206a45ea0a8ce4302ea006208dc337122a0f3c8078397023605441cb8347122a101c592900f066e043c1e7803b0c12056c0bc8013087e2d642354179880e2c947bb85b517220064067816f01e5056e007805f05fa2d8c0d54151879e05440ad805f05f5056e1e789151eee0d940a8815b06ca0da42038b2500760e5419b903511a2023a0adcbcf14462fd41054151922a0e5c8078337079e046e0a8815f02b62c5489980f309e20bd2087c915079e00ec203863b0c8217bc2fb85fb0c7a190c3be867d1f9216b419b8d231eee1c34087884b12ca085410f811a821f18ec31e8d23021e05e408dc397023500fe007803f11e21914301418180762d2c5ab864d06921f8400c417f880a00241d5417d8b0608fc2c341778076182460640af92be02ba0bac17d02f620b478d416d8d620fb44d3855f0e6d05ae2e3896682cb142412d416381c604d42224161880e2d5c120844480a7014c02a803b0d0905661ba89390dc1055e2958531112d055649c8386800f004c0038f5d0ec504de09b9152828f3fbc830413d983223ac3fb413b909208bc44f413984f618e209bc013001a0cec43c4131892a11a2097c66d12cd04ae32f896680030004366411f89e6108a08ec3cf15bd045618e83e7140a1d02087c63d105d043627586070b36438c017836d1299042e0fb85da8213166c2ed410385aa0d0207ec3cf110e178c43640eb845e22ca072c90500f614d206dc3430be23d92000c0010ef1031e276911a813f1244571405ba01608da023c4090631007e00f8487008e1382017cc450a29007e00f804709bd007e066801f0aaa00ba00fc05b0b263ce407280db019a016c04f801f21ba011c2c9860700ca05640af815d00921e2c1af85d30c22299449f8f410326080c0fb82cd01fa2c34075824d018d03f64b490d1056a0a4c3b490ce81d70c0c51c80f281cb158402d801f0b263ce43d189590de5036e00f80cd0b261dec072855501b50396066877b06bd036e2eb89590df503362bc90d680b7027c00f90dd0b26003c0218005001a004401f80cd01b600f402d803b0c5e04245868357127e3c4a02dc01f013e43740668579137a164c874805b1e2e175a02dc03f0aaa434402d40db803e164c2b180e50ba50336030805d098502c63dc87c10b521eea04fd0f9008f011c86b405b8f2e1dcc3b087bb0f560e843d840478b26158400f86f30b7a2d4402340598ac22da2026c63f021900be2b18bd8803f164c4b9802f1296007c27687810469007e303801f09221a9427681bf03f217445f9402fa1f2007e0178b070ea6007c2768b8b06ed00be017801f009a158c3c7404d830200be2768593003e284c59d85b10ba21d54289401f89da00bc00f804d00b22cec2a085d10ea101662768593009a402c02c84870daa201c23b4059809a007c01784ed00b21ae4134405989da164c1dc8e03125642941008518809b01343a98b071745013659d89730dd21c5a00fc3cf009a00bc17a80db1676016431d8607013e2d54190801e809b13b446d8b0716ba1d9c60c858c805f13b42c9802f009a067c695805b0ac6174c5ae87670255016e017804d033e164c02c81e4809b13b401780590b261c3c28c402f8b2618ec2768245021a0b4c017879108e2146425e82630c4a2132017c04d0ac600bc31d8593021a121c55380471675013631d84ed0b2616e408684870d1a144c2c6804d019a37d44ce85da805f18ec4b9824509da27442c985b9021a121c346805b091e0b4c25984d71756202c0178f5501d602c432e86691462290422b86d881d715e486a40b18cba02c2066c63b0b26043424385b909da1a3424785131eaa045482d85da816315e43ed8ab280b33a543a9400180b21654245863d021a000407581a7066a03340d680b0819b122c31e800100b2165408680eb034e314c0668a490a220d7c7fd83e0819b03f4245863d000201642ca810d01d6069c62983351f320ea45a483231662069c21080cd0766154c3088607125d03f62ca8059000203ac31e848b021a069c19a8f99061203f45a481ac81fb0164000859501d618f4245810d034e314c5cf83351f3209cc36a84ad06e103ae245863d02160b5c2c786530bda1c92066c17b0d8d000624580011e22016405880010f5a29945d140c190be210c0c7888880030164000863d0916)))) (q (q (ReplayFast.packedGroup 6 0x36c49080bf05661d443084011918623ca006c56106bd001602c81890b3614540c28799009218f43038143003e00bc02180050312166c28a819f00223b74193818d004200dc514863305ea186c05f835f183220f400686110c2638ac21382e905ca111c33088dd03cd00de28a8047170a3d5401b86f306be05fc60c8485107a25640894049805e010c0c4859b003e013c24d8681009218cc30d871a809f166c3cc84730ff50126319819b12a500be0c4859b005e254c319402f83123b740b4857908561e8c0ac40058312166c28a819f0c0e0b040178005092a122405640438b36010c254802e8087062476e85e70f46010c19c81730de5010e0c4859b0f46145402187431832176a021c189021e05f2017c1890c0e0b0401785f109da18dc1598004805f06242cd85151dba067c0028973010a0f442a04021803e291a008c01f209e03f2006c0050312438c2cd8607001a013c02e806300ca057c00884b7214e01242f389690086434414982b50382008475e805709d600bc28b405792b2235428f8ebe8087181c1038f8709d6070a008c0050312438c027806500ba0044006801f0b3612e431e813d200e010c0d086110c0e13ac30d8416809f062400f859b019a13041f885d280870574871859b22f2146c3c984ef01560f6409f804e8023062400f859b00760044532861100ca015c4a840118312166c0c2400d831200148718011001a0f3c12a4011819a029400f81890b3617fc28a8edd000a00440218f9b01f226341a54043857a022c04880f4802317d40088f650e7e0ad2008c1890bfe3b742fa8f9b0c66166c0c485ff005e26f415a82871f1e43fc118400580ce025400280110bfe0232008c2d5003e0fb43df40058c0e007c0c490e305aa001400885ff09d6261a008c2d521c6166c28a810d185e070c4968ff4800b010c002801100be326c0498096814b054c00f816303d205ba04bc05d00c2130204ac067019a0b540c4801f0b360fb426087bf00ba17d42ff8253057a3b7436f897680cf18fc0c490e30b36181c03380971932092c10385fd09de025406580d9020902560c490e30c0e166c04b824b00ce18fc64c820709d613bc04a871a812f019c0c4859b012e299404a917909de1c6a04bc067012e0624084409783420b540c490e30c0e08cc0fb88f70bfe3b7418a809391ee17fc2fa876317621a7a033c2d50312166c0cb85151dba029404680930dbe17d4311831506e23d8c03385d903ee23da049c0a50312166c4bb408d83120b54871808d038a092c4c3408d8b3606240178edd05aa438c0469163043e0c5434f408d8312166c28a80231dba18fc87186071932092c3118a3d02e2023404b8093035e20cc07b40a58b3606240cb802f1dba145416a863f0672041c0528edb20821a7c15e9035012e30bc51e821e820f041c0a0813c820f06240cb8edd0672166c017851505aa04444bc82bd206a041c0858f52822306240cb8edd0672064c08887f106f104460cb911b0686166c0c4802f035a438c64c82bd022205e409e4111822210520c9c1891dba0ce488d83430b3600bc28a82d50c7e438c3038edb20820a243ad82bd206a05e404b86030c4e064c14a419b803e05a406d849a832f065c0c4859b0799065e27581890b3618420c9c2b10279062600f8b30830f32bc654865b195902162cd84ed12ea076441e80851709060e47081ba8303198c08e417f8ac2015c0f0417d8ac2164c0a38ba30e360dac41e861082f30b5431f8b43003e126a0bbc2d703bd03ae48680eb10b905d61a9897d085d058e1f88b7282a3090c535414d945e09c2028c05105e9051e1bb8c1b11be019c2cf413d803e42d2099c92120b1046e3c8813d200102e65b780b90be617d421786511795045e4ad8214821f438c2c990a322c208cc2ea40af815e2db206bcba31675033e1598638818f08840218c8b133d02c60ff8fd8815b43fc47240998ace150a047c14720fd020e31f87bc807f13241064007807618ac003868f006900664cb8b56801f40fc10a4007880e2c9448a8f7700aa001c7e4864d079e00ec1b08b57174e003c55380a9226e043c30490d1003218745148f65186a08740b187e502b605fa00cc969056a020a007c407000e44dc5d389150076003c00c80c707f200fa007c017001d006604780071f9219342038b251eee245401d87e5003225940eb803f86c21b4200cc00716ae02a42039137021e0f3c30482b50c3a28a410e4007880e2c947bb8915079e0cdc003803f091e1224215800f003202640c386131e8d0066067909f003234f44cd82f281330da404c803f0912001c2c88337122a3cc40be8aa706ca074c2df8580813300fc244848f000e0f3c04c8041008a01740308f85133612fc2f882f306cd026648a8337000e00fc244800f0856101c5928019019e061c19b8407164a2454003803f0912003c00c80cf0856123c2c88f770c263c9470180ad03b202642c0886106ce04cc54040999e62419c04c40ad8b2200ec41b89410d92441c798400f8b2213ec007403f82ee001a007c1d702f9001e08b811b066e101c592803b000e003c056879f007d02b605c870a807f00fc0a6840706d23ddc48a8007022e2c94087803b0c1230944b2864d0b2e089460a408f8f5e305201fc7a11eee245408b811b021e00ec2038609007e05fc1ca8597011d) (q (ReplayFast.packedGroup 6 0x4d412780691f910116203861d02ce11140a080b9006a0104060836d17220dbc05480b709ea00ec56d8163079e056c17a8ad9012e019c02d804b0222011400e900f1f9216741e08212809700ec031899500a6024a022c111003a0432020c163028218746924035806a08e40bc848f08d100d630e8633008205c401a404182f6101c56d80b902c6026c0a0861d079e190c328801d092a1ebc15080e3088a04d41f6811102be056406d82cd0392293c83f82ed008207d47d94041809619843378934806b30d40a08163080e2b6c23485691f9205ec05480b70c3a038c01a844506da0fb4020804500d20f4c5bc9155021901160a081630172101c234856901c60db40bd861d088a0fb40208b911f920a6c29380350a7e069c1e7822d00ce2fcc1dd816b02de34d2020c041008a01720bdc163028230d41ac80ed21f105e6203861d20b641bc11c84690f5e00740718111088905c60778c3482df07c408a866a82d7214c42288431082261442b416394a2179c1ca85e120b105060a0840702d218740b18fc916960cfc87e816781c630d2091c8ff192604540914163800a0576247905880bb017408641598ab64162044c08922b5055603280610cb1052e0da800b062e11420a3c0ad0052119a0a2c01d017d050e33188a2827f032c00e842e827b0e4c44e412d87222272094c3811139049e1c2889c824b0ca444e411987ee227208ac38b1139044e226889c8223118c25f410f88c6046200ec489003904362608c57097d025e7fe809681cb1474072410b9f0a0bc2055c8d9112602ac43b410991060a8c4354107865a2272082c155113903d633788a281b7028c1b940d981da039c0b040d58d8210da061c39d018503461f9889c819b151444e40cb88120072062c59109e6074c80585bb0455030e1c3889c80b7164402d820c8183333425040bf88fa0072056c449113902ae12b811d0fb206dc1ff83fd003a12ac471403f8c9a253a007c00f007d0296007897a8147003c55140a1801e045204fc00f107d025e007821c812b003c4234093801e0652046c00f0a5d022e00786a4810f003c2364085801e1cf203ec00f22bd01c600782c080d3003c6bc4067801e309202fc00f139d01660078652809f0b140278b2b20b1013e16290b4809315644144047864e1f8a021c3f5113900a6197889c8047003c04f401d91d2198c452401b872e24e2007c00f008e0e64027400f913a006c007801d0c0e181432385d700be21940938c6f06fa31f200dc6070c0a006c0118029024e320a014c02300362192011c00f0091006e007801d0c8e175c0238399001e321400e8c3b02d6320a007c04700360e640078023008e010c323864b01de03a4324816719062ee42328c86801f14fc02380430c8e01c4303860b034e03bc00e80f10036434430286090bb61db406188d717a20da41f78397001e01f45e988d3013a062c02c400f8046007432386070c1601c402381a70c9600a450a800f0c920f6c0348a0c8047011c02180710c0e182c07780e9199a03c401185e50bda246414f806680d301c40238029008628540bd86470bd2161c078864b0c0e182c0778649028a3ff466685ed0bd611f488280690452028a03ec043008e01c407886470c96181c30581a7005228540778649003a003c5068145003617ac1b4900f0d362a9c06880d480e301f400d90d1008e18143048085010e0e641cb807118dd021e042801b008e0e64641408580fa006c8688047072e0214045853f003a191c2ed86050c12107c0438ad117ee17345fe408b814210d429f801d0c8e176c86886050c12182c6198c690b9a062c38f812c810f181c3028609083e140456240858a7e007432385db0c0e181461d8bff18f231ac2e685011605016602c804680fb006c02383990036434402180470c92181c32586050c8e03bc5bf816711f214041cb8b8e8037011c00e864b0c8e01f400d9021042901f618180468037011c8108047008603bc03e889d21a2192432586050c12052c042801b010e2f545af8bff024a15fc0504087a1a2181c302860b11e9006e00e8b7f170e07cc00d4085913a011c30386050c12182c499892908ea0cbc3e98b8e80fb010c078804680cf011c02180e90c0a182c822405981de2e4a021c04300b1017e02386070c121f4a02cc0470c0e1824625805f113a01641bf87d3188d016602f80590c0e18142b68c5480bf011c02f839918a9017e00e8c2d1896173402c860512d50166625801d0b8a313c023829b0732311c02bc37d1139012600e86470bad011e02480471681013e00e85c5210d012600e854e808f00742a7807d165d00de33188a0805f205401e401d809e1924270860514aa00bc302801d046a013c01b86490bca17b430286090436012402382970c9e0a7c27080e3018a062c3e7401d803a3052027c043009e086c10c85ed0c9618143058057008e0ad400e8c43074e0b2409440578bca17b4835404f846a007411b4049803a421a023c0470c16181415a89690c0e069c5fc880f01822fa403782e71885011e0de8994806f181401b8c14808718143058968806f00dc00e86070c0a182c0d382b512d202ec5fc4037805e00742f6899d1f0d00be10c801d046900860438df4803f14742b4400d803e42d4002c561163e15842f387a3028e15842c987a3001a001482d8be920de) (ReplayFast.packedGroup 6 0x32e00d800706f21d5418f40c382b2435a05cc92121ad02de19290d6816b1dbc86b40b1855a435a057c16921ad02ae52890d68153400c86b40a78f46435a052cf6521ad027631890d68133187c86b40978c36435a04ac56721ad024e2ab90d6811b157c86b407f8ab6435a03ec63321ad01ee15890d680e7198c008406f8bce435a005c177015d0016002800b004a0602031c3cf021100ce1e78062800b0014005802502560472002d0d700160014490820f0066228c03780ad00d22282037c93900d22144775405b838a071c00b86d68017435c02d800a807b3d2c86b400ba1ae09ac86b8ec9001633740938ec3186a24e2005d0d7007a002c61a8374808f006c16a859b069e1f940ba80090332011a035cbf121ad013e00b804e808b032c00e842d009a0112027d03503aa01fa026d0d7003a032c2168337000e1fa40b68019a2960062023c2d51289011600386b3008900d60d3806f01d608e401a81a700de03ac11c8e4a8023004402688fb009e232c02a88770e3e011a026d0d7009a22ca027d0d700d6013c48489670f462e8c4e2406b916601ac86b88b30ee2124404c812e80d71654097404fa1ae3d3402a8327009e1c7c055404fa1ae0c9c02a88771e9a224c08e8491000e013c246834d11c604dc7cd87d911f601ac0b2885d0046226c17a898f00f6026c03987b480f7435c0038551027e1b141fd80ff021e2c8422f8e0b08723652039c04f0ee20cec004803d0fc6435c35d872711660c9c0358f59120619b43d1896680d7001c29f804a808f435c3ec8257023a011c03588d90662027405587110c3e177c319853f054d011e86b8257008e23641988f4d0155011e86b848f000e238c459866d12ce011c3d189031e9a435c30a84e50ee222cc12b811d112608f441c885d00e2165c4c78099019a140c53480d50e4101ae86b848f0ee222cc7a688930cda259c02387a3120620e442e8597013201a600d800712721dd2020c0410a75018e0a4888080bb00dc46c4055a1ae0acc012404d800a04ba019cba921ad00968278025114e00942524027986a435a012d0d700aa017401282e1004e18e42b286350bea018c8008f4f05a600cc058884d0099018e02e898f0049009e012805d0042263a012d0d700ba015461a86350c7217d430d80670042009c17a8069000a14444cc88bf10522f2c031802519ca049c76a4069a1ae30d403380270c6a186c02e802105ea17bc05c813900d222fc042406986aa22ec7698ce1022a3b42033c05b21ad018e03d80e51205017615790d680ab435c02a805b9242258202ad0d7186a18d453b861b117d00960128eba80a318d486b4027804e0acc86b4027a1ae0c0c01e80270299012617a898f1c5500b631c90d68043435c06790d7079e00b41598020807f435c2ad8c3506ed00b686b82d3048a2d8c31f83cf05662f2c7bd80a704da00b40cf8f190a1e142c0d8803f00a20124485403fa1ae0b4c1228bcb0c7e0f3c42687fa805b435c169824517960f3c016884d21ae18fc16982b3027230d4122826d04ce0152016d0d7056618d486b82d3048a2f2c159826d079e3dec02888f7016a02c401f802d050900865508f4f01c2037c5ed802080ab1364350816c80a33c9418180f8807f0914169826d079e014408d402d8bae435c30e89988037435c003803f0c66186c2f9805b005a006c02a405b82ba00fc32689e52181015686b8055007e18cc30d864d02ba001c2e983ef164d015686b803f0c66057430d864d000e237a029c1a700a6435c2b381a70472015466080771c9101560d38055061e229a02ac4d509a63972029ce1700ee32ea01fd0d7007e159c0ae403fa1ae12540038f4d007e057400280530c6a17cc016842b22a627dc4a34053a1ae001c0ae87a3007e18c402980fb0059014e86b87a3000e190c3008094807f123c82c90d7000e19343d18942805b435c5dd86eb005a00fc09990d70c6a187c30d80070606015201fd0d7005a10c421686431776001c077803f009618c403e800d20b100fe86b842d0c8610c40b4839d0c6201f2016d0d70862001c01686390c66186c2a680ef020900b686b80b921ae00fc3758bbb005a001c029861b0c3e18c401e8055860a0dda029c03f085a190c0038053011a0252029d0d7007e001c218842d0c6a26643c7802d0dd60a8455b86510c9a190c0528965003a026c5dd823b0bfe21642c080ed080a0b1c02a82ed20fe14fc12e86bb0e4e014c3788a4f14ce041c68e405389ba014c07a8113024100fe5dd90d70ace4162016d0d7000e002c2d6805b0fd20d242188027006600b4061803f0ace24f41bc405ba1ae16b4328864d0016001c02d8431006600b401f821306ea085c3d1823680b7435c2d6848f075e001c49c4053893e03d2025d0d70c66186c08240458f1e0062020c40b081a2e4415c401981960512003d0d7000e179c5ab83950282001c3d780410c3a05840698b4b003a101c33a8ca716ae454c8ad80e901b21e8400c812305d9010600387a1075d00d672481151981001e1e780350082123c2398006808300d401d80b7080e2b6c0b180b902821874020859708d204c43d783f90c8610ac05280ed01de1b4418e884b008a01dc025812700d6355a025c0731c61011617c889f0cc6232a020c141017200d402080c1015202dc2038adb0c3a0db40b38445008a))) (q (q (ReplayFast.packedGroup 6 0x85c0119075008600fc0288fbd020600ec0fd818708a60012018c00d051e035c4f0402b879e00042d38003004b025433189b48047162c31d803500be175c8378372803b0ddc59a81548007198c001400f879e21ea001c3cf0002169c28e85a11362204c4da400180aa198c4318663000201c427f85a70a3a00742b4823d0c1e01c427280250e8e1b0c2d38001003a139c36586730d6a1b6c02c84ff04ae09dc2d485a1115a21143b5800f0b163df444a802b00460aec0298057036602040e481cd03221614356839f000604941894025800201c411e83fb004a228400d842f085a026c193805b0e561afc0184025800201c42d3802480b714fc7ac402589ca0074014853f0a061ca439586e70dfe1afc02d841b0049007604a89668003198c28e806f114600041fd840107fa228400e8075017d000633180710002147c03b860f047a01bc451870309ca19cc35a8063013629a419386550876107c05a88a080ef198c000851f00e2183c11e84e50e8e0fec35b8063013601dc45085511df101de35b823d0c1e13943a38063083a106c37c4025825a01dc09e40018cc601c411e8277004a01e445081471146095c000407980e2009406684e5047a183c28e80071146148c396874707f6100400e80be80eb228c20083fd009a2282012c05900e2139411e85a90c1e168403d802b0d861adc3a383fb004a22841fe806f1145009612b8277003601e4216842f031a1984036809b09c2009448d807514a501ee02c85a90b4e168403d8101108901ee1708a63123e14e40a8407989ca001c00d88a300f2141c193842d08660fec04d86730d6a2a7203cc7210e560f2435f813f01362a7202cc071047a183c02c818f0d761ad439386c11786147c32b802a801f162c31d853915560b540ec80750fe217f42ff85f10826003a03acfbb0a722aac0ec8be90bfe0962038c5a70cc622a4006896680db00cc00d842f0be60e5403e4025804a023a033c025036d018e01287b480b7009415240019302000202cc02504b5015e0128fee80a700947ed405181d20002021c0e7000100fe0718000807b03bc0004035813a0002018c02504b900ae0128280804700941414021800203b4010801b00550086000802100d60234078809300fe14741aa852b0a62008c018803d006a00fc11c8237192e24f4610821703d60314807804319c2333c3f9818304fe039c6584043822a3bbc7428ee70ae23fc201fccd3022a3a7a01ece75022a331a01ac001004601ac04680f1012600841aa807f0a5601d46748cef0b92259a019c0ed000100c6000806b011a03c4010809306aa008c775807719d5008e0358093011a22ec010c00100d602340788093006600842fc85fb0eae1e3402b853101421e0c01886d280430154000803d004200cc035808d012e034c248881f09b21b1403d82f501460fb41b884cf087a022c02c912d0b3a021c0ab402181a60004035808d004203c4049807f004604ac01a403d80d601fc38f90588067000400d80ed005702dc2174027800200cc013904712ce001c03d8055047201a42958093034e00f4359905315d6426401587f11c9a393c723865b1f3600d201ec001004e00cc034807b000e1e3c041809d003610b4219860101da027c06140338002009c823801b00aa02bc046802d072a033c2198aeb01da00ac029402d8002006c1cd87ea804f000400d905919e202c2012c2a10001005616a8baa800b205c42f400181c2001400a8027004a019c01e803f0002035407e80d100f216544a1400180ce0094013803f00c600f400a8011005a01442f785f1000202b401940018a7e02f4021856901d6139400080790f0e00ce034803280031c7c2ca90f90922021485b815305be042c0da814b0001010e006812a807f005403380050022036c8108303007e003411c80431a963ec2021c00500ce00fc00689670086036c02d802d2042009c02b80fb001a259c00a8239039604ec748403f800a019c06d8025002a0c0c05d803e80b7009c06f403f804e395402b89391ca1005601e801512c202e401f802c802b258403687f1004a009c00a806300b6003405c802d00e20144075853f003617d40198f1f153602b401483fd17b62474401888c80db1fc40128027002a018c070898f00da24f400680b901d601a449c8033015a00a4769406d87de01b44b04079913e219c151887e805f006c2174015804e00bc05c80f501ca2f6c063801500ca24f406e80911e3e263c66c80751d1d005607b80c701ca00bc0708027002a02e401380dd132a053c4c78e8f00f2389207bc0c7004e03945ed82d501f20b2a063c02701ca2f6c07a87f105220bd406382ce81cb03d4070802701fe032c1bc80e5004a03dc38f82fe81ff03d401780e507da02e449e8025005a42dc17b84df15d61364147864d092603dc5bd811681f317d40284015802a0de207ac02d073200ba072c0e5005f038407a802f06063e6c028802d0be219dc2b4402f804e00ba07ac0e1000a036e01380da80b7038401e802700b500ce01988a081d722a443782a31111039605c905881b7036c08240df81be038604b805081bf4164017c02d0172001401780db81f6036c02b811519b5036e762812919bd03660598612817f1e3c5ec80be81ab035407e406380c6228a06ac11912cd034e0539058809701bc02540cf87da) (ReplayFast.packedGroup 4 0x2ac3318074800f001c008800900de050a004c0cd00520044004872300b50026000861709ca1cb42904007800a08f40a3400580e6218a001c05d001201ac00180051791000e0098003007a00ba001c0030012012a001c017002600240018007003601f421685ad085e02642fa8337164e018403287f102e6002c0448bab13a6002403e809900ca17d40018015004d005e00380190012001c1d1800700120412009c0a900130024016801c8013006c00f83cf00aa00d400180070042029401380c100820024009801704a2013c0ea815b04b20324011915b0099008e0598b0100da03ca010c021014e01a2010c01b003e15a40108bc920b1007e001863f001a009c37b8046803b006c01e8f9b0865000e1e78003000b0084019801b003a10ca001c003098a001c00284dd00890016024800380060084002848f019e1362002c0030042001400ec06d00d1001600d80210866036406540039792291a000c51d000600ac2d085a70b5200041e78031000a00e402885691746162c00e85810b0a175c2ff84f9023e085c0118fbd020600ec0fd9075008600fc26f84531406048c4c78e2b0fdd00161e780030002169c01285a10a3a169c2d4800100060f3c0188069003e00dc00280518cc626c2002c0551746162c00e85810b0a175c2ff84f9023e)) (q (ReplayFast.packedGroup 1 0x3a000c011000e00144b080ab0002002400583fd0285002e03386630f921c7c77c40098662198c44f85a31df1000627280090002185c11e8ae68013) (ReplayFast.packedGroup 0 0x2a807312c2029c455800112c2004400690388003000c00880010cc6))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25570 : (runProg 6 (evenMask 217) (s25570,get4 s25570 0) p25570).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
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
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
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
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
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
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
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
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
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
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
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
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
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
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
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
  have Z1613 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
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
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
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
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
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
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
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
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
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
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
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
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2464 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2471 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2473 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2474 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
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
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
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
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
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
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2895 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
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
  have Z3090 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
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
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4156 := (m.poolC true [19, 42] [4] 0 1 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4588 := (m.poolC true [41, 62] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 62] [4] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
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
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [57] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [12, 43] [57] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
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
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 54] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [36, 39, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h8 h20 h23 h64 h76 h84 h96 h99 h104 h108 h127
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u5 := (R u8 (R u7 Z302 7) 8)
  have u3 := (R u8 (R u7 Z303 7) 8)
  have u15 := (R u8 (R u7 Z304 7) 8)
  have u39 := (R u8 (R u7 Z306 7) 8)
  have u72 := (R u8 Z334 8)
  have u12 := (R u76 Z546 76)
  have u35 := (R u99 Z1765 99)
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
  have good : Claims4 f s25570 := ⟨⟨⟨⟨⟨⟨(R u1 Z17 1),Z4977,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1113,Z5537,Z1113,Z1113⟩,⟨(R u57 Z2095 57),Z6392,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z2963 121),Z7351,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z5092 u20 20) u84 84),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1363,Z5678,Z1363,Z1363⟩,⟨Z2345,(R Z6690 u108 108),Z2345,Z2345⟩,⟨Z3422,(R Z7648 u108 108),Z3422,Z3422⟩⟩,⟨⟨(R (R Z620 u5 5) u15 15),(R (R Z5185 u20 20) u84 84),(R (R Z620 u5 5) u15 15),(R (R Z620 u5 5) u15 15)⟩,⟨Z1612,(R Z5859 u127 127),Z1612,Z1612⟩,⟨Z2576,Z6888,Z2576,Z2576⟩,⟨Z3715,(R (R Z7845 u104 104) u108 108),Z3715,Z3715⟩⟩,⟨⟨(R u65 Z849 65),(R Z5402 u127 127),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1831,Z6118,Z1831,Z1831⟩,⟨Z2766,(R Z7124 u108 108),Z2766,Z2766⟩,Z4340⟩⟩,⟨⟨⟨(R u1 Z44 1),Z5010,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u71 Z1169 71),(R Z5580 u127 127),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R (R Z2157 u46 46) u58 58),Z6460,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨(R u121 Z3058 121),Z7442,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R Z462 u12 12),(R (R (R Z5117 u20 20) u84 84) u96 96),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨Z1394,Z5738,Z1394,Z1394⟩,⟨Z2404,(R Z6726 u104 104),Z2404,Z2404⟩,⟨Z3501,(R Z7708 u108 108),Z3501,Z3501⟩⟩,⟨⟨Z654,(R Z5245 u96 96),Z654,Z654⟩,⟨(R u99 (R u65 Z1701 65) 99),Z5970,(R u99 (R u65 Z1701 65) 99),(R u99 (R u65 Z1701 65) 99)⟩,⟨(R Z2634 u35 35),Z6922,(R Z2634 u35 35),(R Z2634 u35 35)⟩,Z3775⟩,⟨⟨Z909,Z5428,Z909,Z909⟩,⟨Z1879,Z6182,Z1879,Z1879⟩,⟨Z2825,(R Z7198 u108 108),Z2825,Z2825⟩,(R (R Z4468 u96 96) u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z5057 u20 20) u84 84),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u57 Z1248 57),(R (R Z5616 u96 96) u127 127),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u99 Z2233 99),Z6532,(R u99 Z2233 99),(R u99 Z2233 99)⟩,⟨(R u126 Z3197 126),(R Z7507 u104 104),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R (R (R Z514 u3 3) u12 12) u15 15),(R (R (R Z5137 u20 20) u84 84) u127 127),(R (R (R Z514 u3 3) u12 12) u15 15),(R (R (R Z514 u3 3) u12 12) u15 15)⟩,⟨Z1479,Z5772,Z1479,Z1479⟩,⟨(R Z2452 u127 127),Z6795,(R Z2452 u127 127),(R Z2452 u127 127)⟩,⟨Z3572,Z7742,Z3572,Z3572⟩⟩,⟨⟨Z699,Z5313,Z699,Z699⟩,⟨Z1749,(R Z6010 u104 104),Z1749,Z1749⟩,⟨Z2667,Z6991,Z2667,Z2667⟩,Z3824⟩,⟨⟨(R (R Z964 u67 67) u84 84),Z5456,(R (R Z964 u67 67) u84 84),(R (R Z964 u67 67) u84 84)⟩,⟨Z1923,Z6248,Z1923,Z1923⟩,⟨(R Z2877 u127 127),Z7246,(R Z2877 u127 127),(R Z2877 u127 127)⟩,(R Z4732 u127 127)⟩⟩,⟨⟨⟨(R u71 Z326 71),(R (R Z5074 u20 20) u84 84),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R (R Z1314 u30 30) u58 58),(R Z5645 u96 96),(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,⟨(R Z2268 u12 12),(R Z6588 u108 108),(R Z2268 u12 12),(R Z2268 u12 12)⟩,⟨(R u64 (R u62 Z3267 62) 64),Z7578,(R u64 (R u62 Z3267 62) 64),(R u64 (R u62 Z3267 62) 64)⟩⟩,⟨⟨(R u76 Z574 76),(R (R Z5163 u20 20) u84 84),(R u76 Z574 76),(R u76 Z574 76)⟩,⟨Z1553,Z5826,Z1553,Z1553⟩,⟨(R (R (R Z2506 u104 104) u108 108) u128 128),Z6848,(R (R (R Z2506 u104 104) u108 108) u128 128),(R (R (R Z2506 u104 104) u108 108) u128 128)⟩,⟨Z3635,(R Z7793 u108 108),Z3635,Z3635⟩⟩,⟨⟨Z754,(R Z5350 u96 96),Z754,Z754⟩,⟨(R u99 Z1793 99),Z6050,(R u99 Z1793 99),(R u99 Z1793 99)⟩,⟨Z2703,Z7036,Z2703,Z2703⟩,Z4116⟩,⟨⟨Z1070,Z5503,Z1070,Z1070⟩,⟨(R Z1974 u104 104),Z6316,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u57 Z2947 57),(R (R Z7283 u104 104) u108 108),(R u57 Z2947 57),(R u57 Z2947 57)⟩,Z4937⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4983 u96 96),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1121,(R Z5550 u127 127),Z1121,Z1121⟩,⟨(R u121 Z2115 121),Z6412,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z7365 u104 104),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z5096 u20 20) u84 84),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1372,Z5696,Z1372,Z1372⟩,⟨(R u126 Z2380 126),Z6704,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3428,(R (R Z7678 u104 104) u108 108),Z3428,Z3428⟩⟩,⟨⟨Z632,(R (R (R Z5189 u20 20) u84 84) u127 127),Z632,Z632⟩,⟨(R u64 Z1616 64),(R Z5867 u127 127),(R u64 Z1616 64),(R u64 Z1616 64)⟩,⟨(R (R Z2586 u54 54) u58 58),Z6892,(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,⟨Z3729,(R Z7850 u108 108),Z3729,Z3729⟩⟩,⟨⟨(R u65 Z856 65),(R Z5414 u127 127),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1835,Z6130,Z1835,Z1835⟩,⟨Z2771,Z7146,Z2771,Z2771⟩,(R Z4372 u96 96)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z5022,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u71 Z1175 71),(R Z5588 u96 96),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2171,Z6484,Z2171,Z2171⟩,⟨Z3071,Z7452,Z3071,Z3071⟩⟩,⟨⟨(R u76 Z470 76),(R (R (R Z5121 u20 20) u84 84) u96 96),(R u76 Z470 76),(R u76 Z470 76)⟩,⟨Z1407,Z5745,Z1407,Z1407⟩,⟨(R (R Z2426 u15 15) u39 39),Z6739,(R (R Z2426 u15 15) u39 39),(R (R Z2426 u15 15) u39 39)⟩,⟨Z3517,(R Z7725 u104 104),Z3517,Z3517⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),Z5275,(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨Z1715,Z5980,Z1715,Z1715⟩,⟨Z2644,Z6936,Z2644,Z2644⟩,Z3782⟩,⟨⟨(R Z913 u84 84),(R Z5433 u96 96),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1899,Z6194,Z1899,Z1899⟩,⟨Z2836,(R Z7223 u108 108),Z2836,Z2836⟩,Z4528⟩⟩,⟨⟨⟨(R u8 Z259 8),(R (R Z5062 u20 20) u84 84),(R u8 Z259 8),(R u8 Z259 8)⟩,⟨(R u121 Z1271 121),(R Z5625 u96 96),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2244,Z6548,Z2244,Z2244⟩,⟨(R u126 Z3205 126),(R Z7517 u104 104),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R (R Z519 u3 3) u15 15),(R (R Z5146 u20 20) u84 84),(R (R Z519 u3 3) u15 15),(R (R Z519 u3 3) u15 15)⟩,⟨Z1495,(R Z5782 u127 127),Z1495,Z1495⟩,⟨Z2461,(R Z6813 u104 104),Z2461,Z2461⟩,⟨Z3589,(R (R Z7759 u104 104) u108 108),Z3589,Z3589⟩⟩,⟨⟨Z703,(R Z5326 u127 127),Z703,Z703⟩,⟨Z1753,Z6018,Z1753,Z1753⟩,⟨Z2672,(R Z6996 u104 104),Z2672,Z2672⟩,Z3837⟩,⟨⟨Z1023,Z5471,Z1023,Z1023⟩,⟨Z1931,Z6272,Z1931,Z1931⟩,⟨Z2888,Z7255,Z2888,Z2888⟩,(R (R (R Z4908 u20 20) u84 84) u96 96)⟩⟩,⟨⟨⟨(R (R u71 (R Z333 u67 67) 71) u72 72),(R (R Z5078 u20 20) u84 84),(R (R u71 (R Z333 u67 67) 71) u72 72),(R (R u71 (R Z333 u67 67) 71) u72 72)⟩,⟨Z1328,(R Z5650 u96 96),Z1328,Z1328⟩,⟨(R (R Z2318 u46 46) u61 61),(R Z6610 u104 104),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨(R u64 (R u62 Z3277 62) 64),(R Z7592 u104 104),(R u64 (R u62 Z3277 62) 64),(R u64 (R u62 Z3277 62) 64)⟩⟩,⟨⟨(R u76 Z580 76),(R (R (R Z5171 u20 20) u84 84) u127 127),(R u76 Z580 76),(R u76 Z580 76)⟩,⟨Z1566,(R Z5837 u127 127),Z1566,Z1566⟩,⟨(R u57 Z2518 57),(R Z6858 u104 104),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3663,(R Z7804 u108 108),Z3663,Z3663⟩⟩,⟨⟨Z788,Z5357,Z788,Z788⟩,⟨(R u99 Z1799 99),Z6068,(R u99 Z1799 99),(R u99 Z1799 99)⟩,⟨(R Z2715 u84 84),(R Z7048 u104 104),(R Z2715 u84 84),(R Z2715 u84 84)⟩,(R (R Z4132 u20 20) u84 84)⟩,⟨⟨Z1075,(R Z5509 u96 96),Z1075,Z1075⟩,⟨(R u71 Z2018 71),(R Z6332 u104 104),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u121 Z2951 121),(R Z7289 u108 108),(R u121 Z2951 121),(R u121 Z2951 121)⟩,Z4952⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4988 u96 96),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1126,Z5559,Z1126,Z1126⟩,⟨(R u121 Z2123 121),(R Z6434 u108 108),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z3030 57),(R Z7394 u108 108),(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z5100 u20 20) u84 84),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1379,(R Z5707 u127 127),Z1379,Z1379⟩,⟨(R u126 Z2388 126),Z6713,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3451,Z7689,Z3451,Z3451⟩⟩,⟨⟨Z644,Z5206,Z644,Z644⟩,⟨(R u1 Z1666 1),(R Z5872 u127 127),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2602,(R Z6897 u108 108),Z2602,Z2602⟩,Z3738⟩,⟨⟨Z884,Z5419,Z884,Z884⟩,⟨(R Z1839 u35 35),(R Z6150 u104 104),(R Z1839 u35 35),(R Z1839 u35 35)⟩,⟨(R u126 Z2807 126),(R Z7166 u104 104),(R u126 Z2807 126),(R u126 Z2807 126)⟩,Z4408⟩⟩,⟨⟨⟨(R u65 Z68 65),Z5045,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R Z1204 u20 20) u23 23),(R (R Z5597 u96 96) u127 127),(R (R Z1204 u20 20) u23 23),(R (R Z1204 u20 20) u23 23)⟩,⟨(R Z2186 u108 108),Z6500,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z3106,(R Z7463 u104 104),Z3106,Z3106⟩⟩,⟨⟨(R u76 Z478 76),(R (R (R Z5125 u20 20) u84 84) u96 96),(R u76 Z478 76),(R u76 Z478 76)⟩,⟨(R u76 Z1430 76),Z5750,(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨Z2432,Z6756,Z2432,Z2432⟩,⟨Z3531,Z7730,Z3531,Z3531⟩⟩,⟨⟨Z680,(R Z5297 u127 127),Z680,Z680⟩,⟨Z1729,Z5988,Z1729,Z1729⟩,⟨(R u99 Z2649 99),Z6949,(R u99 Z2649 99),(R u99 Z2649 99)⟩,Z3800⟩,⟨⟨Z917,(R Z5438 u96 96),Z917,Z917⟩,⟨Z1905,(R Z6214 u104 104),Z1905,Z1905⟩,⟨Z2854,Z7236,Z2854,Z2854⟩,Z4644⟩⟩,⟨⟨⟨Z293,(R (R Z5066 u20 20) u84 84),Z293,Z293⟩,⟨(R u121 Z1279 121),(R Z5633 u96 96),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2250,Z6558,Z2250,Z2250⟩,⟨(R u126 Z3209 126),Z7523,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u76 Z525 76),(R (R Z5151 u20 20) u84 84),(R u76 Z525 76),(R u76 Z525 76)⟩,⟨Z1499,Z5786,Z1499,Z1499⟩,⟨Z2472,(R Z6825 u108 108),Z2472,Z2472⟩,⟨Z3608,(R Z7771 u104 104),Z3608,Z3608⟩⟩,⟨⟨(R u71 Z739 71),Z5338,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1757,Z6028,Z1757,Z1757⟩,⟨Z2683,(R Z7005 u108 108),Z2683,Z2683⟩,Z3861⟩,⟨⟨Z1051,Z5483,Z1051,Z1051⟩,⟨Z1955,Z6288,Z1955,Z1955⟩,⟨Z2911,(R Z7261 u108 108),Z2911,Z2911⟩,(R (R Z4914 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u8 (R u7 Z338 7) 8),(R (R Z5083 u20 20) u84 84),(R u8 (R u7 Z338 7) 8),(R u8 (R u7 Z338 7) 8)⟩,⟨Z1338,Z5657,Z1338,Z1338⟩,⟨Z2325,(R Z6656 u104 104),Z2325,Z2325⟩,⟨Z3317,(R Z7601 u108 108),Z3317,Z3317⟩⟩,⟨⟨(R u76 Z589 76),(R (R Z5176 u20 20) u84 84),(R u76 Z589 76),(R u76 Z589 76)⟩,⟨Z1591,(R Z5846 u127 127),Z1591,Z1591⟩,⟨(R u121 Z2542 121),(R Z6869 u104 104),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3677,(R Z7813 u108 108),Z3677,Z3677⟩⟩,⟨⟨Z811,Z5380,Z811,Z811⟩,⟨(R u99 (R Z1813 u67 67) 99),Z6092,(R u99 (R Z1813 u67 67) 99),(R u99 (R Z1813 u67 67) 99)⟩,⟨Z2735,Z7059,Z2735,Z2735⟩,(R (R (R Z4188 u20 20) u84 84) u127 127)⟩,⟨⟨Z1082,(R Z5513 u96 96),Z1082,Z1082⟩,⟨(R u71 Z2023 71),Z6342,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u121 Z2955 121),Z7298,(R u121 Z2955 121),(R u121 Z2955 121)⟩,Z4962⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u67 67),Z4996,(R (R u65 Z34 65) u67 67),(R (R u65 Z34 65) u67 67)⟩,⟨(R u71 Z1161 71),(R Z5571 u127 127),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2136,Z6448,Z2136,Z2136⟩,⟨(R u57 Z3034 57),Z7413,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z436,(R (R Z5113 u20 20) u84 84),Z436,Z436⟩,⟨Z1390,(R Z5731 u127 127),Z1390,Z1390⟩,⟨(R u126 Z2394 126),Z6719,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3488,Z7695,Z3488,Z3488⟩⟩,⟨⟨Z650,Z5231,Z650,Z650⟩,⟨(R u65 Z1694 65),Z5962,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2611,Z6909,Z2611,Z2611⟩,Z3755⟩,⟨⟨Z897,Z5423,Z897,Z897⟩,⟨(R u99 Z1854 99),Z6172,(R u99 Z1854 99),(R u99 Z1854 99)⟩,⟨(R u126 Z2815 126),(R Z7183 u104 104),(R u126 Z2815 126),(R u126 Z2815 126)⟩,(R Z4432 u96 96)⟩⟩,⟨⟨⟨Z141,(R Z5053 u127 127),Z141,Z141⟩,⟨(R (R (R Z1234 u72 72) u84 84) u96 96),(R (R Z5607 u96 96) u127 127),(R (R (R Z1234 u72 72) u84 84) u96 96),(R (R (R Z1234 u72 72) u84 84) u96 96)⟩,⟨Z2196,(R Z6516 u104 104),Z2196,Z2196⟩,⟨(R (R Z3123 u108 108) u128 128),(R Z7485 u108 108),(R (R Z3123 u108 108) u128 128),(R (R Z3123 u108 108) u128 128)⟩⟩,⟨⟨(R u76 Z482 76),(R (R Z5131 u20 20) u84 84),(R u76 Z482 76),(R u76 Z482 76)⟩,⟨Z1461,Z5759,Z1461,Z1461⟩,⟨(R Z2448 u127 127),(R Z6774 u104 104),(R Z2448 u127 127),(R Z2448 u127 127)⟩,⟨Z3566,(R Z7736 u104 104),Z3566,Z3566⟩⟩,⟨⟨Z689,Z5304,Z689,Z689⟩,⟨Z1741,Z5998,Z1741,Z1741⟩,⟨(R u99 Z2658 99),(R Z6978 u108 108),(R u99 Z2658 99),(R u99 Z2658 99)⟩,Z3808⟩,⟨⟨(R (R (R Z942 u3 3) u20 20) u23 23),(R (R Z5442 u96 96) u127 127),(R (R (R Z942 u3 3) u20 20) u23 23),(R (R (R Z942 u3 3) u20 20) u23 23)⟩,⟨Z1919,Z6226,Z1919,Z1919⟩,⟨Z2863,Z7242,Z2863,Z2863⟩,Z4704⟩⟩,⟨⟨⟨(R Z297 u72 72),(R (R Z5070 u20 20) u84 84),(R Z297 u72 72),(R Z297 u72 72)⟩,⟨Z1302,(R (R Z5637 u96 96) u127 127),Z1302,Z1302⟩,⟨Z2259,Z6572,Z2259,Z2259⟩,⟨(R u64 Z3221 64),Z7540,(R u64 Z3221 64),(R u64 Z3221 64)⟩⟩,⟨⟨Z535,(R (R (R Z5156 u20 20) u84 84) u127 127),Z535,Z535⟩,⟨(R u126 Z1544 126),(R Z5801 u127 127),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R (R (R Z2501 u104 104) u108 108) u128 128),Z6839,(R (R (R Z2501 u104 104) u108 108) u128 128),(R (R (R Z2501 u104 104) u108 108) u128 128)⟩,⟨Z3620,(R (R Z7787 u104 104) u108 108),Z3620,Z3620⟩⟩,⟨⟨(R u71 Z746 71),(R Z5344 u96 96),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1761,Z6040,Z1761,Z1761⟩,⟨Z2695,(R Z7029 u104 104),Z2695,Z2695⟩,Z3881⟩,⟨⟨Z1058,Z5492,Z1058,Z1058⟩,⟨Z1968,Z6304,Z1968,Z1968⟩,⟨(R (R Z2929 u104 104) u128 128),(R Z7267 u104 104),(R (R Z2929 u104 104) u128 128),(R (R Z2929 u104 104) u128 128)⟩,(R (R (R Z4920 u20 20) u84 84) u127 127)⟩⟩,⟨⟨⟨(R u8 (R u7 Z342 7) 8),(R (R Z5088 u20 20) u84 84),(R u8 (R u7 Z342 7) 8),(R u8 (R u7 Z342 7) 8)⟩,⟨Z1346,Z5666,Z1346,Z1346⟩,⟨Z2334,(R (R Z6674 u104 104) u108 108),Z2334,Z2334⟩,⟨Z3412,(R (R Z7623 u104 104) u108 108),Z3412,Z3412⟩⟩,⟨⟨(R (R u76 Z597 76) u108 108),(R (R Z5181 u20 20) u84 84),(R (R u76 Z597 76) u108 108),(R (R u76 Z597 76) u108 108)⟩,⟨(R (R Z1603 u96 96) u127 127),Z5850,(R (R Z1603 u96 96) u127 127),(R (R Z1603 u96 96) u127 127)⟩,⟨(R u121 Z2550 121),Z6884,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3708,(R Z7837 u108 108),Z3708,Z3708⟩⟩,⟨⟨(R u65 Z840 65),Z5395,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u99 (R Z1817 u67 67) 99),Z6108,(R u99 (R Z1817 u67 67) 99),(R u99 (R Z1817 u67 67) 99)⟩,⟨(R (R Z2744 u54 54) u61 61),Z7073,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,(R Z4312 u127 127)⟩,⟨⟨Z1104,(R Z5518 u96 96),Z1104,Z1104⟩,⟨(R Z2051 u39 39),Z6362,(R Z2051 u39 39),(R Z2051 u39 39)⟩,⟨(R u121 Z2959 121),Z7324,(R u121 Z2959 121),(R u121 Z2959 121)⟩,Z4968⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u5 5),(R Z4978 u127 127),(R (R (R u1 Z18 1) u3 3) u5 5),(R (R (R u1 Z18 1) u3 3) u5 5)⟩,⟨Z1114,Z5538,Z1114,Z1114⟩,⟨(R u57 Z2100 57),Z6404,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u121 Z2964 121),Z7353,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z5093 u20 20) u84 84),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1364,Z5685,Z1364,Z1364⟩,⟨Z2346,(R Z6694 u108 108),Z2346,Z2346⟩,⟨Z3424,(R Z7656 u108 108),Z3424,Z3424⟩⟩,⟨⟨(R (R Z621 u5 5) u15 15),(R (R (R Z5186 u20 20) u84 84) u127 127),(R (R Z621 u5 5) u15 15),(R (R Z621 u5 5) u15 15)⟩,⟨(R u64 Z1613 64),Z5860,(R u64 Z1613 64),(R u64 Z1613 64)⟩,⟨(R (R Z2581 u54 54) u58 58),Z6889,(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,⟨Z3718,(R Z7846 u104 104),Z3718,Z3718⟩⟩,⟨⟨(R u65 Z851 65),Z5406,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1832,Z6122,Z1832,Z1832⟩,⟨Z2767,(R Z7133 u108 108),Z2767,Z2767⟩,Z4356⟩⟩,⟨⟨⟨(R u1 Z45 1),Z5012,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u71 Z1171 71),Z5581,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R (R Z2159 u46 46) u58 58),Z6472,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨(R u121 Z3059 121),Z7443,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R Z464 u12 12),(R (R (R Z5118 u20 20) u84 84) u96 96),(R Z464 u12 12),(R Z464 u12 12)⟩,⟨Z1395,Z5740,Z1395,Z1395⟩,⟨Z2407,Z6729,Z2407,Z2407⟩,⟨Z3503,Z7710,Z3503,Z3503⟩⟩,⟨⟨Z657,(R (R Z5246 u96 96) u127 127),Z657,Z657⟩,⟨(R u65 Z1703 65),Z5972,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2637 u35 35),Z6923,(R Z2637 u35 35),(R Z2637 u35 35)⟩,Z3776⟩,⟨⟨Z910,Z5429,Z910,Z910⟩,⟨Z1888,Z6184,Z1888,Z1888⟩,⟨Z2826,Z7200,Z2826,Z2826⟩,Z4472⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z5058 u20 20) u84 84),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u121 Z1265 121),(R Z5618 u96 96),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u99 Z2235 99),Z6534,(R u99 Z2235 99),(R u99 Z2235 99)⟩,⟨(R u126 Z3198 126),(R Z7508 u108 108),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R (R (R Z515 u3 3) u12 12) u15 15),(R (R Z5138 u20 20) u84 84),(R (R (R Z515 u3 3) u12 12) u15 15),(R (R (R Z515 u3 3) u12 12) u15 15)⟩,⟨Z1481,(R Z5773 u127 127),Z1481,Z1481⟩,⟨(R Z2453 u127 127),Z6796,(R Z2453 u127 127),(R Z2453 u127 127)⟩,⟨Z3574,(R Z7743 u104 104),Z3574,Z3574⟩⟩,⟨⟨Z700,(R Z5314 u96 96),Z700,Z700⟩,⟨Z1750,(R Z6012 u104 104),Z1750,Z1750⟩,⟨Z2668,Z6992,Z2668,Z2668⟩,Z3830⟩,⟨⟨(R (R Z966 u67 67) u84 84),Z5459,(R (R Z966 u67 67) u84 84),(R (R Z966 u67 67) u84 84)⟩,⟨Z1924,Z6252,Z1924,Z1924⟩,⟨Z2878,Z7247,Z2878,Z2878⟩,(R (R Z4904 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u71 Z330 71),(R (R (R Z5075 u20 20) u84 84) u96 96),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1317,(R Z5647 u96 96),Z1317,Z1317⟩,⟨Z2295,Z6592,Z2295,Z2295⟩,⟨(R u64 (R u62 Z3268 62) 64),(R Z7584 u108 108),(R u64 (R u62 Z3268 62) 64),(R u64 (R u62 Z3268 62) 64)⟩⟩,⟨⟨(R u76 Z575 76),(R (R (R Z5164 u20 20) u84 84) u127 127),(R u76 Z575 76),(R u76 Z575 76)⟩,⟨Z1554,Z5829,Z1554,Z1554⟩,⟨Z2507,(R Z6852 u108 108),Z2507,Z2507⟩,⟨Z3637,Z7795,Z3637,Z3637⟩⟩,⟨⟨Z758,(R (R Z5351 u96 96) u127 127),Z758,Z758⟩,⟨(R u99 Z1794 99),Z6052,(R u99 Z1794 99),(R u99 Z1794 99)⟩,⟨Z2704,Z7038,Z2704,Z2704⟩,(R Z4120 u127 127)⟩,⟨⟨Z1072,(R Z5505 u127 127),Z1072,Z1072⟩,⟨Z1975,Z6318,Z1975,Z1975⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z7284 u104 104),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,(R Z4939 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4984 u96 96),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1123,Z5551,Z1123,Z1123⟩,⟨(R u121 Z2117 121),Z6416,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u126 (R u121 Z2998 121) 126),(R Z7366 u108 108),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z5097 u20 20) u84 84),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1375,Z5700,Z1375,Z1375⟩,⟨(R u126 Z2382 126),Z6708,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3430,(R Z7683 u108 108),Z3430,Z3430⟩⟩,⟨⟨Z635,(R (R Z5190 u20 20) u84 84),Z635,Z635⟩,⟨Z1623,(R Z5868 u127 127),Z1623,Z1623⟩,⟨Z2590,Z6893,Z2590,Z2590⟩,⟨Z3732,(R Z7851 u108 108),Z3732,Z3732⟩⟩,⟨⟨Z859,Z5415,Z859,Z859⟩,⟨Z1836,Z6134,Z1836,Z1836⟩,⟨(R u126 Z2800 126),(R Z7147 u104 104),(R u126 Z2800 126),(R u126 Z2800 126)⟩,Z4380⟩⟩,⟨⟨⟨(R u65 Z65 65),Z5027,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1177,(R Z5591 u96 96),Z1177,Z1177⟩,⟨Z2180,Z6492,Z2180,Z2180⟩,⟨(R u64 Z3089 64),(R Z7456 u104 104),(R u64 Z3089 64),(R u64 Z3089 64)⟩⟩,⟨⟨Z472,(R (R (R Z5122 u20 20) u84 84) u96 96),Z472,Z472⟩,⟨(R (R Z1419 u12 12) u20 20),(R Z5746 u127 127),(R (R Z1419 u12 12) u20 20),(R (R Z1419 u12 12) u20 20)⟩,⟨Z2428,(R Z6744 u108 108),Z2428,Z2428⟩,⟨Z3519,(R Z7726 u104 104),Z3519,Z3519⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z5292,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1723,Z5982,Z1723,Z1723⟩,⟨(R u99 Z2645 99),Z6937,(R u99 Z2645 99),(R u99 Z2645 99)⟩,Z3783⟩,⟨⟨(R Z914 u84 84),(R Z5434 u96 96),(R Z914 u84 84),(R Z914 u84 84)⟩,⟨Z1900,Z6196,Z1900,Z1900⟩,⟨(R (R Z2849 u23 23) u39 39),Z7225,(R (R Z2849 u23 23) u39 39),(R (R Z2849 u23 23) u39 39)⟩,Z4548⟩⟩,⟨⟨⟨Z267,(R (R Z5063 u20 20) u84 84),Z267,Z267⟩,⟨(R u121 Z1274 121),(R Z5630 u96 96),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2245,(R Z6550 u104 104),Z2245,Z2245⟩,⟨(R u126 Z3206 126),(R Z7518 u108 108),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u76 Z520 76),(R (R (R Z5147 u20 20) u84 84) u127 127),(R u76 Z520 76),(R u76 Z520 76)⟩,⟨Z1496,Z5783,Z1496,Z1496⟩,⟨Z2463,(R Z6814 u108 108),Z2463,Z2463⟩,⟨Z3593,(R Z7761 u104 104),Z3593,Z3593⟩⟩,⟨⟨Z704,(R Z5327 u96 96),Z704,Z704⟩,⟨Z1754,Z6020,Z1754,Z1754⟩,⟨Z2677,(R Z6997 u108 108),Z2677,Z2677⟩,Z3839⟩,⟨⟨(R (R Z1044 u5 5) u23 23),(R Z5472 u127 127),(R (R Z1044 u5 5) u23 23),(R (R Z1044 u5 5) u23 23)⟩,⟨Z1937,(R Z6276 u104 104),Z1937,Z1937⟩,⟨(R u64 Z2895 64),Z7256,(R u64 Z2895 64),(R u64 Z2895 64)⟩,(R (R Z4909 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u8 (R u7 Z335 7) 8),(R (R Z5079 u20 20) u84 84),(R u8 (R u7 Z335 7) 8),(R u8 (R u7 Z335 7) 8)⟩,⟨Z1331,(R (R Z5651 u96 96) u127 127),Z1331,Z1331⟩,⟨(R (R Z2319 u46 46) u61 61),(R Z6614 u108 108),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨(R u64 (R u62 Z3278 62) 64),(R Z7593 u108 108),(R u64 (R u62 Z3278 62) 64),(R u64 (R u62 Z3278 62) 64)⟩⟩,⟨⟨(R u76 Z583 76),(R (R Z5172 u20 20) u84 84),(R u76 Z583 76),(R u76 Z583 76)⟩,⟨(R (R Z1574 u15 15) u23 23),Z5839,(R (R Z1574 u15 15) u23 23),(R (R Z1574 u15 15) u23 23)⟩,⟨(R u121 Z2535 121),(R Z6859 u108 108),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3665,(R (R Z7808 u104 104) u108 108),Z3665,Z3665⟩⟩,⟨⟨(R u76 Z791 76),Z5361,(R u76 Z791 76),(R u76 Z791 76)⟩,⟨(R u99 Z1802 99),Z6080,(R u99 Z1802 99),(R u99 Z1802 99)⟩,⟨(R Z2716 u84 84),Z7052,(R Z2716 u84 84),(R Z2716 u84 84)⟩,(R (R (R Z4140 u20 20) u84 84) u96 96)⟩,⟨⟨Z1076,(R Z5510 u96 96),Z1076,Z1076⟩,⟨(R u71 Z2019 71),(R Z6334 u108 108),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z2952 121),Z7291,(R u121 Z2952 121),(R u121 Z2952 121)⟩,(R Z4953 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4989 u96 96),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1127,Z5562,Z1127,Z1127⟩,⟨(R u121 Z2125 121),Z6438,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z3031 57),Z7397,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u65 Z428 65),(R (R (R Z5101 u20 20) u84 84) u127 127),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1384,Z5715,Z1384,Z1384⟩,⟨(R u126 Z2390 126),Z6715,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3454,(R Z7692 u104 104),Z3454,Z3454⟩⟩,⟨⟨Z646,(R Z5222 u96 96),Z646,Z646⟩,⟨(R Z1680 u35 35),Z5954,(R Z1680 u35 35),(R Z1680 u35 35)⟩,⟨Z2607,Z6898,Z2607,Z2607⟩,Z3739⟩,⟨⟨(R Z885 u20 20),Z5420,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R Z1842 u35 35),(R Z6154 u108 108),(R Z1842 u35 35),(R Z1842 u35 35)⟩,⟨(R u126 Z2809 126),Z7172,(R u126 Z2809 126),(R u126 Z2809 126)⟩,Z4416⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z5046 u127 127),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1212,(R Z5601 u96 96),Z1212,Z1212⟩,⟨(R Z2188 u108 108),Z6502,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R (R Z3118 u108 108) u128 128),(R Z7481 u104 104),(R (R Z3118 u108 108) u128 128),(R (R Z3118 u108 108) u128 128)⟩⟩,⟨⟨(R u76 Z479 76),(R (R (R (R Z5126 u20 20) u84 84) u96 96) u127 127),(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R u76 Z1436 76),(R Z5752 u127 127),(R u76 Z1436 76),(R u76 Z1436 76)⟩,⟨Z2434,(R Z6760 u108 108),Z2434,Z2434⟩,⟨Z3550,Z7731,Z3550,Z3550⟩⟩,⟨⟨Z683,Z5301,Z683,Z683⟩,⟨Z1734,Z5990,Z1734,Z1734⟩,⟨(R u99 Z2651 99),(R Z6954 u104 104),(R u99 Z2651 99),(R u99 Z2651 99)⟩,Z3801⟩,⟨⟨Z932,(R Z5439 u96 96),Z932,Z932⟩,⟨Z1908,(R Z6216 u104 104),Z1908,Z1908⟩,⟨Z2855,Z7238,Z2855,Z2855⟩,(R Z4648 u127 127)⟩⟩,⟨⟨⟨(R Z294 u72 72),(R (R Z5067 u20 20) u84 84),(R Z294 u72 72),(R Z294 u72 72)⟩,⟨(R u121 Z1280 121),(R Z5634 u96 96),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2253,Z6560,Z2253,Z2253⟩,⟨(R (R u126 Z3210 126) u128 128),(R Z7526 u104 104),(R (R u126 Z3210 126) u128 128),(R (R u126 Z3210 126) u128 128)⟩⟩,⟨⟨(R u76 Z526 76),(R (R Z5152 u20 20) u84 84),(R u76 Z526 76),(R u76 Z526 76)⟩,⟨(R u126 Z1533 126),(R Z5788 u127 127),(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨(R u64 Z2473 64),Z6831,(R u64 Z2473 64),(R u64 Z2473 64)⟩,⟨Z3609,(R Z7772 u108 108),Z3609,Z3609⟩⟩,⟨⟨(R u71 Z740 71),(R Z5339 u127 127),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1758,Z6030,Z1758,Z1758⟩,⟨(R Z2691 u20 20),(R Z7012 u108 108),(R Z2691 u20 20),(R Z2691 u20 20)⟩,Z3866⟩,⟨⟨Z1053,Z5484,Z1053,Z1053⟩,⟨Z1957,Z6292,Z1957,Z1957⟩,⟨(R (R Z2925 u104 104) u128 128),Z7263,(R (R Z2925 u104 104) u128 128),(R (R Z2925 u104 104) u128 128)⟩,(R (R Z4915 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u8 (R u7 Z339 7) 8),(R (R Z5085 u20 20) u84 84),(R u8 (R u7 Z339 7) 8),(R u8 (R u7 Z339 7) 8)⟩,⟨Z1339,Z5661,Z1339,Z1339⟩,⟨Z2326,Z6664,Z2326,Z2326⟩,⟨Z3321,Z7603,Z3321,Z3321⟩⟩,⟨⟨(R (R u76 Z594 76) u108 108),(R (R (R Z5177 u20 20) u84 84) u127 127),(R (R u76 Z594 76) u108 108),(R (R u76 Z594 76) u108 108)⟩,⟨(R Z1600 u96 96),Z5847,(R Z1600 u96 96),(R Z1600 u96 96)⟩,⟨(R u121 Z2544 121),(R (R Z6874 u104 104) u108 108),(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3679,(R Z7814 u108 108),Z3679,Z3679⟩⟩,⟨⟨(R u1 Z814 1),Z5383,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u99 (R Z1814 u67 67) 99),Z6100,(R u99 (R Z1814 u67 67) 99),(R u99 (R Z1814 u67 67) 99)⟩,⟨(R (R Z2740 u54 54) u61 61),(R Z7063 u104 104),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,Z4248⟩,⟨⟨Z1088,(R Z5514 u96 96),Z1088,Z1088⟩,⟨Z2041,Z6348,Z2041,Z2041⟩,⟨(R u121 Z2956 121),(R Z7302 u104 104),(R u121 Z2956 121),(R u121 Z2956 121)⟩,Z4964⟩⟩⟩,⟨⟨⟨⟨Z35,Z4998,Z35,Z35⟩,⟨(R u71 Z1163 71),Z5575,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2140,Z6452,Z2140,Z2140⟩,⟨(R u121 Z3046 121),Z7424,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z440,(R (R (R Z5114 u20 20) u84 84) u127 127),Z440,Z440⟩,⟨Z1391,Z5734,Z1391,Z1391⟩,⟨Z2396,Z6720,Z2396,Z2396⟩,⟨Z3489,(R Z7701 u108 108),Z3489,Z3489⟩⟩,⟨⟨Z651,(R Z5240 u96 96),Z651,Z651⟩,⟨(R u65 Z1695 65),Z5964,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2612,Z6911,Z2612,Z2612⟩,Z3756⟩,⟨⟨Z899,Z5424,Z899,Z899⟩,⟨Z1860,Z6174,Z1860,Z1860⟩,⟨(R u126 Z2816 126),Z7186,(R u126 Z2816 126),(R u126 Z2816 126)⟩,(R Z4440 u96 96)⟩⟩,⟨⟨⟨(R u76 Z182 76),Z5054,(R u76 Z182 76),(R u76 Z182 76)⟩,⟨Z1235,(R Z5609 u96 96),Z1235,Z1235⟩,⟨(R Z2210 u35 35),(R Z6518 u108 108),(R Z2210 u35 35),(R Z2210 u35 35)⟩,⟨(R u126 (R u121 Z3155 121) 126),Z7487,(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩,⟨⟨Z483,(R (R Z5132 u20 20) u84 84),Z483,Z483⟩,⟨(R (R Z1469 u30 30) u61 61),Z5766,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2449,Z6779,Z2449,Z2449⟩,⟨Z3568,(R Z7737 u108 108),Z3568,Z3568⟩⟩,⟨⟨Z692,Z5307,Z692,Z692⟩,⟨Z1743,Z6000,Z1743,Z1743⟩,⟨(R u99 Z2659 99),(R Z6987 u104 104),(R u99 Z2659 99),(R u99 Z2659 99)⟩,Z3809⟩,⟨⟨(R (R Z943 u3 3) u23 23),Z5444,(R (R Z943 u3 3) u23 23),(R (R Z943 u3 3) u23 23)⟩,⟨Z1920,Z6232,Z1920,Z1920⟩,⟨Z2864,(R Z7243 u104 104),Z2864,Z2864⟩,Z4716⟩⟩,⟨⟨⟨Z298,(R (R Z5071 u20 20) u84 84),Z298,Z298⟩,⟨(R (R Z1310 u30 30) u58 58),(R (R Z5642 u96 96) u127 127),(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,⟨(R Z2264 u12 12),Z6580,(R Z2264 u12 12),(R Z2264 u12 12)⟩,⟨Z3231,Z7554,Z3231,Z3231⟩⟩,⟨⟨Z538,(R (R Z5158 u20 20) u84 84),Z538,Z538⟩,⟨(R u126 Z1545 126),Z5819,(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨(R (R Z2503 u108 108) u128 128),Z6840,(R (R Z2503 u108 108) u128 128),(R (R Z2503 u108 108) u128 128)⟩,⟨Z3627,(R Z7788 u104 104),Z3627,Z3627⟩⟩,⟨⟨(R u71 Z748 71),(R Z5345 u96 96),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1762,Z6042,Z1762,Z1762⟩,⟨Z2697,(R Z7031 u108 108),Z2697,Z2697⟩,(R (R Z4052 u20 20) u84 84)⟩,⟨⟨Z1060,(R Z5493 u127 127),Z1060,Z1060⟩,⟨(R Z1971 u104 104),Z6308,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R (R Z2930 u104 104) u128 128),(R Z7268 u108 108),(R (R Z2930 u104 104) u128 128),(R (R Z2930 u104 104) u128 128)⟩,Z4932⟩⟩,⟨⟨⟨(R u8 (R u7 Z343 7) 8),(R (R (R Z5089 u20 20) u84 84) u96 96),(R u8 (R u7 Z343 7) 8),(R u8 (R u7 Z343 7) 8)⟩,⟨Z1347,Z5668,Z1347,Z1347⟩,⟨Z2336,(R Z6680 u104 104),Z2336,Z2336⟩,⟨Z3413,(R Z7629 u108 108),Z3413,Z3413⟩⟩,⟨⟨(R (R u76 Z598 76) u108 108),(R (R (R Z5182 u20 20) u84 84) u127 127),(R (R u76 Z598 76) u108 108),(R (R u76 Z598 76) u108 108)⟩,⟨(R (R Z1604 u96 96) u127 127),(R Z5851 u127 127),(R (R Z1604 u96 96) u127 127),(R (R Z1604 u96 96) u127 127)⟩,⟨(R u121 Z2551 121),Z6885,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3710,(R Z7838 u108 108),Z3710,Z3710⟩⟩,⟨⟨(R u65 Z843 65),Z5397,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1818,Z6110,Z1818,Z1818⟩,⟨Z2757,(R Z7077 u104 104),Z2757,Z2757⟩,Z4316⟩,⟨⟨Z1105,(R Z5519 u96 96),Z1105,Z1105⟩,⟨Z2083,Z6368,Z2083,Z2083⟩,⟨(R u121 Z2960 121),Z7335,(R u121 Z2960 121),(R u121 Z2960 121)⟩,Z4971⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),(R Z4979 u96 96),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1116,(R Z5541 u127 127),Z1116,Z1116⟩,⟨(R u57 Z2102 57),Z6408,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z7358 u108 108),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z5094 u20 20) u84 84),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1369,Z5691,Z1369,Z1369⟩,⟨Z2347,(R Z6698 u108 108),Z2347,Z2347⟩,⟨Z3425,(R Z7662 u104 104),Z3425,Z3425⟩⟩,⟨⟨Z629,(R (R Z5187 u20 20) u84 84),Z629,Z629⟩,⟨Z1614,Z5864,Z1614,Z1614⟩,⟨(R (R Z2582 u54 54) u58 58),Z6890,(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,⟨Z3725,(R Z7848 u104 104),Z3725,Z3725⟩⟩,⟨⟨(R u65 Z853 65),(R Z5407 u127 127),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1833,Z6124,Z1833,Z1833⟩,⟨Z2769,(R Z7140 u104 104),Z2769,Z2769⟩,Z4364⟩⟩,⟨⟨⟨(R u65 Z62 65),Z5014,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u71 Z1172 71),(R Z5583 u127 127),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R (R Z2161 u46 46) u58 58),(R Z6476 u104 104),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R u121 Z3060 121),Z7444,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u76 Z467 76),(R (R (R Z5119 u20 20) u84 84) u96 96),(R u76 Z467 76),(R u76 Z467 76)⟩,⟨Z1398,Z5741,Z1398,Z1398⟩,⟨Z2413,Z6732,Z2413,Z2413⟩,⟨Z3505,Z7721,Z3505,Z3505⟩⟩,⟨⟨Z663,Z5261,Z663,Z663⟩,⟨(R u65 Z1704 65),Z5974,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2640,(R Z6927 u104 104),Z2640,Z2640⟩,Z3778⟩,⟨⟨(R Z911 u84 84),(R Z5430 u127 127),(R Z911 u84 84),(R Z911 u84 84)⟩,⟨(R (R Z1893 u5 5) u39 39),Z6188,(R (R Z1893 u5 5) u39 39),(R (R Z1893 u5 5) u39 39)⟩,⟨Z2827,Z7201,Z2827,Z2827⟩,Z4508⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R (R (R Z5060 u20 20) u84 84) u96 96),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u121 Z1268 121),(R Z5623 u96 96),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R Z2238 u108 108),Z6536,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u126 Z3199 126),Z7512,(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R (R Z517 u3 3) u12 12),(R (R Z5141 u20 20) u84 84),(R (R Z517 u3 3) u12 12),(R (R Z517 u3 3) u12 12)⟩,⟨Z1487,Z5777,Z1487,Z1487⟩,⟨Z2454,Z6808,Z2454,Z2454⟩,⟨Z3575,(R Z7744 u108 108),Z3575,Z3575⟩⟩,⟨⟨Z701,Z5319,Z701,Z701⟩,⟨Z1751,(R Z6014 u108 108),Z1751,Z1751⟩,⟨Z2669,Z6993,Z2669,Z2669⟩,Z3833⟩,⟨⟨(R (R Z967 u67 67) u84 84),(R Z5463 u127 127),(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,⟨Z1925,Z6254,Z1925,Z1925⟩,⟨Z2884,Z7248,Z2884,Z2884⟩,(R (R Z4905 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u71 Z331 71),(R (R Z5076 u20 20) u84 84),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1319,(R Z5648 u96 96),Z1319,Z1319⟩,⟨Z2310,Z6596,Z2310,Z2310⟩,⟨(R u64 (R u62 Z3275 62) 64),Z7589,(R u64 (R u62 Z3275 62) 64),(R u64 (R u62 Z3275 62) 64)⟩⟩,⟨⟨(R u76 Z577 76),(R (R Z5165 u20 20) u84 84),(R u76 Z577 76),(R u76 Z577 76)⟩,⟨Z1557,Z5832,Z1557,Z1557⟩,⟨(R u57 Z2509 57),Z6855,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3641,Z7796,Z3641,Z3641⟩⟩,⟨⟨Z774,Z5353,Z774,Z774⟩,⟨(R u99 Z1796 99),Z6056,(R u99 Z1796 99),(R u99 Z1796 99)⟩,⟨Z2706,Z7042,Z2706,Z2706⟩,(R (R Z4124 u20 20) u84 84)⟩,⟨⟨Z1073,(R Z5507 u127 127),Z1073,Z1073⟩,⟨(R Z1976 u104 104),Z6328,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R u121 Z2949 121),(R Z7286 u104 104),(R u121 Z2949 121),(R u121 Z2949 121)⟩,Z4945⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4985 u96 96),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1124,Z5552,Z1124,Z1124⟩,⟨(R u121 Z2119 121),Z6428,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u57 Z3022 57),(R Z7392 u108 108),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z5098 u20 20) u84 84),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1376,Z5703,Z1376,Z1376⟩,⟨(R u126 Z2384 126),Z6710,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3441,(R Z7684 u108 108),Z3441,Z3441⟩⟩,⟨⟨Z637,(R (R (R Z5191 u20 20) u84 84) u127 127),Z637,Z637⟩,⟨(R u64 Z1624 64),Z5869,(R u64 Z1624 64),(R u64 Z1624 64)⟩,⟨Z2596,Z6895,Z2596,Z2596⟩,⟨Z3733,Z7852,Z3733,Z3733⟩⟩,⟨⟨Z864,(R Z5417 u127 127),Z864,Z864⟩,⟨Z1837,Z6136,Z1837,Z1837⟩,⟨(R u126 Z2803 126),(R Z7158 u104 104),(R u126 Z2803 126),(R u126 Z2803 126)⟩,Z4392⟩⟩,⟨⟨⟨(R u65 Z66 65),Z5040,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1182,(R Z5595 u96 96),Z1182,Z1182⟩,⟨(R Z2183 u108 108),Z6494,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R u64 Z3090 64),(R Z7457 u108 108),(R u64 Z3090 64),(R u64 Z3090 64)⟩⟩,⟨⟨Z476,(R (R (R Z5123 u20 20) u84 84) u96 96),Z476,Z476⟩,⟨(R u76 Z1423 76),Z5748,(R u76 Z1423 76),(R u76 Z1423 76)⟩,⟨Z2429,Z6745,Z2429,Z2429⟩,⟨Z3521,(R Z7728 u108 108),Z3521,Z3521⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),Z5293,(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨Z1724,Z5984,Z1724,Z1724⟩,⟨Z2646,(R Z6941 u104 104),Z2646,Z2646⟩,Z3786⟩,⟨⟨Z915,(R Z5435 u96 96),Z915,Z915⟩,⟨Z1902,Z6200,Z1902,Z1902⟩,⟨(R (R Z2850 u23 23) u39 39),Z7227,(R (R Z2850 u23 23) u39 39),(R (R Z2850 u23 23) u39 39)⟩,(R Z4588 u127 127)⟩⟩,⟨⟨⟨Z291,(R (R Z5064 u20 20) u84 84),Z291,Z291⟩,⟨(R u121 Z1276 121),(R (R Z5631 u96 96) u127 127),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2247,(R Z6552 u104 104),Z2247,Z2247⟩,⟨(R u126 Z3207 126),Z7519,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u76 Z522 76),(R (R Z5148 u20 20) u84 84),(R u76 Z522 76),(R u76 Z522 76)⟩,⟨Z1497,Z5784,Z1497,Z1497⟩,⟨(R u64 Z2464 64),Z6818,(R u64 Z2464 64),(R u64 Z2464 64)⟩,⟨Z3595,(R Z7764 u108 108),Z3595,Z3595⟩⟩,⟨⟨(R u71 Z733 71),Z5333,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1755,Z6022,Z1755,Z1755⟩,⟨Z2678,Z6999,Z2678,Z2678⟩,Z3840⟩,⟨⟨(R (R Z1046 u5 5) u23 23),(R Z5480 u127 127),(R (R Z1046 u5 5) u23 23),(R (R Z1046 u5 5) u23 23)⟩,⟨(R (R Z1945 u46 46) u54 54),(R Z6278 u108 108),(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨Z2897,Z7257,Z2897,Z2897⟩,(R (R Z4911 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u8 (R u7 Z336 7) 8),(R (R Z5081 u20 20) u84 84),(R u8 (R u7 Z336 7) 8),(R u8 (R u7 Z336 7) 8)⟩,⟨Z1336,(R (R Z5652 u96 96) u127 127),Z1336,Z1336⟩,⟨(R (R Z2320 u46 46) u61 61),Z6620,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨(R u64 (R u62 Z3279 62) 64),Z7594,(R u64 (R u62 Z3279 62) 64),(R u64 (R u62 Z3279 62) 64)⟩⟩,⟨⟨(R u76 Z584 76),(R (R Z5173 u20 20) u84 84),(R u76 Z584 76),(R u76 Z584 76)⟩,⟨(R (R Z1578 u15 15) u23 23),(R Z5842 u127 127),(R (R Z1578 u15 15) u23 23),(R (R Z1578 u15 15) u23 23)⟩,⟨(R u121 Z2538 121),Z6861,(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3674,(R Z7810 u104 104),Z3674,Z3674⟩⟩,⟨⟨(R u76 Z797 76),Z5373,(R u76 Z797 76),(R u76 Z797 76)⟩,⟨(R u99 Z1805 99),(R Z6082 u104 104),(R u99 Z1805 99),(R u99 Z1805 99)⟩,⟨(R Z2718 u84 84),Z7057,(R Z2718 u84 84),(R Z2718 u84 84)⟩,(R (R Z4156 u20 20) u84 84)⟩,⟨⟨Z1077,(R Z5511 u96 96),Z1077,Z1077⟩,⟨(R u99 (R u71 Z2021 71) 99),Z6338,(R u99 (R u71 Z2021 71) 99),(R u99 (R u71 Z2021 71) 99)⟩,⟨(R u121 Z2953 121),Z7292,(R u121 Z2953 121),(R u121 Z2953 121)⟩,Z4955⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z4990 u96 96) u127 127),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1128,(R Z5565 u127 127),Z1128,Z1128⟩,⟨(R u121 Z2126 121),Z6440,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z3032 57),Z7401,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u65 Z430 65),(R (R (R Z5102 u20 20) u84 84) u96 96),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1388,(R Z5716 u127 127),Z1388,Z1388⟩,⟨(R u126 Z2391 126),Z6716,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3456,(R Z7693 u108 108),Z3456,Z3456⟩⟩,⟨⟨Z647,Z5224,Z647,Z647⟩,⟨(R u99 (R u65 Z1689 65) 99),Z5956,(R u99 (R u65 Z1689 65) 99),(R u99 (R u65 Z1689 65) 99)⟩,⟨Z2608,Z6899,Z2608,Z2608⟩,Z3741⟩,⟨⟨(R Z887 u20 20),Z5421,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u99 Z1847 99),Z6162,(R u99 Z1847 99),(R u99 Z1847 99)⟩,⟨(R u126 Z2812 126),Z7179,(R u126 Z2812 126),(R u126 Z2812 126)⟩,(R Z4420 u127 127)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z5050 u127 127),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R (R Z1229 u72 72) u84 84) u96 96),(R Z5604 u96 96),(R (R (R Z1229 u72 72) u84 84) u96 96),(R (R (R Z1229 u72 72) u84 84) u96 96)⟩,⟨Z2189,Z6512,Z2189,Z2189⟩,⟨(R (R Z3120 u108 108) u128 128),(R Z7483 u108 108),(R (R Z3120 u108 108) u128 128),(R (R Z3120 u108 108) u128 128)⟩⟩,⟨⟨(R u76 Z480 76),(R (R Z5127 u20 20) u84 84),(R u76 Z480 76),(R u76 Z480 76)⟩,⟨(R (R Z1442 u84 84) u96 96),Z5754,(R (R Z1442 u84 84) u96 96),(R (R Z1442 u84 84) u96 96)⟩,⟨Z2438,Z6764,Z2438,Z2438⟩,⟨Z3563,Z7732,Z3563,Z3563⟩⟩,⟨⟨Z685,(R Z5302 u127 127),Z685,Z685⟩,⟨Z1736,Z5994,Z1736,Z1736⟩,⟨(R u99 Z2655 99),(R Z6955 u108 108),(R u99 Z2655 99),(R u99 Z2655 99)⟩,Z3805⟩,⟨⟨(R (R (R Z938 u3 3) u20 20) u23 23),(R Z5440 u96 96),(R (R (R Z938 u3 3) u20 20) u23 23),(R (R (R Z938 u3 3) u20 20) u23 23)⟩,⟨Z1911,(R Z6218 u108 108),Z1911,Z1911⟩,⟨Z2857,Z7239,Z2857,Z2857⟩,Z4668⟩⟩,⟨⟨⟨(R Z295 u72 72),(R (R Z5068 u20 20) u84 84),(R Z295 u72 72),(R Z295 u72 72)⟩,⟨Z1282,(R Z5635 u96 96),Z1282,Z1282⟩,⟨Z2254,Z6562,Z2254,Z2254⟩,⟨(R u64 Z3219 64),(R Z7527 u108 108),(R u64 Z3219 64),(R u64 Z3219 64)⟩⟩,⟨⟨(R u76 Z529 76),(R (R Z5154 u20 20) u84 84),(R u76 Z529 76),(R u76 Z529 76)⟩,⟨(R u126 Z1535 126),Z5799,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R u64 Z2474 64),(R Z6834 u104 104),(R u64 Z2474 64),(R u64 Z2474 64)⟩,⟨Z3611,Z7775,Z3611,Z3611⟩⟩,⟨⟨(R u71 Z742 71),(R Z5340 u96 96),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1759,Z6032,Z1759,Z1759⟩,⟨Z2693,Z7025,Z2693,Z2693⟩,Z3868⟩,⟨⟨Z1054,Z5486,Z1054,Z1054⟩,⟨Z1959,Z6294,Z1959,Z1959⟩,⟨(R Z2926 u128 128),Z7264,(R Z2926 u128 128),(R Z2926 u128 128)⟩,(R (R Z4916 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u8 (R u7 Z340 7) 8),(R (R Z5086 u20 20) u84 84),(R u8 (R u7 Z340 7) 8),(R u8 (R u7 Z340 7) 8)⟩,⟨Z1340,Z5663,Z1340,Z1340⟩,⟨Z2330,Z6668,Z2330,Z2330⟩,⟨Z3323,(R Z7607 u104 104),Z3323,Z3323⟩⟩,⟨⟨(R (R u76 Z595 76) u108 108),(R (R Z5178 u20 20) u84 84),(R (R u76 Z595 76) u108 108),(R (R u76 Z595 76) u108 108)⟩,⟨(R (R Z1601 u96 96) u127 127),Z5848,(R (R Z1601 u96 96) u127 127),(R (R Z1601 u96 96) u127 127)⟩,⟨(R u121 Z2547 121),(R Z6876 u104 104),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3696,Z7817,Z3696,Z3696⟩⟩,⟨⟨(R u1 Z817 1),Z5388,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u99 (R Z1815 u67 67) 99),Z6102,(R u99 (R Z1815 u67 67) 99),(R u99 (R Z1815 u67 67) 99)⟩,⟨(R (R Z2741 u54 54) u61 61),(R Z7064 u108 108),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,Z4256⟩,⟨⟨(R (R Z1101 u30 30) u54 54),(R Z5516 u96 96),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z2042,Z6356,Z2042,Z2042⟩,⟨(R u121 Z2957 121),(R Z7303 u108 108),(R u121 Z2957 121),(R u121 Z2957 121)⟩,(R Z4965 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z5000,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u71 Z1165 71),Z5577,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2145,Z6454,Z2145,Z2145⟩,⟨(R u121 Z3047 121),Z7434,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨Z459,(R (R (R Z5115 u20 20) u84 84) u96 96),Z459,Z459⟩,⟨Z1392,Z5736,Z1392,Z1392⟩,⟨Z2401,Z6723,Z2401,Z2401⟩,⟨Z3493,Z7703,Z3493,Z3493⟩⟩,⟨⟨Z652,(R Z5243 u96 96),Z652,Z652⟩,⟨(R u99 (R u65 Z1698 65) 99),Z5966,(R u99 (R u65 Z1698 65) 99),(R u99 (R u65 Z1698 65) 99)⟩,⟨Z2613,(R Z6912 u104 104),Z2613,Z2613⟩,Z3757⟩,⟨⟨Z907,Z5426,Z907,Z907⟩,⟨(R (R Z1870 u104 104) u108 108),Z6176,(R (R Z1870 u104 104) u108 108),(R (R Z1870 u104 104) u108 108)⟩,⟨(R u126 Z2818 126),Z7192,(R u126 Z2818 126),(R u126 Z2818 126)⟩,(R Z4444 u96 96)⟩⟩,⟨⟨⟨(R (R (R Z190 u67 67) u72 72) u84 84),(R Z5055 u127 127),(R (R (R Z190 u67 67) u72 72) u84 84),(R (R (R Z190 u67 67) u72 72) u84 84)⟩,⟨(R u57 Z1239 57),(R Z5610 u96 96),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u99 Z2226 99),(R Z6520 u108 108),(R u99 Z2226 99),(R u99 Z2226 99)⟩,⟨(R u126 (R u121 Z3156 121) 126),Z7488,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨Z491,(R (R Z5135 u20 20) u84 84),Z491,Z491⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5767 u127 127),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R Z2450 u127 127),(R Z6789 u108 108),(R Z2450 u127 127),(R Z2450 u127 127)⟩,⟨Z3569,Z7739,Z3569,Z3569⟩⟩,⟨⟨Z693,(R Z5309 u127 127),Z693,Z693⟩,⟨Z1744,Z6006,Z1744,Z1744⟩,⟨Z2661,(R Z6988 u108 108),Z2661,Z2661⟩,Z3822⟩,⟨⟨Z958,Z5447,Z958,Z958⟩,⟨Z1921,Z6236,Z1921,Z1921⟩,⟨(R Z2875 u127 127),(R Z7244 u108 108),(R Z2875 u127 127),(R Z2875 u127 127)⟩,Z4724⟩⟩,⟨⟨⟨(R u71 Z324 71),(R (R (R Z5072 u20 20) u84 84) u127 127),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R (R Z1311 u30 30) u58 58),(R Z5643 u96 96),(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,⟨(R Z2266 u12 12),(R Z6584 u104 104),(R Z2266 u12 12),(R Z2266 u12 12)⟩,⟨(R u64 (R u62 Z3265 62) 64),(R (R Z7557 u104 104) u108 108),(R u64 (R u62 Z3265 62) 64),(R u64 (R u62 Z3265 62) 64)⟩⟩,⟨⟨(R Z545 u67 67),(R (R Z5159 u20 20) u84 84),(R Z545 u67 67),(R Z545 u67 67)⟩,⟨(R u126 Z1546 126),Z5821,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R (R Z2504 u104 104) u128 128),(R Z6843 u104 104),(R (R Z2504 u104 104) u128 128),(R (R Z2504 u104 104) u128 128)⟩,⟨Z3632,(R Z7791 u108 108),Z3632,Z3632⟩⟩,⟨⟨(R u71 Z749 71),(R Z5348 u96 96),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1763,Z6044,Z1763,Z1763⟩,⟨Z2698,(R Z7032 u108 108),Z2698,Z2698⟩,(R Z4072 u96 96)⟩,⟨⟨Z1064,Z5497,Z1064,Z1064⟩,⟨(R Z1972 u104 104),Z6310,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u57 Z2945 57),Z7271,(R u57 Z2945 57),(R u57 Z2945 57)⟩,Z4935⟩⟩,⟨⟨⟨(R u8 (R u7 Z344 7) 8),(R (R Z5090 u20 20) u84 84),(R u8 (R u7 Z344 7) 8),(R u8 (R u7 Z344 7) 8)⟩,⟨Z1349,Z5670,Z1349,Z1349⟩,⟨Z2342,(R Z6682 u104 104),Z2342,Z2342⟩,⟨Z3417,(R Z7639 u108 108),Z3417,Z3417⟩⟩,⟨⟨Z599,(R (R Z5183 u20 20) u84 84),Z599,Z599⟩,⟨(R Z1605 u127 127),(R Z5852 u127 127),(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨Z2556,Z6886,Z2556,Z2556⟩,⟨Z3712,(R Z7839 u108 108),Z3712,Z3712⟩⟩,⟨⟨(R u65 Z845 65),Z5400,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1829,Z6112,Z1829,Z1829⟩,⟨Z2758,(R Z7078 u108 108),Z2758,Z2758⟩,(R Z4320 u96 96)⟩,⟨⟨Z1108,(R (R Z5520 u96 96) u127 127),Z1108,Z1108⟩,⟨(R u57 Z2086 57),(R Z6382 u104 104),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z2961 121),Z7344,(R u121 Z2961 121),(R u121 Z2961 121)⟩,Z4973⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R Z4981 u96 96),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1119,Z5549,Z1119,Z1119⟩,⟨(R u121 Z2112 121),Z6410,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z7364,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z5095 u20 20) u84 84),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1370,(R Z5692 u127 127),Z1370,Z1370⟩,⟨(R u126 Z2377 126),Z6702,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3427,(R Z7663 u108 108),Z3427,Z3427⟩⟩,⟨⟨Z631,(R (R Z5188 u20 20) u84 84),Z631,Z631⟩,⟨(R u64 Z1615 64),Z5866,(R u64 Z1615 64),(R u64 Z1615 64)⟩,⟨(R (R Z2585 u54 54) u58 58),Z6891,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3726,(R Z7849 u108 108),Z3726,Z3726⟩⟩,⟨⟨(R u65 Z854 65),Z5409,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1834,Z6126,Z1834,Z1834⟩,⟨Z2770,(R Z7141 u108 108),Z2770,Z2770⟩,(R Z4368 u127 127)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z5019,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u71 Z1174 71),(R Z5586 u127 127),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R (R Z2162 u46 46) u58 58),(R Z6478 u108 108),(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨(R Z3069 u127 127),(R Z7449 u108 108),(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨(R u76 Z469 76),(R (R (R Z5120 u20 20) u84 84) u96 96),(R u76 Z469 76),(R u76 Z469 76)⟩,⟨Z1401,Z5744,Z1401,Z1401⟩,⟨(R (R Z2423 u15 15) u39 39),Z6733,(R (R Z2423 u15 15) u39 39),(R (R Z2423 u15 15) u39 39)⟩,⟨Z3506,(R (R Z7723 u104 104) u108 108),Z3506,Z3506⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R Z5267 u127 127),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨Z1712,Z5978,Z1712,Z1712⟩,⟨(R u99 Z2642 99),(R Z6928 u108 108),(R u99 Z2642 99),(R u99 Z2642 99)⟩,Z3780⟩,⟨⟨(R Z912 u84 84),(R Z5432 u96 96),(R Z912 u84 84),(R Z912 u84 84)⟩,⟨(R (R Z1894 u5 5) u39 39),Z6192,(R (R Z1894 u5 5) u39 39),(R (R Z1894 u5 5) u39 39)⟩,⟨Z2830,Z7217,Z2830,Z2830⟩,Z4524⟩⟩,⟨⟨⟨Z247,(R (R Z5061 u20 20) u84 84),Z247,Z247⟩,⟨(R u121 Z1270 121),(R (R Z5624 u96 96) u127 127),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2243,Z6538,Z2243,Z2243⟩,⟨(R u126 Z3204 126),Z7513,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R (R (R Z518 u3 3) u12 12) u15 15),(R (R Z5142 u20 20) u84 84),(R (R (R Z518 u3 3) u12 12) u15 15),(R (R (R Z518 u3 3) u12 12) u15 15)⟩,⟨Z1490,Z5781,Z1490,Z1490⟩,⟨Z2459,Z6810,Z2459,Z2459⟩,⟨Z3585,(R Z7754 u104 104),Z3585,Z3585⟩⟩,⟨⟨Z702,Z5320,Z702,Z702⟩,⟨Z1752,(R Z6016 u108 108),Z1752,Z1752⟩,⟨Z2671,Z6995,Z2671,Z2671⟩,Z3835⟩,⟨⟨(R (R Z968 u67 67) u84 84),Z5466,(R (R Z968 u67 67) u84 84),(R (R Z968 u67 67) u84 84)⟩,⟨Z1928,Z6260,Z1928,Z1928⟩,⟨Z2885,(R Z7253 u108 108),Z2885,Z2885⟩,(R (R Z4906 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u71 Z332 71),(R (R Z5077 u20 20) u84 84),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1322,(R (R Z5649 u96 96) u127 127),Z1322,Z1322⟩,⟨(R (R Z2316 u46 46) u61 61),Z6600,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨(R u64 (R u62 Z3276 62) 64),Z7591,(R u64 (R u62 Z3276 62) 64),(R u64 (R u62 Z3276 62) 64)⟩⟩,⟨⟨(R u76 Z578 76),(R (R Z5170 u20 20) u84 84),(R u76 Z578 76),(R u76 Z578 76)⟩,⟨Z1560,(R Z5836 u127 127),Z1560,Z1560⟩,⟨(R u57 Z2512 57),Z6857,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3658,(R Z7803 u104 104),Z3658,Z3658⟩⟩,⟨⟨(R u76 Z785 76),Z5356,(R u76 Z785 76),(R u76 Z785 76)⟩,⟨(R u99 Z1797 99),Z6060,(R u99 Z1797 99),(R u99 Z1797 99)⟩,⟨Z2709,Z7044,Z2709,Z2709⟩,(R (R Z4128 u20 20) u84 84)⟩,⟨⟨Z1074,(R Z5508 u127 127),Z1074,Z1074⟩,⟨(R u99 (R u71 Z2016 71) 99),(R Z6330 u104 104),(R u99 (R u71 Z2016 71) 99),(R u99 (R u71 Z2016 71) 99)⟩,⟨(R u121 Z2950 121),(R Z7287 u108 108),(R u121 Z2950 121),(R u121 Z2950 121)⟩,Z4950⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4987 u96 96),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1125,(R Z5558 u127 127),Z1125,Z1125⟩,⟨(R u121 Z2121 121),(R Z6432 u104 104),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u57 Z3029 57),(R Z7393 u108 108),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z5099 u20 20) u84 84),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1378,(R Z5706 u127 127),Z1378,Z1378⟩,⟨(R u126 Z2386 126),Z6712,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3445,Z7688,Z3445,Z3445⟩⟩,⟨⟨Z641,(R (R (R Z5192 u20 20) u84 84) u127 127),Z641,Z641⟩,⟨(R u64 Z1626 64),(R Z5871 u127 127),(R u64 Z1626 64),(R u64 Z1626 64)⟩,⟨Z2599,(R Z6896 u104 104),Z2599,Z2599⟩,Z3737⟩,⟨⟨Z882,(R Z5418 u96 96),Z882,Z882⟩,⟨Z1838,Z6138,Z1838,Z1838⟩,⟨(R u126 Z2806 126),(R (R Z7163 u104 104) u108 108),(R u126 Z2806 126),(R u126 Z2806 126)⟩,Z4396⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z5041 u127 127),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1197,(R Z5596 u96 96),Z1197,Z1197⟩,⟨(R Z2185 u108 108),Z6496,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z3091,Z7458,Z3091,Z3091⟩⟩,⟨⟨(R u76 Z477 76),(R (R (R Z5124 u20 20) u84 84) u96 96),(R u76 Z477 76),(R u76 Z477 76)⟩,⟨Z1424,(R Z5749 u127 127),Z1424,Z1424⟩,⟨Z2431,Z6747,Z2431,Z2431⟩,⟨Z3522,(R Z7729 u108 108),Z3522,Z3522⟩⟩,⟨⟨Z679,Z5296,Z679,Z679⟩,⟨Z1726,Z5986,Z1726,Z1726⟩,⟨(R u99 Z2647 99),(R Z6942 u108 108),(R u99 Z2647 99),(R u99 Z2647 99)⟩,Z3792⟩,⟨⟨(R Z916 u84 84),(R Z5436 u96 96),(R Z916 u84 84),(R Z916 u84 84)⟩,⟨Z1903,Z6212,Z1903,Z1903⟩,⟨Z2852,(R Z7233 u104 104),Z2852,Z2852⟩,Z4624⟩⟩,⟨⟨⟨Z292,(R (R Z5065 u20 20) u84 84),Z292,Z292⟩,⟨(R u121 Z1277 121),(R Z5632 u96 96),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2248,(R Z6554 u108 108),Z2248,Z2248⟩,⟨(R u126 Z3208 126),Z7521,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u76 Z523 76),(R (R Z5150 u20 20) u84 84),(R u76 Z523 76),(R u76 Z523 76)⟩,⟨Z1498,(R Z5785 u127 127),Z1498,Z1498⟩,⟨(R u64 Z2471 64),Z6821,(R u64 Z2471 64),(R u64 Z2471 64)⟩,⟨Z3596,Z7768,Z3596,Z3596⟩⟩,⟨⟨(R u71 Z736 71),Z5336,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1756,Z6026,Z1756,Z1756⟩,⟨Z2680,Z7000,Z2680,Z2680⟩,Z3854⟩,⟨⟨(R (R Z1049 u5 5) u23 23),Z5481,(R (R Z1049 u5 5) u23 23),(R (R Z1049 u5 5) u23 23)⟩,⟨(R (R Z1949 u46 46) u54 54),Z6284,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨Z2908,(R Z7260 u104 104),Z2908,Z2908⟩,(R (R Z4912 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u8 (R u7 Z337 7) 8),(R (R Z5082 u20 20) u84 84),(R u8 (R u7 Z337 7) 8),(R u8 (R u7 Z337 7) 8)⟩,⟨Z1337,Z5653,Z1337,Z1337⟩,⟨Z2323,Z6622,Z2323,Z2323⟩,⟨(R u64 (R u62 Z3280 62) 64),Z7595,(R u64 (R u62 Z3280 62) 64),(R u64 (R u62 Z3280 62) 64)⟩⟩,⟨⟨(R u76 Z586 76),(R (R Z5174 u20 20) u84 84),(R u76 Z586 76),(R u76 Z586 76)⟩,⟨Z1590,Z5844,Z1590,Z1590⟩,⟨(R u121 Z2541 121),Z6862,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3675,(R Z7811 u104 104),Z3675,Z3675⟩⟩,⟨⟨(R (R Z808 u72 72) u96 96),Z5375,(R (R Z808 u72 72) u96 96),(R (R Z808 u72 72) u96 96)⟩,⟨(R u99 Z1808 99),(R Z6084 u104 104),(R u99 Z1808 99),(R u99 Z1808 99)⟩,⟨Z2719,Z7058,Z2719,Z2719⟩,(R (R Z4184 u20 20) u84 84)⟩,⟨⟨Z1079,(R Z5512 u96 96),Z1079,Z1079⟩,⟨(R u99 (R u71 Z2022 71) 99),Z6340,(R u99 (R u71 Z2022 71) 99),(R u99 (R u71 Z2022 71) 99)⟩,⟨(R u121 Z2954 121),Z7297,(R u121 Z2954 121),(R u121 Z2954 121)⟩,Z4959⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4995,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u71 Z1158 71),Z5570,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u121 Z2128 121),Z6444,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z3033 57),(R Z7406 u104 104),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z5108 u20 20) u84 84),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1389,Z5730,Z1389,Z1389⟩,⟨(R u126 Z2393 126),Z6717,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3458,Z7694,Z3458,Z3458⟩⟩,⟨⟨Z649,Z5227,Z649,Z649⟩,⟨(R u65 Z1692 65),Z5958,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2610,Z6900,Z2610,Z2610⟩,Z3754⟩,⟨⟨Z895,Z5422,Z895,Z895⟩,⟨(R u99 Z1848 99),Z6164,(R u99 Z1848 99),(R u99 Z1848 99)⟩,⟨(R u126 Z2813 126),Z7180,(R u126 Z2813 126),(R u126 Z2813 126)⟩,(R Z4428 u96 96)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z5051,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R (R Z1233 u72 72) u84 84) u96 96),(R Z5606 u96 96),(R (R (R Z1233 u72 72) u84 84) u96 96),(R (R (R Z1233 u72 72) u84 84) u96 96)⟩,⟨Z2193,(R Z6514 u104 104),Z2193,Z2193⟩,⟨(R Z3121 u108 108),(R Z7484 u108 108),(R Z3121 u108 108),(R Z3121 u108 108)⟩⟩,⟨⟨(R u76 Z481 76),(R (R Z5128 u20 20) u84 84),(R u76 Z481 76),(R u76 Z481 76)⟩,⟨Z1447,Z5758,Z1447,Z1447⟩,⟨Z2440,Z6770,Z2440,Z2440⟩,⟨Z3564,Z7735,Z3564,Z3564⟩⟩,⟨⟨Z686,Z5303,Z686,Z686⟩,⟨Z1740,Z5996,Z1740,Z1740⟩,⟨(R u99 Z2656 99),Z6961,(R u99 Z2656 99),(R u99 Z2656 99)⟩,Z3806⟩,⟨⟨(R (R (R Z940 u3 3) u20 20) u23 23),(R Z5441 u96 96),(R (R (R Z940 u3 3) u20 20) u23 23),(R (R (R Z940 u3 3) u20 20) u23 23)⟩,⟨Z1914,Z6224,Z1914,Z1914⟩,⟨Z2858,Z7240,Z2858,Z2858⟩,Z4688⟩⟩,⟨⟨⟨(R Z296 u72 72),(R (R Z5069 u20 20) u84 84),(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1288,(R Z5636 u96 96),Z1288,Z1288⟩,⟨Z2256,Z6568,Z2256,Z2256⟩,⟨(R u64 Z3220 64),(R Z7535 u108 108),(R u64 Z3220 64),(R u64 Z3220 64)⟩⟩,⟨⟨Z532,(R (R Z5155 u20 20) u84 84),Z532,Z532⟩,⟨(R u126 Z1536 126),Z5800,(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨Z2484,(R Z6835 u108 108),Z2484,Z2484⟩,⟨Z3613,(R Z7783 u108 108),Z3613,Z3613⟩⟩,⟨⟨(R u71 Z745 71),(R Z5342 u96 96),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1760,Z6036,Z1760,Z1760⟩,⟨Z2694,(R (R Z7027 u104 104) u108 108),Z2694,Z2694⟩,Z3875⟩,⟨⟨Z1056,(R Z5487 u127 127),Z1056,Z1056⟩,⟨Z1960,Z6300,Z1960,Z1960⟩,⟨(R (R Z2928 u104 104) u128 128),Z7266,(R (R Z2928 u104 104) u128 128),(R (R Z2928 u104 104) u128 128)⟩,(R (R Z4919 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u8 (R u7 Z341 7) 8),(R (R (R Z5087 u20 20) u84 84) u127 127),(R u8 (R u7 Z341 7) 8),(R u8 (R u7 Z341 7) 8)⟩,⟨Z1341,Z5665,Z1341,Z1341⟩,⟨Z2332,Z6672,Z2332,Z2332⟩,⟨Z3326,(R Z7608 u108 108),Z3326,Z3326⟩⟩,⟨⟨(R (R u76 Z596 76) u108 108),(R (R Z5180 u20 20) u84 84),(R (R u76 Z596 76) u108 108),(R (R u76 Z596 76) u108 108)⟩,⟨(R (R Z1602 u96 96) u127 127),(R Z5849 u127 127),(R (R Z1602 u96 96) u127 127),(R (R Z1602 u96 96) u127 127)⟩,⟨(R u121 Z2548 121),(R Z6879 u108 108),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3707,(R Z7836 u104 104),Z3707,Z3707⟩⟩,⟨⟨(R u1 Z823 1),Z5390,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u99 (R Z1816 u67 67) 99),Z6106,(R u99 (R Z1816 u67 67) 99),(R u99 (R Z1816 u67 67) 99)⟩,⟨(R (R Z2743 u54 54) u61 61),Z7072,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,(R Z4264 u96 96)⟩,⟨⟨Z1103,(R Z5517 u96 96),Z1103,Z1103⟩,⟨Z2047,Z6358,Z2047,Z2047⟩,⟨(R u121 Z2958 121),Z7322,(R u121 Z2958 121),(R u121 Z2958 121)⟩,(R Z4966 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z5008,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u71 Z1167 71),Z5578,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2151,Z6456,Z2151,Z2151⟩,⟨(R u121 Z3048 121),(R Z7440 u108 108),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R Z461 u12 12),(R (R (R Z5116 u20 20) u84 84) u96 96),(R Z461 u12 12),(R Z461 u12 12)⟩,⟨Z1393,(R Z5737 u127 127),Z1393,Z1393⟩,⟨Z2402,Z6725,Z2402,Z2402⟩,⟨Z3500,(R Z7707 u104 104),Z3500,Z3500⟩⟩,⟨⟨Z653,(R Z5244 u96 96),Z653,Z653⟩,⟨(R u99 (R u65 Z1700 65) 99),Z5968,(R u99 (R u65 Z1700 65) 99),(R u99 (R u65 Z1700 65) 99)⟩,⟨Z2620,Z6915,Z2620,Z2620⟩,Z3763⟩,⟨⟨Z908,Z5427,Z908,Z908⟩,⟨Z1871,Z6178,Z1871,Z1871⟩,⟨Z2821,Z7194,Z2821,Z2821⟩,(R Z4464 u96 96)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z5056 u127 127),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u57 Z1242 57),(R Z5615 u96 96),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u99 Z2232 99),Z6524,(R u99 Z2232 99),(R u99 Z2232 99)⟩,⟨(R u126 (R u121 Z3157 121) 126),Z7491,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨Z493,(R (R Z5136 u20 20) u84 84),Z493,Z493⟩,⟨Z1478,Z5771,Z1478,Z1478⟩,⟨(R Z2451 u127 127),Z6794,(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3570,Z7740,Z3570,Z3570⟩⟩,⟨⟨Z696,(R Z5312 u127 127),Z696,Z696⟩,⟨Z1746,Z6008,Z1746,Z1746⟩,⟨Z2666,Z6990,Z2666,Z2666⟩,Z3823⟩,⟨⟨Z961,Z5452,Z961,Z961⟩,⟨Z1922,Z6244,Z1922,Z1922⟩,⟨(R Z2876 u127 127),Z7245,(R Z2876 u127 127),(R Z2876 u127 127)⟩,(R Z4728 u127 127)⟩⟩,⟨⟨⟨(R u71 Z325 71),(R (R Z5073 u20 20) u84 84),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R (R Z1313 u30 30) u58 58),(R Z5644 u96 96),(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨(R Z2267 u12 12),(R Z6586 u108 108),(R Z2267 u12 12),(R Z2267 u12 12)⟩,⟨(R u64 (R u62 Z3266 62) 64),Z7568,(R u64 (R u62 Z3266 62) 64),(R u64 (R u62 Z3266 62) 64)⟩⟩,⟨⟨(R u76 Z573 76),(R (R Z5162 u20 20) u84 84),(R u76 Z573 76),(R u76 Z573 76)⟩,⟨(R Z1547 u96 96),(R Z5822 u127 127),(R Z1547 u96 96),(R Z1547 u96 96)⟩,⟨(R (R (R Z2505 u104 104) u108 108) u128 128),(R Z6844 u108 108),(R (R (R Z2505 u104 104) u108 108) u128 128),(R (R (R Z2505 u104 104) u108 108) u128 128)⟩,⟨Z3633,(R Z7792 u108 108),Z3633,Z3633⟩⟩,⟨⟨(R u71 Z751 71),(R Z5349 u96 96),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1764,Z6046,Z1764,Z1764⟩,⟨Z2700,(R Z7033 u108 108),Z2700,Z2700⟩,Z4080⟩,⟨⟨Z1067,Z5499,Z1067,Z1067⟩,⟨(R Z1973 u104 104),Z6312,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R u57 Z2946 57),(R Z7278 u104 104),(R u57 Z2946 57),(R u57 Z2946 57)⟩,(R Z4936 u127 127)⟩⟩,⟨⟨⟨Z387,(R (R Z5091 u20 20) u84 84),Z387,Z387⟩,⟨Z1358,Z5673,Z1358,Z1358⟩,⟨Z2344,(R Z6688 u104 104),Z2344,Z2344⟩,⟨Z3420,Z7641,Z3420,Z3420⟩⟩,⟨⟨Z609,(R (R Z5184 u20 20) u84 84),Z609,Z609⟩,⟨Z1611,Z5858,Z1611,Z1611⟩,⟨Z2560,Z6887,Z2560,Z2560⟩,⟨Z3713,(R (R Z7844 u104 104) u108 108),Z3713,Z3713⟩⟩,⟨⟨(R u65 Z847 65),Z5401,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1830,Z6114,Z1830,Z1830⟩,⟨Z2761,Z7097,Z2761,Z2761⟩,Z4328⟩,⟨⟨Z1109,Z5534,Z1109,Z1109⟩,⟨(R u57 Z2089 57),(R Z6386 u108 108),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z2962 121),(R Z7349 u108 108),(R u121 Z2962 121),(R u121 Z2962 121)⟩,Z4975⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25570 ok25570)
