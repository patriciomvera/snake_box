import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1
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
private def s36367 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3318163) (lf 7969714092754625363980) (lf 155653)) (node (lf 125905692565637) (lf 14227767360) (lf 7305703376888051138596) (lf 125905692565637)) (node (lf 57730333745223) (lf 1026943867054456896) (lf 57730333745223) (lf 57730333745223)) (node (lf 66527500738633) (lf 1130531060154433562) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 614411) (lf 94562295316487) (lf 6272613642368306118676) (lf 614411)) (node (lf 1433647) (lf 7822230229749414133804) (lf 8191210149419573297200) (lf 1433647)) (node (lf 14698586323) (lf 8634040113371674230868) (lf 14698586323) (lf 14698586323)) (node (lf 16175177905) (lf 1130525563669954602) (lf 16175177905) (lf 16175177905))) (node (node (lf 10182981046450943836164) (lf 10469507100) (lf 127554087092256) (lf 10182981046450943836164)) (node (lf 9002839869819446395028) (lf 8412670159695316156468) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 16711885013) (lf 1130480481410842632) (lf 16711885013) (lf 16711885013)) (node (lf 1126034063100707004) (lf 1103509466550960216) (lf 1126034063100707004) (lf 1126034063100707004))) (node (node (lf 121506572230805) (lf 9150566931048665137180) (lf 7010483408616565243930) (lf 121506572230805)) (node (lf 96114251522628260181950494) (lf 981886979388473402) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 15101305049) (lf 1103472078591655956) (lf 15101305049) (lf 15101305049)) (node (lf 3244331) (lf 7010528434717234380808) (lf 3244331) (lf 3244331)))) (node (node (node (lf 1335431) (lf 3162479) (lf 7010555458514021908492) (lf 1335431)) (node (lf 819750800901554310) (lf 16107044936) (lf 8191237164420267802660) (lf 819750800901554310)) (node (lf 99740291233317385855918090) (lf 1117021358502264896) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 13355938164155175485482) (lf 1130514567882424352) (lf 13355938164155175485482) (lf 13355938164155175485482))) (node (node (lf 7526974222789667537028) (lf 981886982677020730) (lf 8191102047635353419796) (lf 7526974222789667537028)) (node (lf 12819226795) (lf 1116987273641459756) (lf 8560172056890246201400) (lf 12819226795)) (node (lf 1531272257522401300) (lf 8412697199984778100822) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 2056419) (lf 1103486374658949176) (lf 2056419) (lf 2056419))) (node (node (lf 10805747849) (lf 8633850931400998748188) (lf 111061815083046) (lf 10805747849)) (node (lf 9076653869361651925158) (lf 1116991672091082804) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 122610245001371) (lf 1130507969201946632) (lf 122610245001371) (lf 122610245001371)) (node (lf 3187075) (lf 7969624018563054534664) (lf 3187075) (lf 3187075))) (node (node (lf 4228112411) (lf 1080949680932519964) (lf 7231979445490303877146) (lf 4228112411)) (node (lf 1597507) (lf 9150539925943575281722) (lf 1597507) (lf 1597507)) (node (lf 15772442787) (lf 1103512760522489876) (lf 15772442787) (lf 15772442787)) (node (lf 3408183) (lf 7969849198544423469064) (lf 3408183) (lf 3408183)))) (node (node (node (lf 4630618117) (lf 9060728843) (lf 8191237151226128269324) (lf 4630618117)) (node (lf 129205167038635) (lf 119861129461846) (lf 7969822193439333613606) (lf 129205167038635)) (node (lf 13758980293) (lf 1008923970718318664) (lf 13758980293) (lf 13758980293)) (node (lf 15906480301) (lf 1103489671851704356) (lf 15906480301) (lf 15906480301))) (node (node (lf 1433739) (lf 8456241163) (lf 7305793440084505690132) (lf 1433739)) (node (lf 1080961229026328720) (lf 1008900882987483180) (lf 7969885257028256448574) (lf 1080961229026328720)) (node (lf 119311441748167) (lf 9150593986731289870426) (lf 119311441748167) (lf 119311441748167)) (node (lf 7986667575) (lf 1130531062570352702) (lf 7986667575) (lf 7986667575))) (node (node (lf 1269787) (lf 8043618171436002656284) (lf 130853695766576) (lf 1269787)) (node (lf 1414164371814629418) (lf 1008906378532094006) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 14832738461) (lf 1103466580496564236) (lf 14832738461) (lf 14832738461)) (node (lf 3178765) (lf 104462731952136) (lf 3178765) (lf 3178765))) (node (node (lf 10625756950164884652048) (lf 12080119860) (lf 8560036935707285307424) (lf 10625756950164884652048)) (node (lf 55530505183301) (lf 116553870278720) (lf 55530505183301) (lf 55530505183301)) (node (lf 9003056068993060733092) (lf 16443228222) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3342663) (lf 81373255860236) (lf 3342663) (lf 3342663)))) (node (node (node (lf 319495) (lf 1138752) (lf 108861583835156) (lf 319495)) (node (lf 103915728511147) (lf 126459138850916) (lf 7305703380186586021930) (lf 103915728511147)) (node (lf 6375989319) (lf 8265096220299510841420) (lf 6375989319) (lf 6375989319)) (node (lf 132507192090799) (lf 1130512369261789222) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 10805715081) (lf 119856096591962) (lf 90170288537626) (lf 10805715081)) (node (lf 6863008549520194945170) (lf 918833285130879028) (lf 8560262135479863541828) (lf 6863008549520194945170)) (node (lf 53332287348809) (lf 1053965466563592288) (lf 53332287348809) (lf 53332287348809)) (node (lf 1121531563521933496) (lf 1130522267014070342) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 8043492070650799079562) (lf 1008892084880998428) (lf 130855037943876) (lf 8043492070650799079562)) (node (lf 9224227823600260169882) (lf 8265123229802647207990) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 105785658223678075989245982) (lf 1130512367516958732) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3293467) (lf 6789122469836043321352) (lf 3293467) (lf 3293467))) (node (node (lf 15235063971) (lf 116560447045686) (lf 7969885240535582031904) (lf 15235063971)) (node (lf 1026937276964839556) (lf 1026937269984591936) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 127008828350631) (lf 1130491477735243802) (lf 127008828350631) (lf 127008828350631)) (node (lf 3424597) (lf 118756651761676) (lf 3424597) (lf 3424597))))) (node (node (node (node (lf 548871) (lf 3424613) (lf 7231862344203410636812) (lf 548871)) (node (lf 1026915284114751620) (lf 15301640256) (lf 7010591500505180471332) (lf 1026915284114751620)) (node (lf 48933166948361) (lf 1117015860944044096) (lf 48933166948361) (lf 48933166948361)) (node (lf 136905372803303) (lf 1130494776672829472) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 1663115) (lf 94567060717612) (lf 7231844334202947633172) (lf 1663115)) (node (lf 7449485359) (lf 819749698637578284) (lf 7969885249331675054128) (lf 7449485359)) (node (lf 14430134467) (lf 8412724220483030745172) (lf 14430134467) (lf 14430134467)) (node (lf 811059) (lf 1103483075587145776) (lf 811059) (lf 811059))) (node (node (lf 117108525670547) (lf 117658213859356) (lf 104464611000356) (lf 117108525670547)) (node (lf 34638441930791) (lf 8265123228703135580212) (lf 34638441930791) (lf 34638441930791)) (node (lf 52232909840411) (lf 16845438984) (lf 52232909840411) (lf 52232909840411)) (node (lf 69826438225983) (lf 1130531064717836382) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 121506840682637) (lf 8855446047466539712540) (lf 6493992588950267789338) (lf 121506840682637)) (node (lf 105015844192430) (lf 1053944574500143162) (lf 105015844192430) (lf 105015844192430)) (node (lf 1859683) (lf 1130496974890811412) (lf 1859683) (lf 1859683)) (node (lf 3522861) (lf 7969786148149640167432) (lf 3522861) (lf 3522861)))) (node (node (node (lf 1597579) (lf 3359091) (lf 7305739392490930634764) (lf 1597579)) (node (lf 8486322024707295297670) (lf 117661435084876) (lf 8560181053094384680996) (lf 8486322024707295297670)) (node (lf 129207314784459) (lf 136347898544192) (lf 129207314784459) (lf 129207314784459)) (node (lf 9224444023324234301610) (lf 1103509462792863776) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 139271) (lf 102263642112058) (lf 7305703368091958116372) (lf 139271)) (node (lf 16040583343) (lf 1116987273641525292) (lf 8560181064089500958776) (lf 16040583343)) (node (lf 119311307415701) (lf 8486511197877514797142) (lf 119311307415701) (lf 119311307415701)) (node (lf 1859763) (lf 1103500668310323256) (lf 1859763) (lf 1859763))) (node (node (lf 14563844233) (lf 810733699129049116) (lf 130853024677926) (lf 14563844233)) (node (lf 1107989974220161190) (lf 7896044233139708969014) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 9224371956933029609626) (lf 1130512367248523272) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3252619) (lf 7010429355525432049672) (lf 3252619) (lf 3252619))) (node (node (lf 12819112095) (lf 11543248940) (lf 8191246166121964421146) (lf 12819112095)) (node (lf 13356277955) (lf 8634058113476532584506) (lf 13356277955) (lf 13356277955)) (node (lf 1603338648727339076) (lf 16442982432) (lf 1603338648727339076) (lf 1603338648727339076)) (node (lf 3473723) (lf 7305793433487435923464) (lf 3473723) (lf 3473723)))) (node (node (node (lf 9463472261) (lf 85766202163207) (lf 8560181039900245147660) (lf 9463472261)) (node (lf 6862972516324592599178) (lf 131955757547606) (lf 7969849215037097885734) (lf 6862972516324592599178)) (node (lf 121509793849541) (lf 1117012562409111624) (lf 121509793849541) (lf 121509793849541)) (node (lf 69826572574827) (lf 1103492970386636836) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 783713206245867654) (lf 9060728904) (lf 7453376399873705295892) (lf 783713206245867654)) (node (lf 1466419) (lf 9150620983040286703660) (lf 7969903271426765963326) (lf 1466419)) (node (lf 122609976631495) (lf 8855473103149164445786) (lf 122609976631495) (lf 122609976631495)) (node (lf 16577781975) (lf 1103492972534120516) (lf 16577781975) (lf 16577781975))) (node (node (lf 85231410240267290920763402) (lf 85766739329052) (lf 118759604551736) (lf 85231410240267290920763402)) (node (lf 105016045559987) (lf 1080963973643763766) (lf 105016045559987) (lf 105016045559987)) (node (lf 69825498701915) (lf 1103472078054785036) (lf 69825498701915) (lf 69825498701915)) (node (lf 3293453) (lf 118756383326216) (lf 3293453) (lf 3293453))) (node (node (lf 10805829789) (lf 117659824472116) (lf 8560081971703559094304) (lf 10805829789)) (node (lf 117111747289283) (lf 125351037042752) (lf 117111747289283) (lf 117111747289283)) (node (lf 61029942616135) (lf 16443293766) (lf 61029942616135) (lf 61029942616135)) (node (lf 3195211) (lf 7010429357724455305228) (lf 3195211) (lf 3195211)))) (node (node (node (lf 1630343) (lf 15033491552) (lf 127553281785876) (lf 1630343)) (node (lf 130303739125925) (lf 15301853284) (lf 7231979454286396899370) (lf 130303739125925)) (node (lf 15101173905) (lf 963882478899740748) (lf 15101173905) (lf 15101173905)) (node (lf 131957436268718) (lf 1103509463195516966) (lf 131957436268718) (lf 131957436268718))) (node (node (lf 1319057) (lf 123154363039840) (lf 108861986488346) (lf 1319057)) (node (lf 1387139475112869908) (lf 1026919677798383668) (lf 8560262136579375169606) (lf 1387139475112869908)) (node (lf 66526963769429) (lf 1035953267077333092) (lf 66526963769429) (lf 66526963769429)) (node (lf 2056427) (lf 1130531063107223622) (lf 2056427) (lf 2056427))) (node (node (lf 1286173) (lf 85770363273244) (lf 127556637229126) (lf 1286173)) (node (lf 12685058221) (lf 8855446061760190873654) (lf 12685058221) (lf 12685058221)) (node (lf 122610245099679) (lf 1103503963892465676) (lf 122610245099679) (lf 122610245099679)) (node (lf 3490077) (lf 8560009900915381501960) (lf 3490077) (lf 3490077))) (node (node (lf 12013887651) (lf 126456051843126) (lf 7969903254934091546656) (lf 12013887651)) (node (lf 98530627489893313900199942) (lf 116556688949312) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 9076870068535266394278) (lf 1130500273828397082) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3359063) (lf 6051225687487578062860) (lf 3359063) (lf 3359063))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3359079) (lf 7010510422517748121612) (lf 77978150488493595035746308)) (node (lf 1368103) (lf 16643981376) (lf 7969822192339821985828) (lf 1368103)) (node (lf 1663051) (lf 1080989262411497536) (lf 1663051) (lf 1663051)) (node (lf 136355080093924) (lf 1130500274231050272) (lf 136355080093924) (lf 136355080093924))) (node (node (lf 81000833945388945089052676) (lf 1053941275965161483) (lf 6493992585651732906004) (lf 81000833945388945089052676)) (node (lf 4228243495) (lf 8633913990591875072044) (lf 7305766438277950718008) (lf 4228243495)) (node (lf 8043744303020015894674) (lf 1008922873220038740) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 2056437) (lf 1103490772168654896) (lf 2056437) (lf 2056437))) (node (node (lf 14295474325) (lf 10470015004) (lf 122056797306916) (lf 14295474325)) (node (lf 11437512781245968695334) (lf 8855446060660679245876) (lf 11437512781245968695334) (lf 11437512781245968695334)) (node (lf 1558295504352788506) (lf 1103472077786349576) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 1040481) (lf 5682227753418909384712) (lf 1040481) (lf 1040481))) (node (node (lf 8117414157133615939732) (lf 8634103132980131954716) (lf 7010510430214329516058) (lf 8117414157133615939732)) (node (lf 860289795624386718) (lf 981886979388538938) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 15504023779) (lf 1103486372243030036) (lf 15504023779) (lf 15504023779)) (node (lf 3309873) (lf 7305739390291907379208) (lf 3309873) (lf 3309873)))) (node (node (node (lf 7158066364012550996100) (lf 3252619) (lf 8781478918390379118604) (lf 7158066364012550996100)) (node (lf 90068884478223274941366282) (lf 13691240524) (lf 8191327236412815376420) (lf 90068884478223274941366282)) (node (lf 1053962173263995018) (lf 112158642372680) (lf 1053962173263995018) (lf 1053962173263995018)) (node (lf 15906726117) (lf 1103473179177041956) (lf 15906726117) (lf 15906726117))) (node (node (lf 385055) (lf 123154362794048) (lf 7305739396888977145876) (lf 385055)) (node (lf 11215908654132681342992) (lf 8486421102795223040044) (lf 8560262128882793775160) (lf 11215908654132681342992)) (node (lf 9002984002601856041108) (lf 1008923972731666518) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 2007269) (lf 1130531062167699512) (lf 2007269) (lf 2007269))) (node (node (lf 14564139169) (lf 6863008536317934354460) (lf 118758665027626) (lf 14564139169)) (node (lf 66524816023607) (lf 8486340043499488362550) (lf 66524816023607) (lf 66524816023607)) (node (lf 14832853205) (lf 1130525561388253192) (lf 14832853205) (lf 14832853205)) (node (lf 3547567) (lf 8559955857719852957704) (lf 3547567) (lf 3547567))) (node (node (lf 14966841503) (lf 119858310889516) (lf 7010501426313609642016) (lf 14966841503)) (node (lf 13624729795) (lf 1008908579568877626) (lf 13624729795) (lf 13624729795)) (node (lf 128108474425541) (lf 16443031590) (lf 128108474425541) (lf 128108474425541)) (node (lf 3277119) (lf 8191246156226359771144) (lf 3277119) (lf 3277119)))) (node (node (node (lf 10000375941) (lf 11543085067) (lf 87970862596116) (lf 10000375941)) (node (lf 8633913991695749628042) (lf 126458467762266) (lf 7969885243834116915238) (lf 8633913991695749628042)) (node (lf 15906480325) (lf 1117015860944044104) (lf 15906480325) (lf 15906480325)) (node (lf 69826572574799) (lf 1103509463061299236) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 3288473613) (lf 1117009264881107028) (lf 8781541973183208931348) (lf 3288473613)) (node (lf 12550840499) (lf 819754092523339828) (lf 8781623061066245931070) (lf 12550840499)) (node (lf 1108007568621101266) (lf 1080983765792981082) (lf 1108007568621101266) (lf 1108007568621101266)) (node (lf 2039929) (lf 1103503967650562116) (lf 2039929) (lf 2039929))) (node (node (lf 102815008792731) (lf 1008892084880932892) (lf 118760007204926) (lf 102815008792731)) (node (lf 103916399648923) (lf 7896125297933001785398) (lf 103916399648923) (lf 103916399648923)) (node (lf 69825364451415) (lf 1130496974353940492) (lf 69825364451415) (lf 69825364451415)) (node (lf 3260687) (lf 6125012661583527231496) (lf 3260687) (lf 3260687))) (node (node (lf 1008894837821505680) (lf 126455917625396) (lf 7231979448788838760480) (lf 1008894837821505680)) (node (lf 117111747289221) (lf 954875276826345536) (lf 117111747289221) (lf 117111747289221)) (node (lf 108203214782563847118798918) (lf 16443441240) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3342667) (lf 8191020978444014092300) (lf 3342667) (lf 3342667)))) (node (node (node (lf 9740205138888510980100) (lf 16107233392) (lf 6493947549655459119124) (lf 9740205138888510980100)) (node (lf 103915728511117) (lf 15436071014) (lf 8560262121186212380714) (lf 103915728511117)) (node (lf 15034056848) (lf 8486529206778466173004) (lf 15034056848) (lf 15034056848)) (node (lf 62129856913457) (lf 1130500274902138922) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 10403094675) (lf 1080992562489983082) (lf 91270202834976) (lf 10403094675)) (node (lf 101716973740197) (lf 98964502741044) (lf 8781695125257353756746) (lf 101716973740197)) (node (lf 123709622509781) (lf 1117018060370149476) (lf 123709622509781) (lf 123709622509781)) (node (lf 2056413) (lf 1103503968053215306) (lf 2056413) (lf 2056413))) (node (node (lf 18143888187405) (lf 8486457122796149047324) (lf 122060286967896) (lf 18143888187405)) (node (lf 1564735) (lf 9150639002936354357302) (lf 1564735) (lf 1564735)) (node (lf 122610177982622) (lf 1103512759985618956) (lf 122610177982622) (lf 122610177982622)) (node (lf 3244321) (lf 7231862342004387381256) (lf 3244321) (lf 3244321))) (node (node (lf 55528894341157) (lf 117660227125306) (lf 6789149506826970382372) (lf 55528894341157)) (node (lf 127008023044291) (lf 1080981565829988416) (lf 127008023044291) (lf 127008023044291)) (node (lf 9076870067985174806694) (lf 1103489671180615706) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3359067) (lf 7305604284502109274124) (lf 3359067) (lf 3359067))))) (node (node (node (node (lf 1335429) (lf 3441003) (lf 7305676342096147333132) (lf 1335429)) (node (lf 88859811120685952352403462) (lf 15033172040) (lf 7969849213937586257956) (lf 88859811120685952352403462)) (node (lf 58829979639883) (lf 1080990361923141696) (lf 58829979639883) (lf 58829979639883)) (node (lf 61030076604459) (lf 1103489671583268896) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 112710479126669) (lf 100059853537291) (lf 8560027921910960783380) (lf 112710479126669)) (node (lf 11879702695) (lf 954857684640202796) (lf 8781505964177399201848) (lf 11879702695)) (node (lf 48933972254741) (lf 1053958869493825620) (lf 48933972254741) (lf 48933972254741)) (node (lf 2056439) (lf 1103500667773452336) (lf 2056439) (lf 2056439))) (node (node (lf 99516339626117) (lf 7527046286976412385308) (lf 101166210285606) (lf 99516339626117)) (node (lf 135802505339063) (lf 1035926878798266420) (lf 135802505339063) (lf 135802505339063)) (node (lf 121510733439131) (lf 1103478674856214536) (lf 121510733439131) (lf 121510733439131)) (node (lf 991297) (lf 6493884492663606050824) (lf 991297) (lf 991297))) (node (node (lf 1302559) (lf 1035913684658733084) (lf 7305739400187512029210) (lf 1302559)) (node (lf 4362592305) (lf 102263037689914) (lf 4362592305) (lf 4362592305)) (node (lf 15772475619) (lf 1103492969312894996) (lf 15772475619) (lf 15772475619)) (node (lf 3473717) (lf 8781478916191355863048) (lf 3473717) (lf 3473717)))) (node (node (node (lf 2483101701) (lf 3416479) (lf 8560145011103226118156) (lf 2483101701)) (node (lf 102816082665643) (lf 125358553464916) (lf 8191120071929467584550) (lf 102816082665643)) (node (lf 42336231399437) (lf 1035944469373550664) (lf 42336231399437) (lf 42336231399437)) (node (lf 16175177933) (lf 1103478676735262756) (lf 16175177933) (lf 16175177933))) (node (node (lf 1187975) (lf 131948912050187) (lf 7231979442191768993812) (lf 1187975)) (node (lf 132503030849709) (lf 8412679162496524402732) (lf 7305793463174249873470) (lf 132503030849709)) (node (lf 52232775721031) (lf 1117010363788755030) (lf 52232775721031) (lf 52232775721031)) (node (lf 8523800679) (lf 1130514569895690302) (lf 8523800679) (lf 8523800679))) (node (node (lf 118759605141652) (lf 837755296893321244) (lf 108863462883376) (lf 118759605141652)) (node (lf 16711622837) (lf 100060390490166) (lf 16711622837) (lf 16711622837)) (node (lf 15101305037) (lf 1103463281961631756) (lf 15101305037) (lf 15101305037)) (node (lf 3227913) (lf 91268592222216) (lf 3227913) (lf 3227913))) (node (node (lf 53328528793629) (lf 131952938975276) (lf 8560027928508030550048) (lf 53328528793629)) (node (lf 15235375299) (lf 1053944575842664506) (lf 15235375299) (lf 15235375299)) (node (lf 130307766132901) (lf 16443113520) (lf 130307766132901) (lf 130307766132901)) (node (lf 3162439) (lf 8560199052099731406856) (lf 3162439) (lf 3162439)))) (node (node (node (lf 13221666949) (lf 12214919222) (lf 96766955749396) (lf 13221666949)) (node (lf 24741897609229) (lf 126458870415456) (lf 8781559997477323096102) (lf 24741897609229)) (node (lf 8707854107422429315212) (lf 125352782102600) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 110620845065368920025317422) (lf 1130500274633703462) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 9731940489) (lf 1035947770123173978) (lf 8560262109091584475156) (lf 9731940489)) (node (lf 12282388643) (lf 819754096684089396) (lf 8191246189211708604484) (lf 12282388643)) (node (lf 1777753) (lf 9150612004428334268512) (lf 1777753) (lf 1777753)) (node (lf 136905775456441) (lf 1103512763743715396) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 120409073885339) (lf 1116978477548437532) (lf 111063828348996) (lf 120409073885339)) (node (lf 9224227824150620029098) (lf 918834387998048310) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 69825364418591) (lf 1103486371706159116) (lf 69825364418591) (lf 69825364418591)) (node (lf 3162395) (lf 7453178234893030866952) (lf 3162395) (lf 3162395))) (node (node (lf 2886000675) (lf 12080627764) (lf 7305793446681575456800) (lf 2886000675)) (node (lf 954875284410613892) (lf 1053954470104891456) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 131407277777063) (lf 16846225512) (lf 131407277777063) (lf 131407277777063)) (node (lf 3490125) (lf 96766418878476) (lf 3490125) (lf 3490125)))) (node (node (node (lf 79174032212100) (lf 1032203) (lf 7305604288900155785236) (lf 79174032212100)) (node (lf 8707655931444491223180) (lf 136355548954736) (lf 7231979457584931782704) (lf 8707655931444491223180)) (node (lf 5839167571) (lf 9150639015030982262860) (lf 5839167571) (lf 5839167571)) (node (lf 132507192074417) (lf 1130511270018580522) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 14161240211) (lf 136348771008632) (lf 107762877497376) (lf 14161240211)) (node (lf 101716973625493) (lf 7822338320538517733428) (lf 101716973625493) (lf 101716973625493)) (node (lf 15101272279) (lf 1080992561886003306) (lf 15101272279) (lf 15101272279)) (node (lf 2007229) (lf 1103512764146368586) (lf 2007229) (lf 2007229))) (node (node (lf 88521223397525) (lf 9150548916650155622428) (lf 130856782774366) (lf 88521223397525)) (node (lf 69823216705591) (lf 102259413745722) (lf 69823216705591) (lf 69823216705591)) (node (lf 15101321437) (lf 1103466581033435156) (lf 15101321437) (lf 15101321437)) (node (lf 3227943) (lf 8781388844198808289288) (lf 3227943) (lf 3227943))) (node (node (lf 125905692565667) (lf 131953878499386) (lf 7969759141945038684196) (lf 125905692565667)) (node (lf 1035945575395639430) (lf 1053962166686400576) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 62129454243913) (lf 1130514567479771162) (lf 62129454243913) (lf 62129454243913)) (node (lf 3539291) (lf 7010483400919983849484) (lf 3539291) (lf 3539291)))))) (node (node (node (node (node (lf 286725) (lf 3514795) (lf 6493992581253686394892) (lf 286725)) (node (lf 125906229436549) (lf 14362001472) (lf 7453277329477995986980) (lf 125906229436549)) (node (lf 48933166964745) (lf 1035951066443415616) (lf 48933166964745) (lf 48933166964745)) (node (lf 66528037642313) (lf 1130534358689366042) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 1155211) (lf 94567060209708) (lf 6493974571253223391252) (lf 1155211)) (node (lf 3288719403) (lf 810742499382820908) (lf 8560145030894435418160) (lf 3288719403)) (node (lf 14295916739) (lf 8855401042256591503444) (lf 14295916739) (lf 14295916739)) (node (lf 16175145137) (lf 1103509463463952426) (lf 16175145137) (lf 16175145137))) (node (node (lf 12147925139) (lf 10469572636) (lf 91270471270436) (lf 12147925139)) (node (lf 9002857884217955877012) (lf 8634031088580233429044) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 16711950553) (lf 1103463281693196296) (lf 16711950553) (lf 16711950553)) (node (lf 8523735135) (lf 1130531064315183192) (lf 8523735135) (lf 8523735135))) (node (node (lf 103914386186381) (lf 981870489130188828) (lf 7231844337501482516506) (lf 103914386186381)) (node (lf 105015911309487) (lf 1008908577555349562) (lf 105015911309487) (lf 105015911309487)) (node (lf 15101304993) (lf 1103473178103300116) (lf 15101304993) (lf 15101304993)) (node (lf 3260715) (lf 8781415865796572561416) (lf 3260715) (lf 3260715)))) (node (node (node (lf 1597575) (lf 3285391) (lf 7305703363693911605260) (lf 1597575)) (node (lf 1035923583015338118) (lf 16643981384) (lf 8560172045895129923620) (lf 1035923583015338118)) (node (lf 99740291233317385788735498) (lf 128651317035072) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 131407411765419) (lf 1103500666699710496) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 7527046280383705464964) (lf 1008908577555300363) (lf 7010528441314304147476) (lf 7527046280383705464964)) (node (lf 16040452267) (lf 94566456229932) (lf 8781532985775163473976) (lf 16040452267)) (node (lf 119311307530437) (lf 8486484176279750525014) (lf 119311307530437) (lf 119311307530437)) (node (lf 2056403) (lf 1103489673193881656) (lf 2056403) (lf 2056403))) (node (node (lf 12416458901) (lf 8855211860285916020764) (lf 118758396592166) (lf 12416458901)) (node (lf 1107989974287311026) (lf 837769590544482358) (lf 1107989974287311026) (lf 1107989974287311026)) (node (lf 120410684874907) (lf 1103489669972656136) (lf 120410684874907) (lf 120410684874907)) (node (lf 3195139) (lf 8559919828922833928200) (lf 3195139) (lf 3195139))) (node (node (lf 6375596059) (lf 1116978477951549468) (lf 7969849208440028119066) (lf 6375596059)) (node (lf 4765294659) (lf 954865384040333370) (lf 4765294659) (lf 4765294659)) (node (lf 8634112179769926238370) (lf 1130534358286712852) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3522871) (lf 8191210127429340741640) (lf 3522871) (lf 3522871)))) (node (node (node (lf 2483200005) (lf 10470088732) (lf 8560172032700990390284) (lf 2483200005)) (node (lf 102816082649251) (lf 123159664394326) (lf 8781478932684030279718) (lf 102816082649251)) (node (lf 14832738507) (lf 1053959967663112264) (lf 14832738507) (lf 14832738507)) (node (lf 8855504637150434525356) (lf 1130511269615927332) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 1302663) (lf 9329164352) (lf 7453367392674450538516) (lf 1302663)) (node (lf 1080961229026328720) (lf 8486529189186280128556) (lf 8191246185913173721150) (lf 1080961229026328720)) (node (lf 122610110881991) (lf 1008926171754922074) (lf 122610110881991) (lf 122610110881991)) (node (lf 16712130791) (lf 1130534361105285182) (lf 16712130791) (lf 16712130791))) (node (node (lf 50029725442067) (lf 8633913981795782049820) (lf 107764488110136) (lf 50029725442067)) (node (lf 1414164371814629402) (lf 1026920777310011446) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 8265136760400524181660) (lf 1130488178260787212) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 3195149) (lf 107761266884616) (lf 3195149) (lf 3195149))) (node (node (lf 87046201075363972919820304) (lf 12080185396) (lf 7969759139746015428640) (lf 87046201075363972919820304)) (node (lf 55531042054213) (lf 117653516124224) (lf 55531042054213) (lf 55531042054213)) (node (lf 9003074083391570215076) (lf 16845881406) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3408201) (lf 6051198665889813790732) (lf 3408201) (lf 3408201)))) (node (node (node (lf 581639) (lf 1105992) (lf 111060607123476) (lf 581639)) (node (lf 97318390292621) (lf 128658162139236) (lf 7969786166841337839658) (lf 97318390292621)) (node (lf 7449731143) (lf 8486457149184428113996) (lf 7449731143) (lf 7449731143)) (node (lf 132507192058031) (lf 1130514568285077542) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 11879456905) (lf 1026943867054456843) (lf 101165404979226) (lf 11879456905)) (node (lf 1482805) (lf 954862082686713908) (lf 8560199086184591867974) (lf 1482805)) (node (lf 66526963769431) (lf 9150666047623862812768) (lf 66526963769431) (lf 66526963769431)) (node (lf 1121531563521802424) (lf 1103503967784779846) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 8043618172539944263818) (lf 1053928081825792028) (lf 111063962566726) (lf 8043618172539944263818)) (node (lf 12685107381) (lf 9150566945342316298294) (lf 12685107381) (lf 12685107381)) (node (lf 123710025195735) (lf 1103492968776024076) (lf 123710025195735) (lf 123710025195735)) (node (lf 3375389) (lf 7305631303900850290696) (lf 3375389) (lf 3375389))) (node (node (lf 11476983971) (lf 117659958689846) (lf 8191246169420499304480) (lf 11476983971)) (node (lf 1630279) (lf 1053958868151468096) (lf 1630279) (lf 1630279)) (node (lf 131407143297191) (lf 1103472078994309146) (lf 131407143297191) (lf 131407143297191)) (node (lf 3473749) (lf 122055186694156) (lf 3473749) (lf 3473749))))) (node (node (node (node (lf 286739) (lf 3457381) (lf 7969732107153134878732) (lf 286739)) (node (lf 1026919682161262724) (lf 15435874368) (lf 7231952429390097743908) (lf 1026919682161262724)) (node (lf 57729259970569) (lf 123153758814272) (lf 57729259970569) (lf 57729259970569)) (node (lf 136905372803301) (lf 1103475377931894816) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 1155085) (lf 837768490630152203) (lf 7305631310497920057364) (lf 1155085)) (node (lf 3154468903) (lf 837764092986343468) (lf 8560181059691454447664) (lf 3154468903)) (node (lf 14430134419) (lf 8634085149367948017748) (lf 14430134419) (lf 14430134419)) (node (lf 679987) (lf 1130507971886301232) (lf 679987) (lf 679987))) (node (node (lf 117110136283283) (lf 123155772080156) (lf 107763145932836) (lf 117110136283283)) (node (lf 34638307680295) (lf 9150566944242804670516) (lf 34638307680295) (lf 34638307680295)) (node (lf 1558297154224275530) (lf 1130488177992351752) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 14093884494345342271550) (lf 1130534363252768862) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 103914386137229) (lf 9150593952646429409308) (lf 6789140494130157486106) (lf 103914386137229)) (node (lf 105015844192414) (lf 1080966172667019322) (lf 105015844192414) (lf 105015844192414)) (node (lf 6913040483) (lf 1103478675661520916) (lf 6913040483) (lf 6913040483)) (node (lf 3178801) (lf 8560081958509419560968) (lf 3178801) (lf 3178801)))) (node (node (node (lf 1335443) (lf 3391859) (lf 7969822179145682452492) (lf 1335443)) (node (lf 1400875) (lf 123158993305676) (lf 8781541981979301953572) (lf 1400875)) (node (lf 129207314768067) (lf 1008918473160097864) (lf 129207314768067) (lf 129207314768067)) (node (lf 9224435015574619766954) (lf 1130531060557086752) (lf 9224435015574619766954) (lf 9224435015574619766954))) (node (node (lf 253969) (lf 102263910547514) (lf 7969786154746709934100) (lf 253969)) (node (lf 8781505959783715651750) (lf 94566456295468) (lf 8781541992974418231352) (lf 8781505959783715651750)) (node (lf 121510330671253) (lf 8634085150467459645526) (lf 121510330671253) (lf 121510330671253)) (node (lf 1728691) (lf 1103503966845255736) (lf 1728691) (lf 1728691))) (node (node (lf 14564139157) (lf 7822230220953321111580) (lf 104465013653546) (lf 14564139157)) (node (lf 1515577) (lf 8043618185729653817398) (lf 1515577) (lf 1515577)) (node (lf 9224362949183415074970) (lf 1130514566271811592) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3285391) (lf 7231790284410349322248) (lf 3285391) (lf 3285391))) (node (node (lf 14966595743) (lf 11543314476) (lf 8191327230915257237530) (lf 14966595743)) (node (lf 13624713411) (lf 981886981804605498) (lf 13624713411) (lf 13624713411)) (node (lf 1603338648727339044) (lf 16845635616) (lf 1603338648727339044) (lf 1603338648727339044)) (node (lf 3506491) (lf 7969876220142187741192) (lf 3506491) (lf 3506491)))) (node (node (node (lf 10000343173) (lf 1053928081825431563) (lf 8191327223218675843084) (lf 10000343173)) (node (lf 8633859947400709554314) (lf 136353804124246) (lf 8560145025396877279270) (lf 8633859947400709554314)) (node (lf 112713566560397) (lf 119855223881800) (lf 112713566560397) (lf 112713566560397)) (node (lf 62129856929871) (lf 1103500666968145956) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 1187857) (lf 9329164360) (lf 7969885233938512265236) (lf 1187857)) (node (lf 3691421747) (lf 1035922480751755308) (lf 8560199081786545356862) (lf 3691421747)) (node (lf 135804653068487) (lf 1035947769519194202) (lf 135804653068487) (lf 135804653068487)) (node (lf 16577781943) (lf 1130514570298343492) (lf 16577781943) (lf 16577781943))) (node (node (lf 85232590831888008332066826) (lf 918820090991345692) (lf 127555697705016) (lf 85232590831888008332066826)) (node (lf 105016045559979) (lf 1116992771199598646) (lf 105016045559979) (lf 105016045559979)) (node (lf 53332690001999) (lf 1130493675819008012) (lf 53332690001999) (lf 53332690001999)) (node (lf 3162383) (lf 122054918258696) (lf 3162383) (lf 3162383))) (node (node (lf 15100813471) (lf 119858847760436) (lf 7305739403486046912544) (lf 15100813471)) (node (lf 125907840311491) (lf 131948912115776) (lf 125907840311491) (lf 125907840311491)) (node (lf 61029942616103) (lf 16845946950) (lf 61029942616103) (lf 61029942616103)) (node (lf 3244363) (lf 7305577262904345001996) (lf 3244363) (lf 3244363)))) (node (node (node (lf 1122313) (lf 15301927012) (lf 130851816718356) (lf 1122313)) (node (lf 103915460059277) (lf 128658296356966) (lf 7305766430581369323562) (lf 103915460059277)) (node (lf 16174915729) (lf 8412724216084984234060) (lf 16174915729) (lf 16174915729)) (node (lf 131957436235950) (lf 1103512761730449446) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 1450129) (lf 1117019160754192486) (lf 118757591285786) (lf 1450129)) (node (lf 1387137825643986964) (lf 1053941275965259828) (lf 8560289158177139441734) (lf 1387137825643986964)) (node (lf 66526426865737) (lf 9150639028225121796196) (lf 66526426865737) (lf 66526426865737)) (node (lf 2056411) (lf 1103512763877933126) (lf 2056411) (lf 2056411))) (node (node (lf 18143888236565) (lf 9150503880653881835548) (lf 130855172161606) (lf 18143888236565)) (node (lf 12685058205) (lf 1008906380545622070) (lf 12685058205) (lf 12685058205)) (node (lf 123160269373654) (lf 1130525561656688652) (lf 123160269373654) (lf 123160269373654)) (node (lf 3522845) (lf 6272631650169745866760) (lf 3522845) (lf 3522845))) (node (node (lf 15235113123) (lf 136351656640566) (lf 8191327234213792120864) (lf 15235113123)) (node (lf 98531217785703672605851654) (lf 981902372551442496) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 8781695141208057757862) (lf 1103483074110750746) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3408215) (lf 6789095450437302304780) (lf 3408215) (lf 3408215))))) (node (node (node (node (lf 1106053) (lf 3408231) (lf 7305658327697637818380) (lf 1106053)) (node (lf 10846928735012479320070) (lf 1032256) (lf 8560118002699601379364) (lf 10846928735012479320070)) (node (lf 50033081294923) (lf 1117018059967332416) (lf 50033081294923) (lf 50033081294923)) (node (lf 136355549880550) (lf 1103483074513403936) (lf 136355549880550) (lf 136355549880550))) (node (node (lf 81000834017446539126980612) (lf 1116991672695062580) (lf 7010501419716539875348) (lf 81000834017446539126980612)) (node (lf 7449468967) (lf 837764097147093036) (lf 7969849224932702535736) (lf 7449468967)) (node (lf 1744981) (lf 9150611997831264501844) (lf 1744981) (lf 1744981)) (node (lf 2007267) (lf 1130512369932877872) (lf 2007267) (lf 2007267))) (node (node (lf 12147925125) (lf 6862963500321660567580) (lf 127554355527716) (lf 12147925125)) (node (lf 105015777091763) (lf 9150593965840568942644) (lf 105015777091763) (lf 105015777091763)) (node (lf 122610379350219) (lf 1130493675550572552) (lf 122610379350219) (lf 122610379350219)) (node (lf 1040449) (lf 5903588682303826657288) (lf 1040449) (lf 1040449))) (node (node (lf 8117414157133615939724) (lf 8855464061865049227292) (lf 7010555466210603302938) (lf 8117414157133615939724)) (node (lf 35738356228145) (lf 1008908577555415098) (lf 35738356228145) (lf 35738356228145)) (node (lf 15772459235) (lf 1103489670777962516) (lf 15772459235) (lf 15772459235)) (node (lf 3375413) (lf 7969822176946659196936) (lf 3375413) (lf 3375413)))) (node (node (node (lf 1089541) (lf 3449251) (lf 7231979437793722482700) (lf 1089541)) (node (lf 90068884532267570048622602) (lf 117661971955796) (lf 8560262117887677497380) (lf 90068884532267570048622602)) (node (lf 8634058123378647646346) (lf 963886874261880904) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 15906726093) (lf 1130494776941264932) (lf 15906726093) (lf 15906726093))) (node (node (lf 647215) (lf 126452897726528) (lf 7969822183543728963604) (lf 647215)) (node (lf 11216124826914795126800) (lf 918828890439909420) (lf 8781623057767711047736) (lf 11216124826914795126800)) (node (lf 9003002017000365523092) (lf 1026938371241181270) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 2007253) (lf 1103489673596534846) (lf 2007253) (lf 2007253))) (node (node (lf 14564139145) (lf 819740898383806492) (lf 122057199960106) (lf 14564139145)) (node (lf 66524816023605) (lf 8633913996089433210934) (lf 66524816023605) (lf 66524816023605)) (node (lf 14832853197) (lf 1103509461182251016) (lf 14832853197) (lf 14832853197)) (node (lf 3383707) (lf 84671522357256) (lf 3383707) (lf 3383707))) (node (node (lf 999903581619609754) (lf 123156845821996) (lf 7231862355198526914592) (lf 999903581619609754)) (node (lf 14161600707) (lf 1026922978078392378) (lf 14161600707) (lf 14161600707)) (node (lf 128108474425509) (lf 16845684774) (lf 128108474425509) (lf 128108474425509)) (node (lf 3350935) (lf 8560181037701221892104) (lf 3350935) (lf 3350935)))) (node (node (node (lf 11074117765) (lf 11543863340) (lf 90169885884436) (lf 11074117765)) (node (lf 1417261) (lf 128657491050586) (lf 8191246172719034187814) (lf 1417261)) (node (lf 13758931085) (lf 123153758814280) (lf 13758931085) (lf 13758931085)) (node (lf 69826438324327) (lf 1103512761596231716) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 2214731785) (lf 116557561708628) (lf 8191264177221939052564) (lf 2214731785)) (node (lf 12148170915) (lf 7822239241346715402292) (lf 8560289153779092930622) (lf 12148170915)) (node (lf 1108004270019068102) (lf 1117012562812010586) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 8121032793) (lf 1130525565414785092) (lf 8121032793) (lf 8121032793))) (node (node (lf 120407194837147) (lf 1026906483658850332) (lf 122058542137406) (lf 120407194837147)) (node (lf 103916399583387) (lf 8265060179407863906358) (lf 103916399583387) (lf 103916399583387)) (node (lf 69825364451407) (lf 1103478675124649996) (lf 69825364451407) (lf 69825364451407)) (node (lf 3293455) (lf 6493947543058389352456) (lf 3293455) (lf 3293455))) (node (node (lf 1335331) (lf 128654940913716) (lf 7305766425083811184672) (lf 1335331)) (node (lf 125907840311429) (lf 963882476215304256) (lf 125907840311429) (lf 125907840311429)) (node (lf 108203214755541699262988326) (lf 16443490398) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 3375437) (lf 87970325725196) (lf 3375437) (lf 3375437)))) (node (node (node (lf 1188989884648439812) (lf 16644104312) (lf 6789095454835348815892) (lf 1188989884648439812)) (node (lf 103915460010125) (lf 131957099724906) (lf 7305739412282139934768) (lf 103915460010125)) (node (lf 16107798672) (lf 8634103159368411021388) (lf 16107798672) (lf 16107798672)) (node (lf 7584210993) (lf 1103483075184492586) (lf 7584210993) (lf 7584210993))) (node (node (lf 12013707411) (lf 1117021359777448042) (lf 96767761055776) (lf 12013707411)) (node (lf 99517816152213) (lf 954862082686779444) (lf 8560289168072744091736) (lf 99517816152213)) (node (lf 136903762043093) (lf 1080990362862747750) (lf 136903762043093) (lf 136903762043093)) (node (lf 2056381) (lf 1130525565817438282) (lf 2056381) (lf 2056381))) (node (node (lf 1279039888305635348) (lf 954848891365916700) (lf 127557845188696) (lf 1279039888305635348)) (node (lf 35738356244535) (lf 1053942376819408950) (lf 35738356244535) (lf 35738356244535)) (node (lf 1843297) (lf 1130534357749841932) (lf 1843297) (lf 1843297)) (node (lf 3277089) (lf 7969732104954111623176) (lf 3277089) (lf 3277089))) (node (node (lf 10773132750418740527108) (lf 119859250413626) (lf 6494019616045590200356) (lf 10773132750418740527108)) (node (lf 117661100425350) (lf 1117010363385823296) (lf 117661100425350) (lf 117661100425350)) (node (lf 1908841) (lf 1130511268944838682) (lf 1908841) (lf 1908841)) (node (lf 3440987) (lf 7969687071156861091852) (lf 3440987) (lf 3440987))))) (node (node (node (node (lf 1597573) (lf 3457387) (lf 7453250294686092181516) (lf 1597573)) (node (lf 100617059360931) (lf 15301640264) (lf 7305793448880598712356) (lf 100617059360931)) (node (lf 58829979607107) (lf 1117019159478976576) (lf 58829979607107) (lf 58829979607107)) (node (lf 1630363545429098570) (lf 1130511269347491872) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 112710479093893) (lf 102258876825607) (lf 7010510426915794632724) (lf 112710479093893)) (node (lf 12819243183) (lf 1008900880973955116) (lf 7305793459875714990136) (lf 12819243183)) (node (lf 1531272257522516036) (lf 9150666041026793046100) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 2023651) (lf 1130525564072607792) (lf 2023651) (lf 2023651))) (node (node (lf 117108525670533) (lf 7822194192156302082076) (lf 104464745218086) (lf 117108525670533)) (node (lf 135802102669479) (lf 9150639001836842729524) (lf 135802102669479) (lf 135802102669479)) (node (lf 121510733373595) (lf 1130500272620437512) (lf 121510733373595) (lf 121510733373595)) (node (lf 925793) (lf 6789032397843495747592) (lf 925793) (lf 925793))) (node (node (lf 2214846491) (lf 9150638988642703196188) (lf 7969822186842263846938) (lf 2214846491)) (node (lf 4362592289) (lf 8043699252721969889338) (lf 4362592289) (lf 4362592289)) (node (lf 15504007363) (lf 1103500665894404116) (lf 15504007363) (lf 15504007363)) (node (lf 3506485) (lf 7231979435594699227144) (lf 3506485) (lf 3506485)))) (node (node (node (lf 4630585349) (lf 3359103) (lf 7305793435686459179020) (lf 4630585349)) (node (lf 129204361732267) (lf 126458065109076) (lf 8191147093527231856678) (lf 129204361732267)) (node (lf 182524098199620) (lf 1053958868151468104) (lf 182524098199620) (lf 182524098199620)) (node (lf 16175177901) (lf 1103483074781839396) (lf 16175177901) (lf 16175177901))) (node (node (lf 1302673) (lf 136348502523968) (lf 7305766418486741418004) (lf 1302673)) (node (lf 132503030833297) (lf 963864886713696300) (lf 7969876249829001691198) (lf 132503030833297)) (node (lf 103367511432038939215151174) (lf 8412724223781565628506) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 8523800663) (lf 1130522266477199422) (lf 8523800663) (lf 8523800663))) (node (node (lf 118759605043336) (lf 837755297430192156) (lf 118759067680816) (lf 118759605043336)) (node (lf 136351858475188) (lf 954863182198341686) (lf 136351858475188) (lf 136351858475188)) (node (lf 15101304989) (lf 1130484879725854732) (lf 15101304989) (lf 15101304989)) (node (lf 3260681) (lf 93467615510536) (lf 3260681) (lf 3260681))) (node (node (lf 53328528777233) (lf 136350985551916) (lf 7010510433512864399392) (lf 53328528777233)) (node (lf 8338874188302428700867) (lf 1080966173606936634) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 128108474179749) (lf 16845766704) (lf 128108474179749) (lf 128108474179749)) (node (lf 3211591) (lf 8191327221019652587528) (lf 3211591) (lf 3211591)))) (node (node (node (lf 13221798021) (lf 12483354682) (lf 101165002326036) (lf 13221798021)) (node (lf 26941055082509) (lf 128657893703776) (lf 8560289140584953397286) (lf 26941055082509)) (node (lf 5302214727) (lf 128651317035080) (lf 5302214727) (lf 5302214727)) (node (lf 110621361578709332567638062) (lf 1130507971215212582) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 10805715085) (lf 1053962166686400519) (lf 8560289130689348747284) (lf 10805715085)) (node (lf 12282388627) (lf 837768491032854580) (lf 8560181070686570725444) (lf 12282388627)) (node (lf 53332287348821) (lf 1026943868799320160) (lf 53332287348821) (lf 53332287348821)) (node (lf 136905775325369) (lf 1130534361507938372) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 120409073901723) (lf 85770363207708) (lf 118760409858116) (lf 120409073901723)) (node (lf 9224227824150620029082) (lf 954863185017077814) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 105784551419033653416149022) (lf 1130507969470382092) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3195163) (lf 7969687068957837836296) (lf 3195163) (lf 3195163))) (node (node (lf 11208532131) (lf 102266795671606) (lf 7453367399271520305184) (lf 11208532131)) (node (lf 1026932878448541828) (lf 1117004865827602496) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 135805324288199) (lf 16443621486) (lf 135805324288199) (lf 135805324288199)) (node (lf 3539277) (lf 107761535320076) (lf 3539277) (lf 3539277)))) (node (node (node (lf 106507) (lf 1138814) (lf 7969687075554907602964) (lf 106507)) (node (lf 8707709976289488486540) (lf 16107159664) (lf 7305766433879904206896) (lf 8707709976289488486540)) (node (lf 6107603027) (lf 1053954471447314508) (lf 6107603027) (lf 6107603027)) (node (lf 16175194289) (lf 1130512369530224682) (lf 16175194289) (lf 16175194289))) (node (node (lf 1220629) (lf 94568469331996) (lf 108862389141536) (lf 1220629)) (node (lf 103915996881045) (lf 8486421107193269551156) (lf 103915996881045) (lf 103915996881045)) (node (lf 16711885015) (lf 1117021358905032810) (lf 16711885015) (lf 16711885015)) (node (lf 1941725) (lf 1130534361910591562) (lf 1941725) (lf 1941725))) (node (node (lf 88521223397517) (lf 963856090620674076) (lf 130857453863016) (lf 88521223397517)) (node (lf 96111964126363120197550110) (lf 918836583665762362) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 15101321433) (lf 1130488178797658132) (lf 15101321433) (lf 15101321433)) (node (lf 3309863) (lf 6789149491433807593480) (lf 3309863) (lf 3309863))) (node (node (lf 125906229436579) (lf 12483280954) (lf 8560054952304818077732) (lf 125906229436579)) (node (lf 48933166964805) (lf 1080983764853276736) (lf 48933166964805) (lf 48933166964805)) (node (lf 66527500755017) (lf 1130522264061280282) (lf 66527500755017) (lf 66527500755017)) (node (lf 3162463) (lf 7231844329804901122060) (lf 3162463) (lf 3162463)))))) (node (node (node (node (node (lf 548869) (lf 3375461) (lf 6789140486433576091660) (lf 548869)) (node (lf 810742502000967812) (lf 14630469696) (lf 7969786163542802956324) (lf 810742502000967812)) (node (lf 57729259986953) (lf 1053965465221333056) (lf 57729259986953) (lf 57729259986953)) (node (lf 132506789404901) (lf 1103472079396962336) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 1269899) (lf 1053936879865249836) (lf 6789122476433113088020) (lf 1269899)) (node (lf 3288719399) (lf 6863008545114027376684) (lf 7305793455477668479024) (lf 3288719399)) (node (lf 14295916691) (lf 9150548947436481200212) (lf 14295916691) (lf 14295916691)) (node (lf 1085498367919587504) (lf 1130531061228175402) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 14295408787) (lf 112160655638556) (lf 93469494558756) (lf 14295408787)) (node (lf 9002857885867424645268) (lf 9150539922645040398388) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1117015867454570708) (lf 1130484879457419272) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 8523735103) (lf 1130534362850115672) (lf 8523735103) (lf 8523735103))) (node (node (lf 88521223348365) (lf 8486511165991677591580) (lf 7305631313796454940698) (lf 88521223348365)) (node (lf 105015911309471) (lf 1026922976333267002) (lf 105015911309471) (lf 105015911309471)) (node (lf 15101272225) (lf 1130494775867523092) (lf 15101272225) (lf 15101272225)) (node (lf 3309867) (lf 7231916385199915925512) (lf 3309867) (lf 3309867)))) (node (node (node (lf 1204363) (lf 3309935) (lf 7969786150348663422988) (lf 1204363)) (node (lf 1035927981061849222) (lf 1032264) (lf 7969885242734605287460) (lf 1035927981061849222)) (node (lf 120410282221763) (lf 1117024657037197376) (lf 120410282221763) (lf 120410282221763)) (node (lf 9224444023324234498250) (lf 1103503965234642976) (lf 9224444023324234498250) (lf 9224444023324234498250))) (node (node (lf 7527046286980976582794) (lf 1053944574500093963) (lf 8191120062033862934548) (lf 7527046286980976582794)) (node (lf 12819226791) (lf 918828887084433452) (lf 7969885253729721565240) (lf 12819226791)) (node (lf 117112149942421) (lf 9150566962934502342742) (lf 117112149942421) (lf 117112149942421)) (node (lf 2056371) (lf 1103490772705525816) (lf 2056371) (lf 2056371))) (node (node (lf 14563942549) (lf 9150359765465805717532) (lf 122056931524646) (lf 14563942549)) (node (lf 1107986675685277862) (lf 837769591081353270) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 9224371956933029675210) (lf 1130511267736879112) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3219847) (lf 81372987424776) (lf 3219847) (lf 3219847))) (node (node (lf 6375858207) (lf 98967589650476) (lf 8560145018799807512602) (lf 6375858207)) (node (lf 5033730115) (lf 963872583295090746) (lf 5033730115) (lf 5033730115)) (node (lf 1876069) (lf 16442933274) (lf 1876069) (lf 1876069)) (node (lf 3359035) (lf 8560145008904202862600) (lf 3359035) (lf 3359035)))) (node (node (node (lf 4630683653) (lf 810733698323546123) (lf 7969885229540465754124) (lf 4630683653)) (node (lf 129205167055019) (lf 125358687682646) (lf 7231979452087373643814) (lf 129205167055019)) (node (lf 15906480331) (lf 1117010363385823304) (lf 15906480331) (lf 15906480331)) (node (lf 1957999) (lf 1103490771363348516) (lf 1957999) (lf 1957999))) (node (node (lf 1433735) (lf 117656804573256) (lf 7969876226739257507860) (lf 1433735)) (node (lf 131953275027600) (lf 9150611975841031946284) (lf 8560181067388035842110) (lf 131953275027600)) (node (lf 135804653084887) (lf 1026940570264436826) (lf 135804653084887) (lf 135804653084887)) (node (lf 16712130775) (lf 1103490773510832196) (lf 16712130775) (lf 16712130775))) (node (node (lf 50031738724379) (lf 8855274910680699322396) (lf 108863999754296) (lf 50031738724379)) (node (lf 1414164371814563866) (lf 1035927976698970166) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 1826911) (lf 1103469879031496716) (lf 1826911) (lf 1826911)) (node (lf 3244301) (lf 108860778528776) (lf 3244301) (lf 3244301))) (node (node (lf 10625756967207516225552) (lf 112162266251316) (lf 7305703374689027883040) (lf 10625756967207516225552)) (node (lf 55531042086981) (lf 119852807815232) (lf 55531042086981) (lf 55531042086981)) (node (lf 9003074085041038983332) (lf 16443277380) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3490121) (lf 6493920523659648335884) (lf 3490121) (lf 3490121)))) (node (node (node (lf 1122439) (lf 14362402902) (lf 118757188632596) (lf 1122439)) (node (lf 103915460059301) (lf 131956697071716) (lf 8560081977201117233194) (lf 103915460059301)) (node (lf 7449862223) (lf 9150539935839179931724) (lf 7449862223) (lf 7449862223)) (node (lf 131407411994799) (lf 1130522264866586662) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 1187977) (lf 1053965465221333003) (lf 104463939911706) (lf 1187977)) (node (lf 31339638464533) (lf 981883680853590068) (lf 8781560015069509140550) (lf 31339638464533)) (node (lf 66526426882121) (lf 1080987064327864416) (lf 66526426882121) (lf 66526426882121)) (node (lf 9187586568371679461560) (lf 1130525565549002822) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 8043618171440365453450) (lf 1080949679992668188) (lf 118760544075846) (lf 8043618171440365453450)) (node (lf 12685107373) (lf 981884782781349942) (lf 12685107373) (lf 12685107373)) (node (lf 123710025195679) (lf 1130514566540247052) (lf 123710025195679) (lf 123710025195679)) (node (lf 3440925) (lf 7453205256490795139080) (lf 3440925) (lf 3440925))) (node (node (lf 12013854883) (lf 123157516910646) (lf 8560181050895361425440) (lf 12013854883)) (node (lf 56630151028807) (lf 1080980466318344256) (lf 56630151028807) (lf 56630151028807)) (node (lf 135805189808295) (lf 1130494776270176282) (lf 135805189808295) (lf 135805189808295)) (node (lf 3490133) (lf 127552744914956) (lf 3490133) (lf 3490133))))) (node (node (node (node (lf 548883) (lf 3506533) (lf 8191093036038052151308) (lf 548883)) (node (lf 8412526040113556504708) (lf 15704342592) (lf 7305739405685070168100) (lf 8412526040113556504708)) (node (lf 57730333745161) (lf 1035953265466703936) (lf 57730333745161) (lf 57730333745161)) (node (lf 1117024664621465828) (lf 1130496975696117792) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 42334217805837) (lf 98960341893131) (lf 7969714097152671875092) (lf 42334217805837)) (node (lf 4228243499) (lf 837764093523214380) (lf 8560262124484747264048) (lf 4228243499)) (node (lf 14698569923) (lf 8855446078252865290324) (lf 14698569923) (lf 14698569923)) (node (lf 1666396739890462770) (lf 1103489672657010736) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 10537312389) (lf 125354795368476) (lf 108862657576996) (lf 10537312389)) (node (lf 93696104730989123407855654) (lf 8412724202890844700724) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1558297154224275482) (lf 1103469878763061256) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 1040505) (lf 1103512766159634536) (lf 1040505) (lf 1040505))) (node (node (lf 6936696433977169445004) (lf 1008892086894460956) (lf 7010501423015074758682) (lf 6936696433977169445004)) (node (lf 105015844126878) (lf 1116994970222854202) (lf 105015844126878) (lf 105015844126878)) (node (lf 7181475939) (lf 1103483073708097556) (lf 7181475939) (lf 7181475939)) (node (lf 3211569) (lf 7010591485112017682440) (lf 3211569) (lf 3211569)))) (node (node (node (lf 1597587) (lf 3424627) (lf 8191183108030599725068) (lf 1597587)) (node (lf 58827831877675) (lf 125358016593996) (lf 8191264186018032074788) (lf 58827831877675)) (node (lf 981896882577490058) (lf 1035940071326974024) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 9224444022773874507946) (lf 1103512761327796256) (lf 9224444022773874507946) (lf 9224444022773874507946))) (node (node (lf 385041) (lf 9060286528) (lf 8781442893991406600212) (lf 385041)) (node (lf 1450033) (lf 8265060173910305767468) (lf 8560199078488010473528) (lf 1450033)) (node (lf 9003002018649834406084) (lf 8855446079352376918102) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 9224480056518695862450) (lf 1130525564609478712) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 12416458889) (lf 8264952078723155656732) (lf 107763548586026) (lf 12416458889)) (node (lf 35737953558581) (lf 8264979114614571089974) (lf 35737953558581) (lf 35737953558581)) (node (lf 9224371956382669815962) (lf 1103500665089097736) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3318163) (lf 7305577260705321746440) (lf 3318163) (lf 3318163))) (node (node (lf 12819095707) (lf 116559775957036) (lf 8560262112390119358490) (lf 12819095707)) (node (lf 14161584323) (lf 8634085135074296856634) (lf 14161584323) (lf 14161584323)) (node (lf 1603336999258325028) (lf 16443015204) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3522875) (lf 8191237149027105013768) (lf 3522875) (lf 3522875)))) (node (node (node (lf 11074084997) (lf 1116978478555529244) (lf 8560262104693537964044) (lf 11074084997)) (node (lf 8633913991695816810634) (lf 14362329174) (lf 8781505954281794551846) (lf 8633913991695816810634)) (node (lf 121509793849485) (lf 1026943867054456904) (lf 121509793849485) (lf 121509793849485)) (node (lf 62129856929839) (lf 1103503965503078436) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 1140957193) (lf 963886877550231636) (lf 8191246162823429537812) (lf 1140957193)) (node (lf 3959857203) (lf 1053936879261270060) (lf 8191327250706466537534) (lf 3959857203)) (node (lf 9076798002144061571270) (lf 8855491117547673960538) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 16577650871) (lf 1103500669115629636) (lf 16577650871) (lf 16577650871))) (node (node (lf 85232590957989897477251082) (lf 954848888547180572) (lf 107764890763326) (lf 85232590957989897477251082)) (node (lf 105016045559963) (lf 100064014368822) (lf 105016045559963) (lf 105016045559963)) (node (lf 69825498701911) (lf 1130494775330652172) (lf 69825498701911) (lf 69825498701911)) (node (lf 3211535) (lf 127552476479496) (lf 3211535) (lf 3211535))) (node (node (lf 10805813393) (lf 123157382692916) (lf 7969822190140798730272) (lf 10805813393)) (node (lf 125908377182403) (lf 136347495497792) (lf 125908377182403) (lf 125908377182403)) (node (lf 57731273252903) (lf 16443326538) (lf 57731273252903) (lf 57731273252903)) (node (lf 3260747) (lf 7453151215494289850380) (lf 3260747) (lf 3260747)))) (node (node (node (lf 1188959098322862084) (lf 15301959780) (lf 6051225691885624573972) (lf 1188959098322862084)) (node (lf 103915728511141) (lf 131956831289446) (lf 7969849217236121141290) (lf 103915728511141)) (node (lf 16175079569) (lf 8634085144969901506636) (lf 16175079569) (lf 16175079569)) (node (lf 131407344877742) (lf 1130534359494672422) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 1204243) (lf 126452897923174) (lf 122056126218266) (lf 1204243)) (node (lf 1387139475112755220) (lf 1080962874132135988) (lf 8781650087062056714310) (lf 1387139475112755220)) (node (lf 66526963769417) (lf 1053967665586847844) (lf 66526963769417) (lf 66526963769417)) (node (lf 2056379) (lf 1130534361642156102) (lf 2056379) (lf 2056379))) (node (node (lf 18143888236557) (lf 918820094346887196) (lf 118760812511306) (lf 18143888236557)) (node (lf 12684992669) (lf 1026920779055136822) (lf 12684992669) (lf 12684992669)) (node (lf 123160269373598) (lf 1103509461450686476) (lf 123160269373598) (lf 123160269373598)) (node (lf 3178785) (lf 6493992579054663139336) (lf 3178785) (lf 3178785))) (node (node (lf 8338730055520019054755) (lf 12214845494) (lf 8560262115688654241824) (lf 8338730055520019054755)) (node (lf 98531217821735768226848774) (lf 1008923970718318656) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 9076843046387410583718) (lf 1130504671874973722) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3490135) (lf 7010456379322219577356) (lf 3490135) (lf 3490135))))) (node (node (node (node (lf 1138821) (lf 3539303) (lf 8191102043237306908684) (lf 1138821)) (node (lf 10847144907794593103878) (lf 13690830920) (lf 8781478931584518651940) (lf 10847144907794593103878)) (node (lf 58829174317131) (lf 125352782102592) (lf 58829174317131) (lf 58829174317131)) (node (lf 136355549880548) (lf 1103486373048336416) (lf 136355549880548) (lf 136355549880548))) (node (node (lf 81000834017453136398098442) (lf 98965107228724) (lf 7231862348601457147924) (lf 81000834017453136398098442)) (node (lf 7449600047) (lf 94562832351276) (lf 8191210153817619808312) (lf 7449600047)) (node (lf 48933972369429) (lf 1026937271729553492) (lf 48933972369429) (lf 48933972369429)) (node (lf 2007251) (lf 1103492971191943216) (lf 2007251) (lf 2007251))) (node (node (lf 14295408773) (lf 774704902110019612) (lf 93469628776486) (lf 14295408773)) (node (lf 101717107957927) (lf 1008905281033994292) (lf 101717107957927) (lf 101717107957927)) (node (lf 122610379350171) (lf 1130494775062216712) (lf 122610379350171) (lf 122610379350171)) (node (lf 991345) (lf 6051162634893771505672) (lf 991345) (lf 991345))) (node (node (lf 8117414155484147122316) (lf 1026906485403975708) (lf 7305703371390492999706) (lf 8117414155484147122316)) (node (lf 35738356228129) (lf 1080966172667084858) (lf 35738356228129) (lf 35738356228129)) (node (lf 15369789635) (lf 1103490770289606676) (lf 15369789635) (lf 15369789635)) (node (lf 3391797) (lf 8191183105831576469512) (lf 3391797) (lf 3391797)))) (node (node (node (lf 872488965) (lf 3187075) (lf 7305766414088694906892) (lf 872488965)) (node (lf 90068884532267569981440010) (lf 119860995244116) (lf 8781623046772594769956) (lf 90068884532267569981440010)) (node (lf 1053962173196812426) (lf 1008922871206674504) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 15906726061) (lf 1103475378200330276) (lf 15906726061) (lf 15906726061))) (node (node (lf 81605370723245044590002182) (lf 128651921014848) (lf 8191183112428646236180) (lf 81605370723245044590002182)) (node (lf 91882494649641645491191824) (lf 9150539918246993887276) (lf 8560289150480558047288) (lf 91882494649641645491191824)) (node (lf 9003002018649834291348) (lf 1035945570495938646) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 2007221) (lf 1130511271360757822) (lf 2007221) (lf 2007221))) (node (node (lf 101165808386184) (lf 7822239228152575868956) (lf 127554758180906) (lf 101165808386184)) (node (lf 12416639157) (lf 9150422830154240180278) (lf 12416639157) (lf 12416639157)) (node (lf 14832853149) (lf 1130531058946473992) (lf 14832853149) (lf 14832853149)) (node (lf 3178761) (lf 87970057289736) (lf 3178761) (lf 3178761))) (node (node (lf 1318945) (lf 126455380754476) (lf 7305649331493499338784) (lf 1318945)) (node (lf 15235342531) (lf 8634112156672061128762) (lf 15235342531) (lf 15235342531)) (node (lf 125909316706469) (lf 16443064362) (lf 125909316706469) (lf 125909316706469)) (node (lf 3547567) (lf 7969903241739952013320) (lf 3547567) (lf 3547567)))) (node (node (node (lf 13221601413) (lf 12080701492) (lf 91269397528596) (lf 13221601413)) (node (lf 26941055131685) (lf 14630764634) (lf 8191264187117543702566) (lf 26941055131685)) (node (lf 14832738445) (lf 1053967664244621384) (lf 14832738445) (lf 14832738445)) (node (lf 61030076833871) (lf 1130534359360454692) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 3288473609) (lf 1008923973335646294) (lf 8781559987581718446100) (lf 3288473609)) (node (lf 12148170899) (lf 8043600170231632674868) (lf 8781695118660283990078) (lf 12148170899)) (node (lf 1108007568621101254) (lf 8486529217773582450784) (lf 1108007568621101254) (lf 1108007568621101254)) (node (lf 8120901689) (lf 1103509465208782916) (lf 8120901689) (lf 8120901689))) (node (node (lf 102814874558611) (lf 1053928081825726492) (lf 127556100358206) (lf 102814874558611)) (node (lf 105015911211163) (lf 8412634131997808754742) (lf 105015911211163) (lf 105015911211163)) (node (lf 69825364451359) (lf 1130500272888872972) (lf 69825364451359) (lf 69825364451359)) (node (lf 3326223) (lf 6789095448238279049224) (lf 3326223) (lf 3326223))) (node (node (lf 2617548835) (lf 131953475846196) (lf 7969849211738563002400) (lf 2617548835)) (node (lf 125908377182341) (lf 1008918473160097856) (lf 125908377182341) (lf 125908377182341)) (node (lf 128108608643271) (lf 16846143582) (lf 128108608643271) (lf 128108608643271)) (node (lf 3440973) (lf 90169349013516) (lf 3440973) (lf 3440973)))) (node (node (node (lf 1188989885118226438) (lf 16644137080) (lf 7010456383720266088468) (lf 1188989885118226438)) (node (lf 6936768500368374268044) (lf 136355146301546) (lf 7969822198936891752496) (lf 6936768500368374268044)) (node (lf 16107962512) (lf 9150611993433217990732) (lf 16107962512) (lf 16107962512)) (node (lf 16175194349) (lf 1130507971483648042) (lf 16175194349) (lf 16175194349))) (node (node (lf 14161191059) (lf 131950456062064) (lf 101165807632416) (lf 14161191059)) (node (lf 103916265447589) (lf 1008905279020531764) (lf 8781695132953935151192) (lf 103916265447589)) (node (lf 14564384981) (lf 1117019159881777254) (lf 14564384981) (lf 14564384981)) (node (lf 2007277) (lf 1103509465611436106) (lf 2007277) (lf 2007277))) (node (node (lf 1279039888305635340) (lf 8043744272225569259548) (lf 130856380121176) (lf 1279039888305635340)) (node (lf 69823350956091) (lf 1080963974583681078) (lf 69823350956091) (lf 69823350956091)) (node (lf 53332690018337) (lf 16442884116) (lf 53332690018337) (lf 53332690018337)) (node (lf 3195173) (lf 8191093033839028895752) (lf 3195173) (lf 3195173))) (node (node (lf 10773348923200854310916) (lf 123157785346106) (lf 6789167521225479897124) (lf 10773348923200854310916)) (node (lf 126457193447558) (lf 117656200593472) (lf 126457193447558) (lf 126457193447558)) (node (lf 66527500755045) (lf 1103490770692259866) (lf 66527500755045) (lf 66527500755045)) (node (lf 3473755) (lf 6051252709085342334988) (lf 3473755) (lf 3473755))))) (node (node (node (node (lf 1138823) (lf 3506539) (lf 7969759128750899150860) (lf 1138823)) (node (lf 127005875298467) (lf 15435874376) (lf 7453367401470543560740) (lf 127005875298467)) (node (lf 99739700883462732043010058) (lf 126452293746752) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1630363545428901930) (lf 1130512368859136032) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 112711552966797) (lf 102263641604154) (lf 7305658332095684329492) (lf 112711552966797)) (node (lf 16040468655) (lf 1026915279751872556) (lf 7969876246530466807864) (lf 16040468655)) (node (lf 1531272257522515988) (lf 1080980467258097748) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 2023635) (lf 1103509463866605616) (lf 2023635) (lf 2023635))) (node (node (lf 117110136283269) (lf 8412490002516081475612) (lf 107763280150566) (lf 117110136283269)) (node (lf 135802505322663) (lf 1053941277307781172) (lf 135802505322663) (lf 135802505322663)) (node (lf 122610245066955) (lf 1103483072902791176) (lf 122610245066955) (lf 122610245066955)) (node (lf 925761) (lf 7305541231908302716936) (lf 925761) (lf 925761))) (node (node (lf 4228128799) (lf 1053928083168247836) (lf 8191183115727181119514) (lf 4228128799)) (node (lf 35737953509409) (lf 8633995063081749282874) (lf 35737953509409) (lf 35737953509409)) (node (lf 15504007331) (lf 1103503964429336596) (lf 15504007331) (lf 15504007331)) (node (lf 3522869) (lf 7305766411889671651336) (lf 3522869) (lf 3522869)))) (node (node (node (lf 1409392645) (lf 3383707) (lf 7453367388276404027404) (lf 1409392645)) (node (lf 102815948431523) (lf 136353669906516) (lf 7010591501604692099110) (lf 102815948431523)) (node (lf 1495237412451287052) (lf 1117009263874179144) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 15906676941) (lf 1103486373316771876) (lf 15906676941) (lf 15906676941))) (node (node (lf 1433745) (lf 136348770959424) (lf 7969849205141493235732) (lf 1433745)) (node (lf 97318457409680) (lf 8634058105779951190060) (lf 8560172060188781084734) (lf 97318457409680)) (node (lf 12618104419557713788998) (lf 8486511200076538052698) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 7986798679) (lf 1130525565012131902) (lf 7986798679) (lf 7986798679))) (node (node (lf 118759605141640) (lf 7527109337371195686940) (lf 122057602613296) (lf 118759605141640)) (node (lf 1531963) (lf 963870381587300406) (lf 1531963) (lf 1531963)) (node (lf 14832804045) (lf 16442818572) (lf 14832804045) (lf 14832804045)) (node (lf 3293449) (lf 96766150443016) (lf 3293449) (lf 3293449))) (node (node (lf 53330676293661) (lf 11543756844) (lf 7305658338692754096160) (lf 53330676293661)) (node (lf 1613893) (lf 1116994970625966138) (lf 1613893) (lf 1613893)) (node (lf 9003074085041039229124) (lf 16443179064) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3227975) (lf 8560262102494514708488) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1105927) (lf 1105984) (lf 104463537258516) (lf 1105927)) (node (lf 1351104630041640972) (lf 136354475212896) (lf 8781650069469870669862) (lf 1351104630041640972)) (node (lf 6375989323) (lf 131949851967560) (lf 6375989323) (lf 6375989323)) (node (lf 110621361578709332299202606) (lf 1130511269750145062) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 11879456909) (lf 1053962168901124186) (lf 8781650059574266019860) (lf 11879456909)) (node (lf 12550824099) (lf 8264979113515059462196) (lf 8781541999571487998020) (lf 12550824099)) (node (lf 48934106603593) (lf 1035951068054077536) (lf 48934106603593) (lf 48934106603593)) (node (lf 136904835801273) (lf 1130514570432561222) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 120409073868947) (lf 954848888547246108) (lf 122058944790596) (lf 120409073868947)) (node (lf 9224227824150619963546) (lf 8265105215404137693238) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 105785658228184424664121374) (lf 1103489670241091596) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3244315) (lf 8559982879317617229832) (lf 3244315) (lf 3244315))) (node (node (lf 11476967587) (lf 12214337590) (lf 7969876233336327274528) (lf 11476967587)) (node (lf 1026937276495052932) (lf 112158642372672) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 128108608413863) (lf 16846274670) (lf 128108608413863) (lf 128108608413863)) (node (lf 3375445) (lf 108861046964236) (lf 3375445) (lf 3375445)))) (node (node (node (lf 221195) (lf 837764097751072812) (lf 8191048004439824875540) (lf 221195)) (node (lf 8707709974640019669132) (lf 16644030584) (lf 7453340386469849055280) (lf 8707709974640019669132)) (node (lf 6107619411) (lf 1117004866230616140) (lf 6107619411) (lf 6107619411)) (node (lf 16175177961) (lf 1130514568553513002) (lf 16175177961) (lf 16175177961))) (node (node (lf 46732801187861) (lf 98966515908636) (lf 118757993938976) (lf 46732801187861)) (node (lf 9002857885867424759972) (lf 918833288486420532) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 136904298930389) (lf 1117024657439916144) (lf 136904298930389) (lf 136904298930389)) (node (lf 1941693) (lf 1103503968992739416) (lf 1941693) (lf 1941693))) (node (node (lf 86322065875085) (lf 8265123215508996046876) (lf 6051252716781923729434) (lf 86322065875085)) (node (lf 96114251527134608856825886) (lf 954865381221597242) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 123710025179297) (lf 1103469879568367636) (lf 123710025179297) (lf 123710025179297)) (node (lf 3162411) (lf 7969741112153366380552) (lf 3162411) (lf 3162411))) (node (node (lf 99517413499013) (lf 589888) (lf 7010555471708161441828) (lf 99517413499013)) (node (lf 57729259987013) (lf 1117012562409111616) (lf 57729259987013) (lf 57729259987013)) (node (lf 66528037642341) (lf 1130525562596212762) (lf 66528037642341) (lf 66528037642341)) (node (lf 3211615) (lf 7305631306099873546252) (lf 3211615) (lf 3211615)))))) (node (node (node (node (node (lf 286727) (lf 3391845) (lf 7010501415318493364236) (lf 286727)) (node (lf 1026919682631049378) (lf 15033172032) (lf 8560081973902582349860) (lf 1026919682631049378)) (node (lf 57730333745221) (lf 1080987063388209216) (lf 57730333745221) (lf 57730333745221)) (node (lf 136904835916005) (lf 1103473178908606496) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 1400971) (lf 1080958477629521964) (lf 7010483405318030360596) (lf 1400971)) (node (lf 4228259887) (lf 819749694476828716) (lf 7969876242132420296752) (lf 4228259887)) (node (lf 14698602707) (lf 981901275455766612) (lf 14698602707) (lf 14698602707)) (node (lf 811091) (lf 1130534359763107882) (lf 811091) (lf 811091))) (node (node (lf 99516339626131) (lf 116558702215196) (lf 96768029491236) (lf 99516339626131)) (node (lf 1499191) (lf 954862085505450036) (lf 1499191) (lf 1499191)) (node (lf 1794139) (lf 16442785800) (lf 1794139) (lf 1794139)) (node (lf 8523604031) (lf 1103509466953613406) (lf 8523604031) (lf 8523604031))) (node (node (lf 103914654638221) (lf 8634085118581622439964) (lf 7969714100451206758426) (lf 103914654638221)) (node (lf 860289795624386718) (lf 1035930175722225722) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 1013431976714764448) (lf 1103475377126588436) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3457325) (lf 7305703361494888349704) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1335435) (lf 3482023) (lf 8560081960708442816524) (lf 1335435)) (node (lf 1035927981531652230) (lf 116561923440716) (lf 8191246171619522560036) (lf 1035927981531652230)) (node (lf 129206375243971) (lf 131949851967552) (lf 129206375243971) (lf 129206375243971)) (node (lf 9224444023324234498218) (lf 1130525562998865952) (lf 9224444023324234498218) (lf 9224444023324234498218))) (node (node (lf 7527046286980775231620) (lf 1080966174210916410) (lf 7010555462912068419604) (lf 7527046286980775231620)) (node (lf 16040452263) (lf 1026915279751938092) (lf 8191246182614638837816) (lf 16040452263)) (node (lf 121510599237829) (lf 8412724221582542372950) (lf 121510599237829) (lf 121510599237829)) (node (lf 1859795) (lf 1130514569493037112) (lf 1859795) (lf 1859795))) (node (node (lf 12416360585) (lf 774704906270769180) (lf 127554489745446) (lf 12416360585)) (node (lf 1107989974287311014) (lf 7822257256844736544822) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 9224371956933029675162) (lf 1103490769484300296) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3227907) (lf 6789068426640514777096) (lf 3227907) (lf 3227907))) (node (node (lf 10805829787) (lf 100067101294636) (lf 7969885237237047148570) (lf 10805829787)) (node (lf 5033746499) (lf 8486484160886587736122) (lf 5033746499) (lf 5033746499)) (node (lf 57731139018789) (lf 16845586458) (lf 57731139018789) (lf 57731139018789)) (node (lf 3440955) (lf 8781505937789120135176) (lf 3440955) (lf 3440955)))) (node (node (node (lf 4630814725) (lf 819740903148535836) (lf 8191246158425383026700) (lf 4630814725)) (node (lf 129205167022243) (lf 128657222615126) (lf 7305766428382346068006) (lf 129205167022243)) (node (lf 13758980237) (lf 117656200593480) (lf 13758980237) (lf 13758980237)) (node (lf 62129856929895) (lf 1130512369127571492) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 1433759) (lf 123154362794056) (lf 8191237155624174780436) (lf 1433759)) (node (lf 131953275011216) (lf 1026915281496997932) (lf 8781541996272953114686) (lf 131953275011216)) (node (lf 135804250415303) (lf 8634112174264247173210) (lf 135804250415303) (lf 135804250415303)) (node (lf 16712130743) (lf 1130512371275055172) (lf 16712130743) (lf 16712130743))) (node (node (lf 50031738740763) (lf 837755301054070812) (lf 111063023042616) (lf 50031738740763)) (node (lf 1414162721943142426) (lf 1053942375476887606) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 53332690034775) (lf 1130491476795719692) (lf 53332690034775) (lf 53332690034775)) (node (lf 3260685) (lf 111059801817096) (lf 3260685) (lf 3260685))) (node (node (lf 10625756967207516209168) (lf 116560312827956) (lf 7969786161343779700768) (lf 10625756967207516209168)) (node (lf 97926681079912863791333380) (lf 123151745351744) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1892455) (lf 16845930564) (lf 1892455) (lf 1892455)) (node (lf 3162443) (lf 6789068428839538032652) (lf 3162443) (lf 3162443)))) (node (node (node (lf 1368199) (lf 14630838362) (lf 122055723565076) (lf 1368199)) (node (lf 95119232770189) (lf 136354743648356) (lf 8560118005998136262698) (lf 95119232770189)) (node (lf 16175079629) (lf 954875279644983372) (lf 16175079629) (lf 16175079629)) (node (lf 131957436268774) (lf 1130525563401519142) (lf 131957436268774) (lf 131957436268774))) (node (node (lf 11879587985) (lf 1117015861950873696) (lf 107762474844186) (lf 11879587985)) (node (lf 1387139475112869924) (lf 1008905279020466228) (lf 8191327255104513048646) (lf 1387139475112869924)) (node (lf 53332287332425) (lf 1117015861346893920) (lf 53332287332425) (lf 53332287332425)) (node (lf 1121530463204868280) (lf 1103509465343000646) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 8043618172539877081226) (lf 1116978477548503068) (lf 122059079008326) (lf 8043618172539877081226)) (node (lf 12685107357) (lf 8486511180285328752694) (lf 12685107357) (lf 12685107357)) (node (lf 123710025162911) (lf 1103500665357533196) (lf 123710025162911) (lf 123710025162911)) (node (lf 3473693) (lf 7969714090555602108424) (lf 3473693) (lf 3473693))) (node (node (lf 15235080355) (lf 125356540198966) (lf 8781541979780278698016) (lf 15235080355)) (node (lf 56630687899719) (lf 1117009263874179136) (lf 56630687899719) (lf 56630687899719)) (node (lf 9076870068535266394310) (lf 1130496975293464602) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3539285) (lf 130851279847436) (lf 3539285) (lf 3539285))))) (node (node (node (node (lf 548899) (lf 3539301) (lf 8560027917512914272268) (lf 548899)) (node (lf 1026919682631049348) (lf 16107044928) (lf 7453313358275015016484) (lf 1026919682631049348)) (node (lf 12101532535098123534404) (lf 1053967664244621376) (lf 12101532535098123534404) (lf 12101532535098123534404)) (node (lf 131957033582820) (lf 1103478676466827296) (lf 131957033582820) (lf 131957033582820))) (node (node (lf 80999653353768227677749252) (lf 1026919677798285323) (lf 8191075026037589147668) (lf 80999653353768227677749252)) (node (lf 7449468971) (lf 8043618180232095678508) (lf 7231979461982978293816) (lf 7449468971)) (node (lf 14698569875) (lf 9150593983432754987092) (lf 14698569875) (lf 14698569875)) (node (lf 2023669) (lf 1130511270421233712) (lf 2023669) (lf 2023669))) (node (node (lf 12147990677) (lf 136349911810076) (lf 118758262374436) (lf 12147990677)) (node (lf 11437512784544570728498) (lf 8634085131775761973300) (lf 11437512784544570728498) (lf 11437512784544570728498)) (node (lf 1558297154224209946) (lf 1130491476527284232) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 1040497) (lf 76974940848136) (lf 1040497) (lf 1040497))) (node (node (lf 8117288054694580748428) (lf 8486529180390187106332) (lf 6494001596149522546714) (lf 8117288054694580748428)) (node (lf 105015575691422) (lf 102263037624378) (lf 105015575691422) (lf 105015575691422)) (node (lf 7181492323) (lf 1130504671472320532) (lf 7181492323) (lf 7181492323)) (node (lf 3244337) (lf 7231952413996934955016) (lf 3244337) (lf 3244337)))) (node (node (node (lf 1597603) (lf 3506547) (lf 8560117989505461846028) (lf 1597603)) (node (lf 90067113590792198824411146) (lf 136353133035596) (lf 8560199067492894195748) (lf 90067113590792198824411146)) (node (lf 1053954476615417994) (lf 1053954470104891464) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 16175177963) (lf 1130534359092019232) (lf 16175177963) (lf 16175177963))) (node (node (lf 647185) (lf 117656804573248) (lf 7010591491709087449108) (lf 647185)) (node (lf 62126769446957) (lf 8412634126500250615852) (lf 8191327247407931654200) (lf 62126769446957)) (node (lf 9003002018649834406036) (lf 9150593984532266614870) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 2040053) (lf 1103509464403476536) (lf 2040053) (lf 2040053))) (node (node (lf 14563942537) (lf 810733703289798684) (lf 108863060230186) (lf 14563942537)) (node (lf 66524279136309) (lf 8412553067204515938358) (lf 66524279136309) (lf 66524279136309)) (node (lf 15101305051) (lf 1130522262853320712) (lf 15101305051) (lf 15101305051)) (node (lf 3350935) (lf 7969660047360073564168) (lf 3350935) (lf 3350935))) (node (node (lf 14966579355) (lf 117659287601196) (lf 6789140497428692369440) (lf 14966579355)) (node (lf 15235326147) (lf 9150593969139103825978) (lf 15235326147) (lf 15235326147)) (node (lf 1603338648727093284) (lf 16845668388) (lf 1603338648727093284) (lf 1603338648727093284)) (node (lf 3244351) (lf 7969885227341442498568) (lf 3244351) (lf 3244351)))) (node (node (node (lf 13221568645) (lf 11543830572) (lf 84672327663636) (lf 13221568645)) (node (lf 8633913990596238000266) (lf 123159932829786) (lf 7453376409769309945894) (lf 8633913990596238000266)) (node (lf 14832738501) (lf 1053965465221333064) (lf 14832738501) (lf 14832738501)) (node (lf 69826572574823) (lf 1130525563267301412) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 2214731789) (lf 1053958868151468043) (lf 8560181044298291658772) (lf 2214731789)) (node (lf 3959873587) (lf 1116987274044571692) (lf 8560262132181328658494) (lf 3959873587)) (node (lf 999917878962176198) (lf 1053962168028708954) (lf 999917878962176198) (lf 999917878962176198)) (node (lf 1117028512710705334) (lf 1130522266879852612) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 85232590957989897410068490) (lf 981870486714056732) (lf 108864402407486) (lf 85232590957989897410068490)) (node (lf 103916399648939) (lf 100064014434358) (lf 103916399648939) (lf 103916399648939)) (node (lf 53332690001951) (lf 1103475376589717516) (lf 53332690001951) (lf 53332690001951)) (node (lf 3244303) (lf 130851011411976) (lf 3244303) (lf 3244303))) (node (node (lf 15100813469) (lf 125356405981236) (lf 8191183119025716002848) (lf 15100813469)) (node (lf 125908377247941) (lf 8456306752) (lf 125908377247941) (lf 125908377247941)) (node (lf 61029808136231) (lf 16845979722) (lf 61029808136231) (lf 61029808136231)) (node (lf 3293515) (lf 7969660049559096819724) (lf 3293515) (lf 3293515)))) (node (node (node (lf 9740205138888510980100) (lf 15436144742) (lf 6272586620770541846548) (lf 9740205138888510980100)) (node (lf 97318390243469) (lf 136354877866086) (lf 8560145027595900534826) (lf 97318390243469)) (node (lf 16107962572) (lf 1008918475173527628) (lf 16107962572) (lf 16107962572)) (node (lf 1974385) (lf 1103478677137915946) (lf 1974385) (lf 1974385))) (node (node (lf 1812111379) (lf 126452293746699) (lf 90170691190816) (lf 1812111379)) (node (lf 103916265447603) (lf 1116991671687970868) (lf 8560262138778398425162) (lf 103916265447603)) (node (lf 12691900407449987481672) (lf 1080989263351119972) (lf 12691900407449987481672) (lf 12691900407449987481672)) (node (lf 2056429) (lf 1130522267282505802) (lf 2056429) (lf 2056429))) (node (node (lf 15944730714125) (lf 7896161312436369653788) (lf 122059347443786) (lf 15944730714125)) (node (lf 851282596235411612) (lf 1035927978309894198) (lf 851282596235411612) (lf 851282596235411612)) (node (lf 123160269340830) (lf 1130531059214909452) (lf 123160269340830) (lf 123160269340830)) (node (lf 3211553) (lf 6789140484234552836104) (lf 3211553) (lf 3211553))) (node (node (lf 1351717) (lf 12482773050) (lf 8781695102167609573408) (lf 1351717)) (node (lf 98531217821735768159698950) (lf 1035945568885194816) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 9076870068535266164902) (lf 1130507970409906202) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3342681) (lf 7231817308207136849932) (lf 3342681) (lf 3342681))))) (node (node (node (node (lf 1204357) (lf 3359083) (lf 7010528436916257636364) (lf 1204357)) (node (lf 10847144912193109417990) (lf 14227767368) (lf 7231979450987862016036) (lf 10847144912193109417990)) (node (lf 58829979623499) (lf 1053968763756265536) (lf 58829979623499) (lf 58829979623499)) (node (lf 1925227) (lf 1130507970812559392) (lf 1925227) (lf 1925227))) (node (node (lf 81000834017453136196747268) (lf 100064618348598) (lf 8191093040436098662420) (lf 81000834017453136196747268)) (node (lf 11879702699) (lf 918828887084367916) (lf 8560145035292481929272) (lf 11879702699)) (node (lf 46734814781461) (lf 1035944470984310868) (lf 46734814781461) (lf 46734814781461)) (node (lf 2007219) (lf 1130514568956166192) (lf 2007219) (lf 2007219))) (node (node (lf 14295670933) (lf 774704902646890524) (lf 96768163708966) (lf 14295670933)) (node (lf 105015777091751) (lf 1026919679543509044) (lf 105015777091751) (lf 105015777091751)) (node (lf 121510733439179) (lf 1130496974085505032) (lf 121510733439179) (lf 121510733439179)) (node (lf 991329) (lf 6272523563778688778248) (lf 991329) (lf 991329))) (node (node (lf 8117414157133615890572) (lf 8634112140179386712092) (lf 7453277323980437848090) (lf 8117414157133615890572)) (node (lf 35738356162593) (lf 1116994970222919738) (lf 35738356162593) (lf 35738356162593)) (node (lf 15369789603) (lf 1130512368053829652) (lf 15369789603) (lf 15369789603)) (node (lf 3424565) (lf 8560117987306438590472) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1409359877) (lf 3219847) (lf 7969849200743446724620) (lf 1409359877)) (node (lf 96218878664867) (lf 123159530176596) (lf 7305676356389798494246) (lf 96218878664867)) (node (lf 1679437) (lf 1026937269984591944) (lf 1679437) (lf 1679437)) (node (lf 16175177957) (lf 1130496975964553252) (lf 16175177957) (lf 16175177957))) (node (node (lf 1187979) (lf 131950455947328) (lf 8781478922788425629716) (lf 1187979)) (node (lf 11216124835161333678096) (lf 954857687458938924) (lf 8781695115361749106744) (lf 11216124835161333678096)) (node (lf 1761367) (lf 1080981566769725526) (lf 1761367) (lf 1761367)) (node (lf 2023543) (lf 1130512370872401982) (lf 2023543) (lf 2023543))) (node (node (lf 118757994430600) (lf 819740902544556060) (lf 107763951239216) (lf 118757994430600)) (node (lf 16711622839) (lf 837769594705231926) (lf 16711622839) (lf 16711622839)) (node (lf 15101305045) (lf 1130534357481406472) (lf 15101305045) (lf 15101305045)) (node (lf 3211529) (lf 90169080578056) (lf 3211529) (lf 3211529))) (node (node (lf 35736342749213) (lf 128654404042796) (lf 7969732118148251156512) (lf 35736342749213)) (node (lf 14161633475) (lf 1035930177333149754) (lf 14161633475) (lf 14161633475)) (node (lf 130307766132933) (lf 16845717546) (lf 130307766132933) (lf 130307766132933)) (node (lf 3178821) (lf 8191264170624869285896) (lf 3178821) (lf 3178821)))) (node (node (node (lf 11074183301) (lf 12080734260) (lf 93468420816916) (lf 11074183301)) (node (lf 26941055131661) (lf 125359358771296) (lf 8560199068592405823526) (lf 26941055131661)) (node (lf 15906480269) (lf 1117018059967332424) (lf 15906480269) (lf 15906480269)) (node (lf 69826438324303) (lf 1130496976098770982) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 3288604689) (lf 1117010364392734806) (lf 8191327227616722354196) (lf 3288604689)) (node (lf 12550856883) (lf 8264961099116549947444) (lf 7969885260326791331908) (lf 12550856883)) (node (lf 1108007568553951430) (lf 8634103170363527299168) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 136905775456473) (lf 1130531062973005892) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 120407060603027) (lf 1080949679992602652) (lf 108864805060676) (lf 120407060603027)) (node (lf 102816351084699) (lf 8486421108292781178934) (lf 102816351084699) (lf 102816351084699)) (node (lf 69825364418639) (lf 1103483073171226636) (lf 69825364418639) (lf 69825364418639)) (node (lf 3227925) (lf 7305604282303086018568) (lf 3227925) (lf 3227925))) (node (node (lf 2885984291) (lf 136351522422836) (lf 8560145022098342395936) (lf 2885984291)) (node (lf 1026937276964839618) (lf 1026932871938015296) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 131407277777095) (lf 16443572328) (lf 131407277777095) (lf 131407277777095)) (node (lf 3457357) (lf 91268860657676) (lf 3457357) (lf 3457357)))) (node (node (node (lf 9731907717) (lf 1106046) (lf 7231817312605183361044) (lf 9731907717)) (node (lf 8707709976289488486564) (lf 15704506474) (lf 8781478938181588418608) (lf 8707709976289488486564)) (node (lf 1728595) (lf 1026932873683042380) (lf 1728595) (lf 1728595)) (node (lf 16175194345) (lf 1103489672254357546) (lf 16175194345) (lf 16175194345))) (node (node (lf 12013756563) (lf 131949851967499) (lf 104464342564896) (lf 12013756563)) (node (lf 103916265447573) (lf 1116991671688036404) (lf 8781695136252470034526) (lf 103916265447573)) (node (lf 136904298930391) (lf 9150666053121420951658) (lf 136904298930391) (lf 136904298930391)) (node (lf 2007261) (lf 1130531063375659082) (lf 2007261) (lf 2007261))) (node (node (lf 1279038238836817932) (lf 8265105201110486532124) (lf 127558247841886) (lf 1279038238836817932)) (node (lf 69823350956087) (lf 1116992771602710582) (lf 69823350956087) (lf 69823350956087)) (node (lf 6510338081) (lf 16845537300) (lf 6510338081) (lf 6510338081)) (node (lf 3162407) (lf 8560027915313891016712) (lf 3162407) (lf 3162407))) (node (node (lf 99517413499043) (lf 126456320278586) (lf 7010528450110397169700) (lf 99517413499043)) (node (lf 126458200121478) (lf 1008926169741606976) (lf 126458200121478) (lf 126458200121478)) (node (lf 57731273498697) (lf 1130512368456482842) (lf 57731273498697) (lf 57731273498697)) (node (lf 3490139) (lf 6789122472035066576908) (lf 3490139) (lf 3490139))))) (node (node (node (node (lf 1204359) (lf 3539307) (lf 8560054939110678544396) (lf 1204359)) (node (lf 127005875364007) (lf 15704342600) (lf 7969876235535350530084) (lf 127005875364007)) (node (lf 99740291179273090748661770) (lf 1080992560946430016) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1630361895557480490) (lf 1103492970118201376) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 6346382602072256233604) (lf 102258876825611) (lf 7969741118750436147220) (lf 6346382602072256233604)) (node (lf 11745452199) (lf 1053936877918748716) (lf 8191237175415384080440) (lf 11745452199)) (node (lf 1531270608053633044) (lf 1117009264277127252) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 2023603) (lf 1130534360165761072) (lf 2023603) (lf 2023603))) (node (node (lf 7822230220957683957892) (lf 8486276978811053899804) (lf 108862791794726) (lf 7822230220957683957892)) (node (lf 855785096552530086) (lf 1080962875072053300) (lf 855785096552530086) (lf 855785096552530086)) (node (lf 122610245066907) (lf 1130504670667014152) (lf 122610245066907) (lf 122610245066907)) (node (lf 794689) (lf 7453115184498247565320) (lf 794689) (lf 794689))) (node (node (lf 6375612447) (lf 9150666010240467468316) (lf 8560117997202043240474) (lf 6375612447)) (node (lf 4362543137) (lf 918836587021303866) (lf 4362543137) (lf 4362543137)) (node (lf 15772442819) (lf 1103509461987557396) (lf 15772442819) (lf 15772442819)) (node (lf 3359031) (lf 7453340364479616499720) (lf 3359031) (lf 3359031)))) (node (node (node (lf 2483134469) (lf 123154362793995) (lf 7969876222341210996748) (lf 2483134469)) (node (lf 129204227498147) (lf 14228111444) (lf 7305739406784581795878) (lf 129204227498147)) (node (lf 182524098150412) (lf 116556688949320) (lf 182524098150412) (lf 182524098150412)) (node (lf 15906676909) (lf 1130507971080994852) (lf 15906676909) (lf 15906676909))) (node (node (lf 1302667) (lf 9060728896) (lf 8560145015501272629268) (lf 1302667)) (node (lf 131953275027628) (lf 9150593961442522431532) (lf 8781532989073698357310) (lf 131953275027628)) (node (lf 12618104422856248672326) (lf 8855446081551400173658) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 7986798647) (lf 1103509464806129726) (lf 7986798647) (lf 7986798647))) (node (node (lf 972878685320413320) (lf 7822257242551085383708) (lf 127555160834096) (lf 972878685320413320)) (node (lf 34638576050203) (lf 981884780365217846) (lf 34638576050203) (lf 34638576050203)) (node (lf 14832803997) (lf 16845471756) (lf 14832803997) (lf 14832803997)) (node (lf 3326217) (lf 101164197019656) (lf 3326217) (lf 3326217))) (node (node (lf 10625612834976808796176) (lf 100067638165556) (lf 8191102054232423186464) (lf 10625612834976808796176)) (node (lf 46734412161093) (lf 112155286896704) (lf 46734412161093) (lf 46734412161093)) (node (lf 9003074085041039229092) (lf 16845832248) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3293511) (lf 8560289124092278980616) (lf 3293511) (lf 3293511)))) (node (node (node (lf 73735) (lf 524299) (lf 107762072190996) (lf 73735)) (node (lf 97318390292645) (lf 15033417824) (lf 7010555475006696325162) (lf 97318390292645)) (node (lf 7449731147) (lf 136347898544200) (lf 7449731147) (lf 7449731147)) (node (lf 132507192090855) (lf 1103490771497566246) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 1187981) (lf 119855828156506) (lf 87971265249306) (lf 1187981)) (node (lf 12550824083) (lf 98960878862388) (lf 8191327254005001420868) (lf 12550824083)) (node (lf 66526426882133) (lf 9150639026026098540640) (lf 66526426882133) (lf 66526426882133)) (node (lf 1121531563521933528) (lf 1103500669249847366) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 6862900449933387776138) (lf 981870486714122268) (lf 127556503011396) (lf 6862900449933387776138)) (node (lf 9224218816401005428890) (lf 963870384271835190) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 105785658228184424395685918) (lf 1103490769752735756) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 3277083) (lf 6493974564656153624584) (lf 3277083) (lf 3277083))) (node (node (lf 12013838499) (lf 12214403126) (lf 8560172043696106668064) (lf 12013838499)) (node (lf 8412670172895966150788) (lf 1008922871206674496) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 131407143526599) (lf 1103469879971020826) (lf 131407143526599) (lf 131407143526599)) (node (lf 3391829) (lf 111060070252556) (lf 3391829) (lf 3391829)))) (node (node (node (lf 352267) (lf 837764098019508268) (lf 6051252713483388846100) (lf 352267)) (node (lf 8707709976289488437388) (lf 810742495222071340) (lf 7969849220534656024624) (lf 8707709976289488437388)) (node (lf 14430150867) (lf 8265105231896812109908) (lf 14430150867) (lf 14430150867)) (node (lf 132507057856689) (lf 1130522265135022122) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 10182836931262867980292) (lf 100066027552796) (lf 122056528871456) (lf 10182836931262867980292)) (node (lf 9002857885867424759956) (lf 8265096207105371308084) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 15101272277) (lf 1103458883646619656) (lf 15101272277) (lf 15101272277)) (node (lf 1810621) (lf 1130525566756962392) (lf 1810621) (lf 1810621))) (node (node (lf 103914386186389) (lf 8634058096983858167836) (lf 6789122479731647971354) (lf 103914386186389)) (node (lf 96114251527134608588390430) (lf 963872580610555962) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 15101321377) (lf 1130491477332590612) (lf 15101321377) (lf 15101321377)) (node (lf 3195179) (lf 6494019600652427411464) (lf 3195179) (lf 3195179))) (node (node (lf 125906229502117) (lf 13690830912) (lf 7231916400593078714404) (lf 125906229502117)) (node (lf 40136939708425) (lf 119855223881792) (lf 40136939708425) (lf 40136939708425)) (node (lf 62129454227529) (lf 1103509462390210586) (lf 62129454227529) (lf 62129454227529)) (node (lf 3277151) (lf 7453205258689818394636) (lf 3277151) (lf 3277151)))))))
set_option maxRecDepth 524288 in
private def p36367 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x36fe37586e908be118c74b93571d25287e9ab8ee4815302a49f993c51b6e37740548a1f27e60a9437986f10dda36eca17838d035a064c69f8dbf04ae36ac6d3839d02da2452a18cdf726ae37e2a17c2a527c127e6539822d13f150b6026931ca8570134997541da83a02d2a14c04d00f1506604782b127b71d0c41b878c9a271bac98c4a638112032250fd3f3054a019c3768317072208840ed80bf278a287c6db40a9854a019c05481db1a2602a41528ddd14c606640d881ad03524f6aa07c6e9184e307c3298c18a7b7020ca07941303b6014c03382231b7650649ed86050412094c6d58dbf1baa035c1ce8465000d4f6ea1293db1b55509e713839d1d59506637786eb0dd21a8434c86850bce4d5c6df9425073a38347158e210ce25062a12c6e9141a284c3248a0ea847019c03c542190621d3aa0fc0791a3550763a982b528371cb43c854198c3229caa0bc1a31ba9001600283ea800f0a2437586e905624f043c5800700c61c846db8dcb0efa4d5c11894158c32373aa09c07d00fe379a054c2a50dda02a41c653bd810606149dc40a99b5e02a46dd49d38c321424529488180da1c9605a93bd0e6902a66ee82a50106503c4e98db703ae06a40d681b103321bcc377827700ce0954689888101061bac37480a901ae1c949e78e20910336ac147807f28261e2c390874b0efa08c46df839d11022a8c32b80b4a8270a3c15893db873a36fa721c2a500ce344e18b8220957b208c3af4725851e01fc37586e908be186455e82310efe1c943a680b501ae37842848e2694c70a949ee4a1f80564f6c01786eb0dd206c421a8dbb1b5e369c6e78dd504aa18642848abc93a71bcc37782a50106503c13b80671bba1a94348838b062e087417e941113a627dc6db49d3a82200bc00c80830dde1ba4350869113a6037c051845300f20fd450f85c31a2607c45314d139c86344c1ff8e4693ef1bb411689fb0ca627daa08c6e9136e26f432989b4a81f1bb437481e304a1011e0eb807f08a6111c76d8efb008e0e94008540d8dda0c5c1c4540b80ca4f92a04c2a10719501e024931ca80b0a1403086ed016a1d3c39483890ef20c1c10953d9a7b21ddaa01c6a50d320c941c55401854a0c929ffc17b27c54ff601b806ca7f720d43bb53f9906e1d6a9f9c6f30dde1bb4374827b04fe021c15093f2a7ef1bb49d353f584fe4fce0ee82508f9b20d43dc472b906e1d32004c14b0eb61d7c392872b0e9a1f3405a800908394fc60d493ef8dda4fb614d838ca7d71d7c41187cca7d302d49de876ca7cf0a941c653e5809201e29f1c6ed0dd6058e0428162a7774eec0b680831ae54f8637693df83520e329eec6ed07194f6e0d6939aa7b320d439a53d7866a0e2a9eac335040d4f4e21b841ca7a320f441453c58dda1ba404393c4a79f111c21853cd811210d29e5c72d0ef54f264de871313514f1e3bd80b50e5a1d4a9e2c2a10499083e0e7856c840f081c00c820ea787076410953c185624efe05a878b277b20d43a553bb82d205ac0b68da31ae64ee6028809ea76f1bac374846108ba4ed677693571df54ece9d68e54a7631bac3518699137a26c42a88549135e26cc27c84d0a75f019c15293ad83b608829d5c9b90e1e26f29d4d3a513754e9e05d80bd07194e9638693a38e322a8a9d0c01b005e08129cfc04f26394e7606c8078a7371bb43759399810a059a3d1d31f09a50e2e37683898716031c1c447318e621e8a9c3d3870f494e5e35984f30dc5079e0f281e70d594e560a28172a72703ec09b479590721e5225dc6bd07ce12ea9c8c1b10add4e3e9a48030a71b0d9c087938a8f3f20f43cf538b8d5e0b4419c82fea7131acc23f84f50a7e04442575387907a1e4a9c2c6b305a2045c17f538388f612729c0c5330e014dfe23680c8905b20b434647f18eca1f8641987e08e671ccc3f8850aa6fb14341a187f78fee200c3d5537b8fba4de641e87f0a6ef1abc30486dea6eb039c15e537389761f743f4c83d0fd14dc6376835b06ba0b74125536f8eca1e5e4198796a6db00ac01685a2a6d707ac151824aa6d30a7c125536789ba4d9623c849aa6c7005c01683d8a6c340fc12d9286a6bf077c0ee9350a6bb0d6c9a8808703ba0a84125535b83ba09941245359876210b29abc089076210d29aac2b326a71ddc41a878a86bf1bb41b2835ea6a31bb41af534f80d20fd436483f2a69b0fd42ea85db0d594d2e1b182d105f94d260ef81e10d59133e36484cf268f01a41fa534580d20fca9a1c0890dd210d29a0c6c50ad54cfe34d86a709a11b9636186e48ff720d43fd533d8172030c0e8533b95460d945c7533995420d945c646e78d5e1b9a99bc0c703a14cd637486ed17714cce30a860f0d861b8a998c06501c601e2997c06500f14cb607382c4a657040c0fb8030a6530a74335442d811210b226ac4d50d3a133a993c5830e014c962bc8700a64734ac2848d30a643134426786c9263d4c5604483ab26294c7e03483a907e94c76032931b81ca01e298cc1ab0afe15b298bc06507e94c56220842ca627080c0fd8030a62319043518695261f1504986c36d0e014c2e2a08700a6130a8c126530783c60922403c839100d4c1629c8700a607105c288483b907a20ea980c0f902c14bfe241848500611936325864d01694bf6167837306814bee0f1829f04514be62a3847d0a15) (ReplayFast.packedGroup 6 0x2ec06387090cba19bc1624899818e1ba42ec866c8423069c0d781ad0332031c02f889f1b56370c6ea80d3052253a410894ed016a1d3c4188779018e02fc37486ed2786084ca1b8db6842306b46e18291034e36ac069889f0d4a1a641088329292a017c6dd8397113252aaa10c465276d085ea10821696571bac3768b6506ea2caa9fece2126ae387244fd495034e06b402f86ed1b56370c069829127fa36ec1cb94ab113e0de446054ab834e36ac0d68dc3072e06bc6ea94e90332031c37680b527821d2c129883527ae1e2c6db82b7045a19bca558b8ea7fb4ff469f8035035e3754a7481ad1b860a440d38dab01a6066402f80c729da22029fec1af1baa53a40d68dc30522069c6d580d30332017c06394ed016a1d2c41a873526aa4ff46bb54ed80fe01ec6db94eba9be34faa74c6eb0dd211742308dcf26ae372aa73cb3317111e164008784a9cb539470154d583ba5352a72c33f1d0d538e0ee827aa9c30a5c72b54df81061ba4376826304995126a2480b4a9bb077410254db8e9a02d2a6cce71067e3a2aa6bc0872959535637486ed010e097c12754d3a8ea06faa68c1db1c85533e02f80cd011e01bca66d4730e89532e19f822ea993151c66d54c58dda5312a63c067293953160d693eca9870a6406454c180fe08baa51d4a301692b3614c82bc953f2b343898a9ea97f1bcc37786e90dda09fc13e94bd852e0942575cb1d0e262baaa56c6e90dda52b23c1c8230f0552ee3c294b990021d22a5bc683058952d606e826f057952ce2ee83f6a9631c3c6115455810603741379454a95f0dd4a3554ad83c60a7c12854ab8dd206bc33494a99baa1c246ee54a785320882a52c0170092065c0b253e9a7d2070aa51c8230ea152866ee949f8cf619a2a4ec2992759526e3878c1ea9331c7c67054958dd2525453b54978ea602d2a4ac71314191f7e41c87dea9270b341745491859a0d0a5a3c4351d712cce37486ed168e2ccc99a548f8dd21bb45c48b478dd22d1c1b9837918452d1e3748b7306ea2d1a67cc71d19f12cce1bb8b32a91b08d43c0877f106220dc3bc878d278650d41bb85c729170adc3378666a8ef1c5467c5445859a0b9aa13d4671d71500e75c845f1d854f5e04286e90dda4f5a1c8c1ad07214f5e127824d0056031c9cd53bd881600ec03853b98e3233ea9aac0850dd61bb4078817d02c94c8e1678379068526e606d93bc9363114c0514691855a1a446ee80a9137a26e44d84eff9bce18646fc46918dda0aa4348838c9aff4c8c68549b18e1a26ea348c2a90d221bac34c86e90d4606c40d4866d2806178c26b89a9284e26f44d88551135d214606c94448d230ab4428946d05524f8437986f10dd251e49ee81ad036219b43348691032204440958587135a26ec9d889b309d23bfa348c925017602fc3488d7b1afe4d540b693b11c4d4d569d88dfc9aff4ec46b54d7b817602fc9dc46918de21a4434c86a31a76027ca2280a500aa04dc25984670a0a135c2f18e091bca05ac6c24d3b9afe35ec69d816b1a8535ee0b8816d1af535fe6bf8de102de351a428c6f30de21a44351885105524f84a3b8133024e12bc9eb947927ba02ec0d68191288a24949aa80d12913035c6a35355a78a26b49aa89a501fa3622492c9270e1a2492a3cc6ed066e0e22a3bc85105524f84376838d28ca06c49e2935527623a029aac2a9050a0184374866d0cd2171c337935528694e8e17c820490a321449d1947703324e6c01680850dd651e46ee93c50dd236dc30c84351b9d51e637489b6a8ef04b4a31546b859a51aa9d1c6e9274626daa31cda72823066c6d553a39bba4f146db82850422018437586a10d321ba430c9411137a171c2f8864926ae5132428d3a31bba0a1410880610dd61a8434c86e9282226dc42885f10c92195c9ab93bf28f2518c06b812d0c323882395c0b50e561dfa3bec8350ef94e8e3768389066e4e8c5674d4ba8ee352c6a8548788c6117c03294671aca5216024939ca907519c01a806ca9031bac3748e7d26ae39eaa02c1d9280951fe37586e90862519c21b8035012108660ec85cf043151f603093c3042e173c73d547b90621de2a3cc0d528c6186469549b98dd21a8434c89bd282226dc2f486090c9226e2a3bc25b04ae38daa3ac77128e720c439c54718dd61ba469593571a5151be03093fca8db02a46d9546b85ce4e1c1a147a5907a1e92a34c0d501a24f3c68054678dd61ba404493570862111c6b0546581ae0354687540f98421c346114c178dd2305ca07864f1845518e9e280d701aa3834a30c12d1a2d352e12a8d4aa8bf398c2e78edca8bb4f6c0494743906e1d0a9dfd3bf0565516e9e78d4ca8b31bac3748de51bf2173c9ab8df6a7a31a349e88804a8af037ca2ac053013d514e41b877ea84350843bc545180c250d2a27c649199551367318d2b286a03549aa544b833605b405a809128931d2c41a8740a88f034412d82b2a88b020c024809e976b1bb43748bb70c922ed2a21c6f30de21f06024804b03291cbe22f84631db91cb63e080b50e5e1d52390c7770ef61c8439687350f7e0012394c72928831d3c05a543f816a1d2c3a787210e521cd43de8005800a01c2a1ec8310f7950ee3bd88010f7d50e603080631cc150de0e98250a86b076410a53cf81061bac37493cea86700ac128542f854209429ffd3ff1c21)) (q (ReplayFast.packedGroup 6 0x31c061805f0de61bbc33782b501521a14a1b89b104a609dc13d81db279e088c2ee872f283a3ac61cb8dc28e5f1cbc776845b1df526c6337864d29ae26c402f803900da1ce4418878f05664ecc12a8e74936336bc32680c701861a9434c81db0446088430293d506450ad6a0682110c9a535ca098199018e017c374866d1132178c15a82532a360a0c12b8eb103623c246b589b1279e1cd4779883529ee547e3a580b49d630ad4a8d825704a6193444c80c70dd219b42f1866f0422535ca09819900be547c4d88ee91d6235bc22d93cf1ded547e15a951b04ae0a0c3268899018e1ba4336866f036a0844a6b94130332017c39a8739106a20c43a5878f016a53bc9d9845b1ab654769e78eb8936302ec05f805f00ea53cc03684051d8e00cc4d88d60aa3719343c8d4d71b6d0ad6377864d018e1ba433685e3281a19bc10894d72826066402f86f32a3609ec9e782b51d0239ec73e81b108b650dc9df42b58dde193437994d72a3609ec9e780c70dd219b42f1940d0cde0844a09819900be0a0ca8e81b10f220ad41cb8df71bf2116ca0e551d8c9a031c374866d0bc60844a6b94130332017c7728ef308b64efa15ac2830dde193444c86f329ae546c13d93cf018e1ba433685e30cde0844a09819900be1bac3768791072e0cfca0e82b517022e243c7878d083220c441b8ef71dba1ce43bf8405045e000c038551b8c9a19bca6b8691286e1e441cb89a88f23193406386e90cda178c44c805f1d823adc20282b30f2201d4400873ca8630e5c19f8a8aa81b06d432694d70422031c37986f10dd61bbc374940d08ca11742309431276e520433688990bc63b7477493cf262a519c0c9827b1d8e05b412b840b122d50362a281b504221934a0680a9036550dea7c82871ce9503632694d7281a0a0c6db540d84221934a6b94130332017c05a874b0e9e20d441887350f7a50da758d4d71d0a0a0c05a874b106a1e2c9d982b71d820e74a068eb0a9ff504c6f381d9182d50c637586e908ba1184a1854ed8dd61ba422e84611d724d5c75b54eba9d60a4c14a8e5aa9d739b41488ec2a9d34f3c6b94a1f943e3bcaa50d4ed1da5520e1fb84750d0617a23bbc07d1cba353401d816d01211d262e794ec8cab0cfc30c85091751193632682110332031c05f805f0dd21bb46d38db31baa01f43a494e90caa36dc128802f0eee37741499483182e035406694eb1b75520e06185c70b9e4f1e1fa8dca8eef08446d3864d1baa1ba40638db329d21d2403e819900be19b433485c713a6305c1428776982f4f1c10a46558c9a3754a748db30e9208446d3807d0332031c02f86e9051619546ee866d0cd2171c10a877b10021d4c05a89d381aa1dde33d8dba8cab36cc145864d1baa53a41088da70dd61ba432a89d31b9d19563a480bf00be1bac3749357086a372c1d083ab0b9e371c1ff83eb0f7e20043bd82148c9b36cc0d88dc3035636ac35286990652031c374864d072e2ccc5958dbb29421d241088da700fa0a44069819900be19543bd88010ea61cf405a841908c6520c6e7465585221bb4109837306ee27ea326cdb30e9208446d3807d0362370c14881ab1b56034c352869906520664063805f0dd61ba432682150b8e19543368dbb1bba173c6e593571b9e117c05a874b0e9a20d441b87410efe53fc6db833f0c3208d232ac7490422369c03e8dab01a6370c0cc805f291e4d4c6ee8655182d1d2606380bf0dd21bb40e981d904a236da326c05f0362370c1088da71b6606ac6d580d300fa0a4435286990652066406386e90ef61ddc40088350ea61e2c3a48dbb056e523c337864d0cd237723a4c1ab1b56034c1088da700fa36cc0d88dc30522066402f877b10021d4c05a877910621ebc3c08749018e1ba4a7f8db703b20cfc1be82350cae5282a7fc2111b4e01f40d58dab01a6031c05f86e90dda0934a6f825329fe34fa9fec6eb0dd2117c23193fcaa330cfc4ed55178c3239d260bc29300be035405a874b0e9e20d4418878b0ef20adc10a866f0c8e171c60b5353850a031c374866d0cd2171c337821526a60ada41cc1ab0362385a415c83910561a32a5cd4b90ef554561ba89daaa27094c11755119bfa06ac6f0550f8b0a1342595c6eb0dda2cac1b983771755543637586ed167e2ffc1bc8b80aa17031ca84c6e9293d541e02f9500aa0b51cc3c7550388a611c2a80c03900d953fe01a816d011d535674394d51ca953f69e78e7ca9f7527c73854f9851a0a0c74554f7818e1ba422d845f1dca3c2ca7ac5e30cd94d5630c8ef29b0b00d401b8d4d26aa3612a79c05f277953c614a8e86a9df535c377866f0d0a178c73d8e931c3a3adc14680d527670e5c15b4e37a9ae38dc9d6c0c701864eb244fc307018e030c9d94211842252540d381af035a066402f8db31b56370c6ea94d701a653a46db807f051a02d43a5874f106a20c439a87bd113e0c1ca778dcf0c3250dc6ee54ef818e030c05f805f0dd61ba49ab84351b9600bc1d083ab0452371c2e394ed87fe0faa44fc1af1baa53a40d68dc3042236cca6b8db7051a069c6d580d30332017c03f80b50ea62004412875110461ec43a788310f7a1d2c41a8735292a031c06180bf0dd61ba4a1b8ddd0e1218641bf8dcf072e10d46dd802f113e52ae2e38222a86f031c02f86e90cda178c44c85c71b9637642028004913f) (q (ReplayFast.packedGroup 6 0x94c0a7800b045d0ad63aa80b4808f0dfc00382110c9a535ca098199018e030c05f805f0dd61ba402381a9035637641bd8dc7275a02d43a88753104620043d888251c360ad49ab8839067e227c779870906fa0e04183871d044e171c32e489f867e1ba4376889ea82b509c6ea48399e16142471b42b5a9ae371c19f86eb0dd23bb477285090e123b741c08435060e0ad2023c37f0c9a031c37586e929ea06c41bd804729ee4d5c44c87279bba117c6e7437b86f60a341478eb711323b0a1bdd4d71cea39ec44c93b6808f011c1bf82110c9a535ca098199018e017c37586e9016a1d3441b875b0efe372c9ab88992a360dec0a4800b046a50546ee437ba9ea546c0d88233867e370a023c8391c36011c1bd8e2e808f1934a6b837f2942001c10894130176017c0b6804708be519c6e7404782da02cc0a181450dd21bb471b93bb1ae61064209825304de2e741198e55008e1e044188726a943520422f8e86907353d40d8864d29ae386c41c9455a76e548241cd4f51c3605140b4837f000e084432694d72826066405d80bf00be1bac37480b50e9a20dc3ad877f0f92546c6cb935728aa38bc41c8e210836186420f8233086e023412980a51a8d51560a28169000e084432694d7282605ac0b68d771a7e5154a554d9782d238740b5816d1b2e3584a2a8d7b2942391aa7acdd50dd61ba428494f529ef0dfc6e554f5a6ae373a9dac16d28cd4eb606386eb0dd25424a108ee529ee26c271bc6eb0dd24ed26ecc6eb0dd23adc75e93570a123ae26e3d4810a123a021bfc2110c9a535ca09819900be386c71b837f1c06379ca7a828f01690dfe6e393ad06fd371ea858e371c36084432694d72826066402f8dc71bb2544405a4dd9800e084432694d72826066405d805f0e961d3441a88370e6a1db43ad814b000236ac0e0806f0ae6101423a86831bb1371e71b8e1b04221934a6b94130332017c6e395130169548673a828f1d85544e32694d72a2354446ee4dc7a75a371c0d88dc29b8f38dc32680c7018602fc37586e91baa14246e784351d620eac6e3550ba75a0dfc70d8ddd0c9a535ca859511851e36daa85c0070c9a05a471b821129ae504c0cc805f016a1d2c41a87351b5654060b6805f1a7e5154a808daea9eb38dc70d864d0422031c06180bf0dd61ba4a1284351d620eac6f954f1886e10c2a55cdb71a7e36bc6bd94a183ae544a9d6d51b1c364eb4a1282110c9a535ca098e370332017c9db80b50e9a20dc3bf833f295608bc12994a0a957386c32683e3000e02ec06380c303a61a8434c8223296e179aa50c007287f02ec06382bca84f14246e754258c9a535c108940da92a3bfc70144238c32108a9eac6eb0e1214244c153b7851a53c29d6ce371c36084432694d72826066406380c3017e017c37586e9086210d422093ad1d0e39e414a8eb101694eb671b82110c9a535ca098199018e030c02f828d016a371c758c74f10621ef41d0802f00be0ffca5583ea9c9f00ec1ff806e9c6f386c2318ddc9c37542c0034b47886a39f249dc16d1275227e30c87051771226637494f488370a3419f800d001e053c20d8234800f001c6dd42b5805e0882003c2110c9a535ca098199018e1ba415a80070cda22642e385e3113e0a1c70d81ab168e372c6ec8e2b880a27e25a3c6ef0c9a535c10886f30dd61bb45a38df71dca39ec774845d067e3b74a3393cf262a095c13d8ec708162a325a3c6ef0c9a535c10886f30dda118422d95111d023c24779833f080a4f3c6b5827b168d386e44f82870dd2031c00386ef0c9a226433685e30b8e0ad410894d72826066437986ed1bc238347158e1d067e10144fc845b1c424f3c13d8d47168f095c54649f980be50fa44fc2b51b560dfe0d48dc2800f19340548dc31c361934a6b80a9286e0ad410894130332017c37486ed113e0dec05a80070e9e37847068831067e2e3c5c487bd0c322d1a1bdc45f13f1001e0d582b50c9a02a4a6b94371c36227c10894130332017c05a874b0ea220d4411878b0f62001c38495111d020cfc1bd8307275a3ac4727400784221934a6b9413015250dc0cc805f016a1d4441187b11c360dfc183837d0e9620d439a82b5113e001ca808e36800f084432694d728260664a4a822d000d227e108864d29ae504c0cc805f1c5e3a1ca7281ab1e164edc05a874b0ea220d4411878b0f620dec44f8eb184aa0ac270dc64d01520e646e14b4793f202fc02f86eb0dd21c243298b47035638849ab84351c3a0e841d583eb07fe386a5a3c0bf00be1bac3748ef326ae10d477283a1075652824fcc6eb0dd24ff423284630356287a4d8d3571de519463898cce8c9718645a342b58c9a031c37482b50cd202a475882b50c9a1ba40638669015226c44fc94d7286e3774108864d29ae504c0cc805f27821ba43258651184527e637480c70cd20abc4fc94251d8527e615786ed13de0abc37480c70cd2084432694d7284a53924d8c64d0dd2031c15a86690152535c37689b113f22e2c60f822d1b6d27e6a6b86e90dda0e5c4fc8e7493631934a6b86e9018e0ad433480a9286e1bcc0da82110332017c37886ef27aa0e5c4d88def011605b40c9827b12454f56a0986e90dda50746138b8b183e195ca728ec293630e5c76189b108be118ca1349b184221934a6b94130332017c9df42b584221934a6b94130332) (ReplayFast.packedGroup 6 0x1c249e7809517722edc3238bbb08ce2ec42a384d71749025603e805f016a1d2c41a87410dd202243758431086e051404a947f1a9a35542e786729daf017c7768e4f1db53ac600e8e871dae03341bf48aba82a022400e9421034601f402f86eb0dd23c24455806729ae371c9db80b5262a39e475884349e13022400386e90dda032c066837f04a2008406448ab803a0dc4a7586e90dd650540449421034601f402f86ed016a1d2c41a874111563b5c77bc251005e10d2774c03501253b5e384801d284201f40d1837129d6017c05a874b106a1d0434c86e90dd650549ab86a10be202243768dc71cae173c5db814506fe00d4a7880909157022403e86eb0dd21bb4743824d04a2094c01781dd0866395421b84470072024c6b94673816a1d4c40088250ce61972454c0d301aa53b471042339cfa1bb419f8709115622a406480eb284d007603e800700be1bac374801d04663b5c0449357275a10d47728e8107563b4c01d83ff279e35ac0668b4705020a741538e9b1cce095c0ec822f00e251cc3c04b4781121bac374843500462d1c3344ed78466007403e805f0dd23bcc76b8281053a0a9c15482a31d36399c75e8e8101aa07640d08ee91dca3bdc20c948d26693bde02f86e9016a305c3a585c7106a199c98f87350cee3b4c9de8f089dd31ba422d8c170b8e173433386771e113b5e1198ef3003a01f400386e90cd219ec33b8e9b028e3c24740941705060354374866d0b8e017c1cc8ee51132399c0ec9435182e1de420c88310f0208d21ccc0d508b638aa119c07d0dd61ba40d1850904660304140829d054e0aa415183991cea376475c8e8b1cb610c4220843501aa53f41d087291d821ebe2e386770ccd0e6611982a3054e0a7414080c10a12068c00e807d0dd61ba41cc935708624f3c220843507421ce476e87af0cee119ca7b8ed71d8e102c7744ed7880a0ffc76b47af80be1ba433385c70e5239843d78e928e53017c23087291d953b7606a80cd1aa93b2e02f87bd0ef20fac1ff94351cb91ce628481a300fa017c1bf94811cf2033401a846129f50e6615182a7053a0a0402f8e7d1d2e398c06a87af0cde198c33b8ef729fa3b7498f8ecb0076102c038873910621e3c1cc54fd81aa11842e68e2a8f5f076437486ed0cce171c10a8c170ef2154c4188bbb0f021ebc11782af06f953ee1ff8047808e02d24fcc3ff13f13b0e337839987320ada119c509000e1ba437682330cd23b0ca55c6eb0dd252aaa7bc6ed173215245c954eda7e23a5a119c509003a001c37586e90cd219b433d86770b8e051c119887f2957022421a8023168d21fe00386e90cd219ec0a386ed284e21fc42d80c890ff3a5c37986ef0dda21fa119c509034601f4a40837f04663a1423080cd050e38aa0a3c6e90dda021c1288021028d21fe0418d6504f6095c43f54279d2e39f437986ef0dda03a406f8e21284b359413d93bb84ae50c25a3c6eb0dd20224a138430828f1bcc37786e90dda021c1268251019207749dd401d828e007406282a9284a3af200ec0070dda00741c68ebc803b1ba4376833f284a3a04010801d04a1051e0a2814700fa017c5a394ab05020a7415482a31b9639d4a768e8b019a00d412b9449011d52ae00386eb0dd219a4a558089086210d423594f580460322a55cb470a12001c3768ec3871a3ae25a3c5090dd61ba4376833f1d86008400e8023018a09445a35425800e1bcc37786e90dda0cfca128e80a9530aa41c6542788d60322761c0070de61bbc37486ed067e3b0c6e39425810e0a8c126825103ba19a4064867b2777037c13f53ad8dda021c37482a304a200bc37584349d870cfc2848145028e01f4003805f0dd61ba41f184611d8603a44e98e7d06fe022421880cd006a032421b809105025122761c46107c6142403e805f0dd61ba44e98e7d1c1a0dfc044843101a600d421b944b05020a1ca7d49d38d421a643748087295a0a8c326c6690cda084633b85ec808f1d3ca398070800f1ba40638211000e035406680471bd2350c9e7949f28490dee3748669113219ec7494047808e06ac0d4864d29ae1bac376837b13a636dc6e1833f29522eaa4e9c0470356001c06689d29c374f3c6b54dcb9d7a356c284951c93a750549e78d3e86ff3a046a8850929f90dee00380c70dd2274c33442338cf639c2023c00701a636aa003c64d0422031c37586e906fe001c6fb935711325092003c37f000e084432694d728260664063805f008e08cc0d481ab06f64eb405a874d0ea220dc411875b0efe1f243ff8dcb11321ba43758dcb26ae386c9aa8ddc9c371bac73a8e811d0e1c242ae87558e3e2ffa119c04706fe084432694d728260664063805f0dd61ba476181b106f6386c3aa94f726ae546c119875b106e1d3439380b4846708cc0a647559c360dfc37586e90eaa365c9dad3570e4d365e70e93b50e5d1d56a8d8e1b018e19341bf8ec303620dec02380070422535ca0981990176017c37586e9016a1d3441b875b0efe1f243aa8d9726ae4d566e18dcf0836108a6cbceb7067e365a761c64d29ae386ca888e1b0c9a001c1bf93ad008e0844a6b94130332017c37586e9016a1d3441b875b0f923774761814b001a372c6db93570846373a761cdab02d2084432694d72826066402f80b50e9620d439a9501000d20e638493548eab38bc76193bb067e)))) (q (q (ReplayFast.packedGroup 6 0xa3403e81a100be02d43a788310f7a1d3441b877f0eb608ac1b8801d000e1bac374841b0ce615c42b682ab096e0fa41f784050806171c333857b0cee3c0a599c3f5067e2ccc14c8e4710fe3bea723c3f5051a01f40d0805f016a1d3c41887bd0e9a20dc3bf875b003a106c3394b3387c61a8434c86e916663bec14e86690cda19e42f64b3387ea0a3403e81a100be02d43a788310f7a1d3441b877f0eb6007400386eb083619cc2b8856d053a22ae25b83e90af6100c7824673800e017c37586e90ae215b425b83e907de100c2e3866d0af63c121fac1a1003a01f437586e90dda0fd4208808926ae10c421a8437005e0eac33988ab275a0944127829704a62ccc71b8e931d8e00eca33945d1ded2cce37486eb26ae118c76d94e91dae00eca6680929157022437586e9086a0eac003841102821bcc37894811cf2118c1ff8e87279e2d1c98c8d5103260a74706816d1ce20e5c4a446738dd6001c2b884b701121ba421a83ab074200bc9ab837100be1bb433994ad275a0944a758297016a1d2c3a7883510621cd43de8ed71c8e017c1f483ef07fe173c72e46738dd6001c04486e9086a0e84208805f290219cc3de88310e9e02d41408b47276d0fd65da87270f220fd2339c00700be1bac2b8856d096e0fa420188aa87eb393c00e8db71d96398400e81a100fa36cc043829500be02d43a588350f160dc435286990dd21bb476980c51c8e0ca46dd83f5049e094c15882b31666191c324867287eb1d3c418877900be00bc0e982150b8e0fd2723c0870e9620d43c587350dd21bb47498ef704a6093c0ee95071c8d3bde14a86eb05620e5c98c8e1c9da7001c0a34e61852a01f40d0805f016a1d3c41887790e9620d439a83e31cc2398ca2f8215000601b2730c07d00be02d43a788310f7a001c37583a71cc215c42b684b707d2100c732c57b1cc939861d3805f016a1d3c41887bd000e1bac7304ecb810e001c37486ed1d630a5c12880211cff03ac0644e618b9e386e70d83ee9c9f2ed46ee4e1b896e15c26e5c74b106a1cd4a8394d4976b001c3a48bb48eef1ddc4e98e7a8eef0f8c22d87769b8f0a1c1488e58976b36dc4fcc2a3028d22ae2bd8e7e8f630f8c3bbc9d31cf91d26374829d293d007600e8dd4800b1d2403e81a100091d260668e1a800b3c2c14786e90dd64d5c77284630112017c05a874b106a1d040028e9b279e1ca46b540058dd21bac9ab87771e163b94231828f00be02d43a588350e6a1d3c41887bd0e923c2c772846300be399c2e780048eef1ba437593571dca0ffc98a8ed286ff1a0c996437d852e537a04ac00727dd007600e8007282a02541bf837d0eee03346e582a50f6e02a23bbc095003a50541bf837d1bba0a3c0449421034601f402f86eb0dd202d43a588350e821ddc0548e8b0e52372a3bbd41506fe1d26003838185321eda1bec1a300fa0cfc3bb82991e12022437586e90eee10d41d583a1005e0a64146822b26ae508402f86f30dde1bb405a87490e9e1d443a987091062208c40087bd0f6220941c0837d279e09ec54989f90cba22ac1578e9293f30c1c03385c7044922ae02f865d07d60abc1ff8e8e8eef019c04480070eee032c0644777851a08ac37486eb26ae5084003805f0de61bbc37680b50ea2208c3d888ab0e921c241be93cf262a52ac13d8bbb15260abc7478b9907fe3a4a3a4d421051a017c05a874b106a1d0474f80890dd61ba4a74872984ae53c4774437f812a505400e877706fe1ca40668dcb05363c22394c01d282a02543bb837f1bba022437586e9086a0eac1d0828126ae50840d1807d00be02d43a5874f106a20c439a87bd0e920a6c6e387290b9e393c72e4749803a377402f8dd91cb61d2475a437f81121bac374843507560e84140869926ae1a842f89421034601f402f86ed067e0dfc05a80cd28ce53a43848bb70b9e516a1bfc6ed06fe1c244fd437f8e9e20c43de942100be3bb476d837f07fe15441f44777a82a001c3bb87b71e111dde04a801d13f2377414786e90dd650549ab80892842068c03e800700be02d43a5874f106a20c43a08bb51b8e4f3c98a8431086a10dc01183a101923b2c07485cf0eee38226e3ceb71cc250147494bb5915650523dbc0890dd61ba43db49f9803a1a6437486eb282a4d5c35085f1012a068c03e80070dda0cfc4fc8709176e2ee432394ab177527e64fc80cd29d127e673681d9051a1ba437593570112508402f80b50e961d3441a88370e6a1dfc11788ab1d3e3b5c12b83ab1ae6112c21948ab8dd21bac04480070f6f03ac39cd4f508690dfe37689fa812b001c376809506fe535c9f38e7486ff007404a8ddd282a0224a1081a300fa1bac374837f0e720a041508297086a376472d8e8b0756173c06a89f91d691ce61bf941501121bac37486ed1ded0f1e37486490c9e2ed40a2899686ff00747438e570526505404486eb0dd210d41d58738812b5054044801d2842068c03e805f0de61bac37786e911560a042188435086e00bc00d83a107560254a6b82991b8e39e4738803b07fe03541bf80b501161d2c13d88350e821edc04983c71a9616941044095a82a022437586e9115610d401782810dda3ac414b824f012a3c269e78edc812b094c00e86990dd21baca0a93570d4217c40448435075610c4a1081a300fa017c37686a3016a1d2c41a87351dae) (ReplayFast.packedGroup 6 0x199c0a782130cde0dcc15b48dd8dd61ba46688ccd0ca63322397ce8b1d8e3a7a20dc9131bb90dee00e80070dd61ba4156841b00ce0a645ce872f06f6377407580c911c2195c46e472f85320f8c3db87490e5d2e765ce941127e2344c4af4b9d88360a6400386ed071a398420d829900ce0ab400e800706f62e746cbcddd01d61edc6cb80c897231bac3768b909d971bac7438e750e1203ac47080c89d8f1bac376833f0e122eaa730c7491bba106c003829929ae007403e805f1b6e1edc1478dcf016a26c4765874c9b2f157475c4b9d8532535c033801d000e1bac3768db717230cfc4508e7e800b007403e8f0b1d02001477989b1874e108a4afc1a103463af203ac8350e6a01d220dc0070dda4fb420d4217842e02d241cc28b2785106e20d8dc28abb1bac37480872a2e237220dc01d000e1bac374841b0aba1d2441c93b511bf1bac003856d003a050437986f10e5e4f3c98a93190af6064c7638d971dc210244af48398dd6001c2b6801d02821bb41f184630e5e1edc98a857b052e2e74a728b908abb1bac374874928423c2c231845f13623a4a20dc41b034201f402f8007003a1d24a7580b50e9620d43b686eb0ada15cc352869926320ca46d58b2b0389106e00e80070dd61bb43a4841b1cce39b438480eb1756237c47080c9067e538220dc1a100fa017c3a494eb016a1d4441187ff003a1bac37486ed1cc20f8c9ab841b0aba0cfc5d488391755157603480070aba38de740856181d63b0a2aec06903421d2400e86a10d321c242b0855d096e15cc07594829b9705b49ea441b834201f402f80b50e9a20dc3e4877f0eb6007437586ed1b9638dc075833f03b2106c20e88a1029a08bc21b808d02d2094c0528d729cc3007400386eb0d421a6437486ed0be23a4c76985cf11b2331c5d38ccb067e1c243248e811cc2332276dc7090ac2332c1f38c4a9da7007437586ed1e16372c767c33f0e0e2eaa765c8370f913b0e0438297019110c604484309d271bac35086990dd21bb47728eed0be21c246658bab199e237c323833f19a239ec730c2971cc1399602f80b50e9620d439a80710006305a730c6e90dda021c1268e5d857603222b0c7090ac138763848a54972b395c1be8d4c8e4f356c1be8e748287068400e807d001a0e9c0a7833f0f61007600386ed003a050c39380d301aa29cc9f683f48e4f1bac00e80070ada15c40a086e91cba19145ca8e61263215ec732935728c651b43938e1c9d1f1db40e24e1d80fa38741508dbb280a36da732c6990d46134a730c095172939765ca8ddd1c8f0aa470ec00727b9355627c84d2972b050c6e14a738dd629ca455c3e31155193635086990dd20a043264a73a632385a455c6a10d321ba432643ed88c60f8c37580070ae212dc2b6805f14e60e841d38a8d28be22ac1f64a8d8dd64d0a539c4630dd6001c2b884b70ada017c1f483ef0806173c732494594da29cc3298a7a927729ac536864914e1244e14482931cb1050e00e86eb0286034c44cd3191b55104e03394c287eb1bac98c8e10878f1bac98c8e0d06fa351a1c0ce8706fa35ca0a1c01d000e1bcc37586ef0dd21bb41fa822b067e104c208808926ae10c42b6814311320f1c1c08e9328ce391c72e808b04ae38dc32b827b15250f1e04486eb0dd2007421a9357000e15b4011822b02821bcc37886ef0dda0f1c5cf8e9328ce022c12b931904f638740c9816d12250f1e37480890dd610c49ab841102821bcc37886a10d321bb471b85f128ce022c98c84671b2e064c4a283c7128d22660a1801d08260fd419f84631132022437586e9086a0eac01180070ada10c419f822b0de61bbc3768b9f279e4c642bd846704f624ec5ce8b95151a0abc5bc4b9d88060ffc767493b8de61bc40a081930dda3a3c6aa8e1107fe24ea44cc0890dd61ba400e8435075610c40a086f30de21bb476d844729d20ffc98c8e2f032624ea0a1c6eb003a001c209856d0ae212dc04486e9086a0eac1d08431086e4d5c1fa828d034201f402f80b50e961d3c41a88310e821ef444c8ec70076050c6d983811d26519c12b80928287104c04486eb0dd2007421a83ab26ae001c2b683a10ae212dc1fa828d00fa068402f80b50e9620d43a788310f7a2264763803b0e9a20dc391874103b200440a1947e9133017c1f4840307fe15ec76744138826373a339c2a71131104e00e83f50ce61bac003856d067e1ba4376845f082610645ce8e611bba391e1538e469cc30dc435286990dd21bb419494e69cbb1bac37486ed1d264c6470e8e4f872e2e22723c6e908ce19a25cfc29d1cfd19ce1fa8673113e373a339c67307ea0a3403e81a100be02d43a588350f160dc400e8ddd1c8e2e7c6e74e478dd20a9c334866d1c8e176468994ee9c8f0a64156837a973f1bac00e80070ada0fd4146807d0342017c05a874f10621de43a688370efe0cfc37486ed1b66076411a84171bba2ccc3338467173e2dec1bb93c29667017c2e38c168ce70fd419f801d000e1bac3768673113e15b44558705173122ae201857b1ddd19ce1fa833f0ce622ac77d82a710fd22ae1fa828d00fa068402f80b50e9e20c43de874d106e1dfc3ad801d000e1bac20d8e47054e15c4455856c8ce72ccc1fa828d00fa068402f80b50e9e20c43bc874b106a1e2c37486731df6398c74b94350b8e3b0c333467387ea)) (q (ReplayFast.packedGroup 6 0x106c14c80671b2d02ce038833f003a1bb437589f280e3007400280d5001a034c375807107ea3a2c74f8e1d1d3501c6003801d000a033400680d3078e1c9c038806729ae0a647658e8080e300140668b9501a60f1c0068381000e007437580711d2601a470e8e3680e31bac350869907c6173c2f888d919961c2471b400d800a035400e80070dd61bb43a4800d1d160cfc4f94005803a001c1bd80050166053420a8ddd015201c42318ccd0286528220ace47029b00141bd801d0dd61ba4376814d082a5084038855d067e2ea45d586571e164c64717839717011576002841528421bac37494031bba3af49ab846311bd10560a68005000e106c0338673054e2d1c20a8eb708b63ae220ac6e90cd2001c5a3801d0dd61bb419f887f1752228420a80c908d62e6a20dcdc3003a0fb635286990652085a0a6c00506f6007437586a50d321ba45da942100e23774231845f2942021ca56814d2632237c9fe935706523ae40a7c3972a19053637586e9143d01c66df8e9e801b27e4738400586f600746648005001a3774054841b00e2050e02f806b0dd61a8434c86e90dda27cc52a8a530ca608b430c864914a251349ab85f080e30dec0028007199a36da006ce47000b33241bd801d00fa017c37586e90c9a01c4a6b9437016a1d3441b875b0efe1f240a183ed000a05346ee8eb726ae3ae42ae861908461084006800f086e052c118816904a6095c6ad80df01490536a1b864d00fa1bac376833f1142053c0a6800b01de05a4117825304ae0954a3393550f6100161f681430c9a01f402f8cc906f601c4a6b9437016a1d3441b87c90e9620d43a0801d0dd61ba40028ddd13623ae404493cf0e52356a002c3ed0286193403e805f19920dec03894d7286e02d43a788310f7a1d3441b87c90efe1d6c00e80070dd61ba4376833f17522eac450814f029a003400580ef02d208bc129825704aa1ec476386531c3600123d8cda31ae6395402b87b08f23019ca5943ed8f2201c210bcb2b2a19050e326807d00be33241bd807129ae50dc05a874d106e1dfc3ad86e9054e050c10b866d0ce6171c2ec8eb71c563b0210bc2a700ce007403e80070dd61ba4376833f1142053c005822f04ae2d1c33680c910fe171c2ec80df1ade19cc1cc8d6082870a9ca6b86e90cda19cc2e385d91cf638ac74240718c9a007403e805f0dd61ba40a194eb016a1d2c3a6874f106a20dc41887350eb61f243bc83ed00e2085c75b8e5b1bba4d5c75c94350846171c1d2931f1d69085e326807d003a0cfc0a78001028f017c036407187da193403e805f028653ac05a875110461ffc3a688370f921d2c41a873519920dec00e80070dd61ba410b8eb71cb639d40349357028e3ae405e88dd263e3ad401d83a500e21074204843707ee3aec23884b7098615cc2ad8ebc91bb021c05a874d106e1f2437486ed0b8e305c0e9800f049e10741298437277e19bc23942179b66193403e805f028653ac05a874b106a1e2c664801d0dd636dc10b8ddd14aa1bac37486ed0ca6193c5d48375056d085e04380b50e9620d43c586e90dda085c60b830703a62cac127825305610fb6326807d00be050ca7580b50e9e20c43bc874d106e1dfc3ad874b106a1cd466483e307da237419f8e5b1bba173ca1a48dd8d321a842f8801d00fa1bac37486ed17522eac450814f029a2e9c00580ef02d2194c1178da31dae094c12b80591ae61ec606f809e87db1a640a186a107c617c4a75864d1992007403e805f0dd61ba437683ed1cb639d46ee80870b9e331c60b8ccb03a619241278253277d0fb600e81430d321a841f185f10c9a01f402f94eb016a1d4441187ff0e9e20c43de86eb0f6239b41f68edb1ccd1ec600e837b02861a6435083e30be2193403e805f29d602d43a788310ef21d2c41a878b1992001c37486ed0f62021c0a380bd11ba19bc9df82b704a62cac127830703a6084a46ec6990d420f8c2f8801d0dd61ba447085cf12262372470c01d07c601f402f80b50e9a20dc3e4874b106a1cd43758ed7262a3bec1d38ed28f630f8c37586ed1d0e51f42e78ba706f2332a0a1c64d06f601f402f86e902862384a7c80b50e9620d439a87b11d6e396c0ec8b330cce4c7c33b8eb5277a3b023d8c07d00be02d43a688370efe1d6c664801d0dd61bb419f8bab1142053c0a6800b02d208bc129825704aa1ec402f80b50e9e20c43bc874b106a1e2c37493c316660ddca4548e186f6001c47089f91ce92386326814319920dec00e807d00be1a9434c8287016a1d2c41a878b173a520472b88e10cde0adc1948b2a91c301f402f80b50e9a20dc3e4801d0dd219a433380bd166611cc00793d28c9b06840cd8a7312bd050e0a1837b29f2332400e807d00be1bac37680b50e9a20dc3ad877f0c9a396c19f88a1029e05340058169045e094c12b82550f633534a2b8e328c9b1d3c41887790e9620d43c5805f0dd24f0ca1a83070b8e1734333866f0cee0adc5958ec082870f8c664801d00fa017c37586e913a6193473a81a1016a23843a6840507fe20dc7428e790eb61f2433b9315028619a43d880bd1da71074732c43708e539866668e710c32294a666c2a1028d33261bd8dba973b001c4fc4913a89e331a470c07d00be02d43a788310ef21d3441b875b0e9620d43c58735003a1ba472b8e751cca01c42e380010006) (q (ReplayFast.packedGroup 6 0x34c211ac0870de61bbc37486ed27ea0932117c71112b5053600286e90dda34dc68b8d0f0c320cfc727400d8dde1bcc1bd86e9001a021c15186ed049a09440ee827f029a036c0108234829b0dec374800d010e0a8c376825103a6008400c89f90176053403c80051a2a343ca328061072e4d4a0a6c02100320014a0f400d9b9e00343528699045e06ac0a6422f801a02ec061822f046b4f9400e422f8de60dec3528699001a1ba4063866d0652085c2e38dc7034201f437786ed04f636dc19f8dbb045e38249dd8d4c845f0184a1a81d900c21dec3bc880110621d4c3c08235045e106412b94890169157637986ef04f6001468b87291a350fb628483ec801b0dec00286a50d321bb40068d2b1d2e39f419f855d025a0c84753800707262c8a2aec0051a56019420dce21290a39f474b86f30dde1bb4a12400d88361c9c006855d0e5f1bac98c9414801b1bac98c8005001a34c2395c0051a36158474d47278dd64c647408509082a0014a30441b86f6371c0d0807d0dd61ba4376841b1cae3964704833f072e035c44d8b891702106428480b51cce15f63a5856d106a15cc747441b86f6371c375841b0ada15cc2be80df281600722bec061034201f437986f10dde1ba4376827b03261c9c19f81d91b7615f43978d4704ae0344548822f08321caa397c6ed2862095c69f4729800a1bb468793bb1a011c9e0d0807d0dd61ba47388d511c1a05b406883970387070c4aa894f0ee61064a51464b8ea202d20a7c329029d15f637586ed17022a3c1cb82571a8d1586284855d825a105635286990642085a1bdc6e90dda0dec05f80c7082a1d24a0682510032001498e8d0a882b370c6e7837b018e02fc37486ed082a1d24352869906521ba43768db7067e377430c94e6882b094420a801c886b372c680441b8d4a1a640a6c32902991056071802107e90dee376837b0dd2021c75843f5803201e21e3d44901250dee3a4940d1b6e0dec6e14381800a34841f180690dd61ba46ec807900960124a218d3b12fd0dee6e7889f1bb90536a0a8216812b24c41bb8938803b0014684400d8a12001437586ed1d9e3482003ce6306123a9a002c6ed000e00349f380070dd61ba4376814d011200740068005000e1bb404a94091bcd025604a80050dd21bac0a6935708220034a4a86a10d320dec6ee85f128b227dc4da93cf27e5053600680070dd61ba4376814d010a059c015942f07ea0dee723800c829b003400386ed2812003400386ed29520e0204ac095001b00346e1407588b619cc75b400d801a1ba43758089000e1bb40a6801d82ce00b421a400d9b9e01d400e800c841f130c09b401da92a535c0a1400d800e1bac0a693e3003a0674006820f1b5500766e7807529d600740a686a50d320ca41e3837b08be37721bdd3d701020dec02f80b50e9620d439a8ddd1b7610546c2806c882b020402f80b50e9620d43c5874104a6525415993c10c8e2cac60b8417000607540498daf04ce34fa1e3d4950287050c6ee43999d2e39c430c8e9e80eb001400386eb0dda01d41e38067054e19cc6fb808527c6059c06480f107310f1e37583c7033a226400643c79b661bac0038075029a02143768167003e00b49e386eb000e00740a6808527c60dec3768167003e03c41e382a31b8e36dc03f81d91666373c35286990652525420c8216878f001c06483998de61bc41cc414d800a369a03ac0070de61bc437586ed00ea02149f18167003e03c40a682a701920e6607480df032d05361f18075073200741bd88ab054605346e74399800e1bac34c86a3033a00346d585710ada15f4269437b800e034c06a93ff1db905361d3845b0102371c02f80b50e961d3441a88370e6a1c8c0a68db30dd61bb4042800702ce03c4076805f03b2004401b8d76829b1bac3768085000e059c0788d8928de395a03ac01d000a1bac3748de91bf20a1c0408075054e19b42e385d91c020e640ce800d2632378203ac3a708b600740028de901aa001c375814d0ada01d42bd8dfa80eb1bac0038571096e017c20183e900ea1ee20a6c0051bca22ac1518de703b2116c040828701aa017c374800d1bfa53f460b87af1c0102cea7c94371ce100760029495000e1bac37486ed0e9202cc6f78ddd010a059c016864b0166007414b8e7481671d24003814d29ae0a64059837a829b001400386eb0dd21bb40a683c701124d5c21a8df7005a059a1e3c14d0e92001c1e380b3052e0fd66ee8dcf028652521e3c005000e37dc1c080690ac105363758007029a15c42b683e30d321a8c6aa414d8d321d2435083e30be253ac002800700be1bac374800d029a10440448435005a0e841d5939b1be6380c6fe945907fe118c38483eb11de1ef4418874f016a03349e78d42829b1d24a4a8007078e02cc14b814c878f1a6435083e30be200140038e031bca37f41c080eb0e12173c043829711da0322059c6f30de21bac37680b287030014a06437b800a52540038e030f6e3bfa0a6cddd1b9e050e30c8db6816702149f18167003e03c406480dd01ce065a038c7cd0e69007600280070dd61ba43768def1cea0214a198166801b06946ea4005800e1bac374801d000a034c06a800d00e23b7470893cf115202cc7308ddc81670aa49f04071812a003600280d501a60074006807101660fd43978e9a8167007400680b3000e) (ReplayFast.packedGroup 6 0x18b6374862c8c4b1ba431242ff8d6a0bfa182c6b506090bf635a82fc8dc31abc37046e38d5e1b8a1b0c6ed06c10d76376835c86b31bb41ac4779810a4c020b0c08502c1057e042815e82cb02140b2452d8dd614b21fbc06907ed01d62088074829f021c0a74777800a51c23b6c6c326ed1d7e35a934a8eb70ec49a24759809a4cc23a9c06725f51d460028d368e9f0014698474d800a34ba3a5c0051a551d260028d288e5f0014692472b800a347a394c0051a351c9e0028d168ce7001468a4651800a343a2bec0051a0915860028d008abb00146854435800a348220dc0051a6901b6a69806c883301f4077816b029110562cf803087f318cc38043f58f32209c3c343f381aa51ba0c7c457264d06360c786ff03190fb61b483818c8209da1bec6770b0a11d2119c06907f1085e2b6856f090e14aa0b3c7830ebd01d600394c500e9050e3d987d080f320d43ac4075800e1bb414d838d03621bac3748da7282a01e403a865117f101e600386ed05360e340d88da7282a4fc46d586f30de21bac1be81931a7e05b44a78713130501d63a48142800f001c03a81a7003a1bac376808502ce005c98e4075803a001c03a806500f2001c03a8065010a1bcc37886eb0dda4f8c0b380f1042d01e605d8078842f4e740cb41bf810a06bc73f414f8dd21bb4a5e414d8b0e11d205ac0f1006101d602580850de61bc437586ed2949001e6d3814f000e01d405a8e8b29ae39d475c86f30d4a1a6437786e9029a0c8c0df8ddd0c32085c71f827704aa26da10bc0051a4203840339428837f3a2ca6b8e7500ce1bcc37782a70442076c71f82771a2609549d88ebc829b053c0df8074816b001469080b500ce038437986ef29ae05349f2827c829f01d400e812d0d4a1a64191872f042d05360738acc816b04b403386a50d320c8ca4e4075800e535ca098067000a1bcc37786e9029e05346908eb91d1639d403a8ddd0c32039403c804b009a0124a2182771a9634ec49040759d16385c06b819b000a3484a6b80b30dd20a9c33980751d6e018c1d380b50e9e20c43de86690cda19dc2e38ec107d60ff49cf8eb48387330c3898bf6829b053c00394d700ce00140a6841b1a550536003814f029a070c1c0833f04660394a11439983b608221c0c0e529ae019c7388e871c1a0e5c9f28e0d0de61bc40c987291aa1070e003814f029a0684a6b80b32826019c37482a70ce619a433781c3067e4c6c119c6f10dd61bbc37486ed00960124a21804f1a7611644a08943082e24f20e1ce711c1a1ddc73d80d700c602d43a588350f164eca0a6d4d7000a1bac37486ed1a2e346c687855d067e05341cb82a70ce62e245c086691a52105c33b8b7b1a6a114c5bc83fd1a49053e0038067000a1a8434c8299029e1d240e182331a41070e3a4814f000e0a6403380050d421a640e182331a550dee00c931c83871d240a780070532019c3508699038608ce071823306421a0c2f383f504450c860718299058908ce07186f10dde01e400a801b0092013c73f83f308b2159c23841c3a9ae001469b889f1a2d053e00394d72826019c00286eb0dd2257c0a78d211d7239d470b8ebd01c6117428487491bba515430c88db07023adc4d887c9106e1d3405a80cf27ca356a0a7c0070532535c0a78ef30e923bec0d98232829f001c3a48dd50532019c28481b317220a64a6b80671d95001e375814f2632053c003837b1bfa37a46f28def0d4a1a6435181c3064237b420a839306122d342a88549167a543c5a041c3800a04b4685414f800e37940308df901020dec6f78dc71bd2525437486ed1bc206741cb80d7029e5034701808708be02d43a588350f164f049d982530c8e093c0e98c16829f37bc6f294950d4a1a640e18419029d070e06b819d01020e6433781c28733035c0ce8061072e1ba4376941d04a60e646f3808726110e660028d0b00ca095ca428d428387018437486690cce0a8c2e394fe837f00140968d20800f001c6e1400d854619b2003c6eb037e4c640df800d06f600143528699038634ac74b8efb1de61c2409683211d4e001c1c98b4c838706fc006837b000a1a9434c81c30e560fb46988e67025a0c84756839306121d4a0e1c0051a6e158478541bf9b9e06fc06380bf06f6003437486ed038609346d582530d4a1a6419482171b8e068403e8dbb072e035ca4784191b6601849e041c38d4a1a6419481c31b560e5c0a1948e83871ba4376839929b2539a0dfc37b001a371c0d0807d000a1bac0e18d2b1cc63a5c77d8e2100c20e5c06b81bf1de610d4045856d0e4e1dcc4118751290e02d221ace971c42035c03e86f30de21bac3748d65032605b44ad89550ada195c2b993e8837f388477d81a100fa1bac37694210e1202d45ff8b8f0e96051441a876d037d070e1bd800d000a36ec21a81c30afa501c68747538e0a2d322becdc71b66035c1cb81a100fa1bac0308ddd08be15f405a47278ae607120e1cdc70de61bc437581930ada15cc6d581a100fa0e5c06b87271a9a05b442481c28e4f068403e8061038605b469f41c38dd61ba40e14435801a10d4a0380050dd634dc6878d7f1a620e5c3848bfe886b1bcc37881930e4e1bcc3788193086a38bc713850927aa10540938d3a8e4f0e5c39383ed1ad61ca60b6870512b51c9e3758f0b1ae614240b6894e886b001469b8d0f086a))))) (q (q (q (ReplayFast.packedGroup 6 0x45ac2e5911e9d37095c04794bb298124f6022893c8cb7186432d4e97810e0a840644e93a6ae4d64747c6330c4d3a2e14d838e80230e9400887369d0f016c0184e858d961ab23b3c0bd0cd10fae23185c907d510fe9ed82b2858f130c1fb4177811a10fc3b38176857f0b1c05e82be9d03150404e819693ab27544eb85fd139d39f619c82fe9cf7140c3734e798b1616aa73ac47909b61272738c7ef100939b6281853b0b0d399e19c8e63821e0bfa730c5370e01397629b84ac9cb71b1c30586e09cb3121c2934e5781e2057a72ac6a70b79393e150838e9c8f12042564e3f85461e0a71bc4fd1c1938ce31787009c5f0ec49a34e2b8f2e524a1f0c80910310f5e1eb801b07c1389e06f80a29c430eac1ec4e1d8dbe386e34d85be9b4f182c6d34e178f3a0b9a708c60b0b7938362988481095d1a2634485a89c130b449a84e038fbe201c2d486870935380624084b29bfb07fc1814dfb8d9a135a6fcc47f096137de408861e9be71a9c2df85bd00b60eb41ec4def88fe12ba6f6c3cf0b8537a636683229bcf192430e4de58fc21e9a6f0c5930c49377629984290a49376629a8dd582b2149a6e7c5970061372e2cb85950061371e24085249b871a6c2e14dbf857239726ddc3650e0136de08884ae9b6703f40bb47898f1209726d7c7a50ec536ae12086269b4f164c2df4da38fae1fd26cbc2cd068d36260ee824a9b0b020403f8d7f8b1a187a6bbc47b0a210e46150835507211d9e3eb87669ae7020422f88029adf020c06d80c89ad7005c1024d658a6614aa6b0c3a92689356e02a80a09aab0be402b820a9aa3353487281a1034a43b2595c0e9165535360d181a122a5352e14482952041351e0d580e90191350e89f8405227134fe0b8808e9a771ad4358820a9a6f00ec06a840b00dd34d62cc86249a6314ec0cb4d2f80760ffc695c3eb00e201ba694cd291eca03347ff4d2981a6033c78f4d2580920282690c64108b1347e28f87789a37023c07f81c09a2f03dc168815e9a2b038c689c04f265d226606a828b03b22262687c4870a5e158c2924d0b81e2069c0bc815e93ef18c44fb4d0982be058c07c8524882b168420a4d058a7e1c02680c3b507661ab2666c36b05f9332620285cd00e64f6410a418988aa06240504cc7875e0f6260bc5cd07d52fe63f9850a976b0a6c9ba4bab88f6142a109c1d52a0e4f64109404381de010a5d4c0eb296d2e9e14d82bc973b18cc3154b9b8b2616f2539c38d071e0d9c5394b9580964cba5c8c29d05792e263408700968f162c2d64b3381ce11c42398681264d2cae2bf81d095230cfc0d08148951f0e3c539c2d726a1294614d8a5084f306c413c4a538cd619a42cc862a94a306c473f476f8382024407fc7430edd010e02182e501fd287e1d783dc93f31f5c21d49f78b2618aa4f9c08f01fe1d5c3a249d38c5e18aa4dbd47503810d061668340936300d40a3418f92fe036c0c7497f8cfa1c024afc3a907b1250e01783da92831abc380493d89320402498d35f040924861d482329133095c01a8898922714f438048ef8e461e4a13cc2a9019109d613c86fd04e923b602980db04e6061c04f48e185520e3a46fc5bb07b91fb63f6868c91bb023c46dc8490e8923662dd82069157037c04f48a987520f6a450c3a907b9227e159871d0561226e29c81d0875f0ebc1d686ac913308c442487809073034401f825b107121fe0748470909351cc0a343278dba184a0c7c475031e11ca18fc31f0d3e0c9a41ed43b07d500260408008907301eca0c43c780f60f1a41bc061182d20d6067944a906701a49a64831850a53f2390c0630e41133e26784d0905f044c995482d80fe532a414c2872765108e04084228433018c10c482780f6533a412c6ed26b9208e0348e7e904301ec774481b80ae4e8a039c05f00e501be02f806e829301f40a4421380c2084a049c07b0125025e03d8096846301fc118414b80fa052a1f5c06307d5023e03d808e883f020420f43e980c60fa21f7c06307dd08560308214883b020420e442181021082048c07b0121205e419882c901320cc404475790621d5a401c8352a3d1f1e41a88208f6b20d43e347ad8f6a1eb23cec7b50f391e263da87888ed71ed43b547ed90061fb23f2c8030fc91f6640187d88f8b200c3e2476990061da2408c82710351f5e41387d69017209c4054723907a1c8a400c83d102d1fbe41e88108f671ecc3f747ff900220923e8c8230ffd1dce4118772802320dc0084775906e1dd2346c82f0d191c8e414868c80231c8c008406d81a6017c03647c980c220e220cc19b08311ef603394a68f731b149cb47b786c64e2a3d8c36327091ebe043936a8f0f021c9b446e58d5e1b923c1c08726b51dfe0728474814f020c05340a38106028a2dfc6b10b7d0c0635a830086071ad4181422180ce0882217c089085d10ce04484328c4f1ba4313422980ce08a2112c0670449088e0338222844f019c1134251810e0942124c0870491092e043824a849b021c126477b810e4c1a127c087049d0d6e376835a8dbf1abc36f44af8d6612ba293c6eb0a4d18ae374862a8a531bac294452b8dd614aa292c6eb0a49028604180a0813f020c04f40a5810602922dec6b10b79171635885c48b831ac42e045c38d62170a25ac6b3096912c635984b0895b1acc25644b38d6612ca314c6e90c51) (ReplayFast.packedGroup 6 0x3dfa43ec0c501860e34032888710fa2214444888306ea19247d3422d818a030c1c68065113a23c445388f5116e08b41ba8f80913b0194157889d117e22d411686491f053ec606280c30dda0e340034fad8046004c35986b107b93e5603480651f763e547d883fb1f5a473e83e919d8046004c22784ab07b141f6091858691cf50bc251806511ce15ec83e508f8082095c1e3507d82563e52816c0c501720b127e8ca8d1f8b01d43a548e7a85e128c47383ff00d215ec7e248e7a85e128c2bd88e7025604948e74fc582564a9a473c58109fe239c095929e91d311cc31e861491cf034c002802300260f741ec86b10c7a10dc2298701025646148ce88db2059237e473870d11d1128e032806909464334a37942e8947519c202906928ca21a4a3383ff080651c47e280650afa435c86385850b02423c0699475086e11442208fd121a641f422d83a7289e141c292841d09461f2c46f94732a0e425aa3ac023002613fc1ec4fd181a610dc2298fd111b705b446d547180ca51be2bd946d8afe04daa33c0651e4951962b9942ea8c716442df530b807e20d286ac6a70d36134a856c6b52615184e30a86130b22170a841c3e5042941c62dd8d548bdf1b24a1a45eb8bde1a6c2f550578a7a37ba7e6c4471f953f1601180130d661ac41ee8d928f1b02e42388475273a417c21b86830cde1104229844f12fe518ca328fc51f9a435403d84630f193f16a31808108b61e3682b80c30172017400f825306da057c0e8878d21063f148569071006a0a4c41a478d81aa0a14159878d0e8620847e0546580ce4152a31c06706ca415482bd05720d5518601a8880a0af418c2e7829308c6031401083a70016185c30c824b20ad4a86950840b07fe4aa2950d29b080a4a82a2fc06907fe451246fc0230026237aa2ec18b013d4616061801f002605fc9ff8363023d236e01a88db01213ff629281609fe33fc48c2816f1ff93fc60b8816b1fe1516e299944ea8b310a431254578046004c31c863707b551561d3841ca89f030c00f816128124e62a26c1f10b5d34ae31c862f085d000e00780031a5512ee2c784baa89718dc2de54498b1616a2a21c63f0e0150ee19b86e2a86f0d941c34d2f874634ba463c6c52869231646384db09ce2312463c8c709ba2352a1ac06908fe134aa19c06900ca3d147a785cf10dd50c636386e29193232438988aca7031bac05c847127024bde05c84750c7211c2976d2eb24b6494c2e4925ca5d74bdc97585cb25d94bde2e685cf25ed50bea1788e90e3e22faa17c7110e2622c2a14c013004218f4320820c9d030db4740542786c61c02985c36b2615509612f82bca84714d4380541fa602524aa0ec63f0b8950662c885ec8fdb004c010820b06d2082225dc6bd0fda12ea9cec0b92739505e2728862a10f1be48435415850a20da390c7210429504e35386ab03d95046128824b05ae50361b2835aa8170e8c1fd83e8957b075414982148f9f02f43364785875610b23b0c0ef02de052a3a3c51f273119660f382208017107c32c87ff0f9d000619f82570e8e0524000800b1d351d1e3b08abd0f0a1d1c4168003011d50261b3930a9d370a0c74d540587721ab2a01c0b9016e0eac02c8030a7ff05fc72b53fd90221fd29fac0230026119c1ed53f180ce088c01380c8a7df11fc36686aca7db1b1c9f4c60f0dbd4f961e193e38b1a16a29f0c4870a4a38bc26b4e9783523a5a9eec6fd0df6064c0c88051014538fe2c989f71c7e18929ecc42908b14f562fb858b0b524f4e21d93cf8fb22032710c5bf0b7a016c71046898f2e202434482e8a78f0b540858302a787200430d53bd89fe38329ddd2a31f320ffc95553b78b1a16ac9dace17101d4ece0418087276318fc0ff827ca75b1404371508581820224043869b0d8642129d1c6c30dc14e7633b8474a72f009c110538b89ee3d929c2c5030dc54dde346936b8fca126a9b4c7e50d194d7631b8700a10b18ac316862f0cd541ce32f86849f8f4214839816d1f8d4d6e0da8172a337466c3cd53558b564d4e4058798a69b0b2c174534b8a6e13c46f753438cba1ffca4b4fc3a0fe05b47e1502184b209548105335817e022404290e5265715bc294531ba00e095c8fe53198d520c0a984c4170a154bee04480850a624bea827d04f1f8205b4828530785d24c063ce87e6a5f7120429551818c161b7a843cd3b04f93c4e40887a89e173c2c7894ff9a17a05bc81b4f0b9e16421c0b78ff89e273c4c8c0519b8fca12728c5d1a323aa05b481b50e58112021483ac4870a55401601a8fff80de53344104fed839e064a7e4c71911871c344614f658d8a1b8a78fd00502da462a789d07502e23fb2785c16b02da3f22784c16f20013c1636284fb0dc53c0e859919b02de40aa77fc29f03c6088a77dc40b1def169c50d4ef385323b82513ca39144e3bbe1e08a169ddb11fc3d184ac9dd307a40f586ac9dcb1ab40f593509dc3076c1114edd9c4e0db40504edb810211744014ed781a2035c7894ed382260c12767c1ad06aa057a073c0e71d9706a40644ec78d060afa760c29704be07741244ebd9d7a3b04387871318493b0667e871d18513af638a870d0e32309a75cc48909960ed43564eb7890e375275ac58d0b593ac602d8a1e9d5b3a5c064808526a11ece316863308591cfe3d9873e9d4f01a426a4e9fa2d2)) (q (ReplayFast.packedGroup 6 0x8c009887d07b2110443584a700ca1cac7d6822d0a8a1c048c2914721c614a4284886690fb0dfc254905a90ab1c3438a88f4894f0dfc0118013094e113c1ec437f8172008c009837f10aa21f4441844f07b214dc238488380d201944418f9108124a6a441c40307f63e3a43ec85506fe01a403290b31f264a948ce83ff2539215611685451d4e0dfc43e85390a6e14ec011801307b2215400f8883023e0ce442ec8730e32217242ac01f0026229c08f833910aa233427588d6914f01a403288a71e5a102486048a788060fec795487d86fe02e403284710a8221f499e8136910701a40328f2f21960ffc862487d86fe1bc437d80b908e21bdc37f9381289e11542a0853d089e10dc11685451d4e019400f80130246047c19c888310fa3d241ff915a9107231442a88cc90fb01a40328faf23c241148d380d311b50dfe1bf822d0a8a220c453887d116a100c83e9064916b08b41bf8883114e21f42a2806920fa418243ec5451d4e01a445a9165116e151475388b5017211c400283ff10fa1e34091913b118e019c89148c781aa0ffc21b805d004243f48ad819f20e2114c8878fe100720f9245bc5451d4e22d445b840522e522de2a28ea7116a01a48b248b590ca138443448a79106452403484032289220e11685451d4e220c444889d89722192444c06900ca3d12442c0650e921c0242dc401080e3ea21bfc0c500d2019442d837f1e5a3cbc2008ba91e610dfe42d80c506fe10142018ba921b10dfe062806900ca432c20690cf06fe04da42dc22d110a03145d4885b080a100c8b9485b80d2216c2069164910b1514062806900ca213c091858717523d142a28ea700ca3d2403284b9080223542ba8f68909f019479f46898d124b5c20692da8d13102420592e889470ffc202840325c108b6251942f11ce08b434483ff080622144278403080a03145d49172910f173c55e4885910a15e496f484f91ce08b4344840307fe213c8ad487183b220da427c8e7045a1a24201840522e6128ca1788e7045a1a242018871110e019c01090fd229244ec8919071050a443c444860d1fc2096c42748898806019c89181d501a6030c02e836527fe43ac03e819b2a0e1cd49fd90831005221e2bf8123255d16be0f882ed26a616ba438c3ff080621c443ecfad1d9921c620183ff000a1c04435915a8d13239c0349165285e128c473822d110e15fc032813d045a1034344885a90d702e4228945708e5216e03491688d1308b4204942f0946239c4438579000a008c009868908ce216c7d693f507b225fc302860b05ee21cc19d941710ca1b347764689845a1024344885b80d2455a344c0b908e610dca1784a311ce08b4443857f0af200140108fad20e21144229870111121a241b6884f10e20abc42e485589ca1374468468989460bdc0109071045a1034204801f0026047c1e78615066e0ab4438885510ba21ac42c82af10fa1a241b282750f4e216c11592fc9113001438082f700d240b48e290232402034c01a95070e6e1d0c410809104a609640b4816d24c20dbc1a99194910f01a497392a70812473c96c48858046004c255881b8a720f62116c4a3285e239c7ca80650afe04f4a1784a311ce3e542bc8887017201a40328023002608b42398883110a10042038d271f5217bc1ed945710363c72421c36502bd206e443806500d2349c992857f1ec62224061806900ca008440d836506da4ffc42148898be616fc70e88730b2217ec437488580ce019479c8883110a01947a680b908e6004c01183db0cee1814a19488580ca3d0c032806907f63d12441c0651e9117be05c80131dba389c160c63b0e0108b6a1784a311ce3e5411685ef05810f9614281d504b60f92306c0b9002651721f2c3c701260f943a2947b042917be03480651a5a349c1fd8d22858301947a4860d08ce15fc44380c500d201944418f631f52101c7d982c10c264c942f78ba91f0d17be0348065018a030c438833710ba0abc1cb884f286e3e72160c06500d2031405c80210c8218cc22b82c104963c747c385ef109d220e03283fb1e85183644380c3003e004c01082f92852206c69d932506da047c72e847f090215c2116d42f0946239c7ca888708a23eb4992822d05ee007c0098021103635541b683cf023d08b6a1788e7045a119c06280b90c1a0b14034806511091836251942f11ce3e5421b844108a611447d6822d110e4c9417b857f003e004c306836706ca047c44483531106213a306c4530c1a128c0618fad08a250bc4738f95110e4c949ff822d086e110417b84670afe007c0098889023e0db443e488980ce019402e8111113a22247be8f671f6a3c847b98f5b050a020422d930a913b01a40328f631e3a210e7ab816d1085222603284011e99221e06180690d461a6437584d30ae122167c58f8708023e22306c0c500ca008412982490bde3c5412a8f16845b008425190711f5a11442298441285e119c4738f95018a01945d48fb1264a08b41b2888510fa183412d8f36910b019479e422d89463eb4228942f11ce3e542208fb1264a0bdc0628ba9004241c422984670459220e03285ef0c1921f6443871d110518360328f0e8bdf095c12d8f6a845b030c9ff822d094a0f3c6b285710bde231c306422d818a0194011801f002600841ee811f06da092452989f710fa08b478c8f6d04b2) (q (ReplayFast.packedGroup 6 0xdc2bd858500ca0074033805d045a43e4878910121fe063c46384611fa643cc03d80cd05870a14440422d880a0ffc2bd806700ba034c11682c305ea457488e915f1fb611844638183226e439c14283f300fa1c9217ac065003a019c02e818f08823f947eb8fe31fbe231c230808110e63f62161c0b900263b74a3a8fda845b034c01b857302e2239a0a5c57b0b0a019400e8189030e00146838f351e961e3411688890296210c1618f0e82971184032801d0172004c0c78edd03063d0c21b84471e660e8c7a380ef02d6142420e93eb02950b0e032801d1a0e061c0c4822d111216142bd8f4b0f1a118479a8573000a00f40678171011e3d3416182531a350b0e03280671e72061c2e68461018a02e417a8f3703aa26dc41b8f3d05260b0c33d8f4e85eb0bd40c4408f80ca019c79c805d118e3cf414294db0e8623540478f3704a60bd2116c6fd10d608b23f6c5bb0fd93b6e9fd821507ce21926fac6950d1e135a6aac47b09352cce01e867e936f0754a0a48f18cbe17aa474c2610579231629081609137135c28248898b021c023c1c34b0f05221610285c2908701f403d807f018a030c032801f0042210c7888f1706a609241b6815e908701f404080b900ca004c0c18edd088e3d620c7cfad031d0bee0b8816b1fe5071634e86ab0651063e43580b90026114c2388edd0ede1c020c4c84303121614a17418980ca063c0024187800a030c05c806900ce01943a48889006e07140c48ea5247e0bec44292a10b0a11c423a84370d0649cc06a83f30e6e1d0c0e8889b02d225fc04881872051221617d8889000a01a40c481c5006e02e42c28471086e114c81480cd028e1cdc3a1809102d24cf217dc005031201940c7c0fb027506260e28889000a01a417d913911d222140e280051112035401b806900ca1d24009802122ca10340a391690e6e1cf43a1941b03123f740c784370126094c12d88c52219063e0348067223e0a1405c8023002611cc1ed866f0b760acc12d910c83133eb405c80130312063c2298edc91d304c40e248d584b6023a442c1c5110a222245bc3c309ba4b5a442c06902624594034840922ad0bee06282fb116e2ea444242fb818a0bec46a806910d61a2245bc06900ca1d2407d80b90046004c45b88c702621a242388b3307b20f6c2c184af0d4e16fc46dc26d05e922de44d806900ca1d2406280c30172236c45b81d108ce0b1245bc36d116d236e05c9327171211d245bc0c526e9226e06180b90a82226a442c0691f5a3b9c441c40b1d89071603481c521f521ce1f982850e49210e00280fb00ca04d20c1c0c30172007c00981831086027a0e2c0c5018601a40e2819b033a43a48a78873069a0e32439c1c500d2067c8b3819b21d22224002806501f621cc2bd813690e701a46e480d3006e01943a480b908e24bdc23a843710e645a42059157028e114c39b8fdd0e86206a439d45b12fd07160e2942e90ab206ca6683f2909309c415e41c5911200140698037038a21243b844a78b02129a427c0690026008469d8e4485eb004c01082f5040907162b98889000a034c06280c3017201a400f81c1038a05a40b8884f1fe2057c42a8365069a40d41cb82bd204521560618169003e01a40028889109e3fc40b0852f02e240a442a886b20761024205904511d2412242ac0691abe2212427c16b02d201a40328749018602e400f8013014214e4229884f10aa05844398ec5094d21ce05c80130142111c29c806900ca1d2420488730d2a3b7c2bd852490e702e400980a10a72129a42ac06900ca1d246fa84a6909f02e40b48013013e05ac0618069003e0d940af90e8903705c406780908ebb1b34194410182021d5c3ae476f8046004c29b881a8cff05c43b7467990aa21ca306c5bd0bdf1a9c25942fb8cfe4cb2002c00505f6213a253c7010172115c2f7847287cb01a403386c90bd90dfe14283e485f70dfc00282fa87cb0a2c7bf422d80ca00746838f4307fa3d342c086dd04590bee032812b1e4908b646d8700800b0f9401d84a7000a0dfc11680c300d222dc33c85730b02161447880d3033e220c8588ea50e0226dc6aa82fb0ebe0da49ff860d11ce46640b690289aab007c00984ff023d26de069816911cd23c6034908b0256472a33cc4a706fe19e44788069026204ac84548f1894e0dfc03490b1024a472a33cc3e50076102c253837f045a517c0cf80d3017211c4034805d0256433c33c939d21a211940a387351db6200c864807b1f99239e4db8146916f0f9420584a706fe239c45b8069219e23a636e88da91cf129c034914491b702e433e88e891af096c04948d58b0a4bda1f2c4a707ca0dfc034929b02564302466c5910b7921f61428834894f0dfc1f283ff20be04ac1ff914307cb0dfc011801307ca0f6405c84ff08e10f96253837f02560f923c6c065033e3cd21f2c37f045a21f41f2878c918f03145d443e580ca10dc23080c51e4a1014229858520d23f04828819f07ca2ea482c43e580ca3c940668035080a41a4033905500ba004c010828507ca0f1c46390528f1b01942be887d1f5a0ef4a3384050f1a41a2463c253118b16ec104467980ce01a484e8285052642a48688679205922de095837e910704ac44148b58186007c9cc88a786ce0582441c06920c121f603484a706fe04ac83048678fce1e7417644a7a0b6) (ReplayFast.packedGroup 6 0x17c14a889588ca19c49df48939c523afc7838d6d1d3a34cc786819f050e017c23283c6909b1ac4357843f1325211e35886af1322258c300899a80bb1a3c35784370026019c08f83290882224c468806900ce019402e86af1a7a225407e884d108e3c941978004912b36746c88d931b06365468181a500820a4423080cd078d224e44a870d1125234638b88d09e4b01944138d069e43323c3868c909e3b2c4c3868b149e2f08e40ad80c89e2b0a8476781ad003e0322789c49d06561a2c1744f11854619a2784c4e709d22bda776caef1dbb1c3457848e781a6239a005c45f0015000614380009a37033c68d400988c2002276dc6f5210d3a6e0688e9a9daf408498d48d787824f523d7c6a90f5d01e631a80788d1300fc46b44a389461a2271fc6fd1c7d3ade29993d89cdb1acc9f74e67839e39b2073c29b01cd34fe01e8d3e905b0a34416482981ae20a2211c45f084508661478218904f00d441349198a6a2462462c1af1189398e1b58e62903700f440d4e6581aa3b5a6f0c36b1ccd23860d888e09bab037c76e4da78a6a3ada595c1ab1655350e31b8da690430334410487385a221ca68fc6311bc110760d7841c8f070a843c148e586d24eca471c1af1a3d1dee14f877a9147238c45188e511aa3c4c6c24d258c7618bc31c8a15086210bc46e801b014d285646387730145246e218842f005e0edc6ea824e8ee7006c217473b8e761dcc2bb81c09233056429448dd8dfa1bec46dc1590a4e1aac9a848d580fa01fc6cb48c7817a092c017842e80db1c7c03648b58546032244ec1db0441221e38788788f131e2440f487d8d3a1b7a439c36306b121ae14c822690ab00ac00b820a8f5f0d6c1b083650f5d212614c80dd1091210e0ed8224906f164c31885be8f671ecc31348358d560c923f6c2d106c60d6a390c0df0149000e00187208f1b06c42b6478780ae047a3b7d2ad256e18649334747878a3ad2396cff923451c9607e83c51b250bee17d8f09230d19fe29b84ae894f1b343658232887f286c3018a66883f0f141e18a14830f00d40c3441d81f21d1a1f9c0d91a490dfe48c891d078a246a17ac1dd04110b062408526845b06bc72b42298d5a0ebc109c59d0061063e2eb93468313078c3c34187819a23720c1c0d3028d052619c86e0817318cc2cf84270c4902c647d890d03e223f2055c53b06da0b02047c1db045101e61208276803b0a64111400980fa018c25c81a30e5a502a002c0b900ce01940028187003a002403c8403006e0ffc2028dd12246456c8b9886b031e231c7f0913b019a023c238939d086e113c8ba87010b9e1fb488788d729722af2047c009030e001403c840300ca03ec047946d22e1023e03c840307fe456c3b785450b0e01e420183ff22b621ac6e88065003a4c9c03380790806448c202917307fe456c3f6910f03aa151475388c722760a141f98edb0e6901e60328f49285e01e4753889d1e9501e603280fb28d900260328189030e02ac0048079011e04c479a408f817211c41ff808f0262113c87c408f87fe02c42028065003a02e423a813112fe440203cc0090156061c0028079006e0ffc20280b1011e05240c18065003a4bdc3804183886e02c4032801d00ce017437d8533289e113c221911d22be3f6c8739159118e01ec22d887d226d0526047845507fe02c42028065003a02e423a818f12fe457a047c0b908e101e605580b908e20014032808f1e1e05c401e807b00ce3ce46838009015600740c380c500ba008421b881b0e8201e43da92f70306113c29984431e86513c7a383a307fa3ccc22d841f1e9a03bc0cd88350292185c463837f067a09420c1c0651a0e0074380414b8a82065a047c0090156061c0328d07003a02e423a8471031e11547a1897f07fa3d32004c0ab0312061c00280c30172019c032813102960ef41ff804507fa3ce479a8f4d08e2231c9ce84371e7a3d3c06b828508c6023c0c184471e663d1c077816b0336002428485070ada3d2a047c06500ce3ce44638f3d050a3cd406b843710861bfc37e805d1e1e11640b88835011e3ccc3c688b50a423d2a0a5c189015604c4032801d030e001406280b900ce0174010814b1e723cd44218f4308e2063c21b84411e1e3d1c01e817108b60e9c40d874100f21ed420e841f0a0e185c45a8f3301de066c41a814905160cf41288f3a8297101401b8065003a02e4033847508e204c433784370296063c10990f122023f4c46387ed019a43cc877825b050a10fc46b421380ca00740c780b908e210dc202803700d2019c06982131fca449c40d874528e6541c1f9911311b6350a109c065003a063c05c8471086e231c3f6939d0426034c01b8067028e1cd439b93fb0e86206c7eb88871fcd084e01b80671faa440c42a9106829702e423a866f0262031403390f9223a457c06988c7273a44dc8b0828507e6173c39a873d27f6506ca288abd105244b48858783229902ae0c3800502960ffc20280ab016200dc2c0857b0b0a15cc032801d01721c04253886b21f245748af8fdb01a6067c33e8e650cfd02c67d68dc4815710141ff857b0b0a03140618067045a02c405582f5033606740cf917722ba43b48a991250fda0d341c3821322210bd605580b1018a030c03390f921e2440487f87ed0346069487790df21ee0d341c38213860e084a116c40507fe)))) (q (q (ReplayFast.packedGroup 6 0x119c98686af130e320464e8d970f52204430f858d18033004389871f19b5300660a87111801327664e8cb78e261c645de4c9d971e1c445c14c819dda258e4b18713162931161f0861e984f00840ee8dbf04fd3066299815917e34c44293405d80ba224c5f1cbe317d21c3c5f24be38e261c7464e489388ce12ee25d88478e261c7c64844bb97be1c445f4421199321c4c5f1405d80ba2dd469b85330a4e123c353869d0d2a11dc72c84250dd608ac0448411188a340c1088f11108e219c5d681dd0b860ef49a285f104a61c0444987130e1e2f2c5c58bf119ee306426e82cd0e0e12ea449c89319021c745e78c1d184e4cea640cbbb18ba33cc613c2cd26ce163c35e936891272fd438e8cb68c43163c3298620908f08ac1298701108e1c743898bbb196e33bc1668c8d0b1a33cc30f86bd1125211e423870f17162fc460882cd0d76163440b88190c3d211e60a933b17ea1634166861f191a206460e86bd102d0986130871d0e3e211a130c2610e221c3c6034261984e1c6c6054211884a02241088867175a077464042118dd614cc69b842504a61c04130846708824d1410886850be217cc6f2871f0e2632c466d8cdd176236546294de59a9637943888c0118062f1c32983e707864b726f2cc15179e4cec60e8d958b1a4f9416686bd27a1352e5fa871117d90846108800c9a0733f41a34cff83ba170a67ec46719f3258c58a871315cd33de5c58bcb068237949b34ce58fc2127a588c71d0e3e2c4266bcae719371c6c5764c8da68a17c2622c98708ce307e60f871319f1307ea588c1e930f31144c34c818882170a622c71329312eb612880c50061261e4c38c0496eb14cc5b9c5270d2a1bac6dd4b1f865a4d324cfc4e709b6310a4c3c7111845219e1e982010b85017633c805c8f5742bc85b8709216919e60a085330dd608ac04484110f5619e467f8d031a6e119c78a8c451e22219c3808265130e267c389870f1716365c3d484411022187c2c4858d0b8630424cfc141163e2eec64e89a1133e365c07e831f0f4e0cac7154b1f8282104438e8b8f1b2e11043d488110c3e16242c685c31829261e4c387132935267e5dd8c2716ea32744d082cd1b2e0cb458f4987984632645dc899d01fa365c3d3879729260cac196831f16e5219e35786970d1e1ac4194898710ce1c3c38688d1133e03f464d4867975a1c546788bbd0b1a219a5d6cbbb16ea327467e89a1059a365c1978b1f81fa1e9c3cb82e8930f261c387870d19ed261ea3b8cfa91a336746c887091b4119e6375853306ca1c04357808908d23c5c23386789127205c40c47ab88ce0d1e1a3870f0e3a2bc21a3cb1f0e262bb2065c1a70191017602e81410a661bac0448411019633fc6818f15188a0d1c358870104c2099444a88d10f56224c22085c30d3616449f0898693ab141409b48679b2e37dc3d447ab845627545878d970f4e1ea43d5879710221da45d68de710cd2eb61668989191a339460380fd06ea0ba40b9839d214d2c3e5d887131705275667087131809261e28288dfa65e04da468cadd15ce234438c8b1291a32c3c1158411162a0dd41a287a91022379c58888938c1611042e243479a0631140448cff1e2a104444984410456050469b83471a06311446888df19b61c3466c48df8b1a187c40f87ad1b2e2ec43868bae91a3322c4c38ce119ae2eb46278c0501fa0f0c1ba90b8912733fc68188950dd614cc29184250112224c357870104c2352c3618f25001a1a1436c81389127211c38788678e3a302a423cce50e26301a1a3cadd161a2c3c2c6861f103e1eb41a382c9059e2b5c19486c71e39032e02e85330dd60d9438086af1e421ac4357823d06aa05741b2805d088e10941158089082210dc12988671e2e00c406580eb01d20394235803304fe3c440f780570c2a224c468884713a9219e35788de909b139c2748c568fe303f425087f102e50a4643384a0837706f40b9405d80ba1c4438f8be88373138464040618e1a2f9a02ec05d1a6e33fc6818441188a022478a84470a6610943758253109a1a3c9a7870104c222544b180610e3e1c4438b8c2880c31b14792871f1b2a08bc07e908d213e435c85e90ab219606ec0dc8061052211849e04f258db64cbc09a4d9589ce136c5e149638e3e1c44578484d99fe11d469b8d03188a022478a86eb109a1ac43808265112a170c2e286a90b22182c19493e112c5213667f84751a6e340c62280891e2a148c37588951a96365442686f904c23ba412880c5054600c434280f710660ca426b8962909b1bac380884d0a0a3742426c6eb0e021a4c69b93e1109a1a0c33d85e89b2b136426789909a971abc3808ee91a96098412886091b170a8c3424d4b9dd209442d180c50d5a03dc0184d3783c60a7c1284d038032005c12880c702bd33fe05e80bb04a200ac0af49638a0a258a622c0f1023d264627384e909b631124b1c33b027122560d381d0909b09fc0ee820a80bb111c29984250dd608ac0448411086e094c1b2815d06ae0d5411e87010d5e1ac402e8f170062032c01980eb01d21104072846b04fe3c440f780570c2a224c4ea88d1108e2134049874528e622540b88906912b38647078d371a1921366ac8cff1ad235c46a98d4b034a017c44a484781fa211c426858d0c3e206440485ad0786240a468cd9d1b22340c6d08d8b034a) (q (ReplayFast.packedGroup 6 0x2ab2463cab316b2221e0f882cb05d52076635871118ed1e2658b871116190f860a98a15110a0f8440e878912b214d41b381590326073c30f47898c3e1c4c2978789134520760a988850ee6285411584111c56187c443852f0f130d9c0ac8fec87c3054c44287730456104440e878917b630845778c13154216341e28d7f03e20f842d6478982a620744428773045610444458e2b1dba1c4c5678cf103e202343c48d7e910b231c376842f076e11c4297894106a6149a40ec16902a61dcc11584110da2221c71547738ee610bc017839f87720eac442434587b2170a0a9c3650dda0d140a9839f114a250428d835d26a21aa416e82d711aa20741c748d5817610bc00d83ab014209f4708820a919f03f4460c88d11731c6460c48a59096224653e888f8e262842425c7190e1a284a41fc80d101e1e743f287d905d5207605e82b9085e09ec00d80a08fb31a2c24f472581be028228bc747279e10f21cfc39f00c21abc41f84ba873f0d140a983650dda0e7c3578941107e145c28d884b130e08ac2088cf9180235fc40e87d90e4a223c4c6871312a1223e208822b180235fc40c87e10f2e03f444786090d861db437084d91e25223e07e8411045630046bf88190f2e08f44478891140e228e3898b1f16d5224611e823905ae50441c28d02911f0ee42d147258e3e1c445ee83c508750e7e1cf86b1107e187a1cfc34502a60e7c217802d00360eac08f872519d633ec58d8c7913360f1438880fd1b2620fc66f47258e2e1c346708ced163a31ec4ce8725107d0e7e115834502a6104430f852f107e1a5429381411dba221c445839f111b268c3898958873f0e7c6098d7f078a207e40e87d908750e7e07e871319e235fc1e28819103e1e5c3f0876b093e05cc345839f05d1222e5ed871318f9221e38687191dba2f744ad8c15078a03f42c68d7f103220243f085a90da61282425c60b1096193412f85bf077210ba425c5910c0a16f4422c3ab085d21062c886050b7d20fe2978dba8cf3123c0ae85268c9b0034342457d8c123652226c3c526c905d61d8842e82a714d40ac8b7280bb017435884431b75017602e834502a60d942be844d04f609f415c885502e915f61b289a082a70d941ac86970d5236ec29c844d0892187c13e8e1102a50d161b286ed0a6619320bac175035a4f349af8f3082eb0584547415386b20b742be820a813b0d640d6816080bb0274375853302a601740ba888711ee1c4c45c41758cf205d478b8ce282eb017433c884b045605d41a2846711450d1638f8711118105d603e807b108a223c4458d85103e1dac3d68175068a0e6c4464679813a0174044823916ea19e40ad846b01922104388883e909701f403d88911096233c4528db31b5e235233cc67916e93c4629e8441095a120c24093cc9b771bb46dd4cd18d8617c22fdc5fb14c1328636485f092cb17f43008964816b022425684af075602d25ddc54d194115f600d93cc846f0eac11ac5010959017602e809d8afa15041b6809d177608dc78893990326073c130861f1e2e08d25ddc36d0a821bb438086af1d7a15041b689a18dda193638086af19c5187630e87130e1a2ff230ecbff0e32334a2bec57d17c615f430e822b08220d1c326871d0e1e2ffc4ad8f25171d1936326871317162fec79289568c9b26846688f25177515f630e857d0c9a224a671c4670c3d193632685f3045610442338c01130e3114612ca19180f1c7c4fe461d8c3a0d9437684bb0a722504030cc070e260182603cbe90e32327a30ec3650dda187475e86af0e0214e413047158e2a1c7438c871f19c51c5661287170e2a301a612cc250e36302230ec36504563ccc233861c9c57503c38993b88c3b4d5c4c3861d0c3f187c310c7170e321c34605461f8c3e1c4c38f8ce68c3f30a43888c088c3b0d943768411128211247a3861d0e261c7c6618cb1131a11ec07e862109b212743f188111afe187c60085891c2118863b68cdd0b1e187c40c87e1093a1374629461d9a9611e47158c0b12a22fdc2a8861d01fa142c24e87f509b220443b68621180538ae388895b17fe03f4715461d8fc61f7440893790c3a1c0c2854f4789f61352799c6ed19f214e44a08edd9e661c6476e4f3396421c4c5774f11805a4f3211bc0c71e2108d604e836d0a8202244a0864d046a08dc9e694bf1e63006c1054235813a1a0c11a4f2f8a722502796c4f71e571b142664341a70e0d02792c1451aee1fdc6cb464d8c9a1a1414b8f109e431f94406464d85463c422becf210d6234dc9ab843704a63c4405e80c705020a8414b82a302c64f34016801b07720eac08f932f0b86099c132844312fe15742be874f28721ca42b094692842193401e83c69e434f3478ec3b9075616f278bc60b1e2a094414b8d8a9e2b07ac0ee85be9e23094401793cc9c574be49bd8e749bef181c2c88d94919b181c4664de781d60b126f2c3850645365636185e69a071abc37686ad281a1b1c1c74cf78f2e0bb2619c32d13d9138e27184ed186533ce01882df19df122c3564c458b1a31149f24ca988f635dc9bd849a993b15446544c278a8e4b9a60cc70d12b52fc614a83c6975b1a3c380405d8dd614cc02e815386da054c38087a98d5e3af20a9c1530a662fc20a9c089084a306404e836d0a661bac11584110282055c0a98c2704a22eb414b827f0402) (ReplayFast.packedGroup 6 0x18ec31c88b10c6e207c4ca871312a520fe98384a0903f1fc4449851b014e18dc37d8411011a1f541df881f0e262f2240fc0a70df6224c28d87f1082202343ea83bf0c6e31623f8c0a70c7618e445888db1126146c05386390c6e1fc440f81f110320f0c3898639177d207e3898bd68fe318e431b8c7703e21fc440cc0fd107e3ad228dc0a70c7618e445888930a362064388870d0e2618ec55088091535206605388930c7618e4458851b154618ec38f871915822b3c404c5030ed9146e31c81750c6e18ec208891d1012146c48f88dd124d146e1e2863b082203f445c870d0a364f4c1e2858d0c7616a42f9881f103229fc4da481f8f2e1f84250849f09b21a2c373832b05d1146e40f851a917318ec565863b0822235c55548098c7218ec5588ab314fe206440488b91549247631c86370c762abc563891d158603f453f88190fc21c345628aa7077e4d9c250849f1572136423b8f2a91ef00643de48dd94fe206440488f691631bec48d88dc9127270438989d88d770b2c35f872282a717142df83d31b9d029e0a98893014d0b9e16582e68afb4d4c1764153814e054c2be86bb155a02661b3853302b21f6c29386a70d5620941ad85c30542112c12581930132008474b48a38d52209235dc0a708ce022437680a70a6619e42be86b1084a104467c861f130e1c0407e860b11462dcc38888b10d76121c3628e590dc20d4419586ad0b2e16440188c0307a629fc2e2881903de33da35dc711178e187c3058d4b163a11e435d84dd1682127416587dd0fce1c8c3ce8b5896e7228c30f860b19f203f45a98c0b0c3e182c6a58b1d08f239d45a687e70fca0b2c360879d0d1a2d66175858903de16fa451c61f0c1633e45a987130e3e314c07e8cb1163a11e426e919b11452d4e27d8b1f8d8a1b7a58ec3371cb5268636291808afb029c299857d13422ab6233822f955a08bc4a84aad8e261c7c4c649a18dda0d9c0ac89a0813302640e681928afb029c2be8aac95771da49ad4aad88ce261a54ec6cd09a115f60a980a719fa14cc54e8aad15c225b42be81f108ce03f458b82eb05962d343888b4092db1c4c38f896d03e2119c38f871301fa2aec4514ae18b1a03f4570857d03e2338c3638b1b08ce2c5e3cc880b1d6a0f0c58b8711178d2c6e17682eb06561a2c37186e109b217cc24e8f210b552c5e3cc880b1d6a2bf61e18bce8afb1bb419e857d12824cec3888467153515f6233857c95c31c4c38f8ac988ce297a55dc79910163ad41e18c52955b119c6004a9d8da2338a4b6c4671581255630486e092971aac1b048b98bee4f92400c3370dc11dce165832d05cd16b60f8858b05960cb49da85ac8a2f10f49e785ac87c30f1404687d4814f0f843ed8517014e1c1e4b987131299029e0a987730a2e200445c871307c21f6c0a986ed00c212ec54c8bd117c214bc217808d03e22504017801b076e029c1068527201a0d3438390069173145c0a983e110021f6c6338ab7192a02340f88c9518ce10bc017801b0756029c1069009078230fa400cb070e262b8a28bc3e10fb6145c4008887933a1c4c4aa480182a61dcc0a983e10fb6145c44388b910022352497c1f1078a4f4c3a348018822236c497871312a616340f883c50e8e10bc402802f00360eac400820d24421c0c30d492f91b605d44d1899512b607c41e2871f085e1d1c4c6802f00360edc1d5880d041a3cb490d92210fca25ec23c84b90935236e4b68713129523564938713122922e63ed88b8910f24bc38989288fb714d41b388da8a2f054c3b981530a2e2bac07e816908221f6c4438a9f011a23543898987181e14bc1e287d491ab33b41e287d50a5e261a463c52f1281221e0a988d5152e31cc63d852f153920761db94048fb71b44715451782a61dcc28b457d959e1c4455f451b959e29fc56445178afa03f41f0815308221f6c4638711155a1bfc297851b26a20b5c40e808d0a2e295a40ec711103a221c0f8879910163ad41e18c2a955b054c2be88c70e261f6c2088aad01fa05a455d808d0a2e1f541df8bc895771c4c5eb8a9d83e219e40a986ed11162504217802f00360edc08f820d0a4e425c1a687072125231e3ed841102a60f842be80fd153a1bfc28d935105ae231c046851714d1231e63b88c703e21e6440587f11d692a763ed841102a615f407e81690cf22a7404685170faa0efc62c4a9d98ee07c4217802f00360eac08f820d212a1fc61e18c308fb7054c3ed852f137a1c444d947db82a615f42088aad152e03f40b487db0e262a741e287130cf2054c3768aa1128210bc00d83b70756047c29390c7069a1c1c85c47db8cf2054c54b80fd02d205d43768acf158e25041e28aa30e3e2b04217801b076e0eac08f85271e5a43048638141069a2aec25c90b907361fc23eac0fd087a1f543ed87e10ed6127c6d984770282149a54bcab30e262a5a556c7190e1a2a0e9d28bdd011a305428bc1f1078a145a2bec1530ee615f21cfc02f00360e7a53fc58f0ca6186a2bec15302d205d42088edd155a163457083c514fe023421e87d50fa6202440085a90c361914390842f07ae0ee481d90410afa17243818b1894ff2a0c3898a7e95c32bf43898ae0955b2ba43898b16951f03ac15e49a18a4e221634a870087c30f840a9888500c123de058874691ab31b43888c7a910f231c3888b53110e))) (q (ReplayFast.packedGroup 6 0x2ffc6a5856b0a8e008c103922c96c310ec29f83670dda2d8221dc71f0e222fe425d8c7908751cce399880498f306545fcc3670dda15045b0c3f504c106560868194962b192c3e8855a9627205c5fc4ac199862b042c68b6b196223bc58a4ab396c20ddc66148ef83e20b2c23e86c111de1dca39cc0890e7104366d3942f02b214d42b486ed042e0d9c357848702b21b14559853521ca13ec086817509a5043629a815906ce10940868ace902f0b2c3608816923713cc6f743e189e62a9c6f783bd01f60f823edc1110a0212ba1fac639128109760f8825d07ea0bb20cac15906ce065434e86ab26a2062448d87db12620cdc1924ab38dda3b94540491b8a6a056448d8528832b05641b38dd90fb615ba086c10d0136065253fc1f1276d20461e187e08feb4ff430d4491805e12423f0c7e118310b9e0f882e68fc713cc3b6451b882e0f146aa8ca90fc60504408851b26a1126e68082328133187c04c83b915660d9c376898704c212ec5568535038611ec63984170936050498187f5102229fc65484d918f129fe13083bd17a2237453f449ba71a0984305863706ce2c4c24d4c798eda29fc52f4c7397aa1c4c6374c6d8e3a32fa3aac32d140d026655984bb077202643aa4c558b1e4dda3aac71f0e2210ee4c3875517ba10ec5e74c51854e1962609c5bd00b608124c8c6bd087b11e49bb40998c3e0d9c0ac853501321f6c21e89310d561a7c29581750ade13ec269443d887a26425f0c3e725d12b8624486ac942b4de428647e18fe61f846aa499182b21bb41b3861f0a6a2ab404c942f13220b5c3638a8117c2006450a8c1302461b8254fc69f0dc124c69a88e4f06b5228e0d48a9e887b187c19b836702b22acc04c85350c3e0b5c363843d0b6e285437181251261126e451849b0b7d264631e836711460f4c4c88ae0942b0d9c3ed86ed03264f7404180bd26e229cc50a8216887b4d441ad82a1087902660ac8535013214a24fcc9f90fe930ae0ee8ab88b8316442e0493186ce30aa420c63710811f5e31b85c48937016c498443b88f6105c27383bf093610ec3eb87e298572c4c4128a810b86006437d8c12983311ec2864c138322065406d80a2887b10f41258c0f803200bc1ec4be1962620942df4bd98d6216447424bd198de0efc6294ae186ce2c4c31e85bd0b7e0f2c9af8ae097770ccc59d4b75937e0cc44e044ed992213b461f4b138d52165c5404b0596ea2f7a579caf315ee2c4c2738b0495e72eec78484ed15e52eee57a84eb15fd2dd62768bc096e72c6c5acc9eb065a284258dc333065e27723edc0bf0fb52c061998a0095a70ccc52e4991816e11d2271cb0515c60cc456944df89be26442718b00962f2b3c1ac4b03804207b412180c889bf2c5c26f8b02962f31fc64784e518692c1e9a285ea9607314426e8cae960332142708c3c95fb0d6c1ae8087159d2be6042808706b92b861b38acf006205545404acf85ba0b7c01841cd839a065c06c81369597165c0f64ac7a36e0e5c9024ac5a79a1162561c45901be11d255cc29704952ade358935c95671ac41b386ed0a7e1c0431b83b908dd2ac620b843a955f181c9d14aad8c6e2502451c5bd11461712553c47f09e612b2552d3450bd91f6e06381b126e10ee6358863d103d08de1dc85bc813314d43ed891b0c7a0262114c6ed00620b74114423580a2027a02ec63b1b75008e011805d046a08dc2184aa18a922eea11bc53d279a0edc11b423580ba12042988023046a08dc217423580ba008c2208531090208d253fc71314fe300a54fd32f02792a6e0f889b29533182433185eb0fe30a64342402380461fc22cec6cb0b3a1ab2541c5510a9232ba4b6c6a70d3a25b2540d35106b60a84125496d843a17c24a9c551194d24be354835892570ccc50949278756247e02c83da923b1c7c4c548dd8c6e164430285bc91b72f740468aa28afb1b2435643e18afa3ad2011cce300ba120429885270c3e10bc0178023003613fc05a439f85ae0e0c1ac40a78c6e0e7a02ec05d014e0f8425d48d78d5e1bb416b86c70d5910f621e824a91730b5c1b048b187864f949b5880c910f1bfc29d816126a120660f889a889bf1c6426f8bec80bb0174053863908611d563aa8cc2887b165c67f405d814e0f8440c86af00ba10f4117881f8dda502240cc0a70fe30f8430f470780b60f7202ec05d014e0f844c3405d80ba029c383839f27991c1e21e805d0e0e03f43f887130e22119c600861f153616340f88b1705d62c6c16586c716811fc621e805d0fe21c1c22184671802207c57081f112da2bf440c481f95461c7c56047f18e0e029c368805d19c61c64386841108660e7c541405d82d2029c02e84308fab036c04f47d386662822383ccfd08791c0e36286ac8a2f11a404f443d814e10c21f0c4670861084634786930bcd029e1f08211014e18ec31c88b107c21c1c21e80a707c21044381858d0fa607c43ea808d1dde145a3eac63918ce1c4c5e847d38c762adc3898a988e0718dc64a871317c110f6053863b0c7222c41f086371a4a10445408af9160624ac5838b01011a16341eb8af3078210f482087d30e064f0a28dc22b1afd0f8605386390c761044458851b110e18e437d8aeb0fe21f541f08c7b0e262f623eac6390c6e1bec639808d0faa0efc62a47f18c762a7a28dc4111126146c3f8892f014e) (q (ReplayFast.packedGroup 6 0x1b1c36f4a9f953e0bf437e8e1aa1830b4c018810305fd42f61b18302a16f1bac29a89409c231aac34f84d0868b16f470884410689386e70d86e0a16b016c7ad47f78fee1432859c5cf0b964aa2858c1a702bd42be26584c91dd1011e02f8046a157079c11250a9810e020c13a8852a14f039403281b10191427e043829f01910fa622d83a707d107ae126824903d6189284ec0df088e028400d842ca12f164c31347df8a620b023e1c7df0f8521a638f8868a12b1b74880508786e65242841c36706b536de29f8db6a0fb188c2174723859a1c8a7bdcf7b0b9e3e42497cdab048224ba6d5c6351b5541c636290709e2718bc789410f86d6043a653c535194d1f6e29f87da90cf19044334ded8c7a37b203cc36500f11a2606886889d6f18cc75b4d3f819e34fa7f1c52f1fc5403631f900c9ed70d8c7b54e478a62391a839c6c7066e4e127efcfdf013141c627b86dea0b703f4a49505986d21c02828c05907b1412627f867ea083031c3344fbd8106022422c4fab810a02242954eef89463eac7778fbca0574d1c2694fbba5e64b9c2028fba9c9f2ad4727431986321ab25ddcbbb169a0cbc5784ad595aa40ac572502d953a1aac6f4502b865e2cfa005c3a700152b56199833115a940965bb8c29065a2c8206cc0d90145408e2ca83cd0b7933f667e927f073a4752000c0d1000140862e285bf0b2a0f625ddc33106662b62271cbbb09c54076354869b0645405e27c90d4868b18dc2c98e21068913b6582871309d912162408485273110ce2198006a01b165c0fc85bea0173c5412850098cbe198c1284ca5834e4e62541ca83194a3302790cf2118512b863668ae09ff309f413f82b904a13fce08881cf09fe161c0c6841d095d1fb63f68fed835224c2447c92b111e3f96386892a9397272c20b89c49fc7158c72c46918e521a442b04fdf8dda0d9c5ba4fd782224ef27e6c3e719713ed61e6848309653c4e32f862699df1b2467743459e260d127d9c085010e4d427d8d28f253e1c249514ed79dae497c80b825b23ed3d6e0448f5a9f5f06c41ad4fa99f52498c812825924093ea67d4825504b640727d4d00b04ae47e2542c37706ea2a127cad07526553e2605b80c105793e0e2f58ca90eb52c1e6548b069f03029c2174f7f852e0a743134f7d8f9e11c27b9d2112056096c93a4abf8b2616fc55f8f6d80b616f2609c6370c0a41ca5c8c7cf17211a469e2869104ae1c9a0efc6a903be304a7b5c2d105fd3d9e05e84709ec702ec2384d6b805635aa7adc3ab00610d1668f86370b26384400c802f06893d2e1508250951b2a340034f47876e10b2799c4ff09693cb653e871914253cae15282229e4b0aa43364b7b96f20efc5bd4f21977a0dcc5bb4f1789b2135426f4f138b2618dc68f862b03ba3842784c33113d93bbe1fe8fae9dcb288c51e84e714b92e363658ab50d592cd659a8b8c964b0dd45924eb5874e1724005c61900153ab64fe833313853a164f689fb06e6284a73acdd92a2a27726cacd9514052c0658089c69cb749fc90c825524d92e865f383751741393e3668cee9c2318ac3308248820f041c0184abf8b2618aca6e85be85a70b4c16a8030956b0b647084aa995522afc2738ab49c230b6c0184dd986ee0de44f74dcf800a218a6d3c2a70445365619989c8971b2e341bc8b4a994b1534652415782ae14aa6a5d3c706060b4c01844c5898a04da569cad3139924ae4ec892b14f934963888a0689db352c69284ec9b0b1b34192410f821e0c126bfcdfb0a092ca61ba837716512c165828bcd17ce139c6044b05960a13ac2748bc69a97317c64f84e719cd349627584e918a5340e6148bcf09d62fa267fd29324ea0e5c8e64cfd87260e548e34a418a9a15245204cf7a5fa27ea676cb7d06f22cea59ac37706ea2cd2675c53b1281338607980f50d59337e31a86e90e01330e0d5856e90031b1c4004cbf8a6a1492619c9d91866284a1a0d44506ea0d02657c2cd05962cb25acc60b0c3d2b4e5698a0696372c6c5ac89d696eb14ec3804b1b96362dd2272cbcf09ca2fd25ddcbbb0da20cbc2714445888a1c02654c6c90bd1329e0ac852a99231c4c5904c85817a02ec1c74c7f83e226ea63dd1f5242a18649074a2188da3ab22fec6010bfa288263cc47914812fae23d847917d5222e1e2888a95571c4c5554bcb98ba1c4c5e54bf998be1c4c5e64beda6c2487a5b1c71314012d863898a0495830014456461b8c364ff42874a158d921ab4109c59b04251a2e345850c92ab2ff41968b628133026430f4747a6f23062346c639103d146e361895488774c0424f43e1942a1e4a0e1c6c105961a320cac1f113790436790874681330264600809908762fe49c68195021a261c0e18cf91536146c29f83e08a3731cc130898709760f5c23d83c5082e3ad440293790a16151401183c5082e081c90e4195a71a2fe421d86af01320d9c376851b0a7e1c043218195130e31cc0e1856b19f2105c011820715822c4e3898a5e95832fb460588190aa248b228dd38d17f210ec1b38195130e12ec63981c308f6105c56082d70d8e146c26c943a9583163467c81c315821c4c5f68b410aa22c4a560cac1181510ee357809906ce1bb4388871f087614fc3808b610c8606545ff8bdd130e2a8c20b938d15e207c463c83e18f720cac1f04c798e221c7c5518af103e2) (ReplayFast.packedGroup 6 0xace01c8e652a0e1cf4a0d82b3050e0a148dd91910682404201fc70b1cca3c3c01f8f351a3601ec0b68f511eae3d642e6845b136d1c2e78c8f5f1ea600fc1a0c16d1a350bb617689db13da27741a089be85db1c2c3c982ed11251c2e41d87a50e1633dc509470b9bb21c2a5a3c6ff095a12bc17b80fb262a0ef41958abf11de4d045a3935b8e2628225a3cb470e2627025a3c2cb05d21e644058713141620645a353418e262772477ca71142627b4534858b14aa276452688ef13794cf64fe871314494cee3898948a65b18bc7bf86610d094cae362869d268215bc7b181af21952fae3578701231214dc9a04bc1979e2ce45e08b7912922f141bc82cf17d605149be42c7858e0fdc26586dea64f13f4279856ea637140c27d856aa62338841eb530f803248f26e7c32b1b9d2326a1788c9000a0cac73d530d88fe15f2985c089010e274a984d2a3018219b283cc63d26110bee17d9078a61314f41e78fbc8feb0054013820a8a17105c3fa850aa60f1b0c36f509184b2095c84853038c824c3a8bec69f0d52179a836c3771e153f0e7e1906c9feb3fd48be816f20fd21ee430871310f54be67048083002a021c013827525f2082a7f8c087010a0b5c1af4fcb9fe23f2a97cc083010e18fc97c52fd817e0e3a97cc36504f54bde297852aa5e311fc27884d29c13021c04283631c11054e31e8152a5cb00bc01682e0a5c718f42de50f58c7625022f7c53d079e17bc6f65095a1fa425487a52e1805a12346b290d70a494b764ab870f12b54b6e016824105be27dc1af815d08594a8e043808913ed4a8613e80dd014149d62cb81f91bd9477e3af8f6b00ae477a930c32b280e04d2410d4cd10410f960d4869307ca0324349868f054a0aa42f442b7aa0a0ada274c4e90d5e187a92cc6831b71233e3418e3889d313a435786b300c113a692c84e9039e1abc46752598d6a1abc76e44e989b203ec27481369c1f1ac435983d695372a6c52b44e989d2383c24c9259273e3b5292cce0f0932496424c80fb0dee1ac437c86af0dea1ad4a03925f0c2a065c9cf86831c8249846ae526382e202c292cd39f1c31383e27486b10d5e49649318e29280e18543418d4503de1be435986f51c1e09fc12d89aca4c7496427492631bad49860b89260a4c71be407d86f7280e065c35886af0c2a07bc37a86b51a7a05c4341926184fe02c292fc6b50d62013410581dd040e1be437a94070eb209ea92cc0e5285636b292bc6830c2948f601783dc87d3119c1eb407180e20fa2917c44701be11ca916c68f0d2a15a42685223a7a216a210ac2850429487e22983d6a403112c1ef4cd981be114c6ad44e389c628f2626c6f715e7072c2b385869553487c90080c8909b1ad435786b315e61ac455481f11926213466c4c378d621abc3598c4d109a30da910c6b10d66228290fc68f0d2a48760d584d0a4231a1475e520f8d1e1a5426881ab026d4806347869500d2134a4e1c6630bd113a626c9201242213ac274920f24021ad4481c9c301fa240a907c0fb241e2862908c6af09b2480435a89d701fa243c07d8a2309ce2974907c1cf0dee1be40cb9205a80e04da900c6b10d5e1acc51c8a3d0c02285a8fcc6cb0651186e20b861aa3eb18d48f0c5990c4d477e120824704114756864886b0d093416359836d1a09473e261875a876f0edc28e93cca39b338401851b9847a0d7a4a1c019128546c631f81ff28c5469e31f85bea33b14f41e784ac9c9f393c0184919885224627d7c1af1f5d466e02f80631e89192e02f80d50506192a41cc397050e20e2010c02f004e008400c8367162d0ac61589506a3331204865518d88fe1b3426951898d661bac298870097430ddc1ba8ba120e62c9a8c3c52f0a7605828c2c6fb0dfe09ea06cc04901b1460e54683ab000d1cce23d858d078a16a420b8732a3034d2c29b84f122ff01642565147a6ca11e49b94feb88fa4c22789c5991e25227e8a38feb02de45fa3c7c25b01a251ec3c7889ea2c318f42e2515f8a7e12ca8acc65f1a69451e0b88fea983b4a442e6923c970f30745c38379168944b61528220952f096421c8a96a24b0a8c128508b8a7a12d2844c3c10b5141ee07485869ff713f436f4ff79fee495c97185cf25e13fde7fb924f0b9249627fbc5cd0b964b926efcff71bbe05c46a04ff782de05ac6a24fef9fde05bc0b58ffa9fdf3fbc0b891829f973fdc7e550799f9e41ec0b6908ca0ef41dc0b690889fef422c0b690789fd73fdc0b58feaa1330fec24c895c98ff005c9974a7994ce31fc4eb40ff81fe403a40dca2314ce17fc53c41c7a3be47b41fd91e481ff46e484c9223245e10e40678171103603fc0e34b33819e42448c4819b166544469cb80c8a21700e403750ff855219a287bc22704460c6c0f350f19eee100c91450ed9dd20922874c50702c10ac6a8282b08e7f13fc2c344ef819e438c39f84eea1cf03ac23940038b9a000a871c03500dd437e05d8472a1a3005c86850d9859e0d0a86bc1af02bd434601683daa13700bc01682e1075d424e84d9093217242ec85f85a70b9a2982803c04d0416081449ec63f0b791dc61b6863519d507068d89219231a066c077893d0eae1dc40e080cf280e401a867c5910c0e16fa0f1c1e3053e088284bc631212d432e2148d64a1930a9c11350c781fa4d32047c2a7011d431627986de9c37)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3bcc1118e511ca600bc9a38e450b92287210ccb330d06025c33d82b916be52d412f893f268e0f9476a89ab1e1a39a47418ee7060e0e8c23182190b9e20f21f2c3e514392d7e7288e531c62172c50e4b338d621acc59983d6968f1ac437c86b5057618ec6df8ec301061fd413e4b338d06025c31d8253086e114c4a6825f200a35221e3c6b10d6a21546d6802d002e1ac435983dd1b8a0f1c3588efb0d06375a596c683012e2c9635a8ead0d5e288a039c073142f1a0c04b49b78d5e1ad419d8b1b1d510f1e15d8c7f078d240e25c8dd287cb0f942e585cd1dd50f9673585c91cbd0f1e34180970d0634cc35a86b110aa344400b802d0d5e1acc1ee8d230b4e2f2438c8c5685cb1a3c34b8328830f240c50b409787ca025c0c386930d1e1a5c37c863b0cf6179c1728ed51d8a10042028ecd1a4604cca03875706490b9634980970d1e19ec2f383e5030e1ac437c86b30c763eb41eb939f08a6119c3ab894d010e1a3c34b86af0d661a541948a511afe0f1c172494d8d621be4359827d127e1c1a3abceff1de609f21e3c68f0d5e1acc34a84d309be3b7c2028d2c85cb34cc77384031e01061e35786b506762c6c4d58ea51d4610149cf8d1c812f21ec1f282b91046253415c887b104619ec04b83e50d261a3c37c82bb0c76094c0c38d2324424c7c6b0805b00b217a413e82e5241d061e1e3840d057221ec411809707ca0aec1298186878f025c1f286b10d261be435982b90c76094c76a8d3313560f5c91089350cf6017c21b844100320054019805b1ada3c3477a8625104609f4066845f04a206641e38385052a3afa1f2c3e50d261a3c34b86f90c761d5c69989ab0cf6497ca0380970bce09f47738eff07f63c0409983248eaf1abc35a83fd0eae0cec58d8ea5012e34723abc40707fa1a4c34786970df218ec3ab8d271dbe19ec099925f280e179c1928eff04f926c6223817493571abc35a833b16363aba4a6c935280e0aec15c82531a463b542068186927f00bc00d8eda830f02fc349868f1ba2371433d931f244224d42f4801900b208840c38d7491fb03344d84757812e341c1f2c40b1bad0b960f18eff010e061c6e2922100b235d20c3c199030e35846e241878d1e1a5c27c84c308e210dc0c383e502620c8a0c3c0fb026a0c5c69e803d05ca05c40c38d0685cb38b46868e251c2a017c066846517e1025e15d932f009e371412982bb0c761be4a03925f04fa375c203932f00361a4c347867b268e17a40f18dd100874cbc00d93450066005c025940724be1bdc358868f0d2e1be4099812f09f20c8c0cb84711d9e10dc0218d811a7235f46bc85a702da2432021c6b51bbe010c3a280971a92355c17288fc80871d5c6d68dbd0086369249ac0552441196e147865a91df0d7c0d683589073072c2c3403f8c5e1ba4357803f0e024c9499588390dbd23a60d7851502c5239e0ef8206919329c442dc713141520e698d84fb0a6620667b1856e8ee30dd41bb8b2c807f00fc36f857b07411d4e3898d248e7b297c38f8a1289472d8c51f43a181fe0bde38f871114250b1e2b693350191071e07b815e81ff2c4c503403f807e232431786e90d361b0c842932b265a0b1c23684670afe15ec9bf86e70aca03fc313862b0cf61e142168e21005e00b400d8dd511be0bdc08f8771024e08340e38eef1f5226aa0e3d33d0383128c42d8f4c81ff4cac34d932d08da23a41d0862f0d0a188c36386c30ea64214464932b0d364cb49bf81af036215ec2bf846d0ae60b1c01f8137240a4e7ca158b9b038e443c0e08fcb1e163fd439e80ff080227f20e0c18d1202070439e91b3236a426483f473d872e1cf20e0d0930382485a39ed20323fe400c21c8b32838f4cac236857b0dce4214464869b265a4dfc1d0857f026e4cbc019862f273e2e6c0d79205031a50ac19c86c70d861d4c2b281b10332119c2b982c70d8a00fc2a286af0e7a071c17d80b104a6239c8b288191a3647b41fe91dc903340fc1fe904c838f063437f88190162094c6dd88e7038e23bc95c91d9207620e494248ef8932101c49a893f129a0dcc96241c7a13210040e38d1b2085239e99d896890333fbc24c8a268e7b063437f86af0da2424c39e805d209e02c239ec18d0ae60dbc129873d1032239c4778ba109ba2ca2477cced09ba280a473cbc110770ddc592481989de1c2c26e8a248e7b3f3c17d8d1b21191c2e5ad8ba306e62fa2277cba516be0dcc5fa43a18d864cac2bd86e708ce0b1c362803f0742099441b812707ae1c2c3898a25147e13bc526470b93fa280c50084ef89ba3bba1d0c62f007e4cac2bd86e705ee1a1431186c70d864214464869b265a4dfc2b28467058e1b140938abf07ae081c99e8eef11de128c1768f71080e43c2176c7130567270440c8a08807f18bc37482b3007e2faa159c6df1ff613cc993856b1ec606bc8cc403fa65613f4995908511921a6c996937f0aca06bc0d881990afe119c2b986c3058e1b1436386b70d3a1bfc2a2862f0cde12b498a86250c56191433d875304561bfc2569315095e01646ea86e705ee03ec19584930d5e1b445a382531b76099441b83db0742049c176803f05663e2c7b48f5d1f4a3c8c0b6883885670acc946928b2392409c20184ee807f00fc01c82b321e6239c06981470e6a1f34385816d1fb11c2e8ca9197231e43ac201845b182d) (ReplayFast.packedGroup 6 0x10ca1580ac80871a0c04b800f0dee1be415d82b90c76094c0578019044202b49cf80490252065c13e8dd70086061c6c940af8d624cc49108d331a223bdc69140738d0619ec004800f0d261a3c15d82b90bce088c00c932f1a0d01be0da82bb00de01cc5ca813880e706d409e406f801e341c35a86af06760024349868f0df20ae431d812700de366c341867b273e025c6cf8d9310f6501c3ab85e7043a208c0239007189a36042d38c36808f4d1400d9330801300246d840138e2224aa004c0ad001204cc02340099ba21a0c04b80ad273e19ec347807300ca004c34b82bb05722d1c05f8b95015e0ca485381ad1b92002427480cf1a7100262748da11b2636746bc8293001102be34786930bda0f944d540ad801e341a039c00f1a0e1a3c34982bb0d0619ec2f4806da65e006c9a340478d1e1a5c35786b5064a02b2009c00f280e341a007c68300e6034c03686b50d5e0cec0238317060e004c131800f012e442c39a93fb1b621f246da407380da1ad4357833b008e0c5c05783070026098c00780391c16381c3e493fb0e6a01ca023c0af1b520ab492c816700da1ad43578dc1051a0674069800f03ae01fc34b868f06760ca403380130072094c04b8dd722161cd439b80470efa1dd441681f5168e36942d381af1b8a374c137845d1b99059e00982631b69051e0359392815f01b40918d7500da04c4037c4e91ba101b6009806d057601bc35a86af1636020c347869706460c940d4841280df1ad435983c7002601b40378263001e0ae41298e7303ae3634057816902f607246f580ef14e63a844168167152102be35a86b3078e004c036806f1b1a1a0c04b818680df061432a406d801e01b459686b10d661a0c2338eaf07ae3bec751406d80da384c069800f0026098c73981d70072094c0a387370eea07d40378e0f015d01be03784531d4502be751806f8b4e1a0c757406d80260f1c35986b500da1954930406d8d6a1abc569800f002601ac0b4813502fa36a401c8da5033601b2009ca170c761be400781ef04fa0f1c35986b505760ae4129806f015e086408f801300b208c4066882721c61cd40df8ecf0d060b940b68e29051e3862172cdf1051e37fa0dfc0cd00f6017c341867b037e0a3c7148f0d1d7e05b414a819d1d8637fc40181af08ca3c1a147c6b11df506fe03d8eb31db238640ce829502da200c6f88465037e3b42118c6b11aba1a0c77d8d6c843305a44138d3c815f021c35786b3024a048c057821902d2073c4138d671552137a10cc6b30d6a047c0098e96815f1a3c34b86af0d6a0c8c056cb1b1b7901be50b863b0df2003c0f7827d00be0f1c34b82bb0572094c0378d390cf601ec066882721c636840b48735015a35f45958d9d08ca02bc6bc81a310060a541498d911b0606a49ef806714420742057cb2b1d9e234451240ad82d201ec0b68d791d9e36440ce8295100635cc2328d99118a3672037ca170c761be400781ef04fa1bdc1298b2500de02b40cb8186815b1ad4357833b0cf61a0c04386930d1e1be415d82b90c7604c455480ad1046179c3ab83e51bad02b633d86830d261a3c34b86f90c76069c0d4940d05ca34dc3ab86250eb6179a037cd57104e05a40c3400f815a36b412f863b129a1ac435a8dad0fea02b410c82b9142e003c037867b1ae211942318d69109e351a037ca17001e02bc10c8dad015a097c49f82530cba4014413843702d210bc33d8b2b00de3be42328ef080df117c21c8ed8801f02b46d6825f127e1ac435a87f504321bdc349869505760ae431d800f0d0619ec6b6862700de358c9e68231034e06ac29342318d261a3c41184130bce0f92037c67b1ae2097c31d86930c4e1a0c6b68d4f0d621ad43fa868f0572186403788230bce3bcc1f2406f9ae21bdc34a81a7035206ac6a085271ab235a43848509199d003e12980cd200a02b46d6825f127e1ac435a87f500be1a4c15c863b086e003c6a78d5d0d0619ec03f803b1ada189c6b8842f051e358c1d2806f0e6a1f3440183eb0332208c6af400f886e02b46d6825f127e08641e382530cde19742178743087239dc33d8ed90c320a3c01a807b00be01bc413873502d21df43da87c710062cac118865b1da2003c2aa84228e871acc35a882702d21e1c0c38d988cbb097c349863b0cf6189a32ac051023d061e35986b5030d09be02a86b10d661d0a056c0ad04de098c71a808304321a4c15c82ad0c76094c467867b1666025c3138e53051e195472284630cb9195613782631c6a020c37b86970df21a5432a40ad84de098c71a808304321bdc34986970df21a5415c82ad0c76094c05680af119e19ec04b86271ca62d8c32e865580d2208c4d88d4701ce069c4778e490a4a393471e86551bc51976720867b1ca63944349868f0cde39142f383a307d617245af87bb0f7e019c11194530ffe351c0e994c10cba393419e870927be38f25b1c6b10d66487a10cc2b90432034c0668e05296a351241ec059023d1d0e1d5920084331a4c15c863b04a61a0c33d8097166608647028e191c5a52d412f8d45127e382c313803b0e8610dc7ff4743885e387c21c8619185d08665998683012e19ec349868f057208642f482531b5a52d40ed8d3b0066015c03787370e862d8c41e8dc496c735b469f8d9e907b53cc39b87431aea34fc69e42198d06025c33d82b90432)) (q (ReplayFast.packedGroup 6 0x3f843b18f4921fa00d41a04df1845a43aa6bec87b1429350e70a8dd9067531ce23f8df10baa039a3b1c1a122a11a2e23f8e5c82e705cc3b287630f2e4de434582e898df507c9c1493f927e13e449f85631a1e121c617c4d109aa1b24717493f927e187a049c0cf01252f461b990d895230dd41b98936938b1bf4714493f927e13de36284870ac613dc268493f8dfe0d941b4836d138a35f436284bb04c233e411783eb01fa309449f8f050656524c3cc879b10161f945e88d43093e136427386870dbe268463985f3152230025e8cc25077e2f1c3888bdc927f1c4c38f8c6f17a224fc5eac32b1e0924fe07e82610d8a24fca4984d90f321b7c4d0876d101617cc6008c2f19b92f1e5ea83bf178d37ae4a484e712a135f636284f31afa305a4e2cb5306ca0db427d86ff138a18247128260938b1bfc6f586c5090e40aa199c333138938a66df86849c4b37ac2b18e0e9c3f0cac7b24e158d8a134a6adcd5b04e9383e24384ce9afb121c3628aa71afa13cc1e686072055382e189838885d74c7c86a41f5a6020baa0e4c1c903e9264e1ba949092cb25944c94e07945a14aa702c0f702c937fe5418cd29bfb041408a803097eb074409a481f97ea207a6f8c6b3261937ae21292e08c9701fc3254001834200026f2c45b28a936463498d90974701945d1431781c60c5a348d3f30d21378e06690e29bb313d48c64dc785364f7a6e0c067213d36de2988dc681b7061406d4b9b8c622e6a6dac62f22b136c623f91809b5b1ba434c86a10cce17b4375935721fe001a6d2c5371e652c0e16e8b02991b18ec7fc4b0b8d863232443c53b1fe51676297888685b30b642ce45fb8c0217ea56ac207041607748c2495595aa25545854da180ae4e3a3e6c0550756112c1ed4181835e03c40c087cc9b3f14849e648358d3a20d26cec1a50e124d0a6c8c69b0d521a8424d4d83854a089a5e0cbc104fd35fe2798c169afb1b148624d058c76341240fc0990c82207a6bcc6c31bee5064a3182a7113935ce1b690f49ae314dc60b4d6989fe36da6acc4ff1ab135763208dba9ab311fc9908e5c9a971acc7304d45a0f611ca6a1c0fd0941083602d923d0419350607e81729a7f4e7c09b4d3999a605144d14bbb97764092696c5330c7a10941e584589a3b01ec02f80cd28c1039e36484d2808f039403282992662011c0368317002a1b240738d47142e1342686cbe901fa256a67fc367216d33de13f827506ca4492667c62b0c4a0a8c3354cbd8a7a12b2651cd6b0f0d15f62c8857c990f4b9468041ed848e07b263fc60b155718dc2df4a9595562a522dbc5b70c1d313617e8c378d3e1b8a617c58b1521305e23f8def095a01641ed83a909a52fd6319881e97e30f8c2694beb90e21a9c8654bc9866e3c12226c4db08992f06103820b0c76538a3dacb530675099e2c988710c7a1ed475b805304ce22aa5dbc5d9219128b60af8165035e149220fc41f144e28b25d9c02b005e303c0a983dc944f289c20f83bf14352e9602c8a1e883f107c513429181fa0a425d1c0e11d2d0ade06a8183073a0ada5d0c37306f22f3a5c3c19300a20642161c05f05852e160068f2506b12db61b481ff1a952d8e07881608e4b014439240db81b62d7e02880a0968f18041e0858d27a642225a1c6b505a62a343564b3d96522cf25a0ca8319cd2cce3199458966311544bf4b2f8c6a09041b2827c965b14f41fa4b258c724c12579c60b0c5e350c02d8b9a957b1ba47194aa385ae3792549c66101912a461e285a8951712241f884d295131bfc5794a8789b213ac72e8c86867f4a5c933833f233d2a161b48dfc914f229c1ac4a73888e10c2422c845204e403c12a901e9443328c2a68cbc942f1a74355832293f31ac4a2149b180f60a0c12b93be92db18ec32084728fff105c4fc8fea85cb019c3ff428b85160b924a6c4f51bdd24fe07e941f094123de35a905891df18fc2e148d19f5e15ba44fc635048218aa438c4291739213e1548eca8f7f035c3df4845908a499412c9206908b096c12b91fa814b111c052482786761b7409b482385a242f2401c0bd04411ffe0ed83a28f9b14540b047c9888211ca14bc29728491f1e0f382228f7f0a24a2047bb90f6104a3dac5930b851df614c93f086fb03a41be475788e614e423a474384a2503412547358bc21794356465da81a06241b0465b85b225b42ce45e78c4619b22aac4f908e9142e774825088bf11047b1442381aa541a1f5c9f50e3e27ba1f2c0e11a250f1e2ee9346875f02dc997419d833a0a1c40143a59a024d121d1c3af1d0d0c9605e866a84df09bc2e787bf27962af218bc8f7265d0b9603f8870855b110442242938c721a12147c52126ad0a3698b801b263909be2e783a308c60fba131c4af1b6e395a118c89f1f8d08665c38bb706e62dba0facb6d182a0dcc5d941c983922d0c1bc8b8483930ddc1ba8b2e837f2e1c1bb8375166105f60be8a8715160de4551417d950a2a241b98a9282f72cd4790416796820de45c140af86ca23ba056cbe712b203f45774097956a37a2039c0a104e901be23e850a808733f467f400f801e47cc14391f6801f0a0c14691fc8013003c68386b50d5e002458d833b1b7900260048043025a36a2021c06f00860194347869702720c8c0d48b4680df00240978da880870aec5ca400980de00240da80730576) (q (ReplayFast.packedGroup 6 0x184230dc06726fe3b84041827485d70db400884d90d9a186c1b4857f09b24c7c345934705d60a3409b461b89a212249a346138bfa10fc4b244e384463bfc14c8274815b004426c86fd015a143c80b84e311de50b409b45df907a34fa056c64b0b79009605682db004917565e48ebc83372f240cd455b8e260252287c6f90de6132475c883289c7004426c836d06d2134c80b848b0f0e23ba175c02d0036047a158c21b053e00c41008d5b11dd066e1b28cb7012902b609c813d0096047a012c0251bd102560cd82b10baa1bcc37c836506d224fc00884d9012a02b40cd86d5002102b6056868b1b6222f445d82eb16e5066e3798365012a1754158855b0df21bfc1b4836d127e004426c80ad269603ec3458db10dfa094c17487930f4a066c287895917fa22f4271450f85d21e6c3b487930f4a4de4386895b17fe4e540a281b51b2e161c1158545262a143c286862b0d0e308c30c861b1d7a119c5ee455b85920b2c1668e6d1645138e61488bb028a524459a82eb9cda138c55a42b185620bac04a42b1812a004426c86f30df20d941b4893f015a3af4158801109b21a6ca1a86a908fe1bcc2ad42eb80221364175868a8bab0da437986f906ca24fc00884d9012a02b4776455b89a2435463985670bbe2712271c3a91bb1034e37c86f3108216441e68ce11b4102b634583bd269603ec23f86c520e24e2c70a832b07524d1c3b686070baa31cc6b88ce105922f241708ee9262a2e7405682e901a62bc2056c5f3183e1e6440593e3182a1c3c60840958022136437c86f3012a02b427186c509aa384468093470eda2f8a271c061015b0d941b4836d127e004404a84e309b21bfc2c381b50df21bcc05686c527160cac26a8e111a024d1c3b6834725ba27bc1f0c14504d7416c9b78d40815b007c1b2836906da24fc008809509c6136437f8587036a3a9c83d825307c2156c54e8613267222f457780ad01924e54135876506561e5c82d461389d627f22adc3e10c2613ac5bc8adf1672156c5e746658cca34d2309c6131851192e6e582010b89138e26c86ff0b0e253c57284e317fa13ac5e244e381fa2e0426c86c527162f241958123025a0e2459f8bff20b613441bc879b08ee3ca43f28bc50812127a069c70f15d9025600880951792340c04a8bc9127e187404a8bc901a611ec03040d3812a2f2403080d3012a2f242a2836d06d223043868ebd028a02b4233850d179a2f6c3f983bf19c90f864ac84eb1291034e04a8bc901a5025649f83650a8a004426c836d06d2094c392809507c224e456d8b8116fa0d0407e847b0f361f9424f870f1716119c5bd43e19202138c5688b3f167603f40a2847b07c2524a271ca0106f22814076c14508f6192a069c2530e1a4ce204ac32b1eca2554271809501a611ec0a2850d0ff21eb499180ec8e4b2d344ad8b8f15e22ffc5f48d0d08f6051428687f30f2e4d341958f651775192e3fb90d88c274ce44ac8aef17fa2f9c5a5855b828a35046d7932286832c8c8638ada865f4d647a384d28563230c45e42878d9a019c03480c509a60e34355875c84e71c6447c426b942e0a9441a423b95b224dc07e8b5a8347016c2dd88a083374ce43868b8e828f1c4c69c40ed8e1a2d2a069c93312520cbc4ac409596462b6c197933880fb1d8c04a4025a7ce3612008c4f906ca24fc1b6801f02c60044875401f89f22a22008c0d300fa13e437f801110723a9c83d8573127e12dc26a933f004a44ec13880ed028e0a0415c916d003e4e7c6908d44803f05046a891711fc23d24066801e828f13e426a933f1d4e032401482c522222ea433d8ca9268d03b670886cd0f760ca2069c07d09f21bfc008858706ca371c89d407d89f21bfc00888391d4e161c83d8573127e01f426a933f01a63a9c49f84b706d2384474b913122e2068c284845d01da1ff43e893f90c963d2409681211eca41940a387611b0a3f841528d6e80fb13e437f80110b0e24fc1b6836904a601f484e826b04e645448b6910f2262075c416878128e6108c7a49171025a14247b2902d12aa452203ec4f900fa4542076c50908ba156a03ec4f9002224fc1b48fe100fa3d9481680ed028f45248b8850912a903b627c86ff002220e4753907b127e135499f80d3a2da009637e802480fb034414381a109f21bfc00888391d4e161c83d8573127e12dc37e812d09aa4cfc8b8801f22da009653183b126ae08ec3138665268d007e03e850908ba2c5402f8f48802300942bf807d068213e449f836d06d2066c02f8147003e4004846909d04d609cc138865519b247a48e191b7238e03b48ee81d700720044211401f89f200947f0857f033601ac27c8567026e0d041b6836906ca1bf4129808304e609c4392865519b2037c233801f01920a0489d80d322a20e245e4861322c245cc8878efb22b5034e06983970562443a3b1ca910ec6256a0cdc4f9004a3d24a038fe0804b15fc2b3834109f215cc12980251a8605b40cd8d1b007a00d46acd065024e3d226a1c57f09f243f204bd363107900961b6836906ca3d9409c813d00ca012c072811f004a00b407980c91a861b34a00809686830db41b4836504a613e43458d590afe4d2c6d88573273e0d026a1c38922a2452487e8bbb072a05b449c876386f224ca1a0ccd908fe1be4379813d1be2350c082847f00d24c7c6be813d1c16) (ReplayFast.packedGroup 6 0x4a34301890e8a3b14747a3466587d64e621c6c0bf1c120e32325c36506b1186e5f98c290aa22ff203dc07f00f6020480d4613855e23ea2efc537096912ce97f84b28bbb2b8472745d58baa43cc0688fd28bab035c0678fd888bb17548b1845d22cd1756230845b22dd15de15382208acf1bac356855f891e1234018433191fe243c198890081eb03d40818bd90415156e8f791e50b9e4702287c3e709ba4b0216dc76d05b514363328cce893f0cdc36393ac892718d42d0823f0c4d0fae4538360878f1a141cdc0eb159901b61e385dd005e01b405e82228687021c45a4341985a318c1e18c70865f02ec23a407d80fa1d8c4a3431992a6336a189c6b312250bae0118db6859f067c88042b18c2617f40e48f0a850f200c997426b80ca012c8e64195832a2762116c48709a107ce975925a837742447e041b787122b3c498419b956a0c620b7c03d01a2095c077816f13e5060e01b8182815b01fc03d90188127090484b408b883a08b447484ae808312e48a7402589ba4d9c3e1840e80230db4008819b004a010448e8011033624fc0208025015a0da41b2808b175e2b4c37f8093036e03ec14341b799820514a4987930f361e943b4949107364e52049ccc1028a03f482d87930f361e943b481ba81171c7c0124041804a1c7c49f801106da0d941b481f3004a02b41298a4f0de61be437f826b13ea242c51b8145096e11ec07e8bd507c2416c0db87930f364de43d287690fca35dc28689931b66127c22e84390082024c2af87fb0e81009605681f30336004449f836d06d20d9437f86f90de61bf40128b8317ee2544604814504d62f7c0458bd520b5022e07e847b0f261e6c9bc87690fca35dc6d9849f0822022c1de8459178d009649f8a05059e009437986f90dfe0d941b481f304d6004425d4025815a066c008836d06d20d9412982b1045e1bfc07e93830fba1f9c9bc876b05d6009499c42eb828a4e542bb8c18856302b4008836d06ca136427382b11eca0cac6f58b79028a0f8482d85750e8e1e4a158c49300222c12012cbc909f6387c49c802506824c049c140ad80220da40568cd706d202b40088b1084d713ec5e486c508fe2a9c70a909b268d02b6008893f06d20db41b280ad056209ac38f892c84d70da41b68365127e02b4158801104d61c7c56e426b86d20db41b2893f015a0ac4008814504d50b6e27989a105d50ac65728929028a2b6a056c011127e0da405689cd12c60ac457240ad815a004449f836903e60d9437f831305d61e241978ae715ba0b6c584432f8e3e2b9456f8ae309ce2042189c60b16a50bae362847f09e62a9c70a8c1707924d1a16dcaff08f614343fc87ad17a22f2456b41f383e60b3e008861e8377264c0dd8ce6850f253464741f3802207cc26c82738eda09820f9c2cf050e07cc1398011127e0db41b286ff0de60b6c17580fb01fa246c5ef8b530c120c4a175ca07028a2d4c27d86091eca0cac63782eb06271c6c5f242eb89f62d4c6398e0521d50b6e13981f3059e0a1c00882db0e3e2d4c0a28609179213ec7b2832b29261e4c3d28bd10e3a2da216dc1f3050e004437f80fb01fa246c42342cf80220d941f5428780220da41b2828715ba1c7c56d428780220da41438af50e3e2b7a143c27303e600441b4828705b60b3c57442db86d200440f98273050e1c7c58682cf8c0e2d4a143c28709b21db458884d90eda335a143c14512c62b9c1438ae307861f84158c54915e10a1e3f18c9a84e7004449f827317ee2d4c304871b17f509ce008893f16a6182438f8c6c84d71c7c584423b9efe379a0f9c36d0022066c0f9823b13162d4c304871d131108ee1b6801103361c7c0f9c95912a22d4c304871b12ad066e008862082e71a249ed9446828f20ec5cc40ad80220da464040958eea07ca012c0fb12722b6c07e894d16f900461b68369012a0044012871901f64d2c76e8713193e03f44d14025804a02540568373059e004449f836d06d205cc648832d05d21e4c3d2814721b105ce38c809481a7336467b4025812a009400887130e322dda008c025012a004426c893f06da0da41b286ff0ab6034c59b938b06562d9449b8ad9028a066ca4981730f362aec2c3419b81f64d2c11d41738a8a2b64166893716ca05149c5832b292605cc3c987a507360d0a069c55b012a24fc1b68369015a2764167938b0656244452a8145210e1e9c3cb82e920b603ec9a58a3e815b156c1b289fa804b156c2ea80ad08ce004426c876d0d9a0254012847f1b624d2c345943501a622a46ec40d384e6034a012c0250022136437f8587036a1754056876d127e0da40cd809506da24ac38c8d39193e268c1358b20804b004426c85d5015a1db416d84670d9a24fc1b6836906ca159c2bf8287004a0cbc6da937f0562087c3318313138a143c80b85f085b7232c46984eb11f10ac62bf854508ce13643b6836d06d24dfc6df821f0cc647e415589c50d560b6c11585f30c0a177c17582b1193e33ec63e8cd319e2105c62242eb987e312c62c8c310e66316a158c4eb150e319c64a8c99082e2d1a056c5d50d9a004426c836d06d20d9417592f109aa134c2b386ab091615fc1588329071a030406282a9138a2f242ef80ad0c210ac62ea801109b20bac26a85670d9a134c236877d1b82019c233836d0912122c86a861b01820a9c15889c51792)))) (q (q (ReplayFast.packedGroup 6 0x19fa147c507085906462b193e0818b4b5492685cd258d030e0c88dd5031901a63ec82e880cf0db413b40059b9e0012032c64104fd001642e828f000a41cc4344005851e03140618005071e2164032860900ce0ddc43b406780ce218c43783e71e0a2192032c28f0e260192033c069229d0196147871d11e9001606280c3071e01a44318859000a45540328405229d01960328f40800b0014034806700ca0a4c1848f39080a447a177c6150c1e0b8636186e2858f48348f885cf24290ac631d88f68527019c8a58309224d0a3e147870d117d0a3e14780c5018601a403388bb158222b4a17938b115e0a4c36186c7071e22cc44b83e7053f453c184911e85270a3c45d9385285d0a3e1958ac0850f091c9a8426b8d5a0d5c876422d9446299c2fb8a6e83771aa434f86a50d5617b4628917c836b11ac163416f8c7a0f3c29e860c829714fc25a40a981c204bc68984b480ef4b54965861924dd01b631b860b0a023872030c59703b616fa023c2cd0f2a511441581ef0b122aaa00fc0e5172a4d1407285e50376007c0138015018205ba00fc01f01524d140dd812f04d603940328047043e3b2c8164047803e02a49a280e5265e0064a03942d094e01b42e08077037604bc2f1804704d6384418085e509a2122c1168df9036a17840f182211e263a4c13a80c7054a0fac34293990df61bf431c87c11636052c143828f0c3a018446080fd07c21eac5de428f963638ac63d80b10da63c0a143c9d9083e3ec2135c12f008e03942f1806d0afe087614984708377007c054934501ca178c036813909f211c431c81bb062e1a120ddc0a9268a007c072813909f211c431c932f002a501c03685e3285a019410f80c90d0a1794551821f027213e42388639002a00642f1828f057a52fc0048c8d0e02110c6da4189953627320a6c14d1f85061e4be89770aa226320b7c065025e21ec01880c909164872065c085019505367fa817102d63fa2000c16d000102a6190814d043e0194054816f01c206a49978015019105be0b7817d80964c720b7c01f027203942aa934481534d140b7806d0bc617942f0801f029a087403b8de901521a5c0be813909f21c520bec04b075e09aa0b7c06d003e04bc3728ebc829b178c18b80a9280e01b4a1681e3094e170400f934500ee071c2f089ab06f60a1c11080170096031c152814b0e6a452c422827516e62c6c411810f1a2e05f493791a5217e4a0c0b7903882971aac260848709920c0409c8e930f660fac58d8ca5067d02a60548a8c80ef13ec372401fa85a01b4093812d02664c7403b81870d56007c9a284c902961d5c0a6414b8bc61db419d828f0605007e0c386ab263a00647218077002e0054a03812d024e178c0368065043e0cdc00f8ebd051e0d649a28487099203240d981651a62052c238401f830e1a5498e80770bc601b40dd86fd051e0a7c0c48d350eb6370400f832e853f1bfc37e85e31b76004469b875b1a690a3e37e83c700224d120ddc337043e061c98e801900ee501c0998127285a129c036806b03761bec147827f06424d146fc8487066e0cd42e08edd0c3e0184233853b085a230407e8fc120d23564369905f20a6418c2d3843918e90a3e2f186fb057a48420ddc3371c86501c099812d024e06ea0e3c81b0bfa10fc53241bb8d461a5438081bb0ef618d469b41bb832e1aac1ad88e30b0e187a0c3c13300da061c0e381bb29ae078c18a8734838f179437986df0e6a0c54177833a8377061c09384a7026612c498e80191c86501c09685e5285a01b42e081c70dde1bec39a86df032e0c5418b822104ea031c19d934505c6208c68b84d1051e06ec233829f108a0ac4446817b1e150a7e0be8f0b11a90a3e13a86df0df61bbc10b84ed1a563ea417d8923122a180c48b41c7824e129c09984b1263a01dc00a9407025a17842f1942d0c4e09f40e3875b26ae133c28985630ad20a3c0cb847508261db42768fa905f624920e3d407285a09f42f185e10c4e061c98e80191c86005c099812d024e1794253806d000e1cd418a83170442031c9a284d1038e34c40cb85350c25071e18a8221018e001c0e3835d02c2145438041c7862a0884063800704fa12c417081c705c606ec9928d650ad906ee2e0829f1f821a240dd817d1e160dfc85c4689a1464204837816d00f90a7e2e0841f1fde01f48d0903324f205bc9344187a63a00647218077002e0054a038133025a049c2f085e3285a129c03685c100ca1ad437a86f90d2e1bdc0cb829f0daa09f41ac86271d26059456286891bbe02c47208e511c96101c0c346d5a80e1be409681270dee065c34b86f5263a006472180170266178c36a877b03120d6c69a88c5099e1d6a36ac6f90dea50b413f800906410a7e37b86970df21bd436a829f0e4a381c2928faf01911c963ad922d1b811b562f183591c0e1d6c70785630ad211d420986848d13361c6cc8fc11b262a5c6c04613831a02649cc44a780da50b402783a9094e049c09993470d124d12253c3a9094e4c5a19fc33f256a4a5c95b876f0e122ee2253c4a7062e013c036942d00ca0ea430985e50bc648849a2847f09ea1a2408286d503ce21ec01846d58152460a344c6131bde415c37d946307b5184e1ee83d90c7a518a253c04f265e0ea4253804f2442019405b8ab5268e4d14191821d0bc24fdc2ee46038c26) (ReplayFast.packedGroup 6 0x4ae47cd8403257524ce20483fb1f39246e96783fd25811c0e8e9927b073a4a42244c4890e05172696a92c7080a3e9a2d5c58b0ba239c42d544ef8b96172492343bb8d3a1a6c1dd43739762302c1b98b6a86f313bc59e837916522dfa181c303123524c660d871319e924be0d4813c915f4a8413b470b915e24bc64943758e1633b41ba8377164d24be1df83c318e922be1e083c318c914b629388af0a5924b638e871318b924ae6348b5106ee2f4a494d2c924da186496847c18dd61f02492cfa107fe4b02491d4c9198924762138b9c86070c0c66585471969246e1818cdc922f2a0c5a08dff0a8e32e2285c27504fe18d428549158d8a1b82489cc89077e31aa47bc3c10786318247aca370a9228d2477c3f1037522a697788a924e123a654281ff0d52469a46ac2990cb1234e2848fb883830704777476f99de1dbc0184763805a0f7232fc65f1b6a1d8c78948cb8c6e165c2e1462d8c5a190a1e4c62f0cbe0f22462c53d08b1230e46185cb0b9a4aaa461d23f0b92490a460c66b0c4d22fe3ad85d71a3d09261518248917b38844fb48bb80b20f7245ac171006e3a6a459c44308e11ece3d98a588bb70fdc2ed9344915f110c21748ada246452418491509153186497a45678d6a38241688566914f097c615488b93723ea22edc5db1a0100de01b80351f81136e95592430b9a4ada0dcc1b9188630ec26d8c4e837306e44cf84dd195506e60dc8c8a804b0efc01245ef8dd6222a002c5ef20f20f3c29e863d1f6a2b14029800524ea22aa44bd0790bde37b408281150bd922361c48006911718fc3589422910f25bc4b883e712b90f4683c927507a246721eac3cf06410b4e379841302a5073631f88f6822304440a5c3670185044629d81cf022213fc0a583d5039a237a08dc2d305f9042608d81090bd9206e7b382268fef4ebc0f188728eaf1ad43fb410b91ca18fc811900d0b8a0f5408543b384660ecc25643c7870a1d5a1aac6ed078d08b61aa822c833b009c0ce41538de6054a08cc1ad02311bce2ca881a829f1bcc377827f029e09f21a2c63706891e3e142878e9103017c44045e58dda179243bc6c51afd034606889b085870354161486f804e2c0a434c6071af1000e20280028da710dc513419d80321b4a06bc0d70339098e242826290cb0a6487b486381d22aa242ec631157d178e57c85e290b34b147d283ff25790e36060838c8d4b1bac87284870d49213e3bc89308fa718f43e9433f8dda0cfa18ccaa10631211e0ad852a908b129c12f80ae8ef7008c294421985a21dec7b541bf837e08620ddc69703750c0e51085491939041e083830285ff0dac08382d305fd20fe7848a12907711946ce483581fa20fa189c641062520be2008f9c89eb13d423f853d02c61b944a641f5859a07d2416c6912305208e1b689f890370f2c97148118b2250641d48aa48beb0f342fa4803879e4b8a3fec55f0a4917d62c883d50be91fee282813a8fef0dac5ba46d587f21fc2085c10b0da91fc6372904881a740342e2883701a51f8e82591ab02da47aa3f0ceff1b4e189a111c2231b4e1fc23ecd32d0191077e35481de8fa70f3c72a919c83bf077c2df47d18a8e33723e1c46b01911f0629787008f771f4c4e747b38e3e282a2fdc02f0036082218cc31919750d562fd83550bf6286a3d6c13902fa04f23d5ce0701e214aa3d3c717031117d635983f90be91b463688fe48f4b1bf4342411d87060e1406440b58f1202d2085c11d02150f4629e848307f21b941e884b48f3715bc0d7852a8f2f0024a1f4789a2fe12ba3c0c6fb0d091df60d880c88217042c018449d83de51120fac47901fa07d424e477b882a0bf23bac365125d1dbe24486a48ed310ac44f468b8eca2fe2278c4f10d151d963868719179d1d8e0f18f82828f051c59c814717422de20a3c14706e620ec5a743c9879234d23b0c27b2692014c105475785ae06bc32e83288e8f3404419453f874a17aa19fcd050d6614fc1b3833e8e830fe42574735817a4cda399c2c504e91c9613b827d01bb037416240c38a7e221c6b4811109fe073c0a5858700aa114c20e80c2896718240a44005800a12ca1a1c0050685032e00280ca836b00140da4567800a159a2afc0050abd177600285dc8e2b00146d046e5800a37f20cdc005033506de00281b68dab00145b646d3800a2eca109c00504251a960028a148d1300145a1461d800a2a4a309c00514c50e8e00283a28c1b001485a4603800a2e7a2fec005109d17d60028b8c8bdb00146e545e5800a33ca2f1c005162d178600290c08b8300147ad42d3800a0b4a2d3c005159d15560028afc845300141144153800a054a05ac005016913b60028e96899f001476144a7800a36fa248c00526fd122e0028d4684f3001413c443f800a294221cc0051cfd1056002882e8827001498940c9800a0322018c00500610fe600292fe87c311e435e858b26ed0f263ad85f0875f342429443558bea2872133c02b0921091635882450d3a099a122c0052196056c6ee84290a6618bc233846b036a2a4c122862884cf001431883c72546164c1aa83af04cd0f1e1b39422875f21c41e98247069e159a1bfcc3d1116315a1bdc00508290d5629983f882c70f2465e411986aa058a083c0050232041a1abd2a52482173c959433f957a0262190c5311c010a4e7fd84fd0d3a)) (q (ReplayFast.packedGroup 6 0x2cc0a386ed0e5222343a886730dd61a8434c86e9003600b4017841126ae17043bb85f10e5e19c40d0c3fb08360c9c3a640b380364c7437586e9005a00bca6b87bd225a08843938729016610d400380c7054e51a420885c1273610c43a887770e5e157421b806308c648bc0d0908f0ac1051e00d931d0dda0e2c0a384348fef00a4477876e8b3724b444c8bca8acf166c0fe81f706d21b0c35a86ed271a1edc16887f70ace167c3568d0119a2410442748f186d2313244cc70f179d21fe361860e90cb164430386c3154a227415393451bed12ce36184b2906320c4623465f8b32197a418c71317851f7e4b082b28c2f1c4c2a7c70f141d152e3878713169105165e68c4918be2bdc4b38b97028a52ba216c0a7085912e630588a4892308040fc803086371a6c354886520390b0e2d3836081ef0dbc4738360815b18dc11b8593173612443c280ad0a5e11b4988932d0fbe184c0d3873e816b49247d092c1259a4b3c418927e815b18dc11b8b9b106e1e1424885930dd21ac49888f6710fe11c424087df01ca03dc05681db0c1a03c444e831b026902b631b8237106e12445cd87850b264c4405686b10dd212043ef8a6301ed02b631b823717360eac35886e90b2620dc3c29311090212443ef80f7269e23c40a0847101d6039406f8531077a185c4ba86cf155a1a1483e80ad0a0202d470681f901f605fc514915309720b0c52f8377140d0b0e1618c068973277c4f282c389c23eea056c3bd0a021f7c0a08531090202d470681f901f605fc51484b9015a447c7a282c315264a22161cfdd145600d42a7854b058512e625c8fe12262448c7a48899227525d631b823717361ac43748593106e1e14988848109221f7c07b86c50c3d03de356934901ee183211bc42f055a08da248c593011225d4248803f0c3d1246996849092eb2e6c3c285651ec51e3e3888a4c842b4e7c2e1408180c6020422d944083ab07543c782148ce319c42e58a6c92471b0c30386de8cbf182432f424d8132093218cc923063232ca48cd3470381219e7d78570868b0d9c375863313de246434a932481270d942c980930482219c1a285e30b4e0aa44ba4a658d622992265c4cb09924d22133c26726912a5e63b8b5506ee2f5a491c319124511162218444952744f425c9138858b031c16240418082454a162c0bb05892a4673a8e84949326bc50182af14912a2638e8a7a950f078c49c82a510e52a1615f80eb12d92a0e3768389000e104421a89890eed22c653488b1147d29be49c829b10e5299e7f6940c8ec7005c3b1494793fa282243ec87d096105864a38161150128a64848a2902ee26ba532c63d260928ae485808d93660234515499f933e482a43acfc910e9298e363861e8f771eec533401380262b4a528cd951495293e29984411f291c665808a3c85f71c6417d83fb1f95257677f8f2b06b1254e2a489528dab18fc2cb81f90b8513fe1f3895c87f314dc27f86d507f20f342564a37a87e15c251ac09f002e014c0a9416f82de165c40147d580a61f5207ac59301e9289e1fb92e682df1bcc372816e92af364449085bc8bbb16f42df805b0bb91da651388a48b3f167c3b48956945f03f451e4a27a0e60e82510ca7b0e26283a458ca4d14e222c453b4a1d8e2632c24feca01078627f24b0c71f031107d64b08c4115ea2e4c0fa8c3491eb23d451f4a1b8a9229322d5c1f10b5522c62fb88b08b5717dc2d5499189ba2642458c47909ba22c250bc053115520ee2d28341078a20ea462c8ab118925564aa8cf4942b08f401048a38176228a502c0150ee127d6063866c884f109c01848858c6615043748367110a27ba38ac9db0e2927ce34c8bac817302e47478247006127be2148ca6936326c476f49db805e3cc24e2d2c50b9e492a4bac2411271198633087c292a715344ba41ed85ba07b248ec01106dd23de31780c70542254a41dc3c118710916951824489131abc24441ed8b4207b210cce090431042e0ff810a868b167c48e41638906058a07ac677068903ce07980f481a718fc06942458dd2091216dc4f305b506d623381b484d74f5c1354295852a20ea10cc36504310cce1998a2e8153048405447178e2e23da4d8c3ff1d9921964328328859b0b2c16689da80df163c03749ab885a227a4d0d3532899267e7b783ff2419244e9cf8127096923de47b8912903b4b9440e4993810a0224294498d803208923fec5c10ff90cce19989fe93171b9419048fd8b2618c43c2862a8a3b147431241098d4e04248af41918a5e06422f7c36d0bdd10ee07e843b218d208641088fc93130de40a383e7037d25f637f827e92e31b242f248af847a22ba083c36b0d5216542cb810692df1c4452b4965a65a2a3a4b1c1cb1a7d25761df91468e67021c04180b701821cca4adc103022600c21eac47b18f103b62a380ec800b0f54002495981d611c24abc241129925567e68c5e8b570f9c2d5437f8e160dfa44ac0e911291c667f790771f811396386871909c9254e30e86268ee300a41ee8fbc86e74c2c3538faa82cf0dcc3b8816692a32acc5fb494f9502251c5b1494da6a224dc5b14947818e092c49b493f9b1224e61ac838f126f0d640d6935090b330841bb8b7088034ae420092ba8e6f216439b8f9b080a4ae239bc40b07fa3e7204ac0950e6d24ce3898c02924b24dc4998924926f) (q (ReplayFast.packedGroup 6 0x2ccc3a180c7042d076e0db86390a661a5435a86b3108e3594653852502ba076c22c846708d620f46e084cf06861a142b786930d5e1ad43088ca109861cbc0f0cd8109d2392a0edc6951aca05742998525194e211c35986b5036e214432a846708d6370426783430ade074431c86850d261abc308820f194106de29983650dd60fd467141a9863a1f1a0c9cc2919ce06f44d1410990060f3c83c8108830b41a42e6905482f307cc38489c48277064c5c380df083104e6291877882434f3446240db8b2216f46b08868818325e41f38966814750fc26740438656010c01c88ad13ba1c4c4f640958e222792021c04306560e243d8875f071a02545098a89065620fc53e8c851eca1db437386e30c161a6ca158a250e9222c447b838e812b028c195838900860d8c16880951cc63dac4a681030f6232143af8057071a50ac09e80c103fe19443ea8d2d08e50306195838900861d7c05182d106c6025449c82a91cc63dac0818057071a00e44db80c10432167c425917500ce084c2b3933314ea071c7c188a881830cac021838905a20d8c04a89371ed6040c49c8e63190a1d7ca15813d0e6a167405182a9129a015c01c82090bf607842398b3322ea019c2b08615160d028e195838900860b4473183631ed6025449c893702061ec4642875f0dda26dca15813d0e6a16745928ab7083e0f5c8ad409580860cac1c4875f190a13b403fd42b0279019e324894480930d8c14b838a8087010c6428b950091014e4e88a0b065a27a2024c32b0272010c6428ba303520e3c14d932f00920134033404386560e2402182a10536014c04a813b00fe028c102888b03ad028e37683650146082c13a838101b5028e31f827b030a036c5328734812b0cac09e407f80ae0144033c27503c9014e01580190072010c063832b1866223c1c48c85136e019c09e813b00a61b8c3738735023e1a7434d8537095a21bc2dd820700ba153a033c7131865014e017802700320e241b38179036d010e195892f071d00e601c8c85225a0a941c78019265e1d2201cc32b00a61d3c0f180a300720b8c4398a912432396c47889a9008602540878fa111f61ddc428812104420c0439680c71a2d00e6051832b00a61d3c0f18c33018249b493f92191cb601fc14181d704ea076c3718f650dce1a743618bb7044a089c9688019005600bc24980bd018e192411989452582019c231940702be028422384551f42468c23383f3007203546a6888083b730dc32540c19522076c06041e59f52075a0edc0a30656014c3a781e303ca008432581d700323ea404f86e3017a1b0c11341d7934a269c19689a881830cac02982e10449028e029832b0e99014e0f1832b16361d2c4398a9103ae22740ed8843298e50b406082a70b8e49fc7d092d101aa014c1b481fd23ea17844258a75005a29f449486570c1a0ec495d8d2f2581014e19581e316361d2c4398a9103ae531c93f889d017a03040ed926d1d764ea412b903700a6027c051839905fe1bcc2dc90ac83af0cac0f18b1b0e9621cc5488b73021e1d4419883ed1f4202543de82990032009c015802f03ca046c1b48849287e4dd4263918a812b00e493681d724fe396c04a842287db0cac58d810f03c61d2c4398a910ece396c3bb8221017a4ea41b4827507da2d7c1824777a1520cac00c802f03ca046c1808369024233f44d447678f7a0a640718019004e00bc15e836902351d4690c884b02f51d3e170886a8e9b0b84421474b87124ebc3af4749865624ba3a3cf7b1f311ce646690cf10d2016c4af472f8f4e29e2394c33b126205ec38a4727a232136e85984da8e2b307494b46498c9e19245354457a186476c0b8903c8833115c4b68e2681af20a406b878a87e71e6c2b540d987e602ac06c410186da337a077c0ef02d6040420c46a58882250a348c44f08e214dc1eb46738a0e4c52338c01126491946209811e8be3330c3d645d784b62082038c40300e2378a2bbc7f50e29131e666875f02bd130626384c10e8d01860308576820f041c63f41578abe055c01845c1910a02622b0c6af0d4a2c2a2aec32d138d026e04d83d308b101660ff902111d20164a0e4535847209ea28ac441262a1f24237894307ae4344a018e36883716ec1eb438b85a229ba020c04122a10df623880ab21bd019e31d8066864f14d42b6429d8bda4b8a0d0c5070ad5051e90a927704b640c2059c5150ad501d6016802f1fbe0582031c01b005e1bb498e814700ea018c44686730dd61a8434c86e90dda006c016802f08224d5c2e087770e5e0ff4539841b0d0619dc34887510be210d42e781be80c719bc37586e929ae089489687bd04421c9c2e38435000e1ca406382a700fe104421894690ea21ddc23380630ada0a543a7407580364c74376802f00ea44b4548843480eb006c98e80750e5619cc05987510dd21bb401781a1000e1d2c7a587270c32307a0d0c7510ce61bac35086990dd210449ab87770be2173c49d40b38dd21bb4016802f21fe449482084350e4e4e6c18495190ab901d60a3801b263a1bac37486ed005a00bc05980750cce36b487f912520821d9c2eb8435000e1c9c9cd87390e9217042ae829d0e5e1ca41fd922f0e9a15841be80010ca101d6059814700364c7437586a10d321ba4016802f064e3f1403a93570b821ddc2f8872f07fa0682193c01b263a) (ReplayFast.packedGroup 6 0x2c694407788ca0a5415a80772596050c21040f781ee44cc8bc916722ee118c75a8fb71a52000a07bd25b24aa497491c8eb524a5029e00081b70dd614cc31c820b0182081c55b80a7006616ec02d820516560f3ca6e8467273e328c10386b1023a121c28f939101ed04763759349098a0fca053c4670a661bac00081b70c72082c0608207156e09149d080891b3e0edc5ac820711ce029c07b9391023a3c94104411d8d6215f2060c5330dd617040ac8367068a1c0434b8824814f07740f24033942e1162000c001048a00040a985330c720004358803310962104375820b0ef60304447833b1262029c035815d0d4e1a6c2ca811d21564d1c88c84db0b6229d45118a1127761c7c3298ac882bb210431c884b018224c46f685c3077a14cc4f58a751446275c51e858f0596264422090751495029e00085330c721bac105877b01820ee444b8b2b014d030631c860b18fe171435382ad1ac9029e29986eb0c72082c3bd80010066212c1dc8841111e0cec498815d014e0fdc06080010a6618e4375820b00660cec447816b042903067b08f551e363e440b680c082d7210469693470d62212c49881b70dd61a9c34d811d2156446426d84670d06137c2828f731375057601985330c720004375820b111e0cec05388411a5a4d1c425893107723f8c72c8569149e170c465811d044a1d1c98e804b0462243a053c001108214cc4258931077206dc4288f55014e111c83a411d91c21eba053c1b700020ee44288f6110820fdc7c880c102d63c9c2358234806700cc16b85330c72000423580a71f7a170c08e869b0651029e16b85330dd6000455b82ad07960f4c0538fab1aca0d4c0ae8acb0061029e29986eb00022adc15683cb07a6029c233869d090e0f1c2b740a7932619e4294852500620d4ca0940338a6618e400086eb1082082c0db8eff0066029c0a9c15d010a054c3058ce2814f14cc29488b903620e0c0da40339dfe1ac405380231b3e0edc45c83830351000637585330c72082c0db81db042e07cc0c98033084a008c6cf8001041e06ac01183b70c7207a45958447043507a60f4821f0d3e1b0c6c18360843f196446a90ab054e18243424219937e269c0f889e6800306dc00086eb0a6618e410581d8841f14cc31c86eb041606dc0ecc2b30e2606560ca8a68800318e429986eb03b6085c019820b004610946cf8193000206ae45c846b023900060d580010c7214cc37581db042e00cc1058023084a367c0f48701076e06dc0f9819308ce1f0c595820f0cee1a0c15583490ade0864356821b0c120b6c2d1936d0032047c0ec421b9096223c19d890f1e3e46ba107c20f06c21a7c354824b0ade1ed490986e1138608b2107c8e1041310fc34241d9829a08ba0d5c447006500060ed82170dd600cc29986390416008c2128d9f036206dc0f9943f0356159422381d90436441c8848fd5220a000487041d98fbe43ba019c1db032614cc019846b018e056c104877d0a51064e31c8533041d00ce0ed82170c7206dc0f9853308ce11ac3e1803303b2074437c866303e61bac1058f9506a20d340c9821f0d960aac341875d0a7d064e33181930c122a6436186e10f6a0e920c9c84b111e0cec53c91af241231ec42c819283b3076c37585330c72082c0db83f50e020e7c447833b109629e471d403388ce1bac29986391f2a00cc34b83510e0100ce2998639036e076c10b84670dd61f0c1108f9503e600cc33b86830c221abc1fa834d0556076411290ab003212044558a1f08b1076623385331f2a1bac1fa834d066e0c8a019c639036e119c23585330f860884019811d03b20ca210dc0b1031206f415941d98436088a019c1db0c72475429981b708ce1bac10587c304420a04121822d0d5e1b7c37081330f6a126c2b785252826157c01987df220644148868f3703b23322121c6eb0416090a125c32b0dc2223a121c7df22250886375820b0d3a14942b782190d8a1b343da888f045a212c53c9212842f18e4299842906e62fac314815b0cc1083e00a92fb0ee108260ad894b108d07ce0ac8fdf03d31be434b935083b7085c1a786f903b610a42998639041207cc0f481b70dd6082c10786eb08520edc2128833010e110429984ad064219dc09485010dd61844110865b1315083e10b834f0df2076c21485330c7208240f983b703d206dc21286eb0416083c06380bb0aca15a41258ee900321bac41983dd265e090c30882d90441090e36b86d90be1083e37585330c72085c1a786f903b610a410481f3076e07a4212820f0486119c2b782190d5a168c304861e8443223c425833b14f2267c51142198d921b1430842178dd614cc31c81db085206dc10487010d2e2a0412181f31f5e083e04387c284171ad4a1341f38dd607cc29342098dd60d4c29087010d6a008a0f4c467036e076c21485330c72109410483b703ca090c0f480870dd611ac3e18faf0df23ba410586c30c3d082e0f28243001a0af434242098dd614b40f9c0230d2a509a0f2c24b1572362a0edc1b70c7214cc37581db06aa1c041a7834b06a614a483a8d650d3a120424681f308b2119c5958ba507ba006402781e483e714cc0db863903b60d54375870106a614a483a8d65091e12041a5834f06c6214432a846b013e00642338b2b03cb079433b82a3049600fc4ea41e59aca1a9c29985290dd6))))) (q (q (q (ReplayFast.packedGroup 6 0x518a06dc3890d11034e001847281a33b9c1ff8ed4818300049e640a7a136247a04bc6ed06ce250203dc60b021101d629b8876806714e46ae402d9efe0372001c4b9000618dc233809700ea14bc01986b10f8201ec016801b2046381c810836300ba4e8203dc0030a5e18dc233809700ea1494019807b0d6211b42bd8145014e017406840a780f6000c03a8d0f0a5e18dc23380970a4a15ec2368145268a4bdc0a080331096030405381c120a234fa053d3930c6e029c1de85bd0d361b7c51140d18f5604da060c4670066000c2978637012e01d4292857b25ee05042578e5d01f60ef406089bd146205dc48840c18e2626a44ff81771201029e54a80a70e2625a40bb8c30814f2efc0bb894880eb18dc78e807480671ac431b80030f821bac3ab803308ce17bc03d846d114a3e043058097197e4bdc2bd817f1c3a50ac09b4097890237ca03ac467006610ba001c4b90005016642286848087266c4c0841712d5000e00180078a062292001c637008601bc34d86df0086000c00d807b0b0e14dc003846700b21f5c828813680b318dc021806f0006006c2c893470d5201ec2c386ff00b2005c00c853b0066001c0f7820100ae016c0b0813f03820cac068406f9eda16fa02cc01b002a0064101895b263216fa021c0591096010a02cc63700de16f4233800300f6161c29b902108da14ec37380c111bd010e5fc863708ce000c03d85870a6e1ac4003846d0a76408403785bd012e01641ec83a926c6303c05086ff006608dc06d804301820bc403a838902f605940694043827e0bcc4a7838902f60474053804281b718dc001807b0b0e14dc233806f0b7a001c29d8097066a04f204bc097026d034e78580a7133626044b58417259101be03d80070006161c29b84670c6e408434d85950dbe16449a385b503821a2a003c00308ce01ec31b86b10972001c2df87d70d421aa434d804f198e002e29b873e800f11b4a1540038006036c0038467006606c403d860513ea002c1fb81430a8a034c425893100de4504079871312a903ce8f38397258d034e3418002800f002c2b84003801615c40018467006610c40d8800701b6212c07b40038d6205742338033086206c400380ab00f602ec80680db000618dc34289f50af6034c46e91b1040250ac09e833b12c60fe4079878681b7182c0ae800b08ce00cc21886370ae206c400380db13ea054c34240db8c16119c31b86b1108223743b686c3155e036c100881109fa0c54663415d914a05742bd876c82bb18dc019800b114a182c51b857113ea1a12037cc2117fa2fcc0378bda828b50ac68987d6800705140018874828b02fc2b84143828602fc2b881430c8a00cc31b800302ba1a14302884b0289057605b8015265e00a431b86b11fa219c47c4414591d623e432988f28287050c425814502a6224207bc5790d622e243418637287e09b40e6836504e2469c806884101ee223c353831b09c61ca20a9c6370d62182c83885790af62e242b88e1d04da50fa0a2c467006610c421f80068287191431b84b90d09023e37f835906ba0b7c8c3407b914a050c01986370d62182c83881450b7a119c2c2857f0b0608dc6b0876d0dce1b7c09683390d3a1b1c4f9852511da0574342800d1e4a27d4047807b02a6073c02e8d091aa22a4405ac041016a029c41841538d3e054a0aec69f114e09b4a1f8bb502a735ac0e783eb06dd0516305869b0b0a1b7a0a1c637114a182c2818e1c81ef4d1c98f80f6823b4a4c94884031f190466376820a81ef0ed42e1403388ce00cc57988a481a31d940a240778ed22a42019c4b90c6e11b42c985bd106e01dc29d85370b02160c019942b018204da053c0a7081a100c96240c185f2025a019c0330c6e164c2de80770a6e303c9b18df30a5e23f43c285810a764cb4609800b0d621b9c06081650232227c13586cf0fc20c7a060c637006611b403b85810af2160c34292a30c3a228c0d940778c6e164c41b86e90d622af403b862b1c7e3c54132820b0409029e4178fa480ef00cc31b8685254611b430e8593265a16f405693110f0a1df40d682c080671a0c01985930c6e1ba441b85bd015a4c446a587830cf6425a019c67b1a3d002e45280038c1641c2000c1b7067a18e433785330dd6141c21b820b000203041038d6b0d622adc1228467014e264c01182eb0ef614940198ca302b60d4c1a8834d0d3a121c1de805b0b761ff417288111242074c235939f19b21f0c0e88281000619ec0e2919b006e002c03b845d22ce44bc89c8fdd034a034203bd27b21763e7481a926b116a474a01ec09513d900de26c86df1e2d002e8cd807b049601dc282800b22ee118484a915501ae44fa005c00b0f66173480a91bf2472428491d8171007a3a6a005c00b223617343d9400b88c201ec0d2800b1e7200dc88b8e651101002e0d284610b9a002c2ea828b1e7501de12586df06764522001c69d0cde0714001400b806e3322001c24b13aa1b7c26c80030016434c86690db21ba3ad4852400ba0d6417482a9061030a01da001c0f7000644a40059127222a3ad4890400ba37a493c92392372026186438481711339000e005917b08ba3d3c7f3916b019a000a005c00b226a172c03b912a8017119400585cb00ee453c75a8d2900063e7a03bc70916de266464b8b19061620d2005d19b059e45a403d85cf00ee) (ReplayFast.packedGroup 6 0x472037c0bf0add016602c800300de15ac000881880df000c25c8b530c3d016625c900d0d6218fc02c82d700de1bb47f885dd0b22165435393471bf5016603784b900b221048d386a70d3616549a384d680b301bc1b286ed0972000c31f815525f204fc087823900b206a4049816d9282229202cd2f904020d9425c863f0b4e01642f1410f897201bc0aa92f9027e18fc0b684b900de08041b2900d0c7e1ac449c810f0d561a7c3549023035224f44af84d682ab08041b284b9201a1ac415c825f12721aac34f86a9127a043c1d484d6821f24e4354869f0bca4bf42f1406f89720be449e81bb00de204407cc6c3114901be17c81bb097224f41de863f0b7e0d94376800312ae03e4425810f00de408c0d48155155a05b4049835905721a7c36f824b1192000c425815503de0b841484155911e0cec28284df1262446411192b080df0d9431f84b900de16fc0b685e2821f03e425c863f05f201bc49e85bf000632140aa8177071e540c0874177817e169c02c4155990a000c0d4847081f312e417c893d02ee03e41d688d7114903e61c282d71fe218fc25c806f127a16fc1b286ed00061ac4248830b06be055407c80f103360bd415d8cd904f50c2e25c863f02da16fa0bbc2d7097218fc17c81770b7d06ee25c8365201a06ec11282d712b906ee31f84b900de24f41b2900d061644b40f183590bc60ea40dd430b897218fc2df942d127a1bb480680030d623fc416b86cb17b217d41d18ce101f21974a68851b0ff50bfe425891685f316441b286a9170a3ecc25c80030c7e1ac402e8685094e21142e2844f1ec50a4626c82bd04860a4416742f5a8562fd2065c3650e6a032c0e88a67070a0d6a179c2a30bcd0b9631f8593048222f20e0c1c119690b8617083bd0c6e182c15a82e500061ac4548833f06ce33fc346893911fa0b2434f86df16a6136415e82d307aa1afc9bb858f130d0b8631b860b056a0b942e285bd0d421aa42cb82e10dfe0d6454842e58c160b9431b91d500064cf433d82f18b921ecc175c4ef13890b9600193470de62562170c60b0c6e1ac4411870105820dac5c88af304090b7e969857523ad07ce00182f703e611e467c8caf14b6315452c42d3800600f2167c003045d0b065478684857b000c25d42b58eb234542e242af8a021b7a132c70d0329035e13280d6816b099405a42ab84ca1efa05bc0b71a25042653d810913790a9e2cc83c883fb07fc2e241f7864a199c33587c90a19034e16980d308e1046e0fe8369023607dc2f041fd86d207f476940498712321402441b5889e106a08bc75f036a21ca079c50101e6045c34e869f095e1bfc73e42a58c162a7a150c6bd0b550a5e0f893550ee50136a03804c821b04342264295a01a18dc805912505721a1212cc3390dcd095e12b825904b639ba12bce3504ae38e20b8c44120a1033e0678171033e1cec0c1428b87f64cf2134c26905e90a0e51789d684e31eec1e1871884db13042ed426b8a26008a132c85f0e2621e2122c3390289090e0018cf8846f0b4454342358b9e0752111c5cd254908861d4891e843f1d8413b421b80220c4c4fc8876842f0fc43084215a9c609fa018c0310b4e46e2107c089084d082e9399291072e472a104ca150131080e6c68d8f0e01013e25a804f0e8106de25b81870a9a06da0f9c6bd0d8227a2032c9a105cd01561eb83dd00aa0192050c47f0f4637e204fc09f014200441c041e98b763ac20f2c71b19a9076e35f87ef0d76174c23b8bf0809b09fc0268ad483a7114423740fd81fa26120e6ca4d038b1c4c50141c18e262fba0b1c9cb15d5048635191831cb9018e0318a8c800b058c00283cf0c7a04547238120836f151c4c1417b82f627920dacec123be229a0d5ce7b10fe4e120d4c6f313b5069629e82da83270de44928830830b1c74510417f8a76208a0bdc9dd037a23fa060c0c1085d026e2a0809a80c32edc030416f8d022a120b5c7691865029606f80a482bb41e40b7405180a2145a0a9c1331225051628187ac827f1bb42c886b10c7e403403789710ede0b5c3fb40dd8dd21bac03184328167181c31b813f11ba03741e6873881273df43c0406d8b36000c6124047828a18fc08e804711ba210455788690f6a0ea4432404782a6051467c815d06762d4c0498a0700da12ec02386bd0d7e2d72023cb0f14322d4c65789e501661a1c02387a1061d02ce521847913221c8c1de8793093a5072036ccf9195e2c3c049814502ba0cec280806d0dbe07bc35b94450f261e7c187871316d5024e0a2863f01262e6ca0e944b040216541b8816702da0d942f14093828a057419d8b531ac233e40a2815d06760ef45a9809318fe01b42c484bb0166281c4f282cb06ee314c4c88cb081672d9c66e83771805024e358816700ba0d941de8371201a18fc0f78201012605b432585e306ba0b2434f83cd016612ec01b829102d6385c3f3416b82ce35549b2895119fe25da0aed00d044a18fc3108a5d0dc21a7c34d86c518fe16f40b5895700b205740b381778c9605b612f864c80b30e241b28b851f6601620b5d00d01260e240b3892102bb1c540a9c93319b9024e2c992a3113e183404992da828b182c0a1c84b14b904fe30488410de6219208ec76913ca1d544e6410f86ca0ae429a4109855e284a07ec0fd097503de19c810e81e70ce49d640dd90ca)) (q (ReplayFast.packedGroup 6 0x281445d870700aa07840358d671b3605cc067828110c6388a02fc01d267a341c3d480090d621be43598e99080610340418e911d3a0f5c1d481a3119e119c02a806a803b1acc358801d00261a5434786af0f520f5c233889b07521c1c2298441263e36d4450801900121be402a87630dee149434b81310256065c0b0824f010e341c21b88211a79007600981311b52004c0958d751ba6067c99e8d070f523714205805f0012060ca398db91bae19dc0688dda80274cf400980e31b79004e00e8df51a0e002435886b300263a24751893507520f5c3838d57086e175c71d4013803a1a3c34a84d109f2004a071c6b50d621abc3598270803b341c3d4801d01c63bf40a48ee30d621abc359933d0a0a0ffc23383d71da1052635886af0d66358499e85051da2119c425870a81c700747558d0701c63b8c6b080d51da1038e48180e2803b341c00e81491b920556201933c829335846e280d588124cf200ecdbd1a0e1ea435886af0d6603546e8801d267a14141ff813f88ce00961eb8dc4803b1abc359850500121bdc35886af0d661ad434a84670b0a4cf41eb801d06661c643dd8ec51d1a3864012875b073a1804292861a81c71abc35a8a5081ab1ea406a86af0d6a294435786b30a0a3aa206ac6b10d66119c1eb86af0d6a2944751884b06fd034623282aa819b50f41f785c70c21021e00482571aa6352412a8d4e8107002468c84091d1901ae99e86b3016a213202dc00901aa03346a9401f80b6002435886f90d661bd435a820713b634ec1ef84530429007635886af0d661ad43dd8719078a0cca004c00901060524301400980d64cf409f86b10d5e1ad40048611045a34cc78680e31a2a4cbc76a8019003600741198e691dce173c1fd89311e021b440998eae8013057403586b10d261a3c35786b50bd2084400f8d33038e212c004820714f2344200fc0e3265e006c00f406b80d604fc349868f01d605741fb808708e6002433d839b0bd1021e358806b027e057435786b3267a35840cd81870a0a119c0e38dd680d70574043933d0d621acc03583d7086e034422988211ad9034635886b307ae10dc043933d080a114c4108d5e80d701ac0aa80d0833710342048ed4830f3b342058f0082ab05544418d2682ab0ff42028d22810f094c3b481548107020c00a8087004e3b6c7c441778d5e0bfa009c6af0d6a004a0aec6b10d5e495a0abc3c3267904fe09f815500121ea20aac1490d6a1abc19d888f0d62081c71d82b304323a2c0ca83771d4105263cb82c4827f1a5c09f829b05321d7209fc7a900122a3a085c26514f1041e35786b5111d03d6094812f280e08c204bc53b012d034e04380891739031616e8286816b13ac25d40b38266452a056c4dd17c1026e97792f30a1246b202ac70700a9011e001861f001b182c3b480ad008e003401f80030c6e026c5a9856e815b003431b80b30eda130c434409b818e27d4160400d8c16200400680470c1618dc5a980b301362e441fb82b523aa50fc7458003267a0bc4001807b05a60ddc39e409b8c160034023859312c901ee17b8a0680db01040e082eb01890186381820b07260e548e24037836e061c4a9897a801b182c31b800310022d4c0598037001a1edc0a480f3067203ec34d86b70dce16f426c83bd0f6601b415e84a10fba1fa40e683e708f212f2006c037008e182c31b868510022d4c05993090006077c006806101323c944fa87cf00462e141b086ff00f613642808471146a000422c83eb077a35ac63f85890f66090c16982bd0596057203dce1d0dbe35ac34e8ffc80c3182c02386370d0a20045a980b3001a000c4fb8b9b262a10a40568c8508e10036006862310b900de30586370d0a011c03080371e2a0922030c0470c1618dc342880116a602cc9848003029203cc19c869f0d360a946f085bd03f6285c54880f5071227d43e782ad03a211c4069844f0206342478582ce806f182c4008b530166011c3058801071218dc5a983f702aa0184220885d006d01861c485c5285a2a4439b933c806f011c30586370d0a27d4400838902aa11ac0838063156e0dbc03d8b5307ee4c2409f81df00c2000c358809b265e042c0f78d6b040a0a741de8157016a293c65f81410d3a00dc548860b027e20045a98243057a51ac0f989f0816b0e2433282671aa21b6c05a415787122a4438a87b28217000c31b860b008e042c342930910022d4c70e8c7f0b8a067426c8589077a055c3d9824305a60af4166815d8d7e0f549bb4155808e182c31b8685000602b47b3885d0cd9042e00d93a120461bcc81041078c1620041c486370216041c227815d25c611ac22a85c517361a6c30586df09b2000c31b8685008e27d40e88d6b02be07bc6518b5307ee0bdc5218a5902ee07d2083c0470c16000c056810682171bfc023860b0c6e000c85b8541085a041e42e8092816b2a4405a404785ee011a02cc7131499011e25c80030c7e042c02c80470b7e07fc0aa40478216016425c863f0b260a5402388e506d207fc08381fd19b24ec2023c4b90d361b84001810b00b20cdc023405989721ac402e819b0d36164c370833900b1066e25c863f0b7e24f40ff805905ca112444f410b897218fc085902303361bb41b2805923122cb42c989aa833712e4085800302a905de00183e71f9608ba0aacb1d008d04fe001810f85ee) (q (ReplayFast.packedGroup 6 0x4a9c1fe929e806f005402e83650dda003c31d8769273e0034072876d0dbe1b9c14691d50d3a1a7c34d8127096200dc29c810b000205dc22a80cb11a24cf4a158259113e09f45c2803f02360c0c833804d09c24bcc97383fd25bd013607e8cf8807f280c0e0890925da0bec18c83910bee156c8bd8179037a32c201bc0e5001e1b9c093939f0dbe1a74258832b0ed218ec3b691d5051a005402e83650dda003419c812d2856501c0268b2f04fa19ec1028471267a15e44638ceb003e00dc17d839100da00fc23e814f152e060c97685f70aa202b451f418386822d5c631843b15f5053e99e811b14d6105c22b883b03c1046e1f38e9e807f24ac0e08ff7082e291a01bc90512124cf401b855112e626544cc81c7015900de9768997131e20ec3ff401ba4fa464c2849280802b003c3b4939f001a0394997942b280e2d4c00c8015002e006c0259345029e00dc15c867b062e060c2818133007e046c087418390fa060a01fc5eb071202cc099803f118606fa0c1c3170bd62d4c1c480e50dce0594096933d01924b3c95e90bf09324b142f5806d0872068c740818283474cf486b82fb110d03262008407123500fe99e80b302664a441fe928e806f18ec34281a304ea0a8c67b900905e6032401f84591ec6140c41c400f8c761da49cf800d0c1219dc341931d285a0a3499e94070032005402581a304ea09fc271814f00ba35cc1588011071200dc0278165001e119c0e484bb09ba143c90c903724fe075492441c9871208340e48a32841b4b4495d9219249209bc96041c989ce290a007d39f051a05941c4800e82cb4cf41bc898906ea22dc0e4400fa80e107c00792bf242e491495c8235206500de98e80170032140c36e8501021e00da07ac9e3065a272201bc28d273e059407a90d702be031c01b416587124cf403e890d25224a3c1e18886806f04bc1c49407273e039412881650c26057c1d780f5006e01f494a416583663d8c75b816480cb26d44f48a61147627441e1806484171a9c28e420584d6110c2184187830e4d1a101c79f061d06de0db9284840318ec5e041fd805e13d20fac5f7267907ce8d292d30a124b2a0f7c481003d07ae48c933c805b18d413b802d04f907a63fa873283cf149400f41e1981a1c4c67441df877e4cf20d4c3c30351074626e933c839f129445d41c78bee29c206ec3c320e60b8c0b580dd00ca27b206ed07313da0f0c0dd80dd137906ee171816b122210ec23d8479003e13dc52640dda0e6073c0558467028a51e406e41b7a436096c81d41a9a51e49e41ce91d083471bec4be4009801220720cec00904d9066e00481e88333002410f41878012321a053c009014d0406004810081b3002406c418380120df20bbc009088905a600484ca82c300242bb415d8012142a055c0090155052e0048d5c829300241d2413f80122cc2095c0092135042e0049302820f002485740e380123f7a068c00916e90176004805c819f002411440cd80120b62061c009111102d600481e6813b00247744091801225fa043c0091065020e004934881030024356406b8012207a002c3d10009017e45f83f680b70cfc23740558fb61aac9c4814b0186219c733404389ba13fa01ac5f9267900ce1e0933c804b0024019401f96c22952009c5a10056091c16e80c510e20272007c3d7083e49e2004c035001e049c012801309b2078437c800f00121bd4a03802504fe007a01ac1071b79004e00780e5285a003c00486f70d621be437a86b5280e4cbc13f804b008604cc09680131c96359c01a8e2280871abc35a888f0dea002437c827f001e1bdc35886b51d5238ec1018d57025e384c01ac19724c5004e00781330025009692f800e803f212c35886af0d6a29e200ec28502e5004e0938d9a801f004c007933d1a0e10243d486b10d6604fa009c00f267a1acc35780b51dc9003e6838013001e1ea400e84671ba21abc35984c30a090076009800f00d61bdc34a91cf098615ec1f9400fa67a004c35886af0d66003c1eb8043003a1c2c2bd8716803b1ac43598024801f4cf40078dc507fe3722007c43700121ac435986b5001e3a442298d5f1042094c12d820d1c89003e3d48467267a10146eb801d00261ea434b86f9001e00047d7856c801f1ea433b845300b6110400986af0d66141425b80350ada1e3406381991b9a015400486b10df21abc37a86b5003e09fc0f5810b001d01561d3845b0d621abc0668080806b114c02d84410d5e1acc28284b70d621d8c37b843700121a542838e0702d2015474a8d63006a02443a294730846007c72440558d621abc22d83a71bca03343e5401d80261ea437b868f0d2a119c22084d307e5004e3d486f70d621a3c35986951a0e4cf46e9801d0026133402183d70882119c2928176808726c420484031d89004e00e933d0026341c3d486f70d621a3c35786b30d6a1a5402a84670b0e0f5c02f806b0812020c3c883f70eb60a9c09181cf0a4a3b242728d930506010a041c68f0d2a1342035c6b10d660f5c20f8ecc80ab00746e9933d0dee1ac4359869500aa01ac1d8852501063b340438319078623d2043cd07267a007402a805f00d61ac4357821681071a3c35786b30d2a134426f406b8d1e1a54268934480bf066c0c3405580be00746e98d070f5219bc00486f70d621be435986f507ae114c1d48d61086e) (ReplayFast.packedGroup 6 0x10a014c1710d8a13cc9f44017802e0afc0c1853705b5005e36284f30dbe13cc00b817b0051005e00b847f0fb603cc27980fb02e21b140b186f10dfe025c29e87b906561344269818101b206c40b7818706ba08ac6008cf9045e011412e93c8808b0234388871f11b500a60b8847f0fb60b6c3078aa7002e041408a86c509e6305c26880450052021c067844b1af6435c021408789e605c423f82db0c1e011400b86c509a2134c553882d02e6021a014c085011202fa00bc105022a11fc3ed80fb01e605c43628ffb271613c429b8075002e4e7c2f9832b077a0b6c014860f105a1144797836f019e215c43685af10a5060e23f86c509e650fc15f82db012e0364268417b824e3d920bccf6301b105ce23f87db01e605c411084ab08820694228832f02da010c1a8836e82e313cc491847f0d8a13cc0b88aa7079a40aa0b8c00d0a6e098205fc0bf008505be304826082c7127c452416183a210f20adc0890195056606e858682a3077c5d58da31561053e79f914902aa45120a3c1d102ae0f820a1cfbf11a63d72001c5f3114a000c0a0c6c3055d04ee04b81e6800704ec79687110276000c0a1413b806a000c099c13303ea1eca099c00d180100d601a8a2081fb321423a40358cde000c01a80fd08de0f3c0f2412f83de025c257400380062324026c0351441000e00188c903ea0132011c0c90045046e207933c821f0ffc99e410d89c24cf2085c4e7267903f62ff933c81df141c2a140dd8a0e15c206cc5070ad9034e2839398803f149c00f40cb8a56007a064c429003d02e6215801e8167146400f40a38ac6007a04cc159003d025e298801e811f14bc00f4065890e007a01fc6fd007d0186006894280ab3f5c02a4059875605c201cc769007100a601481fc80a30eb40e740458d922a2a021c56f20ea15b201fc6fb027500de1b187ec803b21540b0401780a21c82007c0d301710006072939f0ed2003c01f828d000219dc341931d285a00640258017003a36948458470803b4e7c3b4800f007e0a3400086770d0650b498e80190096005c1129407001a00dc99e866f00860f9c00e84dd135a12ec233841f036d007691292d724a24a2482286d30039010e53089b514760f0c26e8bec806f4e7c3b4800f007e0a3400086770d0650b498e80190096005c99e867d0be6003401b846700860704782832b06720192021c00d083e17cc0218045009b4d6c53440458be65124407879d008a280c4d489dd1e0a0cac19c82e7138101160228713137901160228f6500b101162f99449101e1e7419586d9067201144f182e713910116a24880526f24cf40c884d309aa007c2a2820b1756058c38980dc808700345008a33135a278451c8f050b160ce414b89c6806f4c7400c8225051a00dc98e804b280e4cf49cf81cd0d8a3c1409684d309aa121c2b681af031a0bec48384e7121500dea03933d285a0a349cf8037135e28cc52283c317d900de98e804b280e4cf4a16939f0d8a3c14096833909a61354243856d0f1a06bc106818d05f602c45638900802f501c36e812f0a0213ec2818225267a00343378017223200dc3d9933d058e0f9c939902925364aac14486d302e500de0e089af146629140a383c30b9e4a6a00bd33d001a043c3db83891522005c01b8a03146606a4522403787ce1eca00bc061128e4ae2000c0e500020cac37086e70d3e04a4281942b0602043a000c03f1192003400080b30a064cf42fb8c00800300045a981cc8003000400ac3e72679000601f828d22d20394006939f0ed200fc14680170dce049c36f80010d3219d4007887b002a01041c48f250bfa0cf430e81ad006e119c06c8097267a3f2c2fb890c806f459419c8207006e443487d8575031100de86691e325b246a424c804501dd005636f869d096209e496092b921761264251400181ca1b9c093939f0dbe1a742588675007e0a340078769001a2a440008467012e4cf4a158259083e0f9c06182ed243500063b48a9106e203943738127273e1b7c34e84b10d361a7c34c86750c8a2d4c01f828d001e003402180370002007c99e825907ce00542708c26806f2a441b8800d009a3ecc1ad816d170a00dc2a1815b0c390136548837106c604b4026808f007a02640ca8a771462297c534810d147d02661bb8d24811f4c2c30e404d86c60d9c4fa81b302820d4c0ad89d3003e104423e85110fe61fe43b58c01045e33e425d858b102e05ec6a040438d3e1a742b7856b11a227d40d786ff06c2188c2954037810a05443ec8098802f03943b4803f119201343738127273e1b7c34e84b1001a09640969407267a1adc34f8b53051a003c00b8467083e010c01b8ba70191010e0068467083e096499e86df0d6e0dc454880cb287e05bc051808f012e010a065c6df0d6e03263d28781032e010e2c3854501861c4c5008a03008627fa061ca3f13da06ec4ec401781ca4cbc00b933d273e02b401b8a9108e218e40008685287e028c1f540ad974e0872026c28d01ca04cc997898d0e4d00fe3b681330a3500de06492cf258a0fec95e401599f2290c4d982a114ad003e0078b53273e1da400780370266146c146863b23aa0394a15801506ca501c13f867b0dda030c09487b7007e0004238403f803e4c6c01f816b023a290402692ed038100fe3938303007d01362a3803f0e2205aa01fd33d0166)))) (q (q (ReplayFast.packedGroup 6 0x229207ecf65114903de3b688a481eb1b9c45240f38dbe2292078c6d9114903be36388a481db181c45240e78c12229206cc6dd1149033e37188a4819713f445240c9866e2292063c71300a9030e2a88549148502e65a988a4815b2c7c4524029813e07bc014812e81531da407a406b8ed201aa04bca210e1e0152049c141114901ce98388a4803b169c11e864a801b229404b81ef095a0f348ce8789025e18fc006900d03f2181c049801d092608fc994832500e5024e1b288ae812348cc7bb81552451016e28088a480ab1cf4019c05f114a00cc0568a3100b629a40038a1313b2024c29d8101137a015451f809101510156452805b14d202b402a8a308123229402d8a69015a28c450983c50b5a41cc4f6405581222762019c8a500b629a40568a3100be2764049803300aa28fa019c8a500b629a40568a310066017c4ec809314ee16348398e6713da1514165802d01462934360816080b7229402d8a12815b284c2338184815329c438e876d1441024e45282e3012628fc1e290730185024e45280918a6e13f400b8a4d14261c7451080330eda29c483986bd0b16284c171816b13da0b2c2d689bd00ba2a440fa85a904062012046c09f002e24841d94087914a13f42a2855100ea021c788407f914a41cc00b807f150613f4046860f0526247c0f5408d914a14dc9518631212e250410587f10926091c1b7407f914a14dc27e80170152022c0a28127025d01de4528501013e005c6d28e5d0246022c0f7406b8aba278202fc8a50672000202dc00d03090166561846e801305dc004828e807701ac02d40378266229200dc67d03a5000617b8001140e2c4c000c03b114a1da400d938b0a064e1473d86c3002600041c480370b760fdc02bc05700b23e7406a92c080b30a2c0878fa080af4aec7cd8155257100de452938b00024e1436185030ed2004c1c480f30356119c1eb841f25763e6c0aa83f72571007e7c6929302aa03549488921251d006e45282450afe22942818c4d06d24e2c9c286c307ee1bfc37e869b0d3a1d7c01b82451a1603cc3b483890002015c00f805900be003454882bf0082292400d405f914a0f5c23381aa80af0e242e1819302ca0102025c0491436290a024c5470aa2297a01dc01300ed00de45280f701e600040098769060a0c0437f86ab0d3e0b547829385006e00ec5488769002603fc3888a3f122227b452680ed13f500ee00f8cc3026900de85881348003229401b800101ca50ac997804b06021a7c9c2877e806f0ce44524013914a0ce4024803b006e0d8c376807f0dc205dc1dd8e7b114a0b441b1833905fa3dac02b804900be00dc70487690bc210540ee8013127e21cc05e82a9015a03f203fc04908a2113c08c4049914a00dc19c8e7b114a0b441b1833905fa3dac02b80370dda1da42378f67001a12cc49c804923be09a4049894080bf4e34452403b914a0ce44528037122a2294168803b0d860fda01dc6ed029100de45282d10dda00ec36b84fb0292229401d86ed05a20d8c36e82fd1ed61b5c0638129006e450c79f810f228900f645286091eca0fda01dc8a506c60b4470486ed0ed203cc19c8e7d271a044c08182fd007607fc0fd84130b7616e42d98489007a01fc49f805f02da229437183bb0172083c077403d914a0d8c19c86ed011a250201dc8a5067200ec01e808d8b061eb201ec8a50dda0d8c19c8091035500ee45283390dc622941b182d11cfa382419c82fd0ed24e3403f893903ba256c089826901e604640da803c806f229401d832b1ed60b441b182fd0dda1da4081808d019204f401b81cb230e25042dc809105dd0326168836306560bf47b58057263902361958f6b05a20d8c17e8057263a229419582d10ed200ec9c6813d112a00da03fc0bd0e6a01fa024c2d106c60bf43b48049022d00f645286c30d8a50b409e80e9011900ee45286d7007622941959385007900ee452876906c608dc37682d106560bf47b586d7018e04a49c2850100763d0c09284fb033a4474168836306560bf43768769061243e48ab914d190a01249c880fd08e244dc8ae813f050a067c2308d1d1fb500ee452832b1ed6049409484fb0dae0b441b1832b05fa1da411b86ed019200ec08780cb02920a7a065c2d106c60cac17e8769046e1bb4024814921f644e488f8285056e19bc07e40c9914a1da479a8f3906123d0402480fd1e7a00341ce8946807b1da401e40c78952066a05fc001114902864529227246205540008f74813f027c29b873c813f14dc3a9408d87ee22cc1dd408ba1be0562042c08502b502267c9929d021e4a92043c0c900e9018e04b806280eb07bc09d401d812e07bc00e4065818e15ba00ec01d0085018e51680ca808b07042a887d0808710bc065403180ca028c61781e6805b105c0a84017802e2292014c91f09590076078842f1459005e00b84f30d8a028400b934b09e609ca00bc17102c6005c00e853700ea052c10d838900c5007623f86c509e6007416d81a5012e05e4268401d88fe13cc01480e709e605c40798017005207a4082811508fe1f6c36283f109a200740c0808b019e2a9a00ec47f0d8a13cc268817101e6005c01481e907e21b940828115042600443ed816300620e24546801d013a00b402280d90086025c0ba8aa70c821f3413e40458022031c05d82c5013e0572021c0d9012e) (q (ReplayFast.packedGroup 6 0x25c02380f5007a033c01480150d3e004400e802b03a2055c1f492d6803b025c06786990002015407e8021001203d401e869f002202ac054809f00ba04cc1c48a9116560102008c0530152005408e810d0a9a4b9c009856f258206bca068a90801f027c2574009804203f400480bf003a03d4307863f001e04ca004c02101fa0fdc0088009008e0074236869100ba007a004c02101ea03f41fb80110012183c2db85b103ee00c416290e704763a2c012802e8063008407e83f70022002439580f50c1e05fc66c85bb0b6e09fc1b2801f87122a4400f402f80aa019c5489298805701ac50040299412273c19689e68023004404440278ed2075a00ec0270efe0072013c0bf003b007407b83f7029d00760108009803a0fdc237801103a6110422980290012009c0e0804d0056183c2d881f70c4a06e432392ab02aa3e62015d2ad205e4aa40388f96805300441e780350c1e4aa40aa8f96804f0024641810b1959007600e802181f2033a00ec26101ea19dc13080cf0d3a02fc02a83f701120074227844107e64abc06181e6803b0fdc06780ef10363d9c7b18357071e22b44f440198a8a1544047858680274e44513401180223e4406a929a80230a2c0aa8f8e801f038406783e52856370a002c0e5000900260e884ba800b03a405d802f005600840088017013e001400780090dfa18c431980c5005243a4045803a8013003c0108005048e0064013802b06f6002405e88c0801f0084002800f0c5e19dc01840058022005c0758021002600bc004934701d202ec05e8027003200fc00e80050cde011c23680c1040e15bc03a87c307b6015c8cd80b103b243bc05080550aa6035a002c021005e009c00c803f0022027c00b85a701d202ec00282092106056404c40058032009c01580430bda003c010802f0022027c00b85a70dda03a405d800502b207bc04080f102650016002846e80870024028403f8022058c64240118042004c074802b003200441b3803e806300ac013801906f6091c31340118022003c01780470cfa037c074846d01d6008400986ed017602f4015801902da080401885e30aaa091c12690e9008602cc04e403180623212028c60f001d004600780090c1e03ac0178009268e004436a80b10c2e0422021c0f1027900460088c0e801f002401781eb268e003c60781eb000600b68b9916902aa3d32007c009017a00b4023866b201a0064013802b0bda008400980e90fa618f400780e3007f047c09b402d801200bc0f58943261e005c22080bb08d215bc03a800300424d1c015803b21d2050c04d815522d1008600480bb017a00bc013802103d600b402387c3128500b60048021007e037c07593a7005e07ac07480bb005600b4806930f1286049404f803508d211442b7821500ea0db406981f302020162016c009004202f4335803f00be4e9c0179347017604d41138043005a15bc548806c80870084004805f005e07ac9a3930f040e00d40ec8090807f02b4010c021006303bc02840218042011c02f8261005b002402380bd0cd602ec074802f005a005c04f907b02b211a40f7811104c601fc021402d817602f41c3802f00124d1c2348c0f01050086004860f0176002405e8387005e4d1c23580610105002600480f7002311a41304009805a004437e807301da03dc0178027003200242d3801d06b2091c321400980e603b4017801907b603e400880cf0df603dc074846f20f6002420e803f0042017c01840518192033a018c02b0032209c03b811e801301cc076802f00320f6c004802d00ae004437780cd1521002600886fd0df61bbc03980ed004e00ac00c821301ee03e405e802f268a063c07580df08de41ec2648169020e028c06680db02ba0024316402d81f2033c0648c8480230044010c073019203b407b82ee8023017c03980e9005a00bc0089345027a132400b802b003203dc4138031023d0046016807301da03e4074801100a2017c41380ce802300b403980f901d202ec05e802b003203ac06f8021042a1bfc008836d06ca0da4067815f070e209c02b811f03de01661bc807d02b2037402487e3021a059a010c02d00e6321402b8a91190a1aac07680270056006410980f7017602f40178013040e02d408181e312720b0c01086ff0272238c83d8058816b02f42ec81ed0cd102c6058913b051603547c340b19f0a4a140aa9286805b01cc07680270056006410980f701f202f40178c85151a02d4040809d0b4e00b49a2810f14a632140928082805b00bc00c80270056084c07c8c85151a02042d3807301da005c987802d01072a4402b402d802e00bc00c80270056084c07c8c85151a02042d38083013a1a2403980ed01ee03a405d80bd005a24740af811f0e4a0afc13081270e4202c40a6807d1dae4eaa058c195056602c48368218805b00bc00c80270056084c07c8c85151a020404e8073031e478407686890592020c07b80e9005900c607f8260805b005c64285f309a2151407e832b104e034437f801103160afc130846900622f8c1a393ab183e00b476b8a7f152d034605d80d1064e05b2054c0a91405018603088a48277202445241359c362292099c145114904a632f88a4824f3cbc45241258a2a229208cd3851149045ea1888a4822b0a4c45241138fb62292087cb0b1149040e66888a482034fb445240ff9cce) (ReplayFast.packedGroup 5 0x6a00ec56f08be0fca00dc09f01e61a74256800322a900361c480170022008404f800d095a12d435186ab0292009a006c01d0036005c6b08011013e008402f8389005e10d4095816d005207bc042812f02261b94082836f00c600343524029834201247d192cd02aa4b0a00ec38901960074014800322aa34fc015c0cb07120484010805f012e011c23380a68053032c1c4801f0bbe009e0be8056803f032c00b8d61268a120c72e401d819600242bf808d0081006600c805f003e039c07b813b025200a426c805b003a1c4c5018a0102ae11e49b287e51382070c2c687111809007600e801f800e216a00ec13b12dd00662a58007003204ec04a40198e262d12009c7692681001e38980070ed22772003c05f0e2627043898007006216942e3860f05961ae4018858b002620ac3d0801d0b4a0b8c18386530c8a28344d48861006a39d400c4013800e004401882cb08ee004c500809f095e12b407d83bd002a203c3ce801e8027001c01080110be600c42c584791406004c2e781db100a009c00ac5f32891004e2c581570be616a4406880f0f8a1f943ce802b092a046a003c7130026173c2e580310b160b2c18386b90b8e001c384803910561fac25f8014807300e45008479002900e600b83f722d1001e16586b9000e1e8400c40078e26004c2e580310d720b2c2c5882b08ee1e5400380fb007228048248d2480731e5416586b90b1620ac0038497092a380a013c01713f9004e389803105960c1c0098a01028e005650182e30051004e01881f50b160b2c35c8017140600542e988150e62004a00ec03105961ae401381f10f321e4c405879f1cf2172c382801c806b18bc3748dab06ca090401a86a70d521a6c4228198806b01e43ba8dab04823a2c35480ae8063193c3898a09008e2882000c827000100be0a98000800f001c9a6402b800e01a2014c7b50001009e00382e6804b04b4000402181e2000200fc00705d10076003830c8033001c1874013800e0c42008c0d90001002e0918000801300240738096801300040988072800f0cac000c3a1000e00840008009002a2322004c05501fa0712000c001004203f41fb91448003008407e83f7022e002402a80010152014c00a801101ea046434e80131d8e03fc01380a900320744015809f095e12b4005907b13722a4c00e904704b62364913401d8aa2021c0f38473008e249a00cc03924a24a2414292e70aae00642a885590b06079c05290451a3a096c7a2942d2449004e2bf8132802302a4029801507ee0474086854d0072004c960925125ce0c24032806f13ba2a3c2458cfc8013045c07e80550002008400480a900a6))) (q (ReplayFast.packedGroup 4 0x133405187528007224c16581468003128c00280930002001408a817d002e032c0048e5d0006358401640018012000402d817d001d000604b805f000a0004023800d013e0174005400d80b60232005c05b006e076410380908013001434e805b01e50016008809f001205f400280b709690026008809f0016017c0008017012e03dc02e808d001a002400c81ef095a007400080750046249a00cc05f040e00440d081d900960282004c0970002003402f8011013e002c02e820701ee023400b812f034207640508045002219dc004800700a9003604b86770002004404f809700ba017c00580f7011a1da4019820700321c4c15980088017011c04b400580b6027c0be804f096a001468940018ed20002004cf792456055491a40019522003400480010ae60e2400b805b004a002c097808d00521e3a006c05b001a03cc07c808d013e1a7425680010ae60e2400b801d0006006c1bc8989021a4ba200dc2df259d00360008a91002e00343c7400195220e24000801b001214dc065808d0afe002c09784b50cfe19cc013802b004a007a015d2c9259a14248d14027834e121200fcf4102aa453a000c05f0712006c0658001003e009c0be800300563e949678155258900060658537022a12d49cf80008037005c00d8a1d1405006e1c4800d00b6) (q (ReplayFast.packedGroup 1 0x600080550026224c0018055000a02e40e2400583ea055c02a8005100e0052002c0070d7e0b2c2c588130ba21c4c1f18a0324460084008847708f6) (ReplayFast.packedGroup 0 0x2f80c700f6025c09d8a0b0002025c02a804726b5)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36367 : (runProg 6 (evenMask 217) (s36367,get4 s36367 0) p36367).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1.H1 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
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
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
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
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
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
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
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
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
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
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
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
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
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
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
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
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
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
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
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
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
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
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2464 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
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
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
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
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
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
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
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
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2887 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z3018 := (m.sepC 58 (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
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
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3090 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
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
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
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
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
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
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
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
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3971 := (m.poolC true [62] [2, 4] 1 0 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4069 := (m.poolC true [13, 31] [2] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4134 := (m.poolC true [19, 28] [2] 1 0 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4158 := (m.poolC true [19, 44] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4198 := (m.poolC true [21, 28] [2] 1 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4201 := (m.poolC true [21, 31] [2] 0 0 (by decide))
  have Z4202 := (m.poolC true [21, 31] [2] 1 0 (by decide))
  have Z4238 := (m.poolC true [21, 52] [2] 1 0 (by decide))
  have Z4242 := (m.poolC true [21, 55] [2] 1 0 (by decide))
  have Z4250 := (m.poolC true [21, 62] [2] 1 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4369 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4395 := (m.poolC true [28, 47] [4] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4410 := (m.poolC true [28, 55] [2] 1 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4512 := (m.poolC true [35, 62] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4710 := (m.poolC true [52, 55] [2] 1 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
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
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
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
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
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
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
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
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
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
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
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
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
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
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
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
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 12] [57] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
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
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [10, 36] [57] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6230 := (m.poolC false [10, 54] [57] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [12, 34] [57] 1 0 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 20] [57] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 54] [57] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6624 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [36, 46] [57] 1 0 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6696 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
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
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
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
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 20, 30] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 20, 46] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 20, 30] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 20, 46] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 54] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 30] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 18, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 46] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 30, 34] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h11 h20 h64 h75 h76 h84 h96 h100 h103 h104 h127
  have u11 := negOk (f:=f) (i:=11) (fun eq => h11 ((cell (p:=z) (x:=10) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u40 := (R u104 Z2030 104)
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
  have good : Claims4 f s36367 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3756,Z6942,(R u1 Z5 1)⟩,⟨Z909,(R (R (R Z5117 u20 20) u84 84) u96 96),Z7515,Z909⟩,⟨Z1826,(R Z5632 u96 96),Z1826,Z1826⟩,⟨Z2680,Z6288,Z2680,Z2680⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4201 u96 96),Z7070,(R u7 (R u1 Z207 1) 7)⟩,⟨Z1129,Z5198,Z7702,Z1129⟩,⟨(R u121 Z2115 121),Z5757,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u104 Z2920 104),Z6484,(R u104 Z2920 104),(R u104 Z2920 104)⟩⟩,⟨⟨(R Z462 u12 12),(R (R (R Z4908 u20 20) u84 84) u96 96),(R (R Z7200 u11 11) u75 75),(R Z462 u12 12)⟩,⟨Z1338,Z5376,Z1338,Z1338⟩,⟨(R u76 Z2284 76),Z5956,(R u76 Z2284 76),(R u76 Z2284 76)⟩,⟨(R (R u126 Z3210 126) u128 128),Z6694,(R (R u126 Z3210 126) u128 128),(R (R u126 Z3210 126) u128 128)⟩⟩,⟨⟨Z685,Z5034,Z7298,Z685⟩,⟨Z1579,(R Z5513 u96 96),Z1579,Z1579⟩,⟨(R u104 Z2491 104),Z6114,(R u104 Z2491 104),(R u104 Z2491 104)⟩,⟨Z3521,Z6820,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3818,Z6983,(R u65 Z26 65)⟩,⟨(R Z964 u84 84),(R (R (R Z5135 u20 20) u84 84) u100 100),Z7543,(R Z964 u84 84)⟩,⟨Z1895,(R Z5648 u96 96),Z1895,Z1895⟩,⟨(R Z2745 u61 61),Z6328,(R Z2745 u61 61),(R Z2745 u61 61)⟩⟩,⟨⟨Z295,Z4392,Z7104,Z295⟩,⟨(R u71 Z1169 71),(R Z5245 u96 96),Z7746,(R u71 Z1169 71)⟩,⟨(R (R Z2162 u46 46) u58 58),Z5790,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨(R u121 Z2958 121),Z6534,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u76 Z583 76),Z4933,(R (R Z7221 u11 11) u75 75),(R u76 Z583 76)⟩,⟨Z1389,(R Z5417 u127 127),Z1389,Z1389⟩,⟨Z2336,Z5996,Z2336,Z2336⟩,⟨Z3318,Z6727,Z3318,Z3318⟩⟩,⟨⟨(R u7 Z719 7),(R Z5055 u127 127),Z7362,(R u7 Z719 7)⟩,⟨Z1659,Z5549,Z1659,Z1659⟩,⟨(R u121 Z2551 121),Z6166,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3574,Z6852,Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z3971 u127 127),Z7013,(R u1 Z42 1)⟩,⟨Z1058,(R (R Z5157 u20 20) u84 84),Z7593,Z1058⟩,⟨(R u104 Z1951 104),(R Z5673 u100 100),(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨(R u126 Z2818 126),Z6370,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u71 Z325 71),(R (R Z4467 u96 96) u127 127),Z7145,(R u71 Z325 71)⟩,⟨(R Z1231 u84 84),(R Z5297 u127 127),Z7778,(R Z1231 u84 84)⟩,⟨Z2217,Z5821,Z2217,Z2217⟩,⟨(R u57 Z3034 57),Z6596,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z599,Z4971,(R (R Z7247 u11 11) u75 75),Z599⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z5436 u96 96),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R u126 Z2394 126),Z6038,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3372,(R (R Z6755 u11 11) u75 75),Z3372,Z3372⟩⟩,⟨⟨(R Z780 u12 12),(R (R (R Z5075 u20 20) u84 84) u96 96),Z7421,(R Z780 u12 12)⟩,⟨Z1724,(R (R Z5588 u96 96) u100 100),Z1724,Z1724⟩,⟨Z2610,(R (R Z6198 u11 11) u75 75),Z2610,Z2610⟩,⟨Z3651,(R (R Z6884 u11 11) u75 75),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R (R Z4140 u20 20) u84 84) u96 96),(R (R Z7046 u11 11) u75 75),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1104,(R (R Z5178 u20 20) u84 84),Z7636,Z1104⟩,⟨(R u7 Z1995 7),Z5710,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z2855,Z6424,Z2855,Z2855⟩⟩,⟨⟨(R u71 Z365 71),(R Z4648 u127 127),(R (R Z7174 u11 11) u75 75),(R u71 Z365 71)⟩,⟨Z1282,(R Z5341 u96 96),Z7813,Z1282⟩,⟨Z2247,(R Z5849 u127 127),Z2247,Z2247⟩,⟨(R Z3119 u128 128),Z6640,(R Z3119 u128 128),(R Z3119 u128 128)⟩⟩,⟨⟨Z647,(R Z4995 u100 100),(R (R Z7271 u11 11) u75 75),Z647⟩,⟨Z1499,Z5481,Z1499,Z1499⟩,⟨Z2427,Z6076,Z2427,Z2427⟩,⟨Z3447,Z6783,Z3447,Z3447⟩⟩,⟨⟨(R u65 Z847 65),(R (R Z5092 u20 20) u84 84),Z7470,(R u65 Z847 65)⟩,⟨(R Z1764 u100 100),(R Z5611 u96 96),(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨Z2655,Z6236,Z2655,Z2655⟩,⟨Z3710,(R (R Z6913 u11 11) u75 75),Z3710,Z3710⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3778,Z6951,(R u1 Z11 1)⟩,⟨(R Z913 u84 84),(R (R (R Z5121 u20 20) u84 84) u96 96),Z7522,(R Z913 u84 84)⟩,⟨Z1833,(R Z5636 u96 96),Z1833,Z1833⟩,⟨Z2697,Z6300,Z2697,Z2697⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4250 u127 127),Z7074,(R u71 (R u65 Z233 65) 71)⟩,⟨(R u7 Z1139 7),(R Z5221 u127 127),Z7714,(R u7 Z1139 7)⟩,⟨(R u121 Z2123 121),Z5768,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z2946 57),Z6494,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z473,(R (R Z4912 u20 20) u84 84),(R (R Z7206 u11 11) u75 75),Z473⟩,⟨Z1346,Z5390,Z1346,Z1346⟩,⟨Z2310,(R (R Z5964 u11 11) u75 75),Z2310,Z2310⟩,⟨Z3231,Z6704,Z3231,Z3231⟩⟩,⟨⟨Z693,Z5039,Z7309,Z693⟩,⟨(R (R Z1601 u96 96) u127 127),(R Z5517 u96 96),(R (R Z1601 u96 96) u127 127),(R (R Z1601 u96 96) u127 127)⟩,⟨Z2507,Z6124,Z2507,Z2507⟩,⟨Z3534,Z6835,Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3833,Z6994,(R u65 Z30 65)⟩,⟨Z969,(R (R Z5139 u20 20) u84 84),Z7550,Z969⟩,⟨Z1905,(R (R Z5652 u96 96) u127 127),Z1905,Z1905⟩,⟨Z2769,Z6342,Z2769,Z2769⟩⟩,⟨⟨(R u7 Z303 7),(R Z4418 u127 127),Z7121,(R u7 Z303 7)⟩,⟨(R u71 Z1175 71),(R Z5256 u100 100),Z7752,(R u71 Z1175 71)⟩,⟨Z2177,Z5797,Z2177,Z2177⟩,⟨(R u121 Z2962 121),Z6554,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u76 Z587 76),(R Z4939 u96 96),(R (R Z7226 u11 11) u75 75),(R u76 Z587 76)⟩,⟨(R Z1393 u75 75),Z5422,(R Z1393 u75 75),(R Z1393 u75 75)⟩,⟨Z2345,Z6004,Z2345,Z2345⟩,⟨Z3322,Z6739,Z3322,Z3322⟩⟩,⟨⟨(R u71 Z739 71),(R (R (R Z5060 u20 20) u84 84) u96 96),Z7380,(R u71 Z739 71)⟩,⟨(R u65 Z1689 65),Z5562,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R (R Z2581 u54 54) u58 58),(R (R Z6174 u11 11) u75 75),(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,⟨Z3594,Z6856,Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4069 u96 96),Z7020,(R u65 Z62 65)⟩,⟨Z1070,(R (R Z5162 u20 20) u84 84),Z7601,Z1070⟩,⟨Z1955,(R Z5685 u100 100),Z1955,Z1955⟩,⟨Z2827,Z6378,Z2827,Z2827⟩⟩,⟨⟨(R (R u71 Z333 71) u103 103),(R (R Z4510 u100 100) u127 127),Z7152,(R (R u71 Z333 71) u103 103)⟩,⟨Z1235,Z5305,Z7783,Z1235⟩,⟨Z2226,Z5829,Z2226,Z2226⟩,⟨(R u121 Z3058 121),Z6606,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨Z620,(R (R Z4979 u96 96) u100 100),(R (R Z7253 u11 11) u75 75),Z620⟩,⟨Z1474,(R Z5440 u96 96),Z1474,Z1474⟩,⟨Z2404,Z6046,Z2404,Z2404⟩,⟨Z3378,(R (R Z6760 u11 11) u75 75),Z3378,Z3378⟩⟩,⟨⟨(R u76 Z785 76),(R (R Z5079 u20 20) u84 84),Z7442,(R u76 Z785 76)⟩,⟨Z1743,(R (R Z5592 u96 96) u100 100),Z1743,Z1743⟩,⟨Z2619,(R (R Z6206 u11 11) u75 75),Z2619,Z2619⟩,⟨Z3663,Z6892,Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z4162 u20 20) u84 84),(R (R Z7051 u11 11) u75 75),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1109,(R (R (R Z5182 u20 20) u84 84) u127 127),Z7652,Z1109⟩,⟨(R u104 Z2071 104),(R Z5724 u127 127),(R u104 Z2071 104),(R u104 Z2071 104)⟩,⟨(R (R Z2875 u103 103) u127 127),Z6442,(R (R Z2875 u103 103) u127 127),(R (R Z2875 u103 103) u127 127)⟩⟩,⟨⟨(R u104 (R u71 Z369 71) 104),(R Z4670 u127 127),(R (R Z7181 u11 11) u75 75),(R u104 (R u71 Z369 71) 104)⟩,⟨(R (R Z1311 u30 30) u58 58),(R Z5346 u96 96),Z7828,(R (R Z1311 u30 30) u58 58)⟩,⟨Z2254,(R Z5856 u127 127),Z2254,Z2254⟩,⟨(R u126 (R u121 Z3155 121) 126),Z6648,(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩,⟨⟨Z652,(R (R Z5001 u100 100) u127 127),(R (R Z7276 u11 11) u75 75),Z652⟩,⟨(R u126 Z1544 126),Z5491,(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨Z2440,Z6090,Z2440,Z2440⟩,⟨Z3456,Z6791,Z3456,Z3456⟩⟩,⟨⟨(R u65 Z854 65),(R (R Z5097 u20 20) u84 84),Z7475,(R u65 Z854 65)⟩,⟨Z1787,(R (R Z5616 u96 96) u127 127),Z1787,Z1787⟩,⟨Z2661,Z6252,Z2661,Z2661⟩,⟨Z3716,Z6918,Z3716,Z3716⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3784,Z6962,(R u1 Z18 1)⟩,⟨Z917,(R (R (R Z5125 u20 20) u84 84) u96 96),Z7527,Z917⟩,⟨Z1871,(R Z5640 u96 96),Z1871,Z1871⟩,⟨(R (R Z2716 u84 84) u100 100),Z6308,(R (R Z2716 u84 84) u100 100),(R (R Z2716 u84 84) u100 100)⟩⟩,⟨⟨Z269,Z4299,Z7084,Z269⟩,⟨(R u7 Z1146 7),Z5231,Z7734,(R u7 Z1146 7)⟩,⟨Z2131,(R Z5773 u127 127),Z2131,Z2131⟩,⟨(R u121 Z2950 121),Z6506,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R u76 Z479 76),(R (R (R Z4920 u20 20) u84 84) u127 127),(R (R Z7212 u11 11) u75 75),(R u76 Z479 76)⟩,⟨(R Z1365 u11 11),Z5400,(R Z1365 u11 11),(R Z1365 u11 11)⟩,⟨(R (R Z2320 u46 46) u61 61),Z5974,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨(R u64 (R u62 Z3267 62) 64),Z6715,(R u64 (R u62 Z3267 62) 64),(R u64 (R u62 Z3267 62) 64)⟩⟩,⟨⟨Z701,Z5043,Z7323,Z701⟩,⟨(R Z1605 u127 127),(R Z5524 u100 100),(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨(R u121 Z2535 121),Z6134,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3550,Z6841,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3854,Z7000,(R u65 Z34 65)⟩,⟨Z1046,(R (R (R Z5147 u20 20) u84 84) u127 127),Z7561,Z1046⟩,⟨(R Z1921 u103 103),(R (R Z5662 u100 100) u127 127),(R Z1921 u103 103),(R Z1921 u103 103)⟩,⟨(R u126 Z2803 126),Z6350,(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨(R u7 Z314 7),(R Z4442 u96 96),Z7130,(R u7 Z314 7)⟩,⟨(R Z1203 u20 20),Z5263,Z7764,(R Z1203 u20 20)⟩,⟨Z2186,(R Z5801 u127 127),Z2186,Z2186⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6564,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u76 Z591 76),Z4952,(R (R Z7234 u11 11) u75 75),(R u76 Z591 76)⟩,⟨Z1401,Z5426,Z1401,Z1401⟩,⟨(R u126 Z2380 126),Z6020,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3339,Z6746,Z3339,Z3339⟩⟩,⟨⟨(R u71 Z751 71),(R (R Z5065 u20 20) u84 84),Z7402,(R u71 Z751 71)⟩,⟨(R u65 Z1698 65),(R Z5571 u127 127),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2589,(R (R Z6182 u11 11) u75 75),Z2589,Z2589⟩,⟨Z3610,Z6866,Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4123 u20 20) u84 84),(R (R Z7038 u11 11) u75 75),(R u65 Z66 65)⟩,⟨Z1075,(R (R Z5167 u20 20) u84 84),Z7614,Z1075⟩,⟨(R u104 Z1962 104),(R Z5691 u100 100),(R u104 Z1962 104),(R u104 Z1962 104)⟩,⟨Z2833,Z6394,Z2833,Z2833⟩⟩,⟨⟨(R u7 Z337 7),Z4582,Z7157,(R u7 Z337 7)⟩,⟨(R u121 Z1268 121),(R Z5314 u96 96),Z7793,(R u121 Z1268 121)⟩,⟨(R Z2238 u75 75),(R Z5836 u127 127),(R Z2238 u75 75),(R Z2238 u75 75)⟩,⟨Z3071,Z6618,Z3071,Z3071⟩⟩,⟨⟨Z628,(R Z4984 u96 96),(R (R Z7261 u11 11) u75 75),Z628⟩,⟨Z1479,Z5455,Z1479,Z1479⟩,⟨Z2413,Z6056,Z2413,Z2413⟩,⟨Z3386,Z6766,Z3386,Z3386⟩⟩,⟨⟨(R Z808 u96 96),(R (R Z5083 u20 20) u84 84),Z7453,(R Z808 u96 96)⟩,⟨Z1756,(R Z5598 u96 96),Z1756,Z1756⟩,⟨Z2634,(R (R Z6218 u11 11) u75 75),Z2634,Z2634⟩,⟨Z3670,Z6898,Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),(R (R Z4178 u20 20) u84 84),Z7057,(R Z164 u20 20)⟩,⟨Z1116,(R (R (R Z5186 u20 20) u84 84) u127 127),Z7683,Z1116⟩,⟨(R u104 (R (R Z2078 u100 100) u103 103) 104),Z5738,(R u104 (R (R Z2078 u100 100) u103 103) 104),(R u104 (R (R Z2078 u100 100) u103 103) 104)⟩,⟨Z2885,Z6452,Z2885,Z2885⟩⟩,⟨⟨(R u65 Z418 65),Z4710,(R (R Z7189 u11 11) u75 75),(R u65 Z418 65)⟩,⟨Z1316,(R (R Z5351 u96 96) u127 127),Z7842,Z1316⟩,⟨Z2269,(R Z5862 u127 127),Z2269,Z2269⟩,⟨(R u126 Z3198 126),Z6662,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨Z663,Z5016,(R (R Z7287 u11 11) u75 75),Z663⟩,⟨Z1553,Z5504,Z1553,Z1553⟩,⟨(R (R Z2453 u103 103) u127 127),Z6098,(R (R Z2453 u103 103) u127 127),(R (R Z2453 u103 103) u127 127)⟩,⟨Z3471,Z6798,Z3471,Z3471⟩⟩,⟨⟨Z882,(R (R Z5106 u20 20) u84 84),Z7491,Z882⟩,⟨Z1805,(R Z5622 u96 96),Z1805,Z1805⟩,⟨Z2665,Z6262,Z2665,Z2665⟩,⟨Z3733,Z6925,Z3733,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3805,Z6975,(R u65 Z22 65)⟩,⟨Z943,(R (R (R Z5131 u20 20) u84 84) u100 100),Z7535,Z943⟩,⟨Z1885,(R Z5644 u96 96),Z1885,Z1885⟩,⟨Z2735,Z6318,Z2735,Z2735⟩⟩,⟨⟨Z288,(R Z4319 u96 96),Z7093,Z288⟩,⟨(R u71 Z1161 71),(R Z5237 u96 96),Z7740,(R u71 Z1161 71)⟩,⟨Z2151,(R Z5785 u127 127),Z2151,Z2151⟩,⟨(R u121 Z2954 121),Z6518,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨Z483,Z4926,(R (R Z7217 u11 11) u75 75),Z483⟩,⟨Z1374,(R Z5411 u127 127),Z1374,Z1374⟩,⟨Z2328,Z5986,Z2328,Z2328⟩,⟨(R u64 (R u62 Z3277 62) 64),Z6720,(R u64 (R u62 Z3277 62) 64),(R u64 (R u62 Z3277 62) 64)⟩⟩,⟨⟨Z705,(R Z5050 u127 127),Z7355,Z705⟩,⟨(R u64 Z1615 64),(R (R Z5531 u100 100) u127 127),(R u64 Z1615 64),(R u64 Z1615 64)⟩,⟨(R u121 Z2544 121),Z6146,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3568,Z6847,Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3875,Z7007,(R u1 Z38 1)⟩,⟨Z1051,(R (R Z5151 u20 20) u84 84),Z7575,Z1051⟩,⟨Z1931,(R Z5667 u100 100),Z1931,Z1931⟩,⟨(R u126 Z2812 126),Z6358,(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4459 u96 96),Z7137,(R u71 Z319 71)⟩,⟨Z1212,Z5279,Z7769,Z1212⟩,⟨Z2194,(R Z5816 u127 127),Z2194,Z2194⟩,⟨(R u57 Z3029 57),Z6580,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u76 (R Z595 u75 75) 76),(R Z4966 u96 96),(R (R Z7241 u11 11) u75 75),(R u76 (R Z595 u75 75) 76)⟩,⟨(R u76 Z1436 76),(R (R Z5431 u96 96) u100 100),(R u76 Z1436 76),(R u76 Z1436 76)⟩,⟨(R u126 Z2388 126),Z6030,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3353,(R (R Z6751 u11 11) u75 75),Z3353,Z3353⟩⟩,⟨⟨Z762,(R (R Z5070 u20 20) u84 84),Z7409,Z762⟩,⟨(R u65 Z1704 65),(R Z5583 u127 127),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2599,(R (R Z6190 u11 11) u75 75),Z2599,Z2599⟩,⟨Z3642,Z6872,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4130 u20 20) u84 84),(R (R Z7042 u11 11) u75 75),(R u65 Z70 65)⟩,⟨Z1082,(R (R Z5173 u20 20) u84 84),Z7622,Z1082⟩,⟨Z1975,(R (R Z5697 u100 100) u127 127),Z1975,Z1975⟩,⟨Z2848,Z6408,Z2848,Z2848⟩⟩,⟨⟨(R u71 Z361 71),Z4630,Z7168,(R u71 Z361 71)⟩,⟨(R u121 Z1276 121),(R Z5326 u127 127),Z7800,(R u121 Z1276 121)⟩,⟨Z2242,Z5841,Z2242,Z2242⟩,⟨Z3106,Z6626,Z3106,Z3106⟩⟩,⟨⟨Z635,(R Z4989 u96 96),(R (R Z7266 u11 11) u75 75),Z635⟩,⟨Z1495,(R Z5463 u127 127),Z1495,Z1495⟩,⟨Z2420,Z6066,Z2420,Z2420⟩,⟨Z3441,Z6773,Z3441,Z3441⟩⟩,⟨⟨(R u1 Z823 1),(R (R (R Z5087 u20 20) u84 84) u127 127),Z7461,(R u1 Z823 1)⟩,⟨(R Z1760 u100 100),(R Z5604 u96 96),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨Z2646,(R (R Z6228 u11 11) u75 75),Z2646,Z2646⟩,⟨Z3677,(R (R Z6906 u11 11) u75 75),Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),(R (R (R Z4187 u20 20) u84 84) u127 127),Z7061,(R (R Z190 u84 84) u100 100)⟩,⟨Z1125,(R (R Z5190 u20 20) u84 84),Z7697,Z1125⟩,⟨(R u57 Z2086 57),Z5748,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z2911,Z6464,Z2911,Z2911⟩⟩,⟨⟨(R u65 Z431 65),(R Z4732 u127 127),(R (R Z7194 u11 11) u75 75),(R u65 Z431 65)⟩,⟨Z1328,Z5363,Z1328,Z1328⟩,⟨(R u76 Z2275 76),(R Z5870 u127 127),(R u76 Z2275 76),(R u76 Z2275 76)⟩,⟨(R u126 Z3206 126),Z6670,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨Z679,Z5027,(R (R Z7291 u11 11) u75 75),Z679⟩,⟨Z1566,(R (R Z5509 u96 96) u100 100),Z1566,Z1566⟩,⟨(R u104 Z2482 104),Z6106,(R u104 Z2482 104),(R u104 Z2482 104)⟩,⟨Z3501,Z6805,Z3501,Z3501⟩⟩,⟨⟨Z897,(R (R Z5112 u20 20) u84 84),Z7508,Z897⟩,⟨(R Z1817 u103 103),(R Z5628 u96 96),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2672,Z6272,Z2672,Z2672⟩,⟨Z3741,Z6937,Z3741,Z3741⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3763,Z6948,(R u1 Z6 1)⟩,⟨Z910,(R (R (R Z5118 u20 20) u84 84) u96 96),Z7516,Z910⟩,⟨Z1827,(R Z5633 u96 96),Z1827,Z1827⟩,⟨Z2683,Z6292,Z2683,Z2683⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4202 u96 96),Z7071,(R u71 (R u65 Z221 65) 71)⟩,⟨(R u7 Z1132 7),(R Z5207 u127 127),Z7703,(R u7 Z1132 7)⟩,⟨(R u121 Z2117 121),Z5758,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u104 Z2923 104),Z6486,(R u104 Z2923 104),(R u104 Z2923 104)⟩⟩,⟨⟨(R u76 Z469 76),(R (R (R Z4909 u20 20) u84 84) u100 100),(R (R Z7202 u11 11) u75 75),(R u76 Z469 76)⟩,⟨Z1339,Z5378,Z1339,Z1339⟩,⟨(R u76 Z2287 76),Z5958,(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨(R u64 Z3219 64),Z6696,(R u64 Z3219 64),(R u64 Z3219 64)⟩⟩,⟨⟨Z686,(R Z5035 u127 127),Z7299,Z686⟩,⟨Z1590,(R Z5514 u96 96),Z1590,Z1590⟩,⟨(R u104 Z2495 104),Z6118,(R u104 Z2495 104),(R u104 Z2495 104)⟩,⟨Z3522,Z6828,Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3823,Z6985,(R u65 Z27 65)⟩,⟨(R Z966 u84 84),(R (R (R Z5136 u20 20) u84 84) u100 100),Z7544,(R Z966 u84 84)⟩,⟨Z1897,(R (R Z5649 u96 96) u127 127),Z1897,Z1897⟩,⟨Z2761,Z6334,Z2761,Z2761⟩⟩,⟨⟨Z296,Z4395,Z7109,Z296⟩,⟨(R u71 Z1171 71),(R (R Z5246 u96 96) u127 127),Z7747,(R u71 Z1171 71)⟩,⟨Z2164,Z5791,Z2164,Z2164⟩,⟨(R u121 Z2959 121),Z6538,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u76 Z584 76),Z4934,(R (R Z7223 u11 11) u75 75),(R u76 Z584 76)⟩,⟨(R Z1390 u75 75),(R Z5418 u96 96),(R Z1390 u75 75),(R Z1390 u75 75)⟩,⟨Z2339,Z5998,Z2339,Z2339⟩,⟨Z3319,Z6729,Z3319,Z3319⟩⟩,⟨⟨(R u7 Z720 7),(R Z5056 u127 127),Z7366,(R u7 Z720 7)⟩,⟨(R u1 Z1663 1),(R Z5550 u127 127),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2556,Z6168,Z2556,Z2556⟩,⟨Z3579,Z6853,Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4050 u20 20) u84 84),Z7014,(R u1 Z43 1)⟩,⟨Z1060,(R (R Z5158 u20 20) u84 84),Z7596,Z1060⟩,⟨(R u104 Z1952 104),(R Z5676 u100 100),(R u104 Z1952 104),(R u104 Z1952 104)⟩,⟨Z2821,Z6372,Z2821,Z2821⟩⟩,⟨⟨(R u71 Z327 71),(R (R Z4468 u96 96) u127 127),Z7146,(R u71 Z327 71)⟩,⟨(R Z1232 u96 96),Z5298,Z7779,(R Z1232 u96 96)⟩,⟨Z2220,(R Z5822 u127 127),Z2220,Z2220⟩,⟨(R u121 Z3046 121),Z6600,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z606,Z4975,(R (R Z7249 u11 11) u75 75),Z606⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5437 u96 96),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2396,Z6040,Z2396,Z2396⟩,⟨Z3373,(R (R Z6756 u11 11) u75 75),Z3373,Z3373⟩⟩,⟨⟨Z782,(R (R (R Z5076 u20 20) u84 84) u100 100),Z7430,Z782⟩,⟨Z1726,(R (R Z5589 u96 96) u100 100),Z1726,Z1726⟩,⟨Z2611,(R (R Z6200 u11 11) u75 75),Z2611,Z2611⟩,⟨Z3653,Z6887,Z3653,Z3653⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R (R Z4142 u20 20) u84 84) u100 100),(R (R Z7047 u11 11) u75 75),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1105,(R (R Z5179 u20 20) u84 84),Z7639,Z1105⟩,⟨(R u7 Z1996 7),Z5712,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z2858,Z6428,Z2858,Z2858⟩⟩,⟨⟨(R u71 Z366 71),Z4651,(R (R Z7178 u11 11) u75 75),(R u71 Z366 71)⟩,⟨Z1288,(R Z5342 u96 96),Z7821,Z1288⟩,⟨Z2248,Z5850,Z2248,Z2248⟩,⟨(R Z3120 u128 128),Z6642,(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨Z649,(R Z4998 u100 100),(R (R Z7272 u11 11) u75 75),Z649⟩,⟨(R u126 Z1533 126),Z5486,(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨Z2428,Z6078,Z2428,Z2428⟩,⟨Z3451,Z6786,Z3451,Z3451⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z5093 u20 20) u84 84),Z7471,(R u65 Z849 65)⟩,⟨Z1765,(R Z5613 u96 96),Z1765,Z1765⟩,⟨Z2658,Z6238,Z2658,Z2658⟩,⟨Z3712,(R (R Z6914 u11 11) u75 75),Z3712,Z3712⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3780,Z6955,(R u1 Z15 1)⟩,⟨(R Z914 u84 84),(R (R (R Z5122 u20 20) u84 84) u96 96),Z7523,(R Z914 u84 84)⟩,⟨Z1834,(R (R Z5637 u96 96) u127 127),Z1834,Z1834⟩,⟨Z2703,Z6302,Z2703,Z2703⟩⟩,⟨⟨Z247,Z4259,Z7075,Z247⟩,⟨(R u7 Z1141 7),(R Z5222 u96 96),Z7716,(R u7 Z1141 7)⟩,⟨(R u121 Z2125 121),Z5770,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z2947 57),Z6500,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z476,(R (R Z4914 u20 20) u84 84),(R (R Z7207 u11 11) u75 75),Z476⟩,⟨Z1352,Z5395,Z1352,Z1352⟩,⟨(R (R Z2316 u46 46) u61 61),Z5968,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨(R Z3237 u61 61),Z6708,(R Z3237 u61 61),(R Z3237 u61 61)⟩⟩,⟨⟨Z695,Z5040,Z7310,Z695⟩,⟨(R (R Z1602 u96 96) u127 127),(R Z5518 u96 96),(R (R Z1602 u96 96) u127 127),(R (R Z1602 u96 96) u127 127)⟩,⟨(R u57 Z2509 57),Z6126,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3545,Z6837,Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3835,Z6997,(R u65 Z31 65)⟩,⟨Z1023,(R (R Z5141 u20 20) u84 84),Z7551,Z1023⟩,⟨Z1914,(R Z5656 u100 100),Z1914,Z1914⟩,⟨Z2770,Z6344,Z2770,Z2770⟩⟩,⟨⟨(R u7 Z304 7),(R Z4420 u127 127),Z7124,(R u7 Z304 7)⟩,⟨Z1177,(R (R Z5257 u100 100) u127 127),Z7753,Z1177⟩,⟨Z2180,Z5798,Z2180,Z2180⟩,⟨(R u121 Z2963 121),Z6558,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u76 Z588 76),Z4942,(R (R Z7229 u11 11) u75 75),(R u76 Z588 76)⟩,⟨Z1394,Z5423,Z1394,Z1394⟩,⟨Z2346,Z6008,Z2346,Z2346⟩,⟨Z3324,Z6740,Z3324,Z3324⟩⟩,⟨⟨(R u71 Z740 71),(R (R (R Z5061 u20 20) u84 84) u100 100),Z7392,(R u71 Z740 71)⟩,⟨(R u65 Z1692 65),(R Z5565 u127 127),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R Z2582 u54 54) u58 58),(R (R Z6176 u11 11) u75 75),(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,⟨Z3595,Z6859,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4107,Z7031,(R u65 Z63 65)⟩,⟨Z1072,(R (R Z5163 u20 20) u84 84),Z7603,Z1072⟩,⟨Z1957,(R (R Z5686 u100 100) u127 127),Z1957,Z1957⟩,⟨Z2828,Z6386,Z2828,Z2828⟩⟩,⟨⟨Z334,(R (R Z4512 u100 100) u127 127),Z7154,Z334⟩,⟨(R u57 Z1239 57),(R Z5306 u127 127),Z7785,(R u57 Z1239 57)⟩,⟨Z2232,(R Z5831 u127 127),Z2232,Z2232⟩,⟨(R u121 Z3059 121),Z6608,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z621,(R Z4980 u96 96),(R (R Z7255 u11 11) u75 75),Z621⟩,⟨Z1475,(R Z5441 u96 96),Z1475,Z1475⟩,⟨Z2406,Z6048,Z2406,Z2406⟩,⟨Z3382,(R (R Z6761 u11 11) u75 75),Z3382,Z3382⟩⟩,⟨⟨(R u76 Z791 76),(R (R Z5080 u20 20) u84 84),Z7446,(R u76 Z791 76)⟩,⟨Z1744,(R (R Z5595 u96 96) u100 100),Z1744,Z1744⟩,⟨Z2620,(R (R Z6208 u11 11) u75 75),Z2620,Z2620⟩,⟨Z3665,Z6894,Z3665,Z3665⟩⟩⟩,⟨⟨⟨Z141,(R (R Z4166 u20 20) u84 84),(R (R Z7052 u11 11) u75 75),Z141⟩,⟨Z1110,(R (R Z5183 u20 20) u84 84),Z7653,Z1110⟩,⟨(R u104 Z2072 104),Z5732,(R u104 Z2072 104),(R u104 Z2072 104)⟩,⟨(R (R Z2876 u103 103) u127 127),Z6446,(R (R Z2876 u103 103) u127 127),(R (R Z2876 u103 103) u127 127)⟩⟩,⟨⟨(R u104 (R u71 Z370 71) 104),Z4704,(R (R Z7184 u11 11) u75 75),(R u104 (R u71 Z370 71) 104)⟩,⟨(R (R Z1313 u30 30) u58 58),(R Z5348 u96 96),Z7830,(R (R Z1313 u30 30) u58 58)⟩,⟨Z2256,Z5858,Z2256,Z2256⟩,⟨(R u126 (R u121 Z3156 121) 126),Z6650,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨Z653,Z5010,(R (R Z7277 u11 11) u75 75),Z653⟩,⟨(R u126 Z1545 126),(R Z5493 u127 127),(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨(R (R Z2448 u103 103) u127 127),Z6092,(R (R Z2448 u103 103) u127 127),(R (R Z2448 u103 103) u127 127)⟩,⟨Z3458,Z6794,Z3458,Z3458⟩⟩,⟨⟨(R u65 Z856 65),(R (R Z5100 u20 20) u84 84),Z7483,(R u65 Z856 65)⟩,⟨Z1788,(R Z5617 u96 96),Z1788,Z1788⟩,⟨Z2662,Z6254,Z2662,Z2662⟩,⟨Z3718,Z6922,Z3718,Z3718⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3786,Z6964,(R u65 Z19 65)⟩,⟨(R Z938 u20 20),(R (R (R (R Z5126 u20 20) u84 84) u96 96) u127 127),Z7529,(R Z938 u20 20)⟩,⟨Z1873,(R Z5641 u96 96),Z1873,Z1873⟩,⟨(R (R Z2717 u84 84) u100 100),Z6310,(R (R Z2717 u84 84) u100 100),(R (R Z2717 u84 84) u100 100)⟩⟩,⟨⟨Z270,Z4306,Z7086,Z270⟩,⟨(R u7 Z1148 7),(R Z5234 u127 127),Z7737,(R u7 Z1148 7)⟩,⟨Z2136,Z5777,Z2136,Z2136⟩,⟨(R u121 Z2951 121),Z6508,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u76 Z480 76),Z4923,(R (R Z7213 u11 11) u75 75),(R u76 Z480 76)⟩,⟨Z1368,Z5401,Z1368,Z1368⟩,⟨Z2323,Z5976,Z2323,Z2323⟩,⟨(R u64 (R u62 Z3268 62) 64),Z6716,(R u64 (R u62 Z3268 62) 64),(R u64 (R u62 Z3268 62) 64)⟩⟩,⟨⟨Z702,Z5044,Z7344,Z702⟩,⟨Z1611,(R Z5525 u100 100),Z1611,Z1611⟩,⟨(R u121 Z2538 121),Z6138,(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3563,Z6844,Z3563,Z3563⟩⟩⟩,⟨⟨⟨Z35,Z3861,Z7001,Z35⟩,⟨Z1047,(R (R Z5148 u20 20) u84 84),Z7562,Z1047⟩,⟨Z1922,(R Z5663 u100 100),Z1922,Z1922⟩,⟨(R u126 Z2806 126),Z6352,(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨(R u7 Z316 7),(R Z4450 u96 96),Z7133,(R u7 Z316 7)⟩,⟨(R Z1205 u20 20),(R Z5267 u127 127),Z7765,(R Z1205 u20 20)⟩,⟨Z2187,(R Z5806 u127 127),Z2187,Z2187⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6570,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u76 Z592 76),(R Z4953 u96 96),(R (R Z7235 u11 11) u75 75),(R u76 Z592 76)⟩,⟨Z1407,Z5427,Z1407,Z1407⟩,⟨(R u126 Z2382 126),Z6022,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3341,(R (R Z6748 u11 11) u75 75),Z3341,Z3341⟩⟩,⟨⟨(R Z754 u75 75),(R (R Z5066 u20 20) u84 84),Z7403,(R Z754 u75 75)⟩,⟨(R u65 Z1700 65),(R Z5576 u127 127),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2590,(R (R Z6184 u11 11) u75 75),Z2590,Z2590⟩,⟨Z3613,Z6867,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4124 u20 20) u84 84),(R (R Z7039 u11 11) u75 75),(R u65 Z67 65)⟩,⟨Z1076,(R (R Z5168 u20 20) u84 84),Z7615,Z1076⟩,⟨(R u104 Z1963 104),(R (R Z5692 u100 100) u127 127),(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨Z2836,Z6398,Z2836,Z2836⟩⟩,⟨⟨(R u7 Z339 7),(R Z4588 u127 127),Z7160,(R u7 Z339 7)⟩,⟨(R u121 Z1270 121),Z5317,Z7794,(R u121 Z1270 121)⟩,⟨(R Z2239 u75 75),(R Z5837 u127 127),(R Z2239 u75 75),(R Z2239 u75 75)⟩,⟨(R u64 Z3088 64),Z6620,(R u64 Z3088 64),(R u64 Z3088 64)⟩⟩,⟨⟨Z629,(R Z4985 u96 96),(R (R Z7262 u11 11) u75 75),Z629⟩,⟨Z1481,Z5457,Z1481,Z1481⟩,⟨Z2415,Z6058,Z2415,Z2415⟩,⟨Z3388,Z6768,Z3388,Z3388⟩⟩,⟨⟨Z811,(R (R Z5084 u20 20) u84 84),Z7454,Z811⟩,⟨Z1757,(R Z5599 u96 96),Z1757,Z1757⟩,⟨Z2637,(R (R Z6222 u11 11) u75 75),Z2637,Z2637⟩,⟨Z3671,(R (R Z6902 u11 11) u75 75),Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u20 20),(R (R Z4182 u20 20) u84 84),Z7058,(R (R Z165 u12 12) u20 20)⟩,⟨Z1119,(R (R Z5187 u20 20) u84 84),Z7690,Z1119⟩,⟨(R u104 (R (R Z2079 u100 100) u103 103) 104),Z5739,(R u104 (R (R Z2079 u100 100) u103 103) 104),(R u104 (R (R Z2079 u100 100) u103 103) 104)⟩,⟨(R u64 Z2887 64),Z6454,(R u64 Z2887 64),(R u64 Z2887 64)⟩⟩,⟨⟨(R u65 Z421 65),Z4716,(R (R Z7191 u11 11) u75 75),(R u65 Z421 65)⟩,⟨Z1322,(R Z5353 u100 100),Z7849,Z1322⟩,⟨Z2271,(R Z5867 u127 127),Z2271,Z2271⟩,⟨(R u126 Z3199 126),Z6664,(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R Z5020 u127 127),(R (R Z7288 u11 11) u75 75),(R (R Z675 u30 30) u46 46)⟩,⟨Z1554,(R Z5505 u127 127),Z1554,Z1554⟩,⟨Z2454,Z6100,Z2454,Z2454⟩,⟨Z3472,Z6802,Z3472,Z3472⟩⟩,⟨⟨(R Z885 u20 20),(R (R Z5107 u20 20) u84 84),Z7501,(R Z885 u20 20)⟩,⟨(R (R Z1813 u100 100) u103 103),(R Z5623 u96 96),(R (R Z1813 u100 100) u103 103),(R (R Z1813 u100 100) u103 103)⟩,⟨Z2666,Z6264,Z2666,Z2666⟩,⟨Z3737,Z6928,Z3737,Z3737⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3806,Z6976,(R u65 Z23 65)⟩,⟨Z954,(R (R (R Z5132 u20 20) u84 84) u100 100),Z7539,Z954⟩,⟨Z1888,(R Z5645 u96 96),Z1888,Z1888⟩,⟨(R (R Z2740 u54 54) u61 61),Z6320,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨Z291,(R Z4369 u96 96),Z7098,Z291⟩,⟨(R u71 Z1163 71),(R Z5240 u96 96),Z7741,(R u71 Z1163 71)⟩,⟨(R (R Z2157 u46 46) u58 58),Z5786,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨(R u121 Z2955 121),Z6524,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z484,Z4927,(R (R Z7218 u11 11) u75 75),Z484⟩,⟨Z1376,Z5413,Z1376,Z1376⟩,⟨Z2330,Z5988,Z2330,Z2330⟩,⟨(R u64 (R u62 Z3278 62) 64),Z6721,(R u64 (R u62 Z3278 62) 64),(R u64 (R u62 Z3278 62) 64)⟩⟩,⟨⟨(R u7 Z707 7),Z5052,Z7358,(R u7 Z707 7)⟩,⟨(R u64 Z1616 64),Z5534,(R u64 Z1616 64),(R u64 Z1616 64)⟩,⟨(R u121 Z2547 121),Z6154,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3569,Z6848,Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3880,Z7009,(R u1 Z39 1)⟩,⟨Z1053,(R (R Z5152 u20 20) u84 84),Z7585,Z1053⟩,⟨(R (R (R Z1945 u40 40) u46 46) u54 54),(R Z5668 u100 100),(R (R (R Z1945 u40 40) u46 46) u54 54),(R (R (R Z1945 u40 40) u46 46) u54 54)⟩,⟨(R u126 Z2813 126),Z6362,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4462 u96 96),Z7138,(R u71 Z320 71)⟩,⟨Z1224,(R Z5284 u127 127),Z7772,Z1224⟩,⟨Z2210,Z5817,Z2210,Z2210⟩,⟨(R u57 Z3030 57),Z6588,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u76 (R Z596 u75 75) 76),(R Z4967 u100 100),(R (R Z7244 u11 11) u75 75),(R u76 (R Z596 u75 75) 76)⟩,⟨(R (R Z1442 u84 84) u96 96),(R Z5433 u96 96),(R (R Z1442 u84 84) u96 96),(R (R Z1442 u84 84) u96 96)⟩,⟨(R u126 Z2390 126),Z6032,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3355,(R (R Z6752 u11 11) u75 75),Z3355,Z3355⟩⟩,⟨⟨Z773,(R (R Z5071 u20 20) u84 84),Z7414,Z773⟩,⟨Z1706,(R Z5585 u127 127),Z1706,Z1706⟩,⟨Z2602,(R (R Z6192 u11 11) u75 75),Z2602,Z2602⟩,⟨Z3644,Z6878,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4134 u20 20) u84 84),(R (R Z7043 u11 11) u75 75),(R u65 Z71 65)⟩,⟨Z1088,(R (R Z5174 u20 20) u84 84),Z7630,Z1088⟩,⟨(R u7 Z1990 7),(R (R Z5704 u100 100) u127 127),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2849,Z6416,Z2849,Z2849⟩⟩,⟨⟨(R u71 Z362 71),Z4633,Z7170,(R u71 Z362 71)⟩,⟨(R u121 Z1277 121),(R Z5327 u96 96),Z7801,(R u121 Z1277 121)⟩,⟨Z2243,(R Z5842 u127 127),Z2243,Z2243⟩,⟨Z3107,Z6628,Z3107,Z3107⟩⟩,⟨⟨Z641,(R (R Z4990 u96 96) u127 127),(R (R Z7268 u11 11) u75 75),Z641⟩,⟨Z1496,(R Z5472 u127 127),Z1496,Z1496⟩,⟨Z2423,Z6068,Z2423,Z2423⟩,⟨Z3443,Z6775,Z3443,Z3443⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z5088 u20 20) u84 84),Z7462,(R u65 Z840 65)⟩,⟨(R Z1761 u100 100),(R Z5606 u96 96),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨Z2647,(R (R Z6230 u11 11) u75 75),Z2647,Z2647⟩,⟨Z3679,(R (R Z6909 u11 11) u75 75),Z3679,Z3679⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R (R Z4188 u20 20) u84 84) u127 127),Z7064,(R u7 (R u1 Z195 1) 7)⟩,⟨Z1126,(R (R (R Z5191 u20 20) u84 84) u127 127),Z7698,Z1126⟩,⟨(R u57 Z2089 57),(R Z5749 u127 127),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u104 Z2914 104),Z6468,(R u104 Z2914 104),(R u104 Z2914 104)⟩⟩,⟨⟨Z440,(R (R Z4904 u20 20) u84 84),(R (R Z7195 u11 11) u75 75),Z440⟩,⟨Z1331,Z5368,Z1331,Z1331⟩,⟨(R u76 Z2278 76),(R Z5871 u127 127),(R u76 Z2278 76),(R u76 Z2278 76)⟩,⟨(R u126 Z3207 126),Z6672,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z680,(R Z5028 u127 127),(R (R Z7292 u11 11) u75 75),Z680⟩,⟨Z1574,(R Z5510 u96 96),Z1574,Z1574⟩,⟨(R u104 Z2485 104),Z6108,(R u104 Z2485 104),(R u104 Z2485 104)⟩,⟨Z3505,Z6808,Z3505,Z3505⟩⟩,⟨⟨Z899,(R (R (R Z5114 u20 20) u84 84) u127 127),Z7510,Z899⟩,⟨Z1820,(R Z5629 u96 96),Z1820,Z1820⟩,⟨Z2674,Z6280,Z2674,Z2674⟩,⟨Z3750,Z6938,Z3750,Z3750⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3775,Z6949,(R u1 Z7 1)⟩,⟨(R Z911 u84 84),(R (R (R Z5119 u20 20) u84 84) u96 96),Z7518,(R Z911 u84 84)⟩,⟨Z1828,(R Z5634 u96 96),Z1828,Z1828⟩,⟨Z2693,Z6294,Z2693,Z2693⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4238,Z7072,(R u71 (R u65 Z231 65) 71)⟩,⟨(R u7 Z1135 7),Z5208,Z7705,(R u7 Z1135 7)⟩,⟨(R u121 Z2119 121),Z5759,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R Z2926 u128 128),Z6488,(R Z2926 u128 128),(R Z2926 u128 128)⟩⟩,⟨⟨(R u76 Z470 76),(R (R Z4910 u20 20) u84 84),(R (R Z7203 u11 11) u75 75),(R u76 Z470 76)⟩,⟨Z1340,Z5380,Z1340,Z1340⟩,⟨(R Z2289 u100 100),Z5960,(R Z2289 u100 100),(R Z2289 u100 100)⟩,⟨(R u64 Z3220 64),Z6700,(R u64 Z3220 64),(R u64 Z3220 64)⟩⟩,⟨⟨Z689,Z5037,Z7300,Z689⟩,⟨Z1591,(R Z5515 u96 96),Z1591,Z1591⟩,⟨(R u104 Z2498 104),Z6120,(R u104 Z2498 104),(R u104 Z2498 104)⟩,⟨Z3524,Z6831,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3824,Z6988,(R u65 Z28 65)⟩,⟨(R Z967 u84 84),(R (R (R (R Z5137 u20 20) u84 84) u100 100) u127 127),Z7548,(R Z967 u84 84)⟩,⟨Z1902,(R Z5650 u96 96),Z1902,Z1902⟩,⟨Z2766,Z6338,Z2766,Z2766⟩⟩,⟨⟨Z297,Z4407,Z7115,Z297⟩,⟨(R u71 Z1172 71),(R Z5247 u100 100),Z7750,(R u71 Z1172 71)⟩,⟨Z2171,Z5794,Z2171,Z2171⟩,⟨(R u121 Z2960 121),Z6542,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u76 Z585 76),Z4935,(R (R Z7224 u11 11) u75 75),(R u76 Z585 76)⟩,⟨(R Z1391 u75 75),(R Z5419 u100 100),(R Z1391 u75 75),(R Z1391 u75 75)⟩,⟨Z2342,Z6000,Z2342,Z2342⟩,⟨Z3320,(R (R Z6731 u11 11) u75 75),Z3320,Z3320⟩⟩,⟨⟨(R u7 Z725 7),(R (R Z5057 u20 20) u84 84),Z7368,(R u7 Z725 7)⟩,⟨(R u1 Z1666 1),(R Z5558 u127 127),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2560,(R (R Z6170 u11 11) u75 75),Z2560,Z2560⟩,⟨Z3589,Z6854,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4059,Z7018,(R u1 Z44 1)⟩,⟨Z1064,(R (R Z5159 u20 20) u84 84),Z7597,Z1064⟩,⟨(R u104 Z1953 104),(R Z5678 u100 100),(R u104 Z1953 104),(R u104 Z1953 104)⟩,⟨Z2825,Z6374,Z2825,Z2825⟩⟩,⟨⟨(R u71 Z328 71),(R Z4478 u100 100),Z7148,(R u71 Z328 71)⟩,⟨(R (R Z1233 u84 84) u96 96),Z5301,Z7780,(R (R Z1233 u84 84) u96 96)⟩,⟨Z2221,(R Z5827 u127 127),Z2221,Z2221⟩,⟨(R u121 Z3047 121),Z6602,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨Z609,Z4976,(R (R Z7250 u11 11) u75 75),Z609⟩,⟨(R (R Z1471 u30 30) u61 61),(R Z5438 u96 96),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨Z2401,Z6042,Z2401,Z2401⟩,⟨Z3375,(R (R Z6757 u11 11) u75 75),Z3375,Z3375⟩⟩,⟨⟨(R Z783 u12 12),(R (R Z5077 u20 20) u84 84),Z7437,(R Z783 u12 12)⟩,⟨Z1729,(R (R Z5590 u96 96) u100 100),Z1729,Z1729⟩,⟨Z2612,(R (R Z6202 u11 11) u75 75),Z2612,Z2612⟩,⟨Z3658,Z6890,Z3658,Z3658⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z4154 u20 20) u84 84),(R (R Z7049 u11 11) u75 75),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1107,(R (R Z5180 u20 20) u84 84),Z7641,Z1107⟩,⟨(R u7 Z1997 7),Z5715,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z2864,Z6436,Z2864,Z2864⟩⟩,⟨⟨(R u104 (R u71 Z367 71) 104),Z4659,(R (R Z7179 u11 11) u75 75),(R u104 (R u71 Z367 71) 104)⟩,⟨Z1302,(R Z5344 u96 96),Z7822,Z1302⟩,⟨Z2250,(R Z5851 u127 127),Z2250,Z2250⟩,⟨Z3121,Z6644,Z3121,Z3121⟩⟩,⟨⟨Z650,(R Z4999 u100 100),(R (R Z7274 u11 11) u75 75),Z650⟩,⟨(R u126 Z1535 126),(R Z5487 u127 127),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2431,Z6080,Z2431,Z2431⟩,⟨Z3454,Z6787,Z3454,Z3454⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z5095 u20 20) u84 84),Z7472,(R u65 Z851 65)⟩,⟨Z1771,(R Z5614 u96 96),Z1771,Z1771⟩,⟨Z2659,Z6244,Z2659,Z2659⟩,⟨Z3713,(R (R Z6915 u11 11) u75 75),Z3713,Z3713⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3782,Z6956,(R u1 Z16 1)⟩,⟨Z915,(R (R (R Z5123 u20 20) u84 84) u96 96),Z7524,Z915⟩,⟨Z1838,(R Z5638 u96 96),Z1838,Z1838⟩,⟨(R Z2713 u100 100),Z6304,(R Z2713 u100 100),(R Z2713 u100 100)⟩⟩,⟨⟨Z267,(R Z4263 u96 96),Z7078,Z267⟩,⟨(R u7 Z1143 7),(R Z5223 u100 100),Z7728,(R u7 Z1143 7)⟩,⟨(R u121 Z2126 121),Z5771,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6502,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u76 Z477 76),(R (R Z4915 u20 20) u84 84),(R (R Z7208 u11 11) u75 75),(R u76 Z477 76)⟩,⟨Z1363,Z5397,Z1363,Z1363⟩,⟨(R (R Z2318 u46 46) u61 61),Z5970,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨(R u64 (R u62 Z3265 62) 64),Z6710,(R u64 (R u62 Z3265 62) 64),(R u64 (R u62 Z3265 62) 64)⟩⟩,⟨⟨Z699,(R Z5041 u127 127),Z7311,Z699⟩,⟨(R (R Z1603 u96 96) u127 127),(R Z5519 u96 96),(R (R Z1603 u96 96) u127 127),(R (R Z1603 u96 96) u127 127)⟩,⟨(R u57 Z2512 57),Z6130,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3546,Z6839,Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3837,Z6998,(R u65 Z32 65)⟩,⟨Z1032,(R (R Z5142 u20 20) u84 84),Z7554,Z1032⟩,⟨(R Z1919 u103 103),(R Z5658 u100 100),(R Z1919 u103 103),(R Z1919 u103 103)⟩,⟨Z2771,Z6346,Z2771,Z2771⟩⟩,⟨⟨(R u7 Z305 7),(R (R Z4422 u96 96) u100 100),Z7127,(R u7 Z305 7)⟩,⟨Z1182,Z5261,Z7757,Z1182⟩,⟨Z2183,Z5799,Z2183,Z2183⟩,⟨(R u121 Z2964 121),Z6560,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u76 Z589 76),Z4945,(R (R Z7230 u11 11) u75 75),(R u76 Z589 76)⟩,⟨Z1395,Z5424,Z1395,Z1395⟩,⟨Z2347,Z6014,Z2347,Z2347⟩,⟨Z3326,Z6741,Z3326,Z3326⟩⟩,⟨⟨(R u71 Z745 71),(R (R Z5063 u20 20) u84 84),Z7393,(R u71 Z745 71)⟩,⟨(R u65 Z1694 65),Z5568,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R Z2585 u54 54) u58 58),(R (R Z6178 u11 11) u75 75),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3596,Z6860,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4114,Z7032,(R u65 Z64 65)⟩,⟨Z1073,(R (R (R Z5164 u20 20) u84 84) u127 127),Z7604,Z1073⟩,⟨Z1959,(R Z5687 u100 100),Z1959,Z1959⟩,⟨Z2829,Z6390,Z2829,Z2829⟩⟩,⟨⟨(R u7 Z335 7),Z4554,Z7155,(R u7 Z335 7)⟩,⟨(R u57 Z1242 57),(R Z5309 u127 127),Z7791,(R u57 Z1242 57)⟩,⟨Z2236,Z5832,Z2236,Z2236⟩,⟨(R u121 Z3060 121),Z6614,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨Z623,(R Z4981 u96 96),(R (R Z7257 u11 11) u75 75),Z623⟩,⟨Z1476,(R (R Z5442 u96 96) u127 127),Z1476,Z1476⟩,⟨Z2407,Z6052,Z2407,Z2407⟩,⟨Z3384,(R (R Z6762 u11 11) u75 75),Z3384,Z3384⟩⟩,⟨⟨(R u76 Z795 76),(R (R Z5081 u20 20) u84 84),Z7449,(R u76 Z795 76)⟩,⟨Z1746,(R (R Z5596 u96 96) u100 100),Z1746,Z1746⟩,⟨Z2623,(R (R Z6210 u11 11) u75 75),Z2623,Z2623⟩,⟨Z3666,Z6895,Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),(R (R Z4168 u20 20) u84 84),Z7054,(R (R Z162 u12 12) u20 20)⟩,⟨Z1113,(R (R Z5184 u20 20) u84 84),Z7656,Z1113⟩,⟨(R u104 Z2076 104),Z5734,(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨(R (R Z2877 u103 103) u127 127),Z6448,(R (R Z2877 u103 103) u127 127),(R (R Z2877 u103 103) u127 127)⟩⟩,⟨⟨Z387,(R Z4706 u127 127),(R (R Z7185 u11 11) u75 75),Z387⟩,⟨(R (R Z1314 u30 30) u58 58),(R Z5349 u96 96),Z7831,(R (R Z1314 u30 30) u58 58)⟩,⟨Z2259,(R Z5859 u127 127),Z2259,Z2259⟩,⟨(R u126 (R u121 Z3157 121) 126),Z6652,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨Z654,(R Z5011 u127 127),(R (R Z7279 u11 11) u75 75),Z654⟩,⟨(R u126 Z1546 126),(R Z5498 u127 127),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R (R Z2451 u103 103) u127 127),Z6094,(R (R Z2451 u103 103) u127 127),(R (R Z2451 u103 103) u127 127)⟩,⟨Z3469,Z6795,Z3469,Z3469⟩⟩,⟨⟨Z859,(R (R (R Z5101 u20 20) u84 84) u127 127),Z7484,Z859⟩,⟨Z1790,(R Z5618 u96 96),Z1790,Z1790⟩,⟨Z2663,Z6256,Z2663,Z2663⟩,⟨Z3722,Z6923,Z3722,Z3722⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3792,Z6968,(R u65 Z20 65)⟩,⟨(R Z940 u20 20),(R (R (R Z5127 u20 20) u84 84) u100 100),Z7530,(R Z940 u20 20)⟩,⟨Z1874,(R (R Z5642 u96 96) u127 127),Z1874,Z1874⟩,⟨(R (R Z2718 u84 84) u100 100),Z6314,(R (R Z2718 u84 84) u100 100),(R (R Z2718 u84 84) u100 100)⟩⟩,⟨⟨Z271,(R Z4310 u127 127),Z7087,Z271⟩,⟨(R u7 Z1149 7),(R (R Z5235 u96 96) u100 100),Z7738,(R u7 Z1149 7)⟩,⟨Z2140,(R Z5778 u127 127),Z2140,Z2140⟩,⟨(R u121 Z2952 121),Z6510,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u76 Z481 76),(R Z4924 u96 96),(R (R Z7215 u11 11) u75 75),(R u76 Z481 76)⟩,⟨Z1369,(R Z5402 u127 127),Z1369,Z1369⟩,⟨Z2325,Z5980,Z2325,Z2325⟩,⟨(R u64 (R u62 Z3275 62) 64),Z6717,(R u64 (R u62 Z3275 62) 64),(R u64 (R u62 Z3275 62) 64)⟩⟩,⟨⟨Z703,(R Z5046 u127 127),Z7346,Z703⟩,⟨Z1612,(R Z5529 u100 100),Z1612,Z1612⟩,⟨(R u121 Z2541 121),Z6142,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3564,Z6845,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3866,Z7002,(R u1 Z36 1)⟩,⟨Z1049,(R (R Z5149 u20 20) u84 84),Z7563,Z1049⟩,⟨(R Z1923 u103 103),(R Z5665 u100 100),(R Z1923 u103 103),(R Z1923 u103 103)⟩,⟨(R u126 Z2807 126),Z6354,(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4454 u96 96),Z7134,(R u7 Z317 7)⟩,⟨Z1206,Z5275,Z7766,Z1206⟩,⟨Z2188,(R Z5810 u127 127),Z2188,Z2188⟩,⟨(R u126 (R u121 Z2998 121) 126),Z6572,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R u76 (R Z593 u75 75) 76),Z4956,(R (R Z7236 u11 11) u75 75),(R u76 (R Z593 u75 75) 76)⟩,⟨(R u76 Z1423 76),Z5429,(R u76 Z1423 76),(R u76 Z1423 76)⟩,⟨(R u126 Z2384 126),Z6024,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3351,(R (R Z6749 u11 11) u75 75),Z3351,Z3351⟩⟩,⟨⟨Z758,(R (R Z5068 u20 20) u84 84),Z7404,Z758⟩,⟨(R u65 Z1701 65),Z5577,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2596,(R (R Z6186 u11 11) u75 75),Z2596,Z2596⟩,⟨Z3620,Z6870,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4126 u20 20) u84 84),(R (R Z7040 u11 11) u75 75),(R u65 Z68 65)⟩,⟨Z1077,(R (R (R Z5171 u20 20) u84 84) u127 127),Z7620,Z1077⟩,⟨(R u104 Z1965 104),(R Z5694 u100 100),(R u104 Z1965 104),(R u104 Z1965 104)⟩,⟨Z2837,Z6400,Z2837,Z2837⟩⟩,⟨⟨(R u7 Z340 7),Z4594,Z7162,(R u7 Z340 7)⟩,⟨(R u121 Z1271 121),Z5319,Z7796,(R u121 Z1271 121)⟩,⟨(R Z2240 u75 75),Z5838,(R Z2240 u75 75),(R Z2240 u75 75)⟩,⟨(R u64 Z3090 64),Z6622,(R u64 Z3090 64),(R u64 Z3090 64)⟩⟩,⟨⟨Z631,(R Z4987 u96 96),(R (R Z7263 u11 11) u75 75),Z631⟩,⟨Z1487,Z5458,Z1487,Z1487⟩,⟨Z2417,Z6060,Z2417,Z2417⟩,⟨Z3390,Z6769,Z3390,Z3390⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z5085 u20 20) u84 84),Z7457,(R u1 Z814 1)⟩,⟨Z1758,(R Z5601 u96 96),Z1758,Z1758⟩,⟨Z2642,(R (R Z6224 u11 11) u75 75),Z2642,Z2642⟩,⟨Z3674,(R (R Z6903 u11 11) u75 75),Z3674,Z3674⟩⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u20 20),(R (R Z4184 u20 20) u84 84),Z7059,(R (R Z166 u12 12) u20 20)⟩,⟨Z1123,(R (R Z5188 u20 20) u84 84),Z7693,Z1123⟩,⟨(R u104 (R (R Z2081 u100 100) u103 103) 104),Z5741,(R u104 (R (R Z2081 u100 100) u103 103) 104),(R u104 (R (R Z2081 u100 100) u103 103) 104)⟩,⟨(R u104 Z2907 104),Z6460,(R u104 Z2907 104),(R u104 Z2907 104)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4726 u127 127),(R (R Z7192 u11 11) u75 75),(R u65 Z422 65)⟩,⟨Z1325,(R Z5356 u100 100),Z7851,Z1325⟩,⟨(R u76 Z2272 76),(R Z5868 u127 127),(R u76 Z2272 76),(R u76 Z2272 76)⟩,⟨(R u126 Z3204 126),Z6666,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),Z5021,(R (R Z7289 u11 11) u75 75),(R (R Z676 u30 30) u46 46)⟩,⟨Z1557,(R Z5507 u127 127),Z1557,Z1557⟩,⟨Z2461,(R (R Z6102 u11 11) u75 75),Z2461,Z2461⟩,⟨Z3489,Z6803,Z3489,Z3489⟩⟩,⟨⟨(R Z887 u20 20),(R (R Z5108 u20 20) u84 84),Z7502,(R Z887 u20 20)⟩,⟨(R (R Z1814 u100 100) u103 103),(R (R Z5624 u96 96) u127 127),(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,⟨Z2668,Z6266,Z2668,Z2668⟩,⟨Z3738,Z6932,Z3738,Z3738⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3808,Z6978,(R u65 Z24 65)⟩,⟨Z958,(R (R (R Z5133 u20 20) u84 84) u100 100),Z7540,Z958⟩,⟨Z1893,(R (R Z5646 u96 96) u127 127),Z1893,Z1893⟩,⟨(R (R Z2743 u54 54) u61 61),Z6324,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨Z293,(R Z4370 u96 96),Z7100,Z293⟩,⟨(R u71 Z1165 71),(R Z5241 u96 96),Z7744,(R u71 Z1165 71)⟩,⟨(R (R Z2159 u46 46) u58 58),(R Z5787 u127 127),(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨(R u121 Z2956 121),Z6526,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z486,Z4931,(R (R Z7219 u11 11) u75 75),Z486⟩,⟨Z1385,(R Z5414 u127 127),Z1385,Z1385⟩,⟨Z2332,Z5990,Z2332,Z2332⟩,⟨(R u64 (R u62 Z3279 62) 64),Z6724,(R u64 (R u62 Z3279 62) 64),(R u64 (R u62 Z3279 62) 64)⟩⟩,⟨⟨(R u7 Z713 7),(R Z5053 u127 127),Z7359,(R u7 Z713 7)⟩,⟨Z1623,Z5538,Z1623,Z1623⟩,⟨(R u121 Z2548 121),Z6158,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3570,Z6849,Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3881,Z7010,(R u1 Z40 1)⟩,⟨Z1054,(R (R Z5155 u20 20) u84 84),Z7588,Z1054⟩,⟨(R (R Z1949 u46 46) u54 54),(R Z5670 u100 100),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R u126 Z2815 126),Z6366,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4464 u96 96),Z7141,(R u71 Z321 71)⟩,⟨(R (R Z1229 u84 84) u96 96),Z5288,Z7774,(R (R Z1229 u84 84) u96 96)⟩,⟨(R Z2213 u11 11),Z5818,(R Z2213 u11 11),(R Z2213 u11 11)⟩,⟨(R u57 Z3032 57),Z6592,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u76 (R Z597 u75 75) 76),Z4968,(R (R Z7245 u11 11) u75 75),(R u76 (R Z597 u75 75) 76)⟩,⟨Z1447,(R Z5434 u96 96),Z1447,Z1447⟩,⟨(R u126 Z2391 126),(R (R Z6034 u11 11) u75 75),(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3357,(R (R Z6753 u11 11) u75 75),Z3357,Z3357⟩⟩,⟨⟨Z774,(R (R (R Z5072 u20 20) u84 84) u127 127),Z7416,Z774⟩,⟨Z1712,(R Z5586 u127 127),Z1712,Z1712⟩,⟨Z2607,(R (R Z6194 u11 11) u75 75),Z2607,Z2607⟩,⟨Z3645,Z6879,Z3645,Z3645⟩⟩⟩,⟨⟨⟨Z88,(R (R (R Z4138 u20 20) u84 84) u96 96),(R (R Z7044 u11 11) u75 75),Z88⟩,⟨(R (R Z1101 u30 30) u54 54),(R (R Z5176 u20 20) u84 84),Z7631,(R (R Z1101 u30 30) u54 54)⟩,⟨(R u7 Z1992 7),(R (R Z5706 u100 100) u127 127),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2850,Z6420,Z2850,Z2850⟩⟩,⟨⟨(R u71 Z363 71),Z4636,Z7171,(R u71 Z363 71)⟩,⟨(R u121 Z1279 121),Z5333,Z7802,(R u121 Z1279 121)⟩,⟨Z2244,(R Z5846 u127 127),Z2244,Z2244⟩,⟨Z3117,Z6632,Z3117,Z3117⟩⟩,⟨⟨Z644,(R Z4992 u100 100),(R (R Z7269 u11 11) u75 75),Z644⟩,⟨Z1497,Z5474,Z1497,Z1497⟩,⟨Z2425,Z6070,Z2425,Z2425⟩,⟨Z3445,Z6777,Z3445,Z3445⟩⟩,⟨⟨(R u65 Z843 65),(R (R (R Z5089 u20 20) u84 84) u96 96),Z7464,(R u65 Z843 65)⟩,⟨(R Z1762 u100 100),(R (R Z5607 u96 96) u127 127),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨Z2649,(R (R Z6232 u11 11) u75 75),Z2649,Z2649⟩,⟨Z3707,(R (R Z6910 u11 11) u75 75),Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4198,Z7065,(R u7 (R u1 Z205 1) 7)⟩,⟨Z1127,(R (R (R Z5192 u20 20) u84 84) u127 127),Z7699,Z1127⟩,⟨(R u57 Z2095 57),(R Z5752 u127 127),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u104 Z2916 104),Z6472,(R u104 Z2916 104),(R u104 Z2916 104)⟩⟩,⟨⟨Z459,(R (R Z4905 u20 20) u84 84),(R (R Z7198 u11 11) u75 75),Z459⟩,⟨Z1336,(R Z5372 u127 127),Z1336,Z1336⟩,⟨Z2280,(R Z5872 u127 127),Z2280,Z2280⟩,⟨(R u126 Z3208 126),Z6690,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨Z683,Z5029,Z7293,Z683⟩,⟨Z1577,(R Z5511 u96 96),Z1577,Z1577⟩,⟨Z2487,Z6110,Z2487,Z2487⟩,⟨Z3517,Z6814,Z3517,Z3517⟩⟩,⟨⟨Z907,(R (R (R (R Z5115 u20 20) u84 84) u96 96) u100 100),Z7513,Z907⟩,⟨Z1821,(R Z5630 u96 96),Z1821,Z1821⟩,⟨Z2677,Z6284,Z2677,Z2677⟩,⟨Z3752,Z6939,Z3752,Z3752⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3776,Z6950,(R u1 Z10 1)⟩,⟨(R Z912 u84 84),(R (R (R Z5120 u20 20) u84 84) u96 96),Z7520,(R Z912 u84 84)⟩,⟨Z1832,(R Z5635 u96 96),Z1832,Z1832⟩,⟨Z2694,Z6298,Z2694,Z2694⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4242,Z7073,(R u71 (R u65 Z232 65) 71)⟩,⟨(R u7 Z1137 7),(R Z5209 u96 96),Z7708,(R u7 Z1137 7)⟩,⟨(R u121 Z2121 121),(R Z5767 u127 127),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u57 Z2945 57),Z6492,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z472,(R (R Z4911 u20 20) u84 84),(R (R Z7204 u11 11) u75 75),Z472⟩,⟨Z1341,(R Z5381 u127 127),Z1341,Z1341⟩,⟨Z2295,(R (R Z5962 u11 11) u75 75),Z2295,Z2295⟩,⟨(R u64 Z3221 64),Z6702,(R u64 Z3221 64),(R u64 Z3221 64)⟩⟩,⟨⟨Z692,Z5038,Z7303,Z692⟩,⟨(R Z1600 u96 96),(R Z5516 u96 96),(R Z1600 u96 96),(R Z1600 u96 96)⟩,⟨(R Z2503 u128 128),Z6122,(R Z2503 u128 128),(R Z2503 u128 128)⟩,⟨Z3531,Z6832,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3830,Z6990,(R u65 Z29 65)⟩,⟨(R Z968 u84 84),(R (R Z5138 u20 20) u84 84),Z7549,(R Z968 u84 84)⟩,⟨Z1903,(R (R Z5651 u96 96) u127 127),Z1903,Z1903⟩,⟨Z2767,Z6340,Z2767,Z2767⟩⟩,⟨⟨Z298,Z4410,Z7119,Z298⟩,⟨(R u71 Z1174 71),(R Z5252 u100 100),Z7751,(R u71 Z1174 71)⟩,⟨Z2173,Z5796,Z2173,Z2173⟩,⟨(R u121 Z2961 121),Z6548,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u76 Z586 76),(R Z4936 u127 127),(R (R Z7225 u11 11) u75 75),(R u76 Z586 76)⟩,⟨(R Z1392 u75 75),Z5421,(R Z1392 u75 75),(R Z1392 u75 75)⟩,⟨Z2344,Z6002,Z2344,Z2344⟩,⟨Z3321,Z6738,Z3321,Z3321⟩⟩,⟨⟨(R u71 Z733 71),(R (R Z5058 u20 20) u84 84),Z7379,(R u71 Z733 71)⟩,⟨(R u1 Z1672 1),Z5561,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2576,(R (R Z6172 u11 11) u75 75),Z2576,Z2576⟩,⟨Z3593,Z6855,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4062,Z7019,(R u1 Z45 1)⟩,⟨Z1067,(R (R Z5161 u20 20) u84 84),Z7598,Z1067⟩,⟨(R u104 Z1954 104),(R (R Z5679 u100 100) u127 127),(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨Z2826,Z6376,Z2826,Z2826⟩⟩,⟨⟨(R u71 Z330 71),(R Z4486 u100 100),Z7149,(R u71 Z330 71)⟩,⟨(R (R Z1234 u84 84) u96 96),(R Z5302 u127 127),Z7781,(R (R Z1234 u84 84) u96 96)⟩,⟨Z2223,Z5828,Z2223,Z2223⟩,⟨(R u121 Z3048 121),Z6604,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z615,(R Z4978 u127 127),(R (R Z7251 u11 11) u75 75),Z615⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5439 u96 96),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2402,Z6044,Z2402,Z2402⟩,⟨Z3376,(R (R Z6758 u11 11) u75 75),Z3376,Z3376⟩⟩,⟨⟨(R Z784 u12 12),(R (R Z5078 u20 20) u84 84),Z7440,(R Z784 u12 12)⟩,⟨Z1735,(R (R Z5591 u96 96) u100 100),Z1735,Z1735⟩,⟨Z2613,(R (R Z6204 u11 11) u75 75),Z2613,Z2613⟩,⟨Z3661,Z6891,Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4158 u20 20) u84 84),(R (R Z7050 u11 11) u75 75),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1108,(R (R Z5181 u20 20) u84 84),Z7650,Z1108⟩,⟨(R u104 Z2070 104),(R Z5716 u127 127),(R u104 Z2070 104),(R u104 Z2070 104)⟩,⟨(R (R Z2872 u103 103) u127 127),Z6440,(R (R Z2872 u103 103) u127 127),(R (R Z2872 u103 103) u127 127)⟩⟩,⟨⟨(R u71 Z368 71),Z4666,(R (R Z7180 u11 11) u75 75),(R u71 Z368 71)⟩,⟨(R (R Z1310 u30 30) u58 58),(R Z5345 u96 96),Z7827,(R (R Z1310 u30 30) u58 58)⟩,⟨Z2253,(R Z5852 u127 127),Z2253,Z2253⟩,⟨(R Z3123 u128 128),Z6646,(R Z3123 u128 128),(R Z3123 u128 128)⟩⟩,⟨⟨Z651,(R Z5000 u100 100),(R (R Z7275 u11 11) u75 75),Z651⟩,⟨(R u126 Z1536 126),Z5489,(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨Z2434,Z6086,Z2434,Z2434⟩,⟨Z3455,Z6789,Z3455,Z3455⟩⟩,⟨⟨(R u65 Z853 65),(R (R Z5096 u20 20) u84 84),Z7473,(R u65 Z853 65)⟩,⟨Z1773,(R Z5615 u96 96),Z1773,Z1773⟩,⟨Z2660,Z6248,Z2660,Z2660⟩,⟨Z3715,(R (R Z6916 u11 11) u75 75),Z3715,Z3715⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3783,Z6957,(R u1 Z17 1)⟩,⟨(R Z916 u84 84),(R (R (R Z5124 u20 20) u84 84) u96 96),Z7525,(R Z916 u84 84)⟩,⟨(R Z1839 u40 40),(R Z5639 u96 96),(R Z1839 u40 40),(R Z1839 u40 40)⟩,⟨(R (R Z2715 u84 84) u100 100),Z6306,(R (R Z2715 u84 84) u100 100),(R (R Z2715 u84 84) u100 100)⟩⟩,⟨⟨Z268,Z4291,Z7079,Z268⟩,⟨(R u7 Z1145 7),Z5227,Z7733,(R u7 Z1145 7)⟩,⟨(R u121 Z2128 121),Z5772,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z2949 121),Z6504,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u76 Z478 76),(R (R Z4919 u20 20) u84 84),(R (R Z7211 u11 11) u75 75),(R u76 Z478 76)⟩,⟨(R Z1364 u11 11),Z5399,(R Z1364 u11 11),(R Z1364 u11 11)⟩,⟨(R (R Z2319 u46 46) u61 61),Z5972,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨(R u64 (R u62 Z3266 62) 64),(R (R Z6714 u11 11) u75 75),(R u64 (R u62 Z3266 62) 64),(R u64 (R u62 Z3266 62) 64)⟩⟩,⟨⟨Z700,Z5042,Z7321,Z700⟩,⟨(R (R Z1604 u96 96) u127 127),(R (R Z5520 u96 96) u127 127),(R (R Z1604 u96 96) u127 127),(R (R Z1604 u96 96) u127 127)⟩,⟨(R u57 Z2518 57),Z6132,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3547,Z6840,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3840,Z6999,(R u65 Z33 65)⟩,⟨Z1044,(R (R Z5146 u20 20) u84 84),Z7555,Z1044⟩,⟨(R Z1920 u103 103),(R Z5659 u100 100),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u126 Z2800 126),Z6348,(R u126 Z2800 126),(R u126 Z2800 126)⟩⟩,⟨⟨(R u7 Z306 7),(R Z4434 u96 96),Z7128,(R u7 Z306 7)⟩,⟨Z1197,Z5262,Z7763,Z1197⟩,⟨Z2185,Z5800,Z2185,Z2185⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6562,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u76 Z590 76),(R Z4951 u127 127),(R (R Z7231 u11 11) u75 75),(R u76 Z590 76)⟩,⟨Z1398,Z5425,Z1398,Z1398⟩,⟨(R u126 Z2377 126),Z6016,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3328,Z6744,Z3328,Z3328⟩⟩,⟨⟨(R u71 Z746 71),(R (R Z5064 u20 20) u84 84),Z7401,(R u71 Z746 71)⟩,⟨(R u65 Z1695 65),Z5570,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R (R Z2586 u54 54) u58 58),(R (R Z6180 u11 11) u75 75),(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,⟨Z3609,Z6865,Z3609,Z3609⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4122 u20 20) u84 84),(R (R Z7037 u11 11) u75 75),(R u65 Z65 65)⟩,⟨Z1074,(R (R Z5165 u20 20) u84 84),Z7612,Z1074⟩,⟨(R u104 Z1961 104),(R Z5689 u100 100),(R u104 Z1961 104),(R u104 Z1961 104)⟩,⟨Z2830,Z6392,Z2830,Z2830⟩⟩,⟨⟨(R u7 Z336 7),Z4575,Z7156,(R u7 Z336 7)⟩,⟨(R u57 Z1248 57),(R Z5312 u127 127),Z7792,(R u57 Z1248 57)⟩,⟨(R Z2237 u75 75),(R Z5834 u127 127),(R Z2237 u75 75),(R Z2237 u75 75)⟩,⟨(R Z3069 u127 127),Z6616,(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨Z625,(R Z4983 u96 96),(R (R Z7258 u11 11) u75 75),Z625⟩,⟨Z1478,(R (R Z5453 u100 100) u127 127),Z1478,Z1478⟩,⟨Z2408,Z6054,Z2408,Z2408⟩,⟨Z3385,(R (R Z6763 u11 11) u75 75),Z3385,Z3385⟩⟩,⟨⟨(R u76 Z797 76),(R (R Z5082 u20 20) u84 84),Z7450,(R u76 Z797 76)⟩,⟨Z1755,(R (R (R Z5597 u96 96) u100 100) u127 127),Z1755,Z1755⟩,⟨Z2632,(R (R Z6212 u11 11) u75 75),Z2632,Z2632⟩,⟨Z3668,Z6897,Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),(R (R Z4170 u20 20) u84 84),Z7056,(R Z163 u12 12)⟩,⟨Z1114,(R (R Z5185 u20 20) u84 84),Z7658,Z1114⟩,⟨(R u104 (R (R Z2077 u100 100) u103 103) 104),(R Z5737 u127 127),(R u104 (R (R Z2077 u100 100) u103 103) 104),(R u104 (R (R Z2077 u100 100) u103 103) 104)⟩,⟨Z2878,Z6450,Z2878,Z2878⟩⟩,⟨⟨(R u1 Z392 1),(R Z4707 u127 127),(R (R Z7188 u11 11) u75 75),(R u1 Z392 1)⟩,⟨Z1315,(R Z5350 u96 96),Z7838,Z1315⟩,⟨(R Z2268 u12 12),(R Z5861 u127 127),(R Z2268 u12 12),(R Z2268 u12 12)⟩,⟨(R u126 Z3197 126),Z6660,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨Z657,Z5012,(R (R Z7280 u11 11) u75 75),Z657⟩,⟨(R Z1547 u96 96),(R Z5502 u127 127),(R Z1547 u96 96),(R Z1547 u96 96)⟩,⟨(R (R Z2452 u103 103) u127 127),Z6096,(R (R Z2452 u103 103) u127 127),(R (R Z2452 u103 103) u127 127)⟩,⟨Z3470,Z6796,Z3470,Z3470⟩⟩,⟨⟨Z864,(R (R (R Z5102 u20 20) u84 84) u96 96),Z7488,Z864⟩,⟨Z1791,(R Z5620 u96 96),Z1791,Z1791⟩,⟨Z2664,Z6260,Z2664,Z2664⟩,⟨Z3732,Z6924,Z3732,Z3732⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3801,Z6973,(R u65 Z21 65)⟩,⟨(R Z942 u20 20),(R (R (R Z5128 u20 20) u84 84) u100 100),Z7531,(R Z942 u20 20)⟩,⟨Z1879,(R Z5643 u96 96),Z1879,Z1879⟩,⟨Z2719,Z6316,Z2719,Z2719⟩⟩,⟨⟨Z272,(R Z4318 u96 96),Z7092,Z272⟩,⟨(R u71 Z1158 71),(R Z5236 u96 96),Z7739,(R u71 Z1158 71)⟩,⟨Z2145,(R Z5782 u127 127),Z2145,Z2145⟩,⟨(R u121 Z2953 121),Z6512,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u76 Z482 76),(R Z4925 u100 100),(R (R Z7216 u11 11) u75 75),(R u76 Z482 76)⟩,⟨Z1372,(R Z5407 u127 127),Z1372,Z1372⟩,⟨Z2326,Z5984,Z2326,Z2326⟩,⟨(R u64 (R u62 Z3276 62) 64),Z6719,(R u64 (R u62 Z3276 62) 64),(R u64 (R u62 Z3276 62) 64)⟩⟩,⟨⟨Z704,Z5047,Z7347,Z704⟩,⟨Z1614,(R Z5530 u100 100),Z1614,Z1614⟩,⟨(R u121 Z2542 121),Z6144,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3566,Z6846,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3868,Z7005,(R u1 Z37 1)⟩,⟨Z1050,(R (R Z5150 u20 20) u84 84),Z7571,Z1050⟩,⟨Z1924,(R Z5666 u100 100),Z1924,Z1924⟩,⟨(R u126 Z2809 126),Z6356,(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4458 u96 96),Z7136,(R u71 Z318 71)⟩,⟨(R Z1207 u20 20),(R Z5276 u127 127),Z7768,(R Z1207 u20 20)⟩,⟨Z2189,(R Z5815 u127 127),Z2189,Z2189⟩,⟨Z3018,Z6576,Z3018,Z3018⟩⟩,⟨⟨(R u76 (R Z594 u75 75) 76),(R Z4965 u127 127),(R (R Z7240 u11 11) u75 75),(R u76 (R Z594 u75 75) 76)⟩,⟨(R u76 Z1430 76),(R Z5430 u127 127),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R u126 Z2386 126),Z6028,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3352,(R (R Z6750 u11 11) u75 75),Z3352,Z3352⟩⟩,⟨⟨Z761,(R (R Z5069 u20 20) u84 84),Z7407,Z761⟩,⟨(R u65 Z1703 65),(R Z5580 u127 127),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2598,(R (R Z6188 u11 11) u75 75),Z2598,Z2598⟩,⟨Z3632,Z6871,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4128 u20 20) u84 84),(R (R Z7041 u11 11) u75 75),(R u65 Z69 65)⟩,⟨Z1079,(R (R Z5172 u20 20) u84 84),Z7621,Z1079⟩,⟨(R u104 Z1966 104),(R Z5696 u100 100),(R u104 Z1966 104),(R u104 Z1966 104)⟩,⟨Z2839,Z6404,Z2839,Z2839⟩⟩,⟨⟨(R u7 Z342 7),Z4614,Z7167,(R u7 Z342 7)⟩,⟨(R u121 Z1274 121),Z5320,Z7799,(R u121 Z1274 121)⟩,⟨(R Z2241 u75 75),Z5839,(R Z2241 u75 75),(R Z2241 u75 75)⟩,⟨Z3105,Z6624,Z3105,Z3105⟩⟩,⟨⟨Z632,(R Z4988 u96 96),(R (R Z7265 u11 11) u75 75),Z632⟩,⟨Z1490,Z5459,Z1490,Z1490⟩,⟨Z2418,Z6062,Z2418,Z2418⟩,⟨Z3415,Z6772,Z3415,Z3415⟩⟩,⟨⟨(R u1 Z817 1),(R (R Z5086 u20 20) u84 84),Z7459,(R u1 Z817 1)⟩,⟨(R Z1759 u100 100),(R Z5602 u96 96),(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨Z2645,(R (R Z6226 u11 11) u75 75),Z2645,Z2645⟩,⟨Z3675,(R (R Z6904 u11 11) u75 75),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u76 Z178 76),(R (R (R Z4186 u20 20) u84 84) u127 127),Z7060,(R u76 Z178 76)⟩,⟨Z1124,(R (R (R Z5189 u20 20) u84 84) u127 127),Z7696,Z1124⟩,⟨Z2083,(R Z5742 u127 127),Z2083,Z2083⟩,⟨(R u104 Z2910 104),Z6462,(R u104 Z2910 104),(R u104 Z2910 104)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4727 u127 127),(R (R Z7193 u11 11) u75 75),(R u65 Z430 65)⟩,⟨Z1326,(R Z5361 u100 100),Z7852,Z1326⟩,⟨Z2274,Z5869,Z2274,Z2274⟩,⟨(R u126 Z3205 126),Z6668,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z5022,(R (R Z7290 u11 11) u75 75),(R (R Z677 u30 30) u46 46)⟩,⟨Z1560,(R Z5508 u127 127),Z1560,Z1560⟩,⟨(R u64 Z2464 64),(R (R Z6104 u11 11) u75 75),(R u64 Z2464 64),(R u64 Z2464 64)⟩,⟨Z3498,Z6804,Z3498,Z3498⟩⟩,⟨⟨Z895,(R (R Z5110 u20 20) u84 84),Z7503,Z895⟩,⟨(R (R Z1816 u100 100) u103 103),(R Z5625 u96 96),(R (R Z1816 u100 100) u103 103),(R (R Z1816 u100 100) u103 103)⟩,⟨Z2669,Z6268,Z2669,Z2669⟩,⟨Z3739,Z6936,Z3739,Z3739⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3809,Z6980,(R u65 Z25 65)⟩,⟨Z961,(R (R (R Z5134 u20 20) u84 84) u100 100),Z7542,Z961⟩,⟨Z1894,(R Z5647 u96 96),Z1894,Z1894⟩,⟨(R (R Z2744 u54 54) u61 61),Z6326,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨Z294,(R Z4371 u96 96),Z7103,Z294⟩,⟨(R u71 Z1167 71),(R Z5243 u96 96),Z7745,(R u71 Z1167 71)⟩,⟨(R (R Z2161 u46 46) u58 58),(R Z5788 u127 127),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R u121 Z2957 121),Z6532,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z491,Z4932,(R (R Z7220 u11 11) u75 75),Z491⟩,⟨(R Z1388 u75 75),(R Z5416 u127 127),(R Z1388 u75 75),(R Z1388 u75 75)⟩,⟨Z2334,Z5992,Z2334,Z2334⟩,⟨(R u64 (R u62 Z3280 62) 64),Z6725,(R u64 (R u62 Z3280 62) 64),(R u64 (R u62 Z3280 62) 64)⟩⟩,⟨⟨(R u7 Z714 7),Z5054,Z7360,(R u7 Z714 7)⟩,⟨(R u64 Z1625 64),(R Z5541 u127 127),(R u64 Z1625 64),(R u64 Z1625 64)⟩,⟨(R u121 Z2550 121),Z6162,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3572,Z6850,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3947,Z7012,(R u1 Z41 1)⟩,⟨Z1056,(R (R (R Z5156 u20 20) u84 84) u127 127),Z7590,Z1056⟩,⟨(R (R (R Z1950 u40 40) u46 46) u54 54),(R (R Z5671 u100 100) u127 127),(R (R (R Z1950 u40 40) u46 46) u54 54),(R (R (R Z1950 u40 40) u46 46) u54 54)⟩,⟨(R u126 Z2816 126),Z6368,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u71 Z324 71),(R (R Z4466 u96 96) u127 127),Z7143,(R u71 Z324 71)⟩,⟨(R (R Z1230 u84 84) u96 96),Z5296,Z7775,(R (R Z1230 u84 84) u96 96)⟩,⟨(R Z2215 u11 11),Z5820,(R Z2215 u11 11),(R Z2215 u11 11)⟩,⟨(R u57 Z3033 57),Z6594,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u76 Z598 76),Z4969,(R (R Z7246 u11 11) u75 75),(R u76 Z598 76)⟩,⟨Z1461,(R Z5435 u96 96),Z1461,Z1461⟩,⟨(R u126 Z2393 126),(R (R Z6036 u11 11) u75 75),(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3359,(R (R Z6754 u11 11) u75 75),Z3359,Z3359⟩⟩,⟨⟨(R Z779 u12 12),(R (R Z5073 u20 20) u84 84),Z7420,(R Z779 u12 12)⟩,⟨Z1723,(R (R Z5587 u96 96) u100 100),Z1723,Z1723⟩,⟨Z2608,(R (R Z6196 u11 11) u75 75),Z2608,Z2608⟩,⟨Z3649,Z6881,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R (R Z4139 u20 20) u84 84) u96 96),(R (R Z7045 u11 11) u75 75),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1103,(R (R (R Z5177 u20 20) u84 84) u127 127),Z7634,Z1103⟩,⟨(R u7 Z1993 7),(R (R Z5707 u100 100) u127 127),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2852,Z6422,Z2852,Z2852⟩⟩,⟨⟨(R u104 (R u71 Z364 71) 104),(R Z4646 u127 127),(R (R Z7173 u11 11) u75 75),(R u104 (R u71 Z364 71) 104)⟩,⟨(R u121 Z1280 121),(R (R Z5340 u96 96) u100 100),Z7812,(R u121 Z1280 121)⟩,⟨Z2245,Z5848,Z2245,Z2245⟩,⟨(R Z3118 u128 128),Z6638,(R Z3118 u128 128),(R Z3118 u128 128)⟩⟩,⟨⟨Z646,(R Z4994 u100 100),(R (R Z7270 u11 11) u75 75),Z646⟩,⟨Z1498,(R Z5480 u127 127),Z1498,Z1498⟩,⟨Z2426,Z6074,Z2426,Z2426⟩,⟨Z3446,Z6782,Z3446,Z3446⟩⟩,⟨⟨(R u65 Z845 65),(R (R (R Z5090 u20 20) u84 84) u100 100),Z7466,(R u65 Z845 65)⟩,⟨Z1763,(R Z5610 u96 96),Z1763,Z1763⟩,⟨Z2651,Z6234,Z2651,Z2651⟩,⟨Z3708,(R (R Z6911 u11 11) u75 75),Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4200,Z7068,(R u7 (R u1 Z206 1) 7)⟩,⟨Z1128,(R Z5195 u96 96),Z7701,Z1128⟩,⟨(R u121 Z2112 121),Z5754,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z2917,Z6480,Z2917,Z2917⟩⟩,⟨⟨(R Z461 u12 12),(R (R Z4906 u20 20) u84 84),(R (R Z7199 u11 11) u75 75),(R Z461 u12 12)⟩,⟨Z1337,Z5375,Z1337,Z1337⟩,⟨(R u76 Z2281 76),Z5954,(R u76 Z2281 76),(R u76 Z2281 76)⟩,⟨(R u126 Z3209 126),Z6692,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨Z684,Z5032,Z7297,Z684⟩,⟨Z1578,(R Z5512 u96 96),Z1578,Z1578⟩,⟨(R u104 Z2489 104),Z6112,(R u104 Z2489 104),(R u104 Z2489 104)⟩,⟨Z3519,Z6818,Z3519,Z3519⟩⟩,⟨⟨Z908,(R (R (R Z5116 u20 20) u84 84) u96 96),Z7514,Z908⟩,⟨Z1822,(R (R Z5631 u96 96) u127 127),Z1822,Z1822⟩,⟨Z2678,Z6286,Z2678,Z2678⟩,⟨Z3754,Z6940,Z3754,Z3754⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36367 ok36367)
