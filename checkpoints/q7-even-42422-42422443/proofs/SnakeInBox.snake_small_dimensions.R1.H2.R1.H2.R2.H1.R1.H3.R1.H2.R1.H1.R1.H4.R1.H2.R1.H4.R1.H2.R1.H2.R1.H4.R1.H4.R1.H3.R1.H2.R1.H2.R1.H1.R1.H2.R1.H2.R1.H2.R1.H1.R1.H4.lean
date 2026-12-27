import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1
import Mathlib
namespace Q7.Orbit033355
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
def fstPort (b : Bool) : Nat := if b then 0 else 62
def sndPort (b : Bool) : Nat := if b then 48 else 14
def common (b : Bool) : List Nat := if b then [16,32] else [30,46]
def exclL (b : Bool) : List Nat := if b then [1,2,4,8] else [54,58,60,63]
def exclR (b : Bool) : List Nat := if b then [49,50,52,56] else [6,10,12,15]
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
    (degree : ∀ p ∈ [0,62,14,48], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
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
end Q7.Orbit033355
namespace Q7.Orbit033355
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

end Q7.Orbit033355
namespace Cert033355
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
end Cert033355
namespace Cert033355
open Q7.Orbit033355
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,62,14,48]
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
  if b then [7,11,13,19,21,22,25,26,28,31,35,37,38,41,42,44,47,55,59,61]
  else [3,5,9,17,18,20,23,24,27,29,33,34,36,39,40,43,45,51,53,57]
def which (s t x : Nat) := if x = 16 ∨ x = 30 then s else t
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
end Cert033355
namespace Q7.Orbit033355
open Cert033355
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
end Q7.Orbit033355
namespace Q7.Orbit033355
open Cert033355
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
end Q7.Orbit033355
namespace Q7.Orbit033355
open Cert033355
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 62 14 48 = [0,3,3,3,5,5] := by decide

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
end Q7.Orbit033355
namespace Q7.Orbit033355
open Cert033355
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0,62,14,48]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))
end Q7.Orbit033355
open Q7.Orbit033355 Cert033355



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
private def s11278 : Store4 := (node (node (node (node (node (lf 90117) (lf 7047094341) (lf 7600833256674315042832) (lf 91264834207782)) (node (lf 11745239183) (lf 16577798375) (lf 92367298920488) (lf 11745239183)) (node (lf 2214797329) (lf 16577880243) (lf 97859890610184) (lf 2214797329)) (node (lf 26941189365801) (lf 3391803) (lf 909804095912099852) (lf 26941189365801))) (node (node (lf 2483101701) (lf 129755929673868) (lf 79173159387152) (lf 1044928579018293290)) (node (lf 5570453523) (lf 128108541542568) (lf 837765196256067630) (lf 5570453523)) (node (lf 26940786663461) (lf 8389615707) (lf 107756703318024) (lf 26940786663461)) (node (lf 1089971177395601554) (lf 3244397) (lf 81369229557780) (lf 1089971177395601554))) (node (node (lf 13355901063) (lf 1630359) (lf 94566321848344) (lf 891820483728162884)) (node (lf 3691192343) (lf 13429788193594314407980) (lf 1080966173472718906) (lf 3691192343)) (node (lf 102815948431499) (lf 3219847) (lf 111056043720712) (lf 102815948431499)) (node (lf 1491112) (lf 3383707) (lf 8560235087493820203028) (lf 1491112))) (node (node (lf 13624500363) (lf 1990891) (lf 95665565057052) (lf 13624500363)) (node (lf 102264984453258) (lf 16040943791) (lf 76971182751752) (lf 102264984453258)) (node (lf 11611234445) (lf 3359007) (lf 8707610877302113878028) (lf 11611234445)) (node (lf 614467) (lf 837748699420622864) (lf 129749620228132) (lf 614467)))) (node (node (node (lf 1106053) (lf 1663051) (lf 774698309066784784) (lf 882798990016774186)) (node (lf 13892968591) (lf 16040911015) (lf 6715398563727063498796) (lf 13892968591)) (node (lf 1368227) (lf 1126035163082014898) (lf 127550328438792) (lf 1368227)) (node (lf 62125695688745) (lf 3547567) (lf 8707908114877520871436) (lf 62125695688745))) (node (node (lf 4630618117) (lf 130855776895118) (lf 1080943083728535568) (lf 107757508788272)) (node (lf 14161436819) (lf 7315742795) (lf 95665565368366) (lf 14161436819)) (node (lf 57727649128487) (lf 138004951548090) (lf 127550328537096) (lf 57727649128487)) (node (lf 417813) (lf 3252619) (lf 7231925398996240449556) (lf 417813))) (node (node (lf 2751602697) (lf 778319) (lf 1080963973643681816) (lf 1044942872669454404)) (node (lf 12282159239) (lf 16175177957) (lf 131949449314388) (lf 12282159239)) (node (lf 8633913991695749628042) (lf 3293453) (lf 666609713080860684) (lf 8633913991695749628042)) (node (lf 12550824107) (lf 10939727956) (lf 1044926379994693668) (lf 12550824107))) (node (node (lf 9887652990688889487364) (lf 893029) (lf 8053751836) (lf 9887652990688889487364)) (node (lf 1279039888305586188) (lf 1974385) (lf 81367081844744) (lf 1279039888305586188)) (node (lf 1433647) (lf 3195173) (lf 765688907835981836) (lf 1433647)) (node (lf 1663171) (lf 79172890460176) (lf 1062947375842476068) (lf 1663171)))) (node (node (node (lf 1204359) (lf 1053955576127045770) (lf 819734305072136208) (lf 1062942977795948586)) (node (lf 26939175837705) (lf 8121098345) (lf 94566053740588) (lf 26939175837705)) (node (lf 88255274378863047984037892) (lf 991317) (lf 91264834125832) (lf 88255274378863047984037892)) (node (lf 62125695672337) (lf 3162451) (lf 81369229459476) (lf 62125695672337))) (node (node (lf 10000375941) (lf 12470512450370236071954) (lf 8053293080) (lf 909835981346619440)) (node (lf 46731190542357) (lf 16846266603) (lf 95665834098734) (lf 46731190542357)) (node (lf 57727112224777) (lf 115457138689183988937637950) (lf 891820483057057800) (lf 57727112224777)) (node (lf 11437512784544503480342) (lf 3449251) (lf 7305793440084505690132) (lf 11437512784544503480342))) (node (node (lf 5033271307) (lf 106994141370981130044981282) (lf 8322187288) (lf 1044943972181082182)) (node (lf 1261021641035644936) (lf 1957999) (lf 666609712007053320) (lf 1261021641035644936)) (node (lf 59926672416811) (lf 3408153) (lf 765688905285795852) (lf 59926672416811)) (node (lf 16845856939) (lf 13087244372) (lf 93463857414180) (lf 16845856939))) (node (node (lf 9731940485) (lf 827429) (lf 8855211866882985787432) (lf 9731940485)) (node (lf 188431) (lf 62129454063665) (lf 909808493555515400) (lf 188431)) (node (lf 96218744414351) (lf 3162407) (lf 909804095509233676) (lf 96218744414351)) (node (lf 125357547602052) (lf 79173158928400) (lf 1062957271447273508) (lf 125357547602052)))) (node (node (node (lf 1597587) (lf 1941701) (lf 927820696129224720) (lf 891806190077001770)) (node (lf 82209907356971112272592904) (lf 132506789388457) (lf 1080958476622889004) (lf 82209907356971112272592904)) (node (lf 8486285992611741450374) (lf 13798705064518622167094) (lf 891806189405683720) (lf 8486285992611741450374)) (node (lf 3959873587) (lf 3260771) (lf 8707628896098669903892) (lf 3959873587))) (node (node (lf 4764803079) (lf 5704933397) (lf 92367298560024) (lf 115454224498736)) (node (lf 1220754) (lf 15772246187) (lf 1080963974449463350) (lf 1220754)) (node (lf 1400875) (lf 16779231470) (lf 1062957271447273480) (lf 1400875)) (node (lf 12282290327) (lf 3416479) (lf 8560181044298291658772) (lf 12282290327))) (node (node (lf 10403029131) (lf 1876131) (lf 94566053412892) (lf 1062960569982255178)) (node (lf 3959660571) (lf 16175194343) (lf 801717702841434120) (lf 3959660571)) (node (lf 26941055082509) (lf 3391773) (lf 76971182948364) (lf 26941055082509)) (node (lf 516155) (lf 756683904919994384) (lf 107756703318052) (lf 516155))) (node (node (lf 5301739535) (lf 15906676933) (lf 783718702192640040) (lf 5301739535)) (node (lf 1237135) (lf 132507124990184) (lf 1062930883167813640) (lf 1237135)) (node (lf 96218677297294) (lf 3359031) (lf 8707664920497642422284) (lf 96218677297294)) (node (lf 4765294601) (lf 756683910288834576) (lf 111056043720740) (lf 4765294601))))) (node (node (node (node (lf 286725) (lf 5436383241) (lf 774698306382430224) (lf 1044926379994775590)) (node (lf 13892722831) (lf 15638257863) (lf 1080956277599633448) (lf 13892722831)) (node (lf 303139) (lf 16846315731) (lf 107756703219720) (lf 303139)) (node (lf 26941189365777) (lf 3440955) (lf 945832893065330700) (lf 26941189365777))) (node (node (lf 4630585349) (lf 44535523139655) (lf 79172891000848) (lf 1062942977796210730)) (node (lf 12013707411) (lf 131957033582760) (lf 837765196524503086) (lf 12013707411)) (node (lf 22542605918217) (lf 8389615675) (lf 108856349163528) (lf 22542605918217)) (node (lf 1089973376418857106) (lf 3342701) (lf 945837291111579668) (lf 1089973376418857106))) (node (node (lf 13356032135) (lf 135254024700054) (lf 819750793317302296) (lf 8560181070686570725444)) (node (lf 3691175943) (lf 13429788191944845590572) (lf 113257751412814) (lf 3691175943)) (node (lf 8633913991695816810658) (lf 3293443) (lf 127550328799240) (lf 8633913991695816810658)) (node (lf 1531963) (lf 3408255) (lf 8707908119275567382548) (lf 1531963))) (node (node (lf 1155085) (lf 8929278100447367282850) (lf 100061195714588) (lf 1155085)) (node (lf 10477894764999764770828) (lf 16040911023) (lf 1044912086343319560) (lf 10477894764999764770828)) (node (lf 15906218155) (lf 3440927) (lf 765688905688498188) (lf 15906218155)) (node (lf 680003) (lf 927820693310210064) (lf 882803388063301668) (lf 680003)))) (node (node (node (lf 1138821) (lf 58829979639883) (lf 8855220860888101011472) (lf 891806189405732906)) (node (lf 7600842263877932630150) (lf 16577781927) (lf 8855220876281263800364) (lf 7600842263877932630150)) (node (lf 1400995) (lf 1024115) (lf 129749620129800) (lf 1400995)) (node (lf 62125695688721) (lf 3227973) (lf 765693303332306964) (lf 62125695688721))) (node (node (lf 2483200005) (lf 7583965263) (lf 79173159682064) (lf 945863679390810160)) (node (lf 1220629) (lf 7315742763) (lf 95665833803822) (lf 1220629)) (node (lf 57727112241161) (lf 1711438235534573676) (lf 129749620228104) (lf 57727112241161)) (node (lf 303125) (lf 3277175) (lf 801722102901522452) (lf 303125))) (node (node (lf 2751668233) (lf 876645) (lf 1080966172666970136) (lf 1062957271447371844)) (node (lf 1499287) (lf 132507057823917) (lf 131949717749844) (lf 1499287)) (node (lf 1417261) (lf 3326221) (lf 6567707499954620760076) (lf 1417261)) (node (lf 12550824091) (lf 8053751875) (lf 93461709930532) (lf 12550824091))) (node (node (lf 9887652997286160605194) (lf 7315693637) (lf 8322187292) (lf 9887652997286160605194)) (node (lf 270359) (lf 62129722695729) (lf 801722100888010760) (lf 270359)) (node (lf 26941189349415) (lf 3227941) (lf 8560054939110678544396) (lf 26941189349415)) (node (lf 1728707) (lf 79173158895632) (lf 891820483057057828) (lf 1728707)))) (node (node (node (lf 1204363) (lf 1663173) (lf 819734305340571664) (lf 7305793452179133595690)) (node (lf 44531361882121) (lf 7584161833) (lf 94566322176044) (lf 44531361882121)) (node (lf 1368103) (lf 1024085) (lf 1044926379994693640) (lf 1368103)) (node (lf 62125695639569) (lf 3490139) (lf 1044916484390027284) (lf 62125695639569))) (node (node (lf 13221601413) (lf 16309182611) (lf 8321728536) (lf 108857020432432)) (node (lf 5704458261) (lf 15906726059) (lf 100063611879478) (lf 5704458261)) (node (lf 57727649128457) (lf 2056439) (lf 107757508788232) (lf 57727649128457)) (node (lf 12282388647) (lf 3506553) (lf 882786896194338836) (lf 12282388647))) (node (node (lf 5033385995) (lf 1892581) (lf 131949449314328) (lf 1062958370958999622)) (node (lf 1261025489527685128) (lf 7584211023) (lf 76968229961736) (lf 1261025489527685128)) (node (lf 24741897609229) (lf 3424537) (lf 76969035464716) (lf 24741897609229)) (node (lf 1126002723126591642) (lf 10939760760) (lf 1044928579017981988) (lf 1126002723126591642))) (node (node (lf 11611021453) (lf 6778560549) (lf 774711502937882664) (lf 11611021453)) (node (lf 778263) (lf 70926083956785) (lf 81369229328392) (lf 778263)) (node (lf 131403384971431) (lf 3162411) (lf 76971183046668) (lf 131403384971431)) (node (lf 1035941177349128326) (lf 6346436645261274316816) (lf 108857020432420) (lf 1035941177349128326)))) (node (node (node (lf 7158066364012550996100) (lf 1613965) (lf 927820696397660176) (lf 8560181056392919564330)) (node (lf 9731948684) (lf 131957033582820) (lf 94566322470956) (lf 9731948684)) (node (lf 8486322021408760414342) (lf 2023667) (lf 909820588183601160) (lf 8486322021408760414342)) (node (lf 133603213598867) (lf 3309923) (lf 801722100888240148) (lf 133603213598867))) (node (node (lf 11208351879) (lf 5704818709) (lf 783720896249823256) (lf 127550328799280)) (node (lf 10000416900) (lf 1941613) (lf 100063880609846) (lf 10000416900)) (node (lf 58827831894059) (lf 8658067577) (lf 108857020432392) (lf 58827831894059)) (node (lf 16577388711) (lf 3506557) (lf 909808493958610964) (lf 16577388711))) (node (node (lf 11476770955) (lf 1925351) (lf 94566321848348) (lf 1062977062656868432)) (node (lf 6107144219) (lf 16175194319) (lf 882782497342062600) (lf 6107144219)) (node (lf 59926672416805) (lf 3440925) (lf 1044912086343516172) (lf 59926672416805)) (node (lf 516151) (lf 774698303697911824) (lf 108856349163556) (lf 516151))) (node (node (lf 5301985295) (lf 7986798631) (lf 783718702461075496) (lf 5301985295)) (node (lf 10335993998) (lf 16175186156) (lf 91262015537160) (lf 10335993998)) (node (lf 130853629149350) (lf 3408183) (lf 882782498147827724) (lf 130853629149350)) (node (lf 7047094343) (lf 756683910557270032) (lf 127550328799268) (lf 7047094343))))) (node (node (node (node (lf 548869) (lf 7046995977) (lf 8855211853688846254096) (lf 882796791798988838)) (node (lf 11745222795) (lf 15638257831) (lf 1080956277868068904) (lf 11745222795)) (node (lf 319523) (lf 16846315699) (lf 108856349065224) (lf 319523)) (node (lf 62125695688749) (lf 3506491) (lf 1044912086343876620) (lf 62125695688749))) (node (node (lf 1409392645) (lf 131405532717255) (lf 79173159436304) (lf 97861903990832)) (node (lf 12013723795) (lf 131957033566376) (lf 927837188803641390) (lf 12013723795)) (node (lf 57727112241189) (lf 8255135803) (lf 111055640854536) (lf 57727112241189)) (node (lf 3422855189) (lf 3285391) (lf 1044916484390125588) (lf 3422855189))) (node (node (lf 22541666230281) (lf 12765696389844702937114) (lf 95665565057048) (lf 8707755023276515573828)) (node (lf 12282159251) (lf 13429788193594314358828) (lf 1080977168320561230) (lf 12282159251)) (node (lf 8633859947400709554314) (lf 3178765) (lf 129749620490248) (lf 8633859947400709554314)) (node (lf 11585104751532957909018) (lf 3441023) (lf 91262686642212) (lf 11585104751532957909018))) (node (node (lf 15944059559941) (lf 1876069) (lf 1080966172666970140) (lf 15944059559941)) (node (lf 1279039888305635348) (lf 16040714415) (lf 1062926485121237000) (lf 1279039888305635348)) (node (lf 130303739125901) (lf 3490079) (lf 7231889365801174908940) (lf 130303739125901)) (node (lf 1614019) (lf 79170474541072) (lf 97861903990820) (lf 1614019)))) (node (node (node (lf 1204357) (lf 50033081278475) (lf 783705508053106704) (lf 93463857463338)) (node (lf 26939175854093) (lf 15503777959) (lf 783720901215895596) (lf 26939175854093)) (node (lf 1466531) (lf 8389599317) (lf 91262686642184) (lf 1466531)) (node (lf 26941055115281) (lf 3293509) (lf 81367081975828) (lf 26941055115281))) (node (node (lf 4630683653) (lf 5436465169) (lf 95660598853656) (lf 1044942872669356080)) (node (lf 1946329107) (lf 7181262891) (lf 1080959576134516782) (lf 1946329107)) (node (lf 26940786647049) (lf 1007711) (lf 97861903990792) (lf 26940786647049)) (node (lf 30239992635415) (lf 3375481) (lf 8560090972305744085012) (lf 30239992635415))) (node (node (lf 1138699) (lf 876647) (lf 102262634922008) (lf 8560235113882099269700)) (node (lf 10330320810210796666888) (lf 16175177901) (lf 131949717815408) (lf 10330320810210796666888)) (node (lf 26941055131685) (lf 3408145) (lf 666609716033650700) (lf 26941055131685)) (node (lf 16845856947) (lf 13087211604) (lf 882798990016725028) (lf 16845856947))) (node (node (lf 9887652997286160605188) (lf 7315693605) (lf 131949717749788) (lf 9887652997286160605188)) (node (lf 221199) (lf 70926084186161) (lf 882786895388639240) (lf 221199)) (node (lf 91277957943850287122169870) (lf 3309861) (lf 8707628891700623392780) (lf 91277957943850287122169870)) (node (lf 1613893) (lf 79170474573840) (lf 107757508788260) (lf 1613893)))) (node (node (node (lf 1597579) (lf 13624713357) (lf 837748701165731856) (lf 882798990822244394)) (node (lf 44533509398541) (lf 108807751488355205487820840) (lf 94566053789740) (lf 44533509398541)) (node (lf 88859811084653856798556166) (lf 8121147447) (lf 93461709930504) (lf 88859811084653856798556166)) (node (lf 11215841098488869093392) (lf 3318163) (lf 1062930883167944724) (lf 11215841098488869093392))) (node (node (lf 13221666949) (lf 133055068520594) (lf 774711497837576216) (lf 1062958370958917680)) (node (lf 5704491029) (lf 16040943787) (lf 100063880314934) (lf 5704491029)) (node (lf 15637749927) (lf 2056431) (lf 945863679390810120) (lf 15637749927)) (node (lf 12282388631) (lf 3187075) (lf 8560172037099036901396) (lf 12282388631))) (node (node (lf 5033517067) (lf 1925349) (lf 131949717749784) (lf 8707908146763358076998)) (node (lf 1261025489527668744) (lf 7584210991) (lf 765688905285599240) (lf 1261025489527668744)) (node (lf 59926403964965) (lf 3490073) (lf 882782497342259212) (lf 59926403964965)) (node (lf 1532077) (lf 13087244408) (lf 1062942977795899428) (lf 1532077))) (node (node (lf 774698310208405636) (lf 15906709733) (lf 774711503206318120) (lf 774698310208405636)) (node (lf 86441664369572614215221262) (lf 111225898279995991999184976) (lf 945837291111350280) (lf 86441664369572614215221262)) (node (lf 131403384971407) (lf 3359023) (lf 1062926485121531916) (lf 131403384971407)) (node (lf 5436399685) (lf 6420223621556246741008) (lf 1044943972181000228) (lf 5436399685)))) (node (node (node (lf 872488965) (lf 15906414733) (lf 1080943082922999824) (lf 909820588586516522)) (node (lf 1187982) (lf 1080992019110461608) (lf 819750797746552878) (lf 1187982)) (node (lf 8486322024707295297670) (lf 2023607) (lf 93463857414152) (lf 8486322024707295297670)) (node (lf 837769598262853778) (lf 3211625) (lf 882786895388868628) (lf 837769598262853778))) (node (node (lf 13355835527) (lf 1728711) (lf 819749693805658136) (lf 129749620490288)) (node (lf 10000416900) (lf 68727060930605) (lf 102262635135034) (lf 10000416900)) (node (lf 90068884532267570048622626) (lf 8658067569) (lf 1044943972181000200) (lf 90068884532267570048622626)) (node (lf 1107986125593821334) (lf 3539325) (lf 1044916484390387732) (lf 1107986125593821334))) (node (node (lf 11476787339) (lf 1990887) (lf 927837185984806940) (lf 11476787339)) (node (lf 6107389979) (lf 16175194287) (lf 891789696731021320) (lf 6107389979)) (node (lf 59926672416781) (lf 3490077) (lf 1062926485121433612) (lf 59926672416781)) (node (lf 516143) (lf 783705503086870544) (lf 5369102372) (lf 516143))) (node (node (lf 9731956875) (lf 6912794663) (lf 8855364989270316662824) (lf 9731956875)) (node (lf 2214830105) (lf 16175186152) (lf 93461307228168) (lf 2214830105)) (node (lf 130853629149326) (lf 3424567) (lf 8707745985290935238668) (lf 130853629149326)) (node (lf 5436399625) (lf 6420241635954756255760) (lf 129749620490276) (lf 5436399625))))) (node (node (node (node (lf 77978150488493595035746308) (lf 7047094281) (lf 774698308798349328) (lf 1062940778772955174)) (node (lf 11745222791) (lf 16040911047) (lf 92367299215400) (lf 11745222791)) (node (lf 352291) (lf 16309182643) (lf 5369004040) (lf 352291)) (node (lf 26941189333009) (lf 3350935) (lf 1062926485121794060) (lf 26941189333009))) (node (node (lf 2483134469) (lf 113813011087502) (lf 1080943083460100112) (lf 891820483057057840)) (node (lf 12013756563) (lf 1925227) (lf 927837189072076846) (lf 12013756563)) (node (lf 26940786663433) (lf 16846315707) (lf 5369102344) (lf 26940786663433)) (node (lf 417829) (lf 3441009) (lf 1062930883168043028) (lf 417829))) (node (node (lf 1677860873) (lf 778331) (lf 95665833492504) (lf 909834882237677636)) (node (lf 1237139) (lf 16175177963) (lf 8053801044) (lf 1237139)) (node (lf 8633913990596238000266) (lf 3244301) (lf 1062977062656868360) (lf 8633913990596238000266)) (node (lf 11585104751532957843482) (lf 8053751843) (lf 91264834125860) (lf 11585104751532957843482))) (node (node (lf 24740957921293) (lf 7047258149) (lf 131948912214044) (lf 24740957921293)) (node (lf 1279039888305635340) (lf 8855513644349823500462) (lf 81366276538376) (lf 1279039888305635340)) (node (lf 129753983303820) (lf 3178789) (lf 7305676342096147333132) (lf 129753983303820)) (node (lf 1630403) (lf 1080943082922508304) (lf 1044932977064558628) (lf 1630403)))) (node (node (node (lf 1138823) (lf 12175328513094792527882) (lf 783705508321542160) (lf 1044928579018031146)) (node (lf 26939175854089) (lf 1908841) (lf 1080958476085788716) (lf 26939175854089)) (node (lf 3020234789) (lf 1024121) (lf 909818389160312840) (lf 3020234789)) (node (lf 62125695672361) (lf 3162443) (lf 882786895388770324) (lf 62125695672361))) (node (node (lf 4630814725) (lf 7583965201) (lf 131948911755288) (lf 1062957271447273520)) (node (lf 1946361877) (lf 16040960235) (lf 1080959576402952238) (lf 1946361877)) (node (lf 57727649128485) (lf 974943) (lf 1044932977064558600) (lf 57727649128485)) (node (lf 11437512784544503578646) (lf 3424633) (lf 8707664924895688933396) (lf 11437512784544503578646))) (node (node (lf 2885787659) (lf 942183) (lf 8053751832) (lf 8707908145663846449220)) (node (lf 1261025489527685140) (lf 1080994218402152620) (lf 81370235961352) (lf 1261025489527685140)) (node (lf 26941055131661) (lf 3375385) (lf 8707529812508821061644) (lf 26941055131661)) (node (lf 12550758555) (lf 10939760724) (lf 891806189405683748) (lf 12550758555))) (node (node (lf 9731940491) (lf 827461) (lf 6420241649148895789096) (lf 9731940491)) (node (lf 778267) (lf 62129722499121) (lf 891794094777597960) (lf 778267)) (node (lf 91277957943850287122137102) (lf 3326245) (lf 891789696731316236) (lf 91277957943850287122137102)) (node (lf 11953940565910645915652) (lf 79172890492944) (lf 1044942872669356068) (lf 11953940565910645915652)))) (node (node (node (lf 1335443) (lf 1663117) (lf 837748703581650960) (lf 8560172049193664806954)) (node (lf 44533509398537) (lf 132506789404841) (lf 94566322225196) (lf 44533509398537)) (node (lf 96218610196615) (lf 7986798647) (lf 882798990016725000) (lf 96218610196615)) (node (lf 1466419) (lf 3514795) (lf 747678907372978196) (lf 1466419))) (node (node (lf 2617319431) (lf 5704933445) (lf 783718697226534936) (lf 111056043720752)) (node (lf 10000416900) (lf 16846250155) (lf 1080963974181027894) (lf 10000416900)) (node (lf 15570641062) (lf 2023663) (lf 1044942872669356040) (lf 15570641062)) (node (lf 16577388723) (lf 3375485) (lf 891794095449096212) (lf 16577388723))) (node (node (lf 9597722763) (lf 1990885) (lf 8322482200) (lf 1044946171204337738)) (node (lf 1946378259) (lf 16175194347) (lf 76969035268104) (lf 1946378259)) (node (lf 59926403964941) (lf 3375389) (lf 891789696731217932) (lf 59926403964941)) (node (lf 1523884) (lf 79166716444688) (lf 97859890708516) (lf 1523884))) (node (node (lf 3154255887) (lf 15638241477) (lf 8855220874082240544808) (lf 3154255887)) (node (lf 1269903) (lf 132507192107241) (lf 1044916484389896200) (lf 1269903)) (node (lf 131403384938639) (lf 3244337) (lf 801717704855011340) (lf 131403384938639)) (node (lf 7047012421) (lf 8855193839290336739344) (lf 1062958370958917668) (lf 7047012421)))) (node (node (node (lf 1409359877) (lf 1941645) (lf 79172890951696) (lf 945849385739747370)) (node (lf 1187980) (lf 1080992019110461608) (lf 819750798014988334) (lf 1187980)) (node (lf 1384489) (lf 1693423836756623464) (lf 1044928579017981960) (lf 1384489)) (node (lf 1089973376620322978) (lf 3178861) (lf 891794094777827348) (lf 1089973376620322978))) (node (node (lf 11208417415) (lf 1728663) (lf 94566053412888) (lf 1062977062656868400)) (node (lf 1220740) (lf 13429734148749317144620) (lf 102262635184186) (lf 1220740)) (node (lf 90068884478223274941366282) (lf 8658034801) (lf 1062958370958917640) (lf 90068884478223274941366282)) (node (lf 1499305) (lf 3359103) (lf 1062930883168305172) (lf 1499305))) (node (node (lf 11476885643) (lf 1892515) (lf 95663149137948) (lf 11476885643)) (node (lf 12550627475) (lf 16040943823) (lf 909804095508938760) (lf 12550627475)) (node (lf 59926403915789) (lf 3522845) (lf 747674509326467084) (lf 59926403915789)) (node (lf 565315) (lf 819734300642705424) (lf 127550328537124) (lf 565315))) (node (node (lf 9731956871) (lf 16040927463) (lf 92367030485032) (lf 9731956871)) (node (lf 2214830097) (lf 16175169768) (lf 3221520392) (lf 2214830097)) (node (lf 130853629116558) (lf 3359035) (lf 891789697402585100) (lf 130853629116558)) (node (lf 7047012361) (lf 6715389541134645952528) (lf 1062977062656868388) (lf 7047012361))))))
set_option maxRecDepth 524288 in
private def p11278 : Prog := (q (q (ReplayFast.packedGroup 6 0x3ea0fdc35703f60cf40ff832a83f70d5c190853303f614da1abc35b067a0d5c195435b864214c21abc33d040e1902195c32b0c910cf6101833c86a706ac1a3c1a70b550d060d381ab0b590cf610281f90ca10cae10381fd0c850c86190854303ee14ea190c20103ea14f218bc08301f50c2e21880b308d10c1602d81468603016c0a242df8622132a133c26700550b561598146838f00bc0e342d38552091e1358246857b0e040e242a5854a069c0d484e6854b13ac0d5850085470acc0e4814680a3014403441e180a20aa40f042958366046a13dc0270042136a128c2ab057d091e0f7838b057d071e0e3802a848b004c0ce41c7838e0db2119c15f0055083e33082be841b0d9c2e581e084170d0414a42098c22033a0f9c19f033a0974008811c83c7013c03441d9851a010c08e41c7871a07ba0d6c03503e505be1a3836a814302840f1416d84ba079c0b64109821604240bd416d8466090a03ec3050601006e03e807f003504ee06c8323038904e609c822d045e131209cc42704561062069c04701a502ee0a282df017503d602d82b30289039e0a2805d00b6026a047c2a304a60a92046c0d903b203fc04780e3011a0244066c36106a60332047c35b06ae0d4c1a1808f0199039615b814681bb0ea407440d782da039203cc193032211ca03bc07900ee1292061c52b03f218d2003c007062611a2003c0070626107a003c007057101961ca80e2800f001c0ea8313098e1244190813a800f08bc06b80c3001a0c4c263800701ba1682003c19300ca0f2c1e384c308fe001c0df84b281af0c8c19084be818703fc0618313097a036406b813901ca0376057844e818703fc0c5806501ae02b618984a880cb0c4c25e400785a601e4124832301b2076419e80ff033203741c2837f07020e1c1ae80f5076e0cc412280ad01ce030c185820f062e082c1068065000d04ee03382bd067a03fc09d832b01b60eec263835d016a03a209dc33d01fe0af4033835e82730d5c1bf81c7020e0c4c25483cb098e091c09d40d781b2022406b8139098e071c335816d86ba0e1209dc2d500ee0c8c0ec833d06ae0d741ba837f06860d941dd816d02de07140d6827b0616083c09d825081af036404483250272082406b435f86be039a15cc313099104fe018807481af071c09f8387070902260448370815b02b406b422981ee027205dc2b90451028e05180ba81a70304069434b86960e8a1dcc089017d0ed618d833886030c0419c431982b215a2128c31904a10b860bc817f05c2051a06bc0d701c90ec616682fe875715642b4814d0ae5037e19380de833701fc04e40df81be066c0e943a986b60d4c067407380e6027a0f4c1e904410d7e195835f07790a161428118874b02c4072439b810205f21c9c08107250e5e06d80d501ca0e561ac835087270b740be437185ca05f21b1c27705060a82095c12b0bbd001e0038362853b09d414e42ad846e1672118c0a9060e068a05ec009002202f2107c269065505be0ee816e83bf077c3364055855a015209fc24706e104f6083813c822b041c09f4105820a04520f0c1e1041d07be0ef81ee83c7078c1184245848e091207ac39701e90d761cb835c870f0e5c1c94355872e0d521b7c38706dd0d2e1c3834a800f0e540034349872a0d221c0c3b907010d961e0836486870f041a1437f87820dfa1bcc3c106f10c661d2831886ef0ea41bb434787520d1a1c8c3b507210cc61e1833087330f141984365877e0cc218cc3ab063109461cc825086c70e6c12840f586ca03d21b0c36301e90d0e1b080f4800f0d0c00341c583b207120e3c1d9038d084613b85f0805b077c01640dd83b203720f9c2770191051608581448287042c0a141e983d2084208dc10902350476084811c828f042c0a3419d821a06720d0c10d0341067e086819e834704340d14149821605220f3c1e703e508d60f5823485830424160435387620d4a1bec3b106f919de01d80fa8ceb020405f464d847608e4326438984ea0a821afc38906bd19ce14282a08ce30b6416b8262875f0ec41d7428b85160a2419c466f83ce0a0c0f9416f80ee05ba171c17b05c60b84131466d84d607ba1c6c39507190ca612d825d065119ae05a80e482db0b540ee818b00ee05b22f8c2750be119a629982ef0a41199e2ec82ef0bd9015602a813e835f076c0d7437587820dd21acc3b906b11996040809c8c03177430081230a4d0466084811886e3036c122432581120dc206ec32501ba0712331c2dd05f51986137836a8cbf0aa415f43a1839e03ea1c5c38b04df0ea41d0402d84de00b411d81ee871f0bdc19c4345871e0ed41a2465d863e18461aa8397076506c616d82fa817f0b740bf40b983b6030418a81b1063e0de41e083ac801b02fc00680b8858b0b140ad815909c90b16269815d0a150b061428135037200fc08d424b858a092c160437385520b0a1b8c2e504510016002800106e107c60f883728b970ed41c7456d876a0dca001c00300020aac09f456380ea0e7600980b686830d041ce43718552083a0f8c3b5073d07961da8370819307940f840c58192031400d454985f609d417e44d18222158c0af86108223056c0ac814d0ad9040e2a985e102ae172a015c1030221009601d803f01f5007600f8025003a00842a44025803e139c01384d0803f007c012802b09a5) (q (ReplayFast.packedGroup 6 0x56c0888159028605140e4800b002615e405b80ea805b008c06a800304aa094c173802d02b604440ac8156806f13542b381ff0ad500b601180d5000600061c3814704ca047c01c8277020e00ac1b5837706da0e341b3800105da0bbc147802d05ca0dd40df83af062a0c7c1d983ad06aa0de41dd83db01820cf40cb800d06a500b61778277023e095412982e702d2065401b80910cd200b400684f2806f05a427082770af60e440f2811f04ae06fc09a855f006e0414127827d0afe19bc008823d0342160c2bb823701410006132803904ee041c08f802b06da013c1b583770692095402d816f012a0b941ed81e300d2000402680af001a05142cc405b84aa094c2a283730c9606540fc81690ca60b9c1128220809f043c2724039823e099409b805b05de0bb4175803906ce0dac2b683770b0a04f40b48173032a013c048851e80b704dc08981bf03860bc4179816f0a8e1624172809100b502e619f80b883870dcc32d8291080d055e1628173026e09dc087c57d0406161a01cc02b02ca0084271400381aa008c001815b0795000e1c3822705d60bb4177815b023e09541328039060204f413b837500061854087823300560db41c6823d03de08dc30f400385d60bb40ad811f037e0ebc00183db07fa05ac05c40038556056c0c58003061e0b0a09ec1370a8606fc089815700b70ebc1ba80b907b500e611382eb05de056c08f825504ca0b9410a8277007200bc01583670ada04f40e1805b076e0c1409f81c906a50ede1e2810e83870b940b98117050e043a09ec16905de056c12b82ab027a070c0df819f076e0d4a01cc27702d2047c1328669004200ac1b3856d03ca100430a8173048200e2200c055042e191a10ac2e502d2047c09b854302e6045c0108621050e00ac1b3856d00aa085432b4227844e0f2e0a6825507950fde2a3864f03f21952113c25504a60fdc1738301044e0a3c1ba833f037e04d41d78401045e0f6c1fe80b902d60f2e1db83ca88031514303862302ae05ac1fe422784a604dc0df822702390fde17283f704ee04d40b78241034b06942a243f785ca04dc08b828707eb086c0fd4233804200bc28b4003873e0e8c2b6836f000600aa0d2c64b03f2194a0b7c22f04561002087c6150c3207e428e40eb834a153a000c027000205bc01540d5870a008c08783f5024203540ad811102b208cc2b040d5870e10141fa40d181aa03ac06843f5828e0d861b08470828f056c0888159028e07240d3857886c30d84239414784ae09540ad811102b2051c00981a7034615e2087c02307ea0fdc0878386880b063c1e343f5876e09541fb83f508e10fde1db8255078e0fd60ad814d079706ac2cc81a7060a07242d743c780f20d861878360807319043028533007209f4082435d84220d742388405030e122a1e2c25504a60b9c1e1c1e7010e05e21adc12900860d6a1e0c4ad0306109a1d0c3f90322120a042c3c5010908461e08191030a063c1fa415d8bfa05742ac413983fe155a011c385004504a60218118823713ec094850880d700fc08d402380d6008a08ac59305d6165205dc3150cba034a042c5d5029e157202dc08500b501ae0358255017609dc0478135042204e41728115078d09ee188841c822b045404b83010a16054427e413985be04e2108c5fd075205742ac830107420e9a05dc25504a60f0c0df813704220b9c08e8009001e00ec02180bb04f601d41e2c15d02a215421e1c06b07820b941e183c5078f10741898428878b0634116847c8787141c2fd83a903fe08cc12085f2875317f40a885d0874f141c1d385ec84230b9409b811702e60a1c13d81510ba6174410384fc80d701ac0c28191011e04d410882e5081a0c3c207421180d609dc12a825305ce0e841d482ef04210ea61d485fc85bf0c3c16f4007800e13321e0c3c107ee060420543c18306063423b42e187860f02120c2e504820a1c007808705c10f0e17882ef0b850f062df82eb0b790efe2ac80910a0d008e0118387870e12621dec19308050d761ae818903260ff21dbc0310ac50d7e21d81890869008e035808f026a0e14011421184220d7c285402386e2008c1db43bb8316034c21d41578316011c21d402385de09dc12a82530752199c283802307420b9c112830f0622055c2fc43a185ca19bc007808700820b8617083a102f10ede108850b040617f208dc1b902350d761f9818b08dd01ae1ae806b0bfd0d76175835c84f717fc13d850a875f12240c583fe8753141c33383a783f217ca1c2c25504a60e1217ac33f05e90e561ed819308690e2e0d0819f0396029407d405b80b605e203cc079080d0e1e188848e870b199404e808305cd0dfe0ff82050c890dd6203818b09190dce2c380910a890dc6003849a86cb124c187849083bf030405780dd81fa0372036c315063d01ae17785fa800301b4000806a82af077c1c5815686c311d40c9840886bf07e42fb42f5862a0bd418f83af074d0d7617885fc86b70b94143427b83fe17da119c25504a605cc08c800f0289089e01d8043044e085610a81fa81a704040694165804e08ca0abc26b06e5013e0ab804e820f00bc13d4055820e015207ac16501e9045604a809709a5013e02782ab02290d5e13f828106710cf618a81ae8657087404f416d866e0cd41848670818f0044063816c850f0a1c0f34321807a) (ReplayFast.packedGroup 6 0xcfc0ed831503320c8c045c13b07060e041be833101e60cf203dc02d021e0634016c0a508220fbc20b842b01fa02bc016406d833a0044036400380f6000c1d8800080f7000402c807b01be022c032818b020d022e000805900f6037c03181bf0002075416f818b016e055a03dc0a500c601ec0df80f680f706fc0ea80dc8033006433b811c80ef062c24e406d811600e2029c0a9046900be01e82428007018c02c80010296047c09a810b05d20bdc16d81bf02a2003410b816103aa086c001805300da063c02384ed09f2139c278802f06220b4a029c06d008e034c152834f032e0de406a400380ee000c25d83130965000e03d800300f610c422b844d01fe00b60cc80d68007076c080804701ce0304279802d099e033427684f909ce08b4154826900a6000a0a8c00100c6075411580dd07d103de0ea80f6821709fc14d82570002037c0df81d5033e042a08bc30f0981042e00682a5012e028205bc30f093e02dc25140f7814a001c0c58461093a02dc25040df80c6016400081bf03aa037c119818d021d039e23081df0939037e05280dd88220fbc05b841681b711240c58442814b114c222818b07d100e60528038819f017c03f40ad8b2a06a42f4407b80f60c2a01fc1a70b5d006601f801880ff0ad40a4407b820a02d4227406d86220992033c10b02cd0166039800080330cd400c405780b2015c07d403d807a079a02dc05f01f50066145811c800300040568241000202b416f40178032005c06f867080030b5c02d806d0002039c0eb809d05ae0b6416d8335066e03dc07c807f03c6074a02dc06700b602640c1824e80cf01b402d844500cb0c3c223405b80da0264056805b02de045c16d806503ba060c20c807b07de06fc20880c1049203f405780cf084608541a7406580da016c04c816f081a06fc24e80c108c2041403380dc80b70264032818303ba016c0df815105b60c3c20d841300f60fc4060841b049203f405780cf069e0d0c06d842482a302640328183015a09ea02dc09900ca0604036805a80cb02b4036809902a201940abc31108bd019616d830f081e129c116806482a30c3c25741158b1605442ca40ad8132061408a806d015a12c208ac06d0132061418781a080db0b74036815700da003408a8431089e02d4104411580da000416e81ef03ca003408a8265016a0c3c2194265861e114208ac2910229093e1f48233861e0faa036c06d04660b74120c2b9099908ce0368105001a082616e800103de0794170406d85ba01b416f4065808e019c03241158132170c0ad8114831f02bc059846280db063c148833f06220c3c23584b5018201b407e8208831f06fc04c818f016106360c6831107d908ae188830f0841063607e80c1015e0c440678415069e06640c6413d82b605342cc40eb81d604f2113c21f013d078e14381e304850896288812d0b8d085606d8342841b03e404e4209815e082204cc09909360c4c24841ef855e0b3a0f5c2b50601035e09d80d901ad079613f829a83c704340f5830704c5029e05382a4838717d40fc85ee80f301e424c41af835e0ea20c6c379067905be0b7818d030210320b7c47903060fe2058c311061e120204cc31106c90006000816f03c602c404c82dd088e06040e1843883c702c404c844083870a6417f414580ba0512058c0010132070c0b782ff053202c40c081e3090d02c623a84930096116c058849683c70c4424041c380020b7404c81a1096106be0ad81ae83430c4425540ad861e02b204cc00101320b740d08299061e0c4c254818108fd06be311814d0bf906860d0800082230df40d7409980020264187843f061e11cc025845909221254058c0fd01620e5a078c12f0242144a076c133024e04b42e4409985320682042c1110109019604c80af01da03c403241a185920bfa074c621040a1852065c0cb0379016e187805a8133040403380af01320d341ac80e8832b0c3c23a4173825a164a0b7c2c90001016e23d818307f5000602d800102af114c083c30f08a9026e1af818f030a10da000c00104aa094c04d816f03220614000815700b60aec16883e907ba0b940df83e307be08ac083416f80020954129809b02ae016c000843f05760b441ed822f037e041c21e415780b6000412a825302ae063c0c8809b07b1055e02d800104aa094c04d8394828f02bc0598466822f0f0424c40eb80f2063c1d040a7826601a603480a681430d4c2c881a90bc9016e02d80eb070e028416f83c08143000413a811704f2028208bc0eb000209e413a825306ba045c0fd413d89060634213411786b60902089c14f0aa9041e14882f480b703ac02d83c7031e06441d0830f07f501a60d481ab0bcd016e000827904ea04dc075805b06e206140c880690819016e075800104ea04dc08981bf04ae016c14881070322043e1878412820f04dc1d783ff02ee011c1c58509034e14ba082c0af061502de06c80b681d7000412a8253013703ac1738081013503ae041809b843e026a05cc0b9026604bc28340d581820cf205cc5fb025a150a05bc0c1015e0192053c3410b25019607e8065019d028609b8069822e0b9414381fa80b70a4405c404f840a07fc2f5404d8a0e17b410285fa8073029c07d402d8a1e05ac28d4001870a0002011c16b00a9000e017820d0055000601180d50006095401682e50002))) (q (ReplayFast.packedGroup 6 0x6e01b8007009e031402582f701d6006a01bc04b000e0bdc13a817f02960a5c05a803703ad013e01e804b0566052c003827502fe013c076838e8037086400d40c5843e012a05ac04b000e01de0bf81828097012c0a3814b00020bea025c09f000e03bc025808e80df0704038806f03ae09d41c480f10ce60d5c06281908097003404f814b000e03bc04280ef029600040038135009601dc0d4811480ef046c0c280b500ee042a05ac0b3016a10b2077c14b0002043a042c275033100de0a883b4803700dc04281f500c5005e00b801a809f0adc0274037827205340ac8566800f001c0a58036810b044c0a681590ac9013e0e88142806f000417e4025845203f40df814f026d001e0ad804f042206fc027815b0296075c1088025000e056c09b8085039e07440a740258296075c0a580d702b60844003813703b200940e78036809f027c003c00702b6013c0df8210800f086c003404f8436013a03bc0af08bd013e0ad800701de0842003c04f02b6052c0268077029a096c180800681df04dc0ec804f82b6013c094814d01ea03ba0c8c333039a06f20a7c28b004900de01b8159029e064409c81ff09f9044e08985cc8273155c0a785ce806f00dc0a681910272134a0a8c2b1064e05420adc03d037104f609e85b509ee07e42dc413d827a08140fb84ee827b13b40ff85b0822b04f408a4129809e056c09441b98cca051a0d7c0e9054a081403441918ba6053c2ad40f7812a025c07b4147828e06bc20f8191099106be115819105bd051e189831108560644266405f839e017c16a411b828e046c085412987ee0dfc29c81f70a7d03be07781af025214620d7c1f703f2147a026c04d035e140c10385ee835f080410185088353041c180412b835604aa0d0c1a1016602d41eb41a187ca02bc1f6405d84c2067a02cc05d00b218f20ccc0d70535060e14b8182832f0cdc17d415381c203ea00ac0150c6904ee136865f0cc200aa045c1af0115018e1d58063027617740a9860c81bf088c06f40e580ee019a069c27501a5016e0dd81b900b60392020c04103cd06360ad812d023902b60d981c0807f02b40d5803e83070b1c1648150830318940d385dc82ff05fc1e7830f079105fe189831107a505be2cd81a70b1905b613a82ce808301041904165819a0c9402140f184be096415040ed81da03c200dc0ed00350576076867082af03b417140c581da03120a8c0ed04c504ee09d814d063104ee2e8814f0ab104ae0d485d681fb0cd417e40d181fa0e92045c08b0bb90116057804501a104a6102861a81770cfc14880ba824b09cc0e3411d804209b4107802a81d70bec17e8283071101e607580788237051c05a842e81cb039419c405584a207c402a411988f2062c1fc400385ba000a025c08102fd011e02383f300960f6a023c049008e10d2065c31d0195045e12e82570535044612e82570541043e10f82fa82170994227410981ae0a72083c25b04aa0a6a081c26d041e033a080c031014503de26c81a709a503ce005839c81e30a0418d8262806700cc0644043808603c2012c025023903a607481ab034e16a2077c6130c2e07fc28b403d85ba00f417e404f81de013c0e140f1851a079a077c5090a0607dc28240e583a20392074c58f0352178a073c25b04aa0a8205fc07d033d00f616e82fb058e02fc073803d026a0ee205fc2dd0a9204240738135052e02fc07c80ed01d2098a076c0ed07a20c441ea40ed86260c3c1e640e785ba0bec2a480e705420b341ab81d103ad03a618d83390606090a01ec66f050600f402180be81cf05ec09a867281bf01441a281e081bb0d5c14d40b1816211fc189848681b7097401e40d784a6096c16740d5866a0bea069c283053d02de04280b6818f0c6c06340cf84da0592066c28d025102de08180cf09a2054c2ba4013816e004a054c0cd0151033e081815509a1033607680f10235030e144811881830304276823709e9030611d82390a6902a60608529015213fa060c0c102561712060c1310246180a05bc239047618aa054c131024a1432052c52b011b13fc0aa851480cf019c314808d0a41019e033808d03ea148a033c0670a4d02360fe82030c4d022e31e81550c1901ee03d85270c7601fe102862880f701ec10082070a4101ee29482030c5901de1068229013a0c5c01e406d8b6a080c27b4007800e145c28f82010a39001e0748207000d014e183805280cf07e43194065818618ba02ec15d02b6161c0ac815c80b317740af8572805b177c30781550c7d006630481550bb100562ed81550c15004e15685a2800f080c30b4003800e00041668007037e00040ea800300320004001806700b2001c16d81bf03aa004c0b380cf00fe017400a80fb047e05b200cc2cb0031004e0ce801300d9006616c829902ce033c00c8136800f06fc02c800105a20754016800700ee036c0ed831500ca10bc225845503320c8c19d808a80cb062c032407780ee01ec18784b880f7062c187849e80ef0b440ed831500f601dc23684650676066419180d506f60df41c0839901de071203bc117015e030403b407b8316055c0c5830f0182128c05780778332036404680d5065a0af41bd4007814a001c03b84b6800f01ec0c5800680f70304250846109620664057813b011a0e0c1978110805b0b44016807b07ce0f7c1eb83e107d6) (q (ReplayFast.packedGroup 6 0x2a00bc5ed035600342d9401380260b3410c80170026001403780ce8027089c10c8043009202140fd800d013208f40094049801a005c0858043010a06fc04c8007029e046c0d0818f0176041200bc01700b60864047800d016201b408d81a105260124043405b84320b34000805b000201ea00bc01702a6027c10e8001002e01f202dc08f014e019a009c007002500b6136802c8043008404140238c0e188c011865880970a1406182f8806f001c04c40038006000200ac0730132027c01b80bd002900de01b8015016d00de003809f043a00dc03d403584da017a019c2770065002e0938035035a002c11e806680171774078800b006b18ec293807f006a0602005c1810c7206b4314823700960404005811f0159012e0d68629046e040407081ad001718a42ee81250296012c00580a280670a0c019405984ee00ca027c25b04aa00ca023c32906ad01061ab80328073043401c403385360014150400180660104023810703260ba40008007011e02a41ed839b0102016c0e040418136011a019c047020e0ba4019807906220102019c047020e062403280b3009e0034019404f80d6011e003804708ea001c0278047800e0e1c00081c1008e0bea020c007027900ce0998032801f0bfc002c29900ee0a5c0bf81b1019e065c06a815d000a08f4020800f03960c22002c0050006019a002c09d018a06b414c8077023e0ba410d82130192002433780df000a025c0458059012607f42b74097812e02441df81290b01022e04580930c6e04542ee408b8ae204542a940058116039415480ed000a135c05a84fe81db138405a8506800b025400284d281cb137c2a080950a49037e00e8077023e0ba4072808b01da0aa406f8505016a1372076c0030a49037e09d84d301be141a072c01d023e0ba400180e50bb615bc318815f04da0142072c0e503fa18da072c2a903fa15cc05a85dc81a706ac2fe40c5835a01dc00185a70356178204ec0770361022e00381128107001c096802a800b09b41778097012a137c26e82a904460afc1cf83a30b960dbc002802a8007000c0674015802a0272032c66500c712a418784aa806f005c01b808e8097018c1518058805f03e4017403382e613da016c15504a100560a58015021e095412d80070066039200ac08b009600b4025808b010601940fe8014805b081c016407d80f6034c033406d818a01b4062820700f9035e06b820302a1035e09584f2801f097400740cf85fa01dc17d40bd8cca03d404f40a7850601dc1c4407d89ee08042764077843e003403b82f7014e0bdc03b807d059a005c09c8142814f001c03e80ea810f08bc2a14035806a028a035c2e9011d017e06780b506d20934105404780be000417e8001008e03b40eb404780d6001c02f8017008e02f40798285027e038407b8142808f017c00b8007008e0a92035c03d00bf000406b822706ba017c0be817b010e04240358295001a029a035c227000e0d8202fc2b302da017c054810680bf035c113835d02e201ac02f80fa820f001c239800703290386070860080df000403d403780e601bc00b8085013e01cc0378017020e08a4106809d0cca0c5c0a28065043600dc04c406f813e199403783f4829f053c2ce40e181c208920a9c32b0085030610280c082a307e42db414f8b4a0814274414d8a0e069c29640718ba2171c0b585dc80bb01c402e808c829313dc0d58508826304c427441478ab206ac2a64143880610241868406827b0ef4247413981d603dc0504133825e04cc273401980320e9a098c1ab09fd049e07885dc824301a40508207054903b60db81cd0671010e0398042811306ac09e4043808609d40ea80888087058c0fd804300f603b4073830f01b903b60b181fb008601ba06ec0ed08f612140c583fa81130a6c19480dc8087022402140c58b6616f410284f28087031402182530785038609381210a0d036e0f980bf02ee006a053c0a701d501be0df806e818b022402180c501b605e205cc0b90bba18ec0988526818f19342e082370b69006606380190a05031e0fa82030a09003e063804103ce003c070413584060a92095c1f509dd04a6154818c805300a4123411d8556091a08cc2770ce50456154811c822714ac27f815f09ad043e0408144807300e40d1410d836a072c07d40fd81fa167a081c1d502a503f60d585da81df03bc2ef40f183561682077c1ab0b4903ae095816e81cf03ac07340ed81da06240c9840e81db10a40c384ae81d703ac0c48193081903ae2568187084d039e08c8482802b001c00a402d800e00b2062c17f02ad017e0b1805e80ab09ac02a40b582be040a052c5d903561672046c167029201c60e4816680a301441a5865e80df076409b401780e6005a032c19b0cdd013e1878472803700e40ce4017802e026200cc1fd0bd5005e00d8019013e052c00b806e80330bfc00b804f000e022c02581fd040600541b180070031013e00b80e70296027c331830080330064317404b800e029201bc007002a019400c81f901190096007866e80370bfc01b809e802f006c1c98025013e001c14b8017043a039200bc2290532027c00d814b01aa01c40eb81d305f6043400b809c8033001c00c401b8036027c07a8675026a00de10e800700f5006e00d8675026a0bfa00dc09f029607ac17d40078036001c025814b0109) (ReplayFast.packedGroup 5 0x1c04c800d000200440018011002d000e074813501410006000821b0242004c0ea8003037e0012000c04d001a002400080eb025a0a92004c0b1001a002400081ab01d20a941018346801300340048011000201a2004c009051e003400081ae80130034009811f0436001c00e826706d609bc00081ab007e03ac17581a70a9600d4187824a800300240008011037e04dc00380db03aa0262004c001002200140e04001801a0002002c1b30031000600780050002047c096812f00120522000c00703aa08c4000800b024a0224060801a800300240008014802f005c002401b847a031a00bc009000206fc0cf81d5006d002e00d800b040e005a00dc1ab09d9006605480b08023003c10d82770026059c02c804103a2011a007c0070131002e0d585b4800f001c00580190022003c00681ab09d1004600c800b040e004200cc00b001a001401980fd03fa04c2000c001022d00560df819e802300340774005814a0014098400f8bbe081c27f40098002023a002c20300150006002805f00ca013c0048013007a01ac00082d900b207a401280668013017c0e0800f00ca0b0402f8013007a012c02b8009002200ec081801e801f0054007805f00ca04441ab80050196014c0178038802b004c0cb400f80260352001c16700360172000c0b1001e061c00a8001002606c4001845c800302c40078187000200640ea844509420364022835106b203440314019801e03fc0588187002a00040ea830f088e128c05780d9008a0d441ac802701c5003e00c8021001d006618783130031005600a830f0045000e1168002804f0254001401b803605d405f4015802a0372011c01501cd008600a822a803f005403a4019802a107a007c0150855001600981b0800700140138003000a002c0b0801f04e60064010836706d615b4137821704e607b40098003001e052c174802d034a05940114019800a0064279803101460532013c21b002d001600f80190026000c0a582e900da00140138271002e0124006802b0b7e0dac137865f042616ea00fc019001a164200cc0130006003c0a582e9003e058410d8217002e06ac2fe85f90ba201540b48071019a006200fc01301a6007c0148017042606ac134801f00da000c0a582e90a0e17e402d8050805300f403680ab0026000c0a582e903da0014110823b0052047415385d100c20234050402d8cbe00b430e400580ca0014006803d00de06ac06b80cd008501be00280b080db00340a3406b80260bea032c01305fd017e009800e80bb01740b381410489016e048800a8093047c00b80b902320382021c4f30b22048c2cb40038006))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok11278 : (runProg 5 (evenMask 217) (s11278,get4 s11278 0) p11278).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.H4 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2529 := (m.upC 48 1 [49, 16] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2533 := (m.upC 48 1 [50, 16] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3042 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z4665 := (m.poolC true [41, 59] [16] 0 0 (by decide))
  have Z4666 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [20, 39, 40] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  intro h26 h36 h58 h68 h76 h82 h88 h90 h96 h100 h102 h104 h112 h124
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u80 := (R u112 (R u96 (R u79 Z794 79) 96) 112)
  have u32 := (R u96 Z1606 96)
  have u38 := (R u102 Z1924 102)
  have u49 := Z2507
  have u113 := Z2508
  have u122 := (R u58 Z2965 58)
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u112 (R u96 Z3300 96) 112) 127)
  have u95 := (R u127 (R u96 (R u79 Z1589 79) 96) 127)
  have u94 := (R (R u96 (R (R (R Z1656 u80 80) u88 88) u95 95) 96) u128 128)
  have u92 := (R (R u96 (R (R (R Z1657 u80 80) u88 88) u95 95) 96) u128 128)
  have u111 := (R u127 (R u112 (R u79 Z2437 79) 112) 127)
  have u110 := (R (R u112 (R (R (R Z2504 u80 80) u104 104) u111 111) 112) u128 128)
  have u108 := (R (R u112 (R (R (R Z2505 u80 80) u104 104) u111 111) 112) u128 128)
  have u28 := (R u92 Z1394 92)
  have u30 := (R u94 Z1500 94)
  have u44 := (R u108 Z2242 108)
  have u46 := (R u110 Z2348 110)
  have u109 := (R u112 (R u110 (R u102 Z2376 102) 110) 112)
  have u106 := (R u112 (R u110 (R u102 Z2385 102) 110) 112)
  have u126 := (R u112 (R u110 (R u102 Z2388 102) 110) 112)
  have u78 := (R u112 (R u110 (R u102 Z2389 102) 110) 112)
  have u107 := (R (R u108 (R (R (R Z2292 u76 76) u100 100) u106 106) 108) u124 124)
  have u43 := (R u107 Z2189 107)
  have good : Claims4 f s11278 := ⟨⟨⟨⟨⟨(R u1 Z4 1),(R u36 Z1830 36),Z4791,(R (R Z7313 u88 88) u104 104)⟩,⟨(R u79 Z334 79),(R u113 Z2622 113),(R (R Z5297 u106 106) u126 126),(R u79 Z334 79)⟩,⟨(R u15 Z763 15),(R u113 Z2953 113),(R (R Z6751 u68 68) u82 82),(R u15 Z763 15)⟩,⟨Z1183,Z3591,(R Z7009 u104 104),Z1183⟩⟩,⟨⟨(R u1 Z38 1),(R (R u102 Z1973 102) u104 104),(R (R Z4888 u106 106) u126 126),(R Z7471 u104 104)⟩,⟨(R u1 Z426 1),(R (R Z2697 u100 100) u124 124),(R Z5452 u124 124),(R u1 Z426 1)⟩,⟨Z971,(R u63 Z3127 63),(R (R Z6796 u68 68) u88 88),Z971⟩,⟨(R Z1285 u90 90),Z3813,(R (R Z7088 u88 88) u104 104),(R Z1285 u90 90)⟩⟩,⟨⟨(R u65 Z129 65),(R u108 (R u107 Z2224 107) 108),(R (R Z4951 u76 76) u126 126),(R Z7734 u104 104)⟩,⟨(R u15 Z518 15),(R Z2777 u38 38),(R Z5706 u126 126),(R u15 Z518 15)⟩,⟨Z1057,Z3320,(R (R Z6856 u68 68) u104 104),Z1057⟩,⟨(R (R u92 (R (R Z1444 u76 76) u90 90) 92) u124 124),Z3881,Z7160,(R (R u92 (R (R Z1444 u76 76) u90 90) 92) u124 124)⟩⟩,⟨⟨(R u65 Z239 65),(R u113 Z2534 113),(R (R Z5100 u78 78) u124 124),(R u65 Z239 65)⟩,⟨(R (R Z669 u78 78) u109 109),(R u127 Z2847 127),(R (R Z6724 u68 68) u104 104),(R (R Z669 u78 78) u109 109)⟩,⟨(R u94 Z1110 94),Z3460,Z6930,(R u94 Z1110 94)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z4739 u76 76),(R (R Z7213 u82 82) u88 88),(R u49 (R u1 Z1678 1) 49)⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),Z1871,(R Z4798 u126 126),(R Z7401 u88 88)⟩,⟨(R u79 Z346 79),(R u113 Z2633 113),Z5314,(R u79 Z346 79)⟩,⟨(R u113 (R u65 Z853 65) 113),(R Z2961 u122 122),(R (R Z6761 u68 68) u82 82),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1189,Z3620,Z7034,Z1189⟩⟩,⟨⟨(R u1 Z42 1),(R (R Z2027 u104 104) u111 111),(R Z4902 u126 126),(R (R Z7524 u88 88) u104 104)⟩,⟨(R u65 Z452 65),(R u49 Z2706 49),(R (R Z5492 u106 106) u124 124),(R u65 Z452 65)⟩,⟨Z977,(R (R Z3175 u109 109) u126 126),(R (R Z6803 u68 68) u88 88),Z977⟩,⟨(R u58 (R u26 Z1298 26) 58),Z3854,Z7097,(R u58 (R u26 Z1298 26) 58)⟩⟩,⟨⟨(R u36 Z160 36),(R u63 (R u15 Z2421 15) 63),(R Z4988 u76 76),(R Z7751 u104 104)⟩,⟨(R u79 Z555 79),(R u102 Z2791 102),(R (R Z5850 u106 106) u124 124),(R u79 Z555 79)⟩,⟨Z1075,Z3378,(R Z6884 u82 82),Z1075⟩,⟨(R u94 Z1478 94),(R (R Z4666 u106 106) u124 124),(R Z7185 u82 82),(R u94 Z1478 94)⟩⟩,⟨⟨(R Z270 u38 38),(R u58 (R u49 Z2546 49) 58),(R (R (R Z5176 u78 78) u106 106) u124 124),(R Z270 u38 38)⟩,⟨(R (R Z697 u30 30) u46 46),Z2859,(R (R Z6734 u68 68) u88 88),(R (R Z697 u30 30) u46 46)⟩,⟨Z1129,Z3489,(R Z6939 u104 104),Z1129⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z4749 u76 76) u124 124),(R Z7225 u82 82),(R u113 (R u65 Z1704 65) 113)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z1923 u109 109),(R Z4836 u124 124),(R Z7409 u88 88)⟩,⟨Z365,(R u36 Z2664 36),(R (R Z5401 u106 106) u124 124),Z365⟩,⟨Z887,(R u58 (R u26 Z2981 26) 58),(R (R Z6772 u68 68) u104 104),Z887⟩,⟨Z1198,Z3697,(R (R Z7046 u82 82) u104 104),Z1198⟩⟩,⟨⟨(R u65 Z66 65),(R Z2107 u43 43),(R (R (R Z4919 u76 76) u78 78) u124 124),(R Z7531 u88 88)⟩,⟨Z472,(R u113 Z2731 113),(R (R Z5508 u124 124) u126 126),Z472⟩,⟨Z986,(R u63 Z3247 63),(R Z6839 u68 68),Z986⟩,⟨(R Z1366 u28 28),Z3861,Z7128,(R Z1366 u28 28)⟩⟩,⟨⟨(R u1 Z201 1),(R u49 Z2524 49),(R (R (R Z5041 u76 76) u106 106) u126 126),(R Z7779 u104 104)⟩,⟨(R (R Z589 u28 28) u44 44),Z2806,(R Z6713 u68 68),(R (R Z589 u28 28) u44 44)⟩,⟨Z1080,Z3433,(R Z6902 u82 82),Z1080⟩,⟨(R u94 Z1482 94),(R (R Z4672 u106 106) u126 126),(R (R Z7195 u82 82) u104 104),(R u94 Z1482 94)⟩⟩,⟨⟨(R u102 Z286 102),(R u58 (R u49 Z2550 49) 58),Z5205,(R u102 Z286 102)⟩,⟨(R u15 Z735 15),Z2878,(R Z6740 u68 68),(R u15 Z735 15)⟩,⟨Z1167,Z3498,(R Z6951 u88 88),Z1167⟩,⟨(R (R Z1762 u100 100) u106 106),(R (R Z4767 u78 78) u126 126),(R Z7255 u82 82),(R (R Z1762 u100 100) u106 106)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u110 (R u102 Z1967 102) 110),(R Z4881 u124 124),(R Z7454 u104 104)⟩,⟨Z375,Z2686,(R Z5415 u124 124),Z375⟩,⟨Z966,(R Z3042 u43 43),(R Z6784 u68 68),Z966⟩,⟨(R u26 Z1236 26),Z3771,Z7080,(R u26 Z1236 26)⟩⟩,⟨⟨(R u1 Z92 1),(R u58 Z2146 58),(R (R Z4936 u76 76) u126 126),(R (R Z7546 u88 88) u104 104)⟩,⟨(R (R (R (R Z508 u76 76) u78 78) u90 90) u106 106),(R u113 Z2745 113),(R Z5651 u126 126),(R (R (R (R Z508 u76 76) u78 78) u90 90) u106 106)⟩,⟨Z1023,(R (R u127 (R (R Z3263 u95 95) u111 111) 127) u128 128),(R Z6846 u68 68),Z1023⟩,⟨(R u92 Z1375 92),Z3875,Z7142,(R u92 Z1375 92)⟩⟩,⟨⟨(R u65 Z225 65),(R u113 Z2529 113),(R (R Z5086 u78 78) u124 124),(R Z7801 u104 104)⟩,⟨(R u15 Z621 15),(R u127 Z2837 127),(R Z6718 u68 68),(R u15 Z621 15)⟩,⟨Z1088,Z3452,(R (R Z6910 u82 82) u104 104),Z1088⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z4734 u76 76),(R (R Z7205 u82 82) u88 88),(R u63 (R u15 Z1569 15) 63)⟩⟩,⟨⟨(R u15 Z309 15),(R u113 Z2573 113),(R Z5220 u124 124),(R u15 Z309 15)⟩,⟨(R u79 Z751 79),(R (R Z2906 u104 104) u128 128),(R Z6746 u68 68),(R u79 Z751 79)⟩,⟨(R (R Z1176 u88 88) u95 95),Z3572,Z6969,(R (R Z1176 u88 88) u95 95)⟩,⟨(R u36 Z1822 36),(R Z4782 u124 124),(R (R Z7265 u82 82) u104 104),(R u36 Z1822 36)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z6 1),(R u36 Z1831 36),(R Z4792 u106 106),(R Z7317 u88 88)⟩,⟨(R u79 Z335 79),(R u113 Z2623 113),(R Z5310 u124 124),(R u79 Z335 79)⟩,⟨(R u49 (R u1 Z821 1) 49),(R u113 Z2955 113),(R (R Z6754 u68 68) u82 82),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1185,Z3593,(R Z7016 u104 104),Z1185⟩⟩,⟨⟨(R u1 Z39 1),Z1978,(R (R Z4896 u109 109) u124 124),(R Z7472 u104 104)⟩,⟨(R u65 Z440 65),(R (R Z2698 u100 100) u124 124),(R Z5453 u126 126),(R u65 Z440 65)⟩,⟨Z973,(R u63 Z3128 63),(R (R Z6797 u68 68) u88 88),Z973⟩,⟨(R Z1286 u90 90),Z3817,(R Z7089 u88 88),(R Z1286 u90 90)⟩⟩,⟨⟨(R u65 Z130 65),(R (R u107 Z2241 107) u111 111),(R Z4953 u76 76),Z7738⟩,⟨(R u15 Z529 15),(R Z2778 u38 38),(R (R Z5821 u106 106) u124 124),(R u15 Z529 15)⟩,⟨Z1071,Z3325,(R (R Z6866 u68 68) u104 104),Z1071⟩,⟨Z1447,Z3882,Z7170,Z1447⟩⟩,⟨⟨Z247,(R u113 Z2540 113),(R (R Z5120 u78 78) u106 106),Z247⟩,⟨(R Z692 u30 30),(R u127 Z2850 127),(R Z6728 u68 68),(R Z692 u30 30)⟩,⟨(R u94 Z1111 94),Z3463,(R Z6932 u88 88),(R u94 Z1111 94)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z4743 u76 76),(R Z7217 u82 82),(R u49 (R u1 Z1679 1) 49)⟩⟩⟩,⟨⟨⟨(R u65 Z20 65),Z1885,Z4810,(R Z7402 u88 88)⟩,⟨Z349,(R u113 Z2635 113),Z5324,Z349⟩,⟨(R u113 (R u65 Z856 65) 113),(R u58 (R u26 Z2972 26) 58),(R (R Z6762 u68 68) u82 82),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1192,Z3635,(R Z7038 u82 82),Z1192⟩⟩,⟨⟨(R u1 Z43 1),(R u36 Z2036 36),(R (R Z4903 u124 124) u126 126),(R Z7525 u88 88)⟩,⟨Z459,(R u49 Z2707 49),(R (R Z5493 u106 106) u126 126),Z459⟩,⟨Z980,(R (R Z3201 u30 30) u46 46),(R (R Z6804 u68 68) u88 88),Z980⟩,⟨(R u58 (R u26 Z1308 26) 58),Z3855,(R Z7100 u104 104),(R u58 (R u26 Z1308 26) 58)⟩⟩,⟨⟨(R u36 Z161 36),(R u49 Z2510 49),(R Z4999 u76 76),(R Z7752 u104 104)⟩,⟨(R u107 (R u79 Z557 79) 107),Z2792,(R (R Z5851 u106 106) u126 126),(R u107 (R u79 Z557 79) 107)⟩,⟨Z1076,Z3380,Z6888,Z1076⟩,⟨(R u94 Z1479 94),(R (R Z4667 u106 106) u124 124),(R (R Z7188 u82 82) u88 88),(R u94 Z1479 94)⟩⟩,⟨⟨(R Z271 u38 38),(R u49 Z2547 49),(R (R (R Z5177 u78 78) u106 106) u126 126),(R Z271 u38 38)⟩,⟨(R u15 Z727 15),Z2872,(R Z6735 u68 68),(R u15 Z727 15)⟩,⟨Z1130,Z3491,Z6943,Z1130⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z4750 u76 76) u126 126),(R Z7248 u82 82),(R u113 (R u65 Z1705 65) 113)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u110 (R u102 Z1955 102) 110),(R Z4837 u126 126),Z7444⟩,⟨Z366,(R u36 Z2666 36),(R (R Z5402 u106 106) u126 126),Z366⟩,⟨Z917,(R u58 (R u26 Z2984 26) 58),(R Z6776 u68 68),Z917⟩,⟨Z1201,Z3739,(R Z7050 u82 82),Z1201⟩⟩,⟨⟨(R u65 Z68 65),(R u107 Z2125 107),(R (R (R Z4920 u76 76) u78 78) u126 126),(R (R Z7532 u88 88) u104 104)⟩,⟨(R u26 Z475 26),(R u113 Z2733 113),(R (R Z5636 u106 106) u124 124),(R u26 Z475 26)⟩,⟨Z989,(R u127 Z3253 127),(R (R Z6841 u68 68) u104 104),Z989⟩,⟨(R u92 Z1369 92),Z3863,(R Z7130 u104 104),(R u92 Z1369 92)⟩⟩,⟨⟨(R u1 Z212 1),(R u113 Z2525 113),(R (R Z5054 u76 76) u124 124),(R Z7780 u104 104)⟩,⟨(R (R Z590 u28 28) u44 44),(R u63 Z2814 63),(R (R Z6714 u68 68) u82 82),(R (R Z590 u28 28) u44 44)⟩,⟨Z1082,Z3434,(R (R Z6903 u82 82) u88 88),Z1082⟩,⟨(R Z1499 u95 95),(R (R Z4730 u124 124) u126 126),(R Z7199 u82 82),(R Z1499 u95 95)⟩⟩,⟨⟨(R u102 Z289 102),(R u49 Z2551 49),(R Z5206 u124 124),(R u102 Z289 102)⟩,⟨(R u15 Z737 15),Z2879,(R (R Z6741 u68 68) u104 104),(R u15 Z737 15)⟩,⟨Z1168,Z3517,(R (R Z6952 u88 88) u104 104),Z1168⟩,⟨(R Z1814 u100 100),Z4768,(R (R Z7258 u82 82) u104 104),(R Z1814 u100 100)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R u110 (R u102 Z1968 102) 110),(R Z4882 u126 126),Z7458⟩,⟨(R (R (R Z403 u80 80) u88 88) u104 104),(R (R Z2694 u100 100) u124 124),(R (R Z5417 u124 124) u126 126),(R (R (R Z403 u80 80) u88 88) u104 104)⟩,⟨Z967,(R u127 (R u107 Z3056 107) 127),(R Z6785 u68 68),Z967⟩,⟨Z1280,Z3773,(R Z7082 u88 88),Z1280⟩⟩,⟨⟨(R u65 Z126 65),(R u58 Z2156 58),(R Z4937 u76 76),(R (R Z7549 u88 88) u104 104)⟩,⟨(R (R (R Z509 u76 76) u90 90) u106 106),Z2753,(R (R Z5652 u124 124) u126 126),(R (R (R Z509 u76 76) u90 90) u106 106)⟩,⟨Z1038,(R u63 Z3265 63),(R (R Z6849 u68 68) u104 104),Z1038⟩,⟨(R u92 Z1376 92),Z3878,(R Z7145 u104 104),(R u92 Z1376 92)⟩⟩,⟨⟨(R u65 Z226 65),(R u113 Z2530 113),(R (R Z5087 u78 78) u126 126),(R Z7830 u104 104)⟩,⟨(R u15 Z622 15),(R u127 Z2840 127),(R Z6721 u68 68),(R u15 Z622 15)⟩,⟨Z1089,Z3454,(R Z6914 u82 82),Z1089⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z4735 u76 76),(R (R Z7206 u82 82) u88 88),(R u63 (R u15 Z1572 15) 63)⟩⟩,⟨⟨(R u15 Z320 15),(R u49 Z2609 49),(R Z5221 u126 126),(R u15 Z320 15)⟩,⟨(R (R (R (R u79 Z757 79) u80 80) u95 95) u111 111),(R (R (R Z2909 u88 88) u104 104) u128 128),(R (R Z6748 u68 68) u82 82),(R (R (R (R u79 Z757 79) u80 80) u95 95) u111 111)⟩,⟨(R (R Z1177 u88 88) u95 95),Z3574,(R Z6994 u104 104),(R (R Z1177 u88 88) u95 95)⟩,⟨(R u36 Z1824 36),(R Z4783 u126 126),(R (R Z7275 u82 82) u104 104),(R u36 Z1824 36)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R u36 Z1834 36),Z4796,(R Z7355 u104 104)⟩,⟨(R u79 Z340 79),(R u113 Z2624 113),(R Z5311 u126 126),(R u79 Z340 79)⟩,⟨(R u49 (R u1 Z827 1) 49),(R u113 Z2956 113),(R (R Z6755 u68 68) u82 82),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1186,Z3595,(R Z7019 u104 104),Z1186⟩⟩,⟨⟨(R u1 Z40 1),Z2015,(R (R Z4897 u109 109) u126 126),(R (R Z7494 u88 88) u104 104)⟩,⟨(R u65 Z446 65),(R (R Z2699 u100 100) u124 124),(R Z5486 u124 124),(R u65 Z446 65)⟩,⟨Z974,(R u63 Z3140 63),(R (R Z6798 u68 68) u88 88),Z974⟩,⟨(R u26 Z1296 26),Z3823,(R Z7092 u88 88),(R u26 Z1296 26)⟩⟩,⟨⟨Z158,(R Z2319 u46 46),(R (R Z4964 u76 76) u124 124),Z7739⟩,⟨(R u79 Z550 79),(R Z2779 u38 38),(R Z5835 u124 124),(R u79 Z550 79)⟩,⟨Z1072,Z3372,(R (R Z6867 u68 68) u104 104),Z1072⟩,⟨(R Z1470 u30 30),Z3883,(R (R Z7174 u82 82) u88 88),(R Z1470 u30 30)⟩⟩,⟨⟨Z258,Z2541,(R Z5135 u78 78),Z258⟩,⟨(R (R Z694 u30 30) u46 46),(R u127 Z2852 127),(R Z6729 u68 68),(R (R Z694 u30 30) u46 46)⟩,⟨Z1112,Z3465,Z6936,Z1112⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z4744 u76 76) u106 106),(R (R Z7220 u82 82) u104 104),(R u113 (R u65 Z1695 65) 113)⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),Z1886,(R Z4811 u124 124),(R (R Z7404 u88 88) u104 104)⟩,⟨Z356,(R u113 Z2636 113),(R Z5325 u124 124),Z356⟩,⟨(R u113 (R u65 Z857 65) 113),(R u58 Z2977 58),(R (R Z6765 u68 68) u88 88),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1194,Z3639,(R (R Z7039 u82 82) u88 88),Z1194⟩⟩,⟨⟨(R u1 Z44 1),(R u36 Z2037 36),(R (R Z4906 u76 76) u78 78),(R Z7528 u88 88)⟩,⟨(R u26 Z465 26),(R u49 Z2719 49),(R Z5506 u124 124),(R u26 Z465 26)⟩,⟨Z982,(R u63 Z3239 63),(R (R Z6811 u68 68) u104 104),Z982⟩,⟨Z1355,Z3858,Z7104,Z1355⟩⟩,⟨⟨Z194,(R u49 Z2514 49),(R (R Z5000 u76 76) u124 124),Z7756⟩,⟨(R Z586 u28 28),(R u102 Z2795 102),(R (R Z5872 u124 124) u126 126),(R Z586 u28 28)⟩,⟨Z1077,Z3393,(R Z6894 u104 104),Z1077⟩,⟨(R u94 Z1480 94),(R (R Z4668 u106 106) u124 124),(R Z7192 u82 82),(R u94 Z1480 94)⟩⟩,⟨⟨(R Z273 u38 38),(R u49 Z2548 49),(R (R Z5191 u78 78) u126 126),(R Z273 u38 38)⟩,⟨(R u15 Z732 15),Z2874,(R Z6738 u68 68),(R u15 Z732 15)⟩,⟨Z1153,Z3495,Z6944,Z1153⟩,⟨Z1712,(R (R Z4761 u78 78) u106 106),(R (R Z7250 u82 82) u104 104),Z1712⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u102 Z1957 102),(R Z4842 u106 106),(R Z7446 u104 104)⟩,⟨Z369,Z2669,(R (R Z5410 u109 109) u124 124),Z369⟩,⟨Z940,(R u63 Z3025 63),(R (R Z6779 u68 68) u88 88),Z940⟩,⟨(R Z1203 u32 32),Z3756,(R Z7051 u82 82),(R Z1203 u32 32)⟩⟩,⟨⟨(R u65 Z70 65),(R (R Z2134 u106 106) u109 109),(R Z4921 u76 76),(R Z7537 u88 88)⟩,⟨(R u26 Z478 26),(R u113 Z2739 113),(R (R Z5637 u106 106) u126 126),(R u26 Z478 26)⟩,⟨(R u92 Z1005 92),(R u127 Z3254 127),(R Z6842 u68 68),(R u92 Z1005 92)⟩,⟨(R u92 Z1370 92),Z3866,Z7134,(R u92 Z1370 92)⟩⟩,⟨⟨(R u1 Z213 1),(R u113 Z2526 113),(R (R Z5055 u76 76) u126 126),Z7794⟩,⟨(R (R Z591 u28 28) u44 44),(R u63 Z2815 63),(R Z6716 u68 68),(R (R Z591 u28 28) u44 44)⟩,⟨Z1083,Z3437,(R Z6907 u82 82),Z1083⟩,⟨(R u96 (R u94 Z1528 94) 96),(R (R Z4732 u124 124) u126 126),(R Z7200 u82 82),(R u96 (R u94 Z1528 94) 96)⟩⟩,⟨⟨(R Z294 u78 78),(R u113 Z2568 113),(R Z5207 u126 126),(R Z294 u78 78)⟩,⟨(R u15 Z741 15),Z2880,(R Z6742 u68 68),(R u15 Z741 15)⟩,⟨Z1171,Z3536,(R Z6957 u88 88),Z1171⟩,⟨(R u36 Z1819 36),Z4769,(R Z7262 u82 82),(R u36 Z1819 36)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R u102 Z1969 102),(R Z4886 u106 106),(R Z7461 u104 104)⟩,⟨(R (R (R (R Z404 u68 68) u80 80) u88 88) u104 104),(R Z2695 u124 124),(R Z5441 u124 124),(R (R (R (R Z404 u68 68) u80 80) u88 88) u104 104)⟩,⟨Z969,(R u127 (R u107 Z3063 107) 127),(R (R Z6786 u68 68) u104 104),Z969⟩,⟨(R Z1282 u90 90),Z3794,(R Z7085 u88 88),(R Z1282 u90 90)⟩⟩,⟨⟨(R u65 Z127 65),(R u108 (R u107 Z2217 107) 108),(R Z4939 u76 76),(R (R Z7550 u88 88) u104 104)⟩,⟨(R (R (R Z510 u78 78) u90 90) u106 106),Z2768,(R (R Z5691 u106 106) u124 124),(R (R (R Z510 u78 78) u90 90) u106 106)⟩,⟨Z1045,(R u63 Z3266 63),(R Z6853 u68 68),Z1045⟩,⟨(R Z1393 u95 95),Z3879,(R Z7155 u104 104),(R Z1393 u95 95)⟩⟩,⟨⟨(R u65 Z232 65),(R u113 Z2531 113),(R Z5094 u78 78),(R u65 Z232 65)⟩,⟨(R u15 Z634 15),(R u127 Z2841 127),(R Z6722 u68 68),(R u15 Z634 15)⟩,⟨Z1092,Z3456,(R Z6915 u82 82),Z1092⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z4736 u76 76),(R (R (R Z7208 u82 82) u88 88) u104 104),(R u63 (R u15 Z1573 15) 63)⟩⟩,⟨⟨(R u79 Z328 79),(R u49 Z2610 49),Z5289,(R u79 Z328 79)⟩,⟨(R u15 Z759 15),(R (R (R Z2910 u88 88) u104 104) u128 128),(R (R Z6749 u68 68) u82 82),(R u15 Z759 15)⟩,⟨(R (R Z1179 u88 88) u95 95),Z3575,Z6999,(R (R Z1179 u88 88) u95 95)⟩,⟨(R u36 Z1825 36),Z4784,(R (R Z7276 u82 82) u104 104),(R u36 Z1825 36)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R u36 Z1837 36),(R Z4797 u124 124),(R Z7381 u104 104)⟩,⟨(R u79 Z343 79),(R u113 Z2632 113),(R (R Z5312 u124 124) u126 126),(R u79 Z343 79)⟩,⟨(R u49 (R u1 Z830 1) 49),(R u113 Z2958 113),(R (R (R Z6757 u68 68) u82 82) u104 104),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1188,Z3613,(R Z7020 u104 104),Z1188⟩⟩,⟨⟨(R u1 Z41 1),(R (R Z2025 u104 104) u111 111),(R Z4901 u124 124),(R Z7522 u88 88)⟩,⟨(R u65 Z449 65),Z2700,(R Z5487 u126 126),(R u65 Z449 65)⟩,⟨Z976,(R u127 Z3163 127),(R (R (R Z6799 u68 68) u88 88) u104 104),Z976⟩,⟨(R u58 (R u26 Z1297 26) 58),Z3828,(R Z7093 u88 88),(R u58 (R u26 Z1297 26) 58)⟩⟩,⟨⟨(R u36 Z159 36),(R u63 (R u15 Z2417 15) 63),(R (R Z4965 u76 76) u126 126),(R Z7741 u104 104)⟩,⟨(R u107 (R u79 Z551 79) 107),(R u102 Z2782 102),(R (R (R Z5845 u106 106) u109 109) u124 124),(R u107 (R u79 Z551 79) 107)⟩,⟨Z1074,Z3375,(R Z6881 u68 68),Z1074⟩,⟨(R Z1471 u30 30),(R (R Z4665 u106 106) u124 124),(R (R Z7181 u82 82) u104 104),(R Z1471 u30 30)⟩⟩,⟨⟨Z261,(R u49 Z2545 49),(R (R Z5175 u78 78) u106 106),Z261⟩,⟨(R (R Z695 u30 30) u46 46),Z2855,(R (R Z6731 u68 68) u82 82),(R (R Z695 u30 30) u46 46)⟩,⟨(R (R Z1125 u82 82) u88 88),Z3488,Z6937,(R (R Z1125 u82 82) u88 88)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z4748 u76 76),(R Z7224 u82 82),(R u113 (R u65 Z1701 65) 113)⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),(R Z1894 u38 38),(R Z4812 u126 126),(R Z7408 u88 88)⟩,⟨Z359,Z2647,(R Z5400 u106 106),Z359⟩,⟨(R u26 Z875 26),(R u58 (R u26 Z2978 26) 58),(R Z6771 u68 68),(R u26 Z875 26)⟩,⟨Z1195,Z3661,(R Z7043 u82 82),Z1195⟩⟩,⟨⟨(R u1 Z45 1),(R u36 Z2049 36),(R (R Z4918 u76 76) u78 78),(R Z7529 u88 88)⟩,⟨(R u26 Z471 26),(R u113 Z2727 113),(R Z5507 u126 126),(R u26 Z471 26)⟩,⟨Z983,(R u63 Z3242 63),(R Z6815 u68 68),Z983⟩,⟨(R Z1364 u28 28),Z3860,Z7105,(R Z1364 u28 28)⟩⟩,⟨⟨(R u1 Z200 1),(R u49 Z2515 49),(R (R (R Z5040 u76 76) u106 106) u124 124),Z7766⟩,⟨(R (R Z588 u28 28) u44 44),(R Z2801 u126 126),(R Z5959 u68 68),(R (R Z588 u28 28) u44 44)⟩,⟨Z1079,Z3432,Z6899,Z1079⟩,⟨(R u94 Z1481 94),(R (R Z4670 u106 106) u126 126),(R Z7193 u82 82),(R u94 Z1481 94)⟩⟩,⟨⟨(R u102 Z277 102),(R u58 (R u49 Z2549 49) 58),Z5193,(R u102 Z277 102)⟩,⟨(R u15 Z734 15),Z2875,(R Z6739 u68 68),(R u15 Z734 15)⟩,⟨Z1154,Z3496,(R Z6950 u88 88),Z1154⟩,⟨(R Z1737 u38 38),(R (R Z4766 u78 78) u124 124),(R Z7254 u82 82),(R Z1737 u38 38)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u110 (R u102 Z1959 102) 110),(R Z4847 u124 124),Z7450⟩,⟨Z372,Z2680,(R (R Z5411 u109 109) u126 126),Z372⟩,⟨Z949,(R u63 Z3036 63),(R Z6783 u68 68),Z949⟩,⟨Z1235,Z3763,(R Z7061 u104 104),Z1235⟩⟩,⟨⟨(R u1 Z91 1),(R u58 Z2144 58),(R Z4922 u76 76),(R (R Z7539 u88 88) u104 104)⟩,⟨(R (R (R Z506 u76 76) u78 78) u90 90),(R u113 Z2744 113),(R Z5650 u124 124),(R (R (R Z506 u76 76) u78 78) u90 90)⟩,⟨(R (R (R Z1019 u68 68) u82 82) u88 88),(R u127 Z3257 127),(R Z6845 u68 68),(R (R (R Z1019 u68 68) u82 82) u88 88)⟩,⟨(R u92 Z1371 92),Z3873,(R Z7138 u104 104),(R u92 Z1371 92)⟩⟩,⟨⟨(R u65 Z221 65),(R u113 Z2527 113),(R (R (R Z5056 u76 76) u124 124) u126 126),(R Z7800 u104 104)⟩,⟨(R u15 Z619 15),(R u127 Z2834 127),(R (R Z6717 u68 68) u88 88),(R u15 Z619 15)⟩,⟨Z1086,Z3451,(R Z6908 u82 82),Z1086⟩,⟨(R (R u94 (R (R Z1551 u78 78) u90 90) 94) u126 126),(R (R Z4733 u76 76) u78 78),(R (R Z7202 u82 82) u88 88),(R (R u94 (R (R Z1551 u78 78) u90 90) 94) u126 126)⟩⟩,⟨⟨(R u15 Z308 15),(R u113 Z2570 113),Z5219,(R u15 Z308 15)⟩,⟨(R u79 Z748 79),Z2886,(R Z6745 u68 68),(R u79 Z748 79)⟩,⟨Z1174,Z3547,(R Z6964 u104 104),Z1174⟩,⟨(R u36 Z1821 36),Z4781,(R Z7263 u82 82),(R u36 Z1821 36)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u110 (R u102 Z1970 102) 110),(R (R Z4887 u106 106) u124 124),(R Z7468 u104 104)⟩,⟨(R (R (R (R Z405 u68 68) u80 80) u88 88) u104 104),(R Z2696 u100 100),(R Z5442 u126 126),(R (R (R (R Z405 u68 68) u80 80) u88 88) u104 104)⟩,⟨Z970,(R (R Z3096 u28 28) u44 44),(R Z6790 u68 68),Z970⟩,⟨(R Z1283 u90 90),Z3810,(R Z7086 u88 88),(R Z1283 u90 90)⟩⟩,⟨⟨(R u65 Z128 65),(R u108 (R u107 Z2219 107) 108),(R (R Z4950 u76 76) u124 124),(R Z7564 u88 88)⟩,⟨(R (R (R (R Z511 u76 76) u78 78) u90 90) u106 106),(R Z2776 u38 38),(R (R Z5700 u109 109) u124 124),(R (R (R (R Z511 u76 76) u78 78) u90 90) u106 106)⟩,⟨Z1046,(R u63 Z3269 63),(R Z6854 u68 68),Z1046⟩,⟨(R u96 (R u92 Z1425 92) 96),Z3880,(R Z7156 u104 104),(R u96 (R u92 Z1425 92) 96)⟩⟩,⟨⟨(R u65 Z237 65),(R u113 Z2533 113),(R (R Z5095 u78 78) u106 106),(R u65 Z237 65)⟩,⟨(R u79 Z656 79),(R u127 Z2846 127),(R Z6723 u68 68),(R u79 Z656 79)⟩,⟨Z1095,Z3458,(R Z6925 u104 104),Z1095⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z4738 u76 76),(R (R Z7212 u82 82) u88 88),(R u49 (R u1 Z1669 1) 49)⟩⟩,⟨⟨(R u79 Z331 79),(R u113 Z2621 113),(R (R Z5296 u106 106) u124 124),(R u79 Z331 79)⟩,⟨(R u15 Z760 15),(R (R (R Z2911 u88 88) u104 104) u128 128),(R (R (R Z6750 u68 68) u82 82) u88 88),(R u15 Z760 15)⟩,⟨(R (R Z1180 u88 88) u95 95),Z3589,(R Z7002 u104 104),(R (R Z1180 u88 88) u95 95)⟩,⟨(R u36 Z1828 36),Z4786,(R Z7290 u82 82),(R u36 Z1828 36)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p11278 ok11278)
