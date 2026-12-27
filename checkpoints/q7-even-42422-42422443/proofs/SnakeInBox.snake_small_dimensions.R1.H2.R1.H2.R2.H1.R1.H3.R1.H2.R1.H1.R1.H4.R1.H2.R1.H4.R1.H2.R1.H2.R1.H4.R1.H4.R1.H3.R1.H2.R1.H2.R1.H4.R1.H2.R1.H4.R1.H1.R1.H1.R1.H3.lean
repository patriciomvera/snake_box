import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H4_R1_H1_R1_H1_R1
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
private def s27954 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3440975) (lf 90117) (lf 90117)) (node (lf 1319055) (lf 6862891440528599253016) (lf 1319055) (lf 1319055)) (node (lf 15503909063) (lf 882810540257738772) (lf 15503909063) (lf 15503909063)) (node (lf 893009) (lf 7748461254658811691028) (lf 893009) (lf 893009))) (node (node (lf 92918464454789) (lf 3383707) (lf 92918464454789) (lf 92918464454789)) (node (lf 127005338427527) (lf 8265069172313467502620) (lf 127005338427527) (lf 127005338427527)) (node (lf 981902380672499858) (lf 122607492530226) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 16712130745) (lf 882796793678037030) (lf 16712130745) (lf 16712130745))) (node (node (lf 5435957257) (lf 119859855032410) (lf 5435957257) (lf 5435957257)) (node (lf 12550824083) (lf 8043645202929371578414) (lf 12550824083) (lf 12550824083)) (node (lf 68725718556701) (lf 122609103142986) (lf 68725718556701) (lf 68725718556701)) (node (lf 2056431) (lf 107759387836476) (lf 2056431) (lf 2056431))) (node (node (lf 10330428900450345598984) (lf 6715299469142098378768) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 33539064487979) (lf 8265123247394833252438) (lf 33539064487979) (lf 33539064487979)) (node (lf 15638241445) (lf 882780301003620360) (lf 15638241445) (lf 15638241445)) (node (lf 3473695) (lf 1098993765584617552) (lf 3473695) (lf 3473695)))) (node (node (node (lf 7158066364012550996100) (lf 3391835) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 4362346525) (lf 6862972505321892069400) (lf 4362346525) (lf 4362346525)) (node (lf 12175256455500754599946) (lf 860288694903832612) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 16309182643) (lf 7748524305053594992660) (lf 16309182643) (lf 16309182643))) (node (node (lf 5033517067) (lf 92368640958480) (lf 5033517067) (lf 5033517067)) (node (lf 1044936279962468516) (lf 1116988376374771758) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 12544308438262509879316) (lf 1098983324787834936) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 8255266907) (lf 1098971775352274986) (lf 8255266907) (lf 8255266907))) (node (node (lf 14161191059) (lf 878304194132918326) (lf 14161191059) (lf 14161191059)) (node (lf 101167016476820) (lf 864791189650931766) (lf 101167016476820) (lf 101167016476820)) (node (lf 1826911) (lf 134155384815696) (lf 1826911) (lf 1826911)) (node (lf 8658034753) (lf 120953527566396) (lf 8658034753) (lf 8658034753))) (node (node (lf 3959660571) (lf 8043483056850111528976) (lf 3959660571) (lf 3959660571)) (node (lf 1423205656265465914) (lf 860288693024784392) (lf 1423205656265465914) (lf 1423205656265465914)) (node (lf 1908841) (lf 801717703512834060) (lf 1908841) (lf 1908841)) (lf 3326251))) (node (node (node (lf 13221601413) (lf 3228003) (lf 13221601413) (lf 13221601413)) (node (lf 15100813457) (lf 1134990677303263256) (lf 15100813457) (lf 15100813457)) (node (lf 120959836651660) (lf 1044940127917113380) (lf 120959836651660) (lf 120959836651660)) (node (lf 16980582645) (lf 1044916484659019796) (lf 16980582645) (lf 16980582645))) (node (node (lf 1206980094371930116) (lf 878301993096364056) (lf 1206980094371930116) (lf 1206980094371930116)) (node (lf 11409850508) (lf 963875884648546368) (lf 11409850508) (lf 11409850508)) (node (lf 2040033) (lf 134153237332028) (lf 2040033) (lf 2040033)) (node (lf 68727732019261) (lf 1098976173398556722) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 10182981046451145187332) (lf 927848738507571264) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 7010591510958326464662) (lf 9298140900131284402234) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 15101304993) (lf 134153237332076) (lf 15101304993) (lf 15101304993)) (node (lf 3293443) (lf 107759387934788) (lf 3293443) (lf 3293443))) (node (node (lf 33537319477269) (lf 7084333429808762830864) (lf 33537319477269) (lf 33537319477269)) (node (lf 140750441922744) (lf 122604674187272) (lf 140750441922744) (lf 140750441922744)) (node (lf 7449960523) (lf 1044912086343876620) (lf 7449960523) (lf 7449960523)) (lf 3359035))) (node (node (node (lf 11208417415) (lf 3309941) (lf 11208417415) (lf 11208417415)) (node (lf 1384613) (lf 7084333436405832597532) (lf 1384613) (lf 1384613)) (node (lf 8781650092016033906830) (lf 122606955495466) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16577880247) (lf 945846087204864036) (lf 16577880247) (lf 16577880247))) (node (node (lf 11745239183) (lf 878304192388087836) (lf 11745239183) (lf 11745239183)) (node (lf 1071961176664227982) (lf 1117015864165466208) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 120410684874907) (lf 107764958199876) (lf 120410684874907) (lf 120410684874907)) (node (lf 139105000128732) (lf 7748515317645549535288) (lf 139105000128732) (lf 139105000128732))) (node (node (lf 10268893331) (lf 138551552344148) (lf 10268893331) (lf 10268893331)) (node (lf 106115288719529) (lf 1008919572671791182) (lf 106115288719529) (lf 106115288719529)) (node (lf 1925315) (lf 7748371176069194350600) (lf 1925315) (lf 1925315)) (node (lf 3457297) (lf 108858899562566) (lf 3457297) (lf 3457297))) (node (node (lf 990879889489084564) (lf 9150449830861283524624) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 1459221259480481796) (lf 76972189941772) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 7449927759) (lf 7453250299084138692628) (lf 7449927759) (lf 7449927759)) (lf 3195205)))) (node (node (node (node (lf 1106053) (lf 3244369) (lf 1106053) (lf 1106053)) (node (lf 1269903) (lf 783718704340123672) (lf 1269903) (lf 1269903)) (node (lf 1908935) (lf 105013293219860) (lf 1908935) (lf 1908935)) (node (lf 7852679251) (lf 81369229656084) (lf 7852679251) (lf 7852679251))) (node (node (lf 11342520453) (lf 3539327) (lf 11342520453) (lf 11342520453)) (node (lf 8486285992611741450374) (lf 1134992876326518812) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 51132995625029) (lf 1099000916571226162) (lf 51132995625029) (lf 51132995625029)) (node (lf 136905641238713) (lf 7231925411090868355114) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 79724123619464) (lf 878301994572759086) (lf 79724123619464) (lf 79724123619464)) (node (lf 133603213598867) (lf 1008901980485746734) (lf 133603213598867) (lf 133603213598867)) (node (lf 12839492372788973043740) (lf 1099000918181838922) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 2023647) (lf 1044943972181000252) (lf 2023647) (lf 2023647))) (node (node (lf 10268893333) (lf 684626313834856464) (lf 10268893333) (lf 10268893333)) (node (lf 94905178124558541550665754) (lf 9298167937122211463254) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 7047274567) (lf 945830694042075144) (lf 7047274567) (lf 7047274567)) (node (lf 3195173) (lf 127550597431376) (lf 3195173) (lf 3195173)))) (node (node (node (lf 4630585349) (lf 3244381) (lf 4630585349) (lf 4630585349)) (node (lf 6509830169) (lf 9150368770466037219352) (lf 6509830169) (lf 6509830169)) (node (lf 15772278987) (lf 1004410480049553444) (lf 15772278987) (lf 15772278987)) (node (lf 66528306159701) (lf 7748542319452104507412) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 13624254603) (lf 878304191582781456) (lf 13624254603) (lf 13624254603)) (node (lf 1400875) (lf 927841590071377974) (lf 1400875) (lf 1400875)) (node (lf 12617996332616565440534) (lf 122608700391484) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 16980599019) (lf 945853783786094642) (lf 16980599019) (lf 16980599019))) (node (node (lf 14161240211) (lf 963877534855512118) (lf 14161240211) (lf 14161240211)) (node (lf 134152365310100) (lf 1116992771199762486) (lf 134152365310100) (lf 134152365310100)) (node (lf 778319) (lf 115455969452114) (lf 778319) (lf 778319)) (node (lf 17249050873) (lf 7748524331441874059332) (lf 17249050873) (lf 17249050873))) (node (node (lf 10537361555) (lf 819747500822282256) (lf 10537361555) (lf 10537361555)) (node (lf 532543) (lf 1004410478170505224) (lf 532543) (lf 532543)) (node (lf 16712016103) (lf 882782497342455820) (lf 16712016103) (lf 16712016103)) (lf 3162419))) (node (node (node (lf 1105927) (lf 3309929) (lf 1105927) (lf 1105927)) (node (lf 319523) (lf 783718704608559132) (lf 319523) (lf 319523)) (node (lf 61028197556295) (lf 1098983323445657636) (lf 61028197556295) (lf 61028197556295)) (node (lf 2023543) (lf 828752495416639524) (lf 2023543) (lf 2023543))) (node (node (lf 10537279629) (lf 107212584943640) (lf 10537279629) (lf 10537279629)) (node (lf 1343628) (lf 1135012670488936512) (lf 1343628) (lf 1343628)) (node (lf 1794139) (lf 909834889686761540) (lf 1794139) (lf 1794139)) (node (lf 68727329235005) (lf 990889781804892210) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 10537345173) (lf 1008913531800387648) (lf 10537345173) (lf 10537345173)) (node (lf 9076653868811560468630) (lf 8265069192104676802624) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 876647) (lf 7231754255613330292744) (lf 876647) (lf 876647)) (node (lf 3178761) (lf 945863681135755332) (lf 3178761) (lf 3178761))) (node (node (lf 51131384569869) (lf 8264925050528321617936) (lf 51131384569869) (lf 51131384569869)) (node (lf 1597507) (lf 1004384090159480844) (lf 1597507) (lf 1597507)) (node (lf 16040943787) (lf 7231862348601457147924) (lf 16040943787) (lf 16040943787)) (lf 3522875))) (node (node (node (lf 13745036271623) (lf 3449251) (lf 13745036271623) (lf 13745036271623)) (node (lf 1876133) (lf 6863008536317934354460) (lf 1876133) (lf 1876133)) (node (lf 6510223377) (lf 122606955659306) (lf 6510223377) (lf 6510223377)) (node (lf 9150697582724241866934) (lf 1098968476817162276) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 11745222791) (lf 963877533110681628) (lf 11745222791) (lf 11745222791)) (node (lf 385041) (lf 7084369475098456277038) (lf 385041) (lf 385041)) (node (lf 9224371956933029609626) (lf 1099000917779185732) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 1056863) (lf 101162318168120) (lf 1056863) (lf 1056863))) (node (node (lf 14429642899) (lf 1135024766928781398) (lf 14429642899) (lf 14429642899)) (node (lf 12953526441) (lf 9150548944137946316878) (lf 12953526441) (lf 12953526441)) (node (lf 1876069) (lf 801715507710803976) (lf 1876069) (lf 1876069)) (node (lf 3375385) (lf 945866977925791818) (lf 3375385) (lf 3375385))) (node (node (lf 270359) (lf 8265069165716397735952) (lf 270359) (lf 270359)) (node (lf 1613957) (lf 1004418175020449804) (lf 1613957) (lf 1613957)) (node (lf 16040911055) (lf 9002776801278559600660) (lf 16040911055) (lf 16040911055)) (lf 3342661)))) (node (node (node (node (lf 1138823) (lf 3391829) (lf 1138823) (lf 1138823)) (node (lf 1564823) (lf 927833892416241688) (lf 1564823) (lf 1564823)) (node (lf 1613961) (lf 990873288258060308) (lf 1613961) (lf 1613961)) (node (lf 7718199347) (lf 7453367392674450538516) (lf 7718199347) (lf 7718199347))) (node (node (lf 11342651529) (lf 107214866432035) (lf 11342651529) (lf 11342651529)) (node (lf 92919941079177) (lf 9298140883638609985564) (lf 92919941079177) (lf 92919941079177)) (node (lf 46734814781461) (lf 1004411580903374904) (lf 46734814781461) (lf 46734814781461)) (node (lf 16712016057) (lf 93465736609834) (lf 16712016057) (lf 16712016057))) (node (node (lf 1204243) (lf 878307492130979886) (lf 1204243) (lf 1204243)) (node (lf 16443187379) (lf 8265123225404600696878) (lf 16443187379) (lf 16443187379)) (node (lf 16980353243) (lf 122610311200848) (lf 16980353243) (lf 16980353243)) (node (lf 9445859000902036996286) (lf 111057922768956) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 10805780629) (lf 9150269686876188377104) (lf 10805780629) (lf 10805780629)) (node (lf 1126004372998078634) (lf 115461539487826) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 16040927463) (lf 1098953083654373384) (lf 16040927463) (lf 16040927463)) (node (lf 3326245) (lf 1044950569519480914) (lf 3326245) (lf 3326245)))) (node (node (node (lf 2483200005) (lf 3408225) (lf 2483200005) (lf 2483200005)) (node (lf 10805813401) (lf 837753099212242968) (lf 10805813401) (lf 10805813401)) (node (lf 14832722117) (lf 909817291058266148) (lf 14832722117) (lf 14832722117)) (node (lf 66528306045013) (lf 1044916484390387732) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 13624500363) (lf 963877532305375248) (lf 13624500363) (lf 13624500363)) (node (lf 12550791339) (lf 1116992774421282870) (lf 12550791339) (lf 12550791339)) (node (lf 14430134423) (lf 115461539381308) (lf 14430134423) (lf 14430134423)) (node (lf 16846315707) (lf 882803390747803698) (lf 16846315707) (lf 16846315707))) (node (node (lf 15944596496403) (lf 1135014320695902262) (lf 15944596496403) (lf 15944596496403)) (node (lf 31339772796951) (lf 7600923351756606799930) (lf 31339772796951) (lf 31339772796951)) (node (lf 1827023) (lf 1099000918718709842) (lf 1827023) (lf 1827023)) (node (lf 17249018049) (lf 909834882237677636) (lf 17249018049) (lf 17249018049))) (node (node (lf 12550627475) (lf 92368641097744) (lf 12550627475) (lf 12550627475)) (node (lf 1581247) (lf 74773166686216) (lf 1581247) (lf 1581247)) (node (lf 136904835899561) (lf 1098955282677465100) (lf 136904835899561) (lf 136904835899561)) (lf 3309875))) (node (node (node (lf 2617368583) (lf 3260781) (lf 2617368583) (lf 2617368583)) (node (lf 1368227) (lf 92369446404124) (lf 1368227) (lf 1368227)) (node (lf 131405532717255) (lf 1004423674323501094) (lf 131405532717255) (lf 131405532717255)) (node (lf 8121147447) (lf 882795692287361060) (lf 8121147447) (lf 8121147447))) (node (node (lf 1286285) (lf 1008913529116033048) (lf 1286285) (lf 1286285)) (node (lf 61026049810471) (lf 136350717116500) (lf 61026049810471) (lf 61026049810471)) (node (lf 104575551798932480008470554) (lf 107758515519556) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 114852675792889672121417788) (lf 891813885987225656) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 1237015) (lf 963883583041880142) (lf 1237015) (lf 1237015)) (node (lf 66524279136281) (lf 1008911876090396736) (lf 66524279136281) (lf 66524279136281)) (node (lf 1925349) (lf 7231790284410349322248) (lf 1925349) (lf 1925349)) (node (lf 3293449) (lf 9003002007648207601732) (lf 3293449) (lf 3293449))) (node (node (lf 86322065875085) (lf 9150404794865009737744) (lf 86322065875085) (lf 86322065875085)) (node (lf 680003) (lf 1004393985764278284) (lf 680003) (lf 680003)) (node (lf 8389501029) (lf 6567788569145960087572) (lf 8389501029) (lf 8389501029)) (lf 3326269))) (node (node (node (lf 1188959098322862084) (lf 3219847) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 10847144912192639614982) (lf 8264979100320919928860) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 63228026200147) (lf 105014769844266) (lf 63228026200147) (lf 63228026200147)) (node (lf 13872528070710259515496) (lf 990882085223497764) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 1187857) (lf 1135014318951071772) (lf 1187857) (lf 1187857)) (node (lf 63225878470707) (lf 9297978763947629002798) (lf 63225878470707) (lf 63225878470707)) (node (lf 68725987057755) (lf 1004418178912763974) (lf 68725987057755) (lf 68725987057755)) (node (lf 974943) (lf 9003002001051137835064) (lf 974943) (lf 974943))) (node (node (lf 7896026202252887867526) (lf 1117015863829921888) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 16711622825) (lf 9298140911126400680014) (lf 16711622825) (lf 16711622825)) (node (lf 7047258149) (lf 74772159889416) (lf 7047258149) (lf 7047258149)) (node (lf 3522841) (lf 8117513259410799607882) (lf 3522841) (lf 3522841))) (node (node (lf 221199) (lf 1008885487811330064) (lf 221199) (lf 221199)) (node (lf 47834057990151) (lf 1098983321835044876) (lf 47834057990151) (lf 47834057990151)) (node (lf 7449976937) (lf 7748434233061047418900) (lf 7449976937) (lf 7449976937)) (lf 3260743)))) (node (node (node (node (lf 1204363) (lf 3424599) (lf 1204363) (lf 1204363)) (node (lf 8191210140627507527822) (lf 1008898685709058072) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 1663051) (lf 860280998322323492) (lf 1663051) (lf 1663051)) (node (lf 16443662515) (lf 8560172037099036901396) (lf 16443662515) (lf 16443662515))) (node (node (lf 2885787659) (lf 123158389325859) (lf 2885787659) (lf 2885787659)) (node (lf 101716168319113) (lf 837765199477293102) (lf 101716168319113) (lf 101716168319113)) (node (lf 64327672045589) (lf 1004418177973239864) (lf 64327672045589) (lf 64327672045589)) (node (lf 8389615723) (lf 990885382684540970) (lf 8389615723) (lf 8389615723))) (node (node (lf 5570453523) (lf 981891932828155950) (lf 5570453523) (lf 5570453523)) (node (lf 12416491669) (lf 9298276001523035996206) (lf 12416491669) (lf 12416491669)) (node (lf 15101304989) (lf 12818677840) (lf 15101304989) (lf 15101304989)) (node (lf 8658067553) (lf 7248412732) (lf 8658067553) (lf 8658067553))) (node (node (lf 12416458905) (lf 6862891436130552741904) (lf 12416458905) (lf 12416458905)) (node (lf 68723839311931) (lf 1004384089891045384) (lf 68723839311931) (lf 68723839311931)) (node (lf 16040911015) (lf 1098953083654602760) (lf 16040911015) (lf 16040911015)) (node (lf 3309863) (lf 9003056064037875679324) (lf 3309863) (lf 3309863)))) (node (node (node (lf 10000343173) (lf 3514795) (lf 10000343173) (lf 10000343173)) (node (lf 10805780625) (lf 9298023787849274884120) (lf 10805780625) (lf 10805780625)) (node (lf 14765605060) (lf 122606553006116) (lf 14765605060) (lf 14765605060)) (node (lf 13724918087124272316500) (lf 8560235087493820203028) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 9887580933094851559428) (lf 1135014318145765392) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 15772115115) (lf 1116994973444538426) (lf 15772115115) (lf 15772115115)) (node (lf 16711950551) (lf 7248273468) (lf 16711950551) (lf 16711950551)) (node (lf 9298289549712696230074) (lf 8560199075189475590194) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 10182728842672787832836) (lf 963877535123947578) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 93696104730989123407757334) (lf 1135009369000935482) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 12987084341976450695200) (lf 1099000919389798492) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 3187075) (lf 9002920942854914785348) (lf 3187075) (lf 3187075))) (node (node (lf 14698373275) (lf 1116985076229275664) (lf 14698373275) (lf 14698373275)) (node (lf 1581121) (lf 990866691188293640) (lf 1581121) (lf 1581121)) (node (lf 1925227) (lf 891789697402585100) (lf 1925227) (lf 1925227)) (lf 3506487))) (node (node (node (lf 11208302727) (lf 3482023) (lf 11208302727) (lf 11208302727)) (node (lf 160531180961796) (lf 1116985077034582044) (lf 160531180961796) (lf 160531180961796)) (node (lf 1071978770998051014) (lf 860285396771553322) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 16712130803) (lf 9002893903664964468772) (lf 16712130803) (lf 16712130803))) (node (node (lf 5301739535) (lf 783712100156727324) (lf 5301739535) (lf 5301739535)) (node (lf 131403384971407) (lf 1117010366607327318) (lf 131403384971407) (lf 131403384971407)) (node (lf 138003542139091) (lf 1004423676336767044) (lf 138003542139091) (lf 138003542139091)) (node (lf 1153060609606975708) (lf 990893079265771576) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 5838675991) (lf 117660831105108) (lf 5838675991) (lf 5838675991)) (node (lf 12953526455) (lf 8265123235300205346880) (lf 12953526455) (lf 12953526455)) (node (lf 1925351) (lf 9002677715489687502856) (lf 1925351) (lf 1925351)) (node (lf 3244301) (lf 7748542346939895201862) (lf 3244301) (lf 3244301))) (node (node (lf 121506840682645) (lf 864770298930003984) (lf 121506840682645) (lf 121506840682645)) (node (lf 1728707) (lf 882782499154460684) (lf 1728707) (lf 1728707)) (node (lf 909415) (lf 747678909252026388) (lf 909415) (lf 909415)) (lf 3506497))) (node (node (node (lf 9731907719) (lf 3441021) (lf 9731907719) (lf 9731907719)) (node (lf 100616656707719) (lf 864776895999770652) (lf 100616656707719) (lf 100616656707719)) (node (lf 133605361377491) (lf 1099000916034355242) (lf 133605361377491) (lf 133605361377491)) (node (lf 13872528070710125199416) (lf 891803990382575654) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 1140957193) (lf 107215269986368) (lf 1140957193) (lf 1140957193)) (node (lf 92487031319406406267060242) (lf 9150422825756193669166) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 68725718605853) (lf 108858899685446) (lf 68725718605853) (lf 68725718605853)) (node (lf 2105583) (lf 107757508788284) (lf 2105583) (lf 2105583))) (node (node (lf 18143619751945) (lf 1135043458626453624) (lf 18143619751945) (lf 18143619751945)) (node (lf 136902151184537) (lf 1008923970718318676) (lf 136902151184537) (lf 136902151184537)) (node (lf 7852564549) (lf 1098953083654209544) (lf 7852564549) (lf 7852564549)) (node (lf 3522845) (lf 1044946171472969802) (lf 3522845) (lf 3522845))) (node (node (lf 778263) (lf 9298140877041540218896) (lf 778263) (lf 778263)) (node (lf 12027736550504384708614) (lf 860280997248581652) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 7315726417) (lf 828743699323617300) (lf 7315726417) (lf 7315726417)) (lf 3195211))))) (node (node (node (node (node (lf 155653) (lf 3457359) (lf 155653) (lf 155653)) (node (lf 1564833) (lf 7084252369413516525592) (lf 1564833) (lf 1564833)) (node (lf 127008023109831) (lf 1004410478975811604) (lf 127008023109831) (lf 127008023109831)) (node (lf 860241) (lf 8560117993903508357140) (lf 860241) (lf 860241))) (node (node (lf 9731907717) (lf 3408255) (lf 9731907717) (lf 9731907717)) (node (lf 127005875298439) (lf 981870486714220572) (lf 127005875298439) (lf 127005875298439)) (node (lf 1089988771729391762) (lf 1004418177570586674) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 141303956283625) (lf 9002893904764476096550) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 82209907356971112272592904) (lf 123158389915744) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 16308986035) (lf 8265006131814288850990) (lf 16308986035) (lf 16308986035)) (node (lf 12839492374438441861204) (lf 1044946171204460618) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 2056415) (lf 1098986069003108412) (lf 2056415) (lf 2056415))) (node (node (lf 10330428900450345582600) (lf 6862873421732043227152) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 67624059232307) (lf 9150566962934502342742) (lf 67624059232307) (lf 67624059232307)) (node (lf 16443547845) (lf 9002893888271801679880) (lf 16443547845) (lf 16443547845)) (node (lf 3490079) (lf 1044956066809086032) (lf 3490079) (lf 3490079)))) (node (node (node (lf 872488965) (lf 3490139) (lf 872488965) (lf 872488965)) (node (lf 6509830173) (lf 7084333434206809341976) (lf 6509830173) (lf 6509830173)) (node (lf 12175328513094792527882) (lf 1004403882979688484) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 9224480056519836713138) (lf 891794097328144404) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 9597722763) (lf 107213659176976) (lf 9597722763) (lf 9597722763)) (node (lf 1044928033423917192) (lf 1135002774884286510) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 12544308438262509764628) (lf 1099000916973879352) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 8255266875) (lf 828760191998033970) (lf 8255266875) (lf 8255266875))) (node (node (lf 12013723795) (lf 878307492667850806) (lf 12013723795) (lf 12013723795)) (node (lf 134152768077988) (lf 8265006136212335362102) (lf 134152768077988) (lf 134152768077988)) (node (lf 794719) (lf 990907373118521426) (lf 794719) (lf 794719)) (node (lf 1056865) (lf 127550597431356) (lf 1056865) (lf 1056865))) (node (node (lf 6107144219) (lf 8264843985735028801552) (lf 6107144219) (lf 6107144219)) (node (lf 1423205656064114716) (lf 1004403881100640264) (lf 1423205656064114716) (lf 1423205656064114716)) (node (lf 8121032807) (lf 801717704855011340) (lf 8121032807) (lf 8121032807)) (lf 3359023))) (node (node (node (lf 11074183301) (lf 3309923) (lf 11074183301) (lf 11074183301)) (node (lf 15101075617) (lf 8043744270026546003992) (lf 15101075617) (lf 15101075617)) (node (lf 14765555852) (lf 105014367191076) (lf 14765555852) (lf 14765555852)) (node (lf 16712114405) (lf 9003056024455457079316) (lf 16712114405) (lf 16712114405))) (node (node (lf 10537246859) (lf 878304192119652376) (lf 10537246859) (lf 10537246859)) (node (lf 1392804) (lf 981890283158061120) (lf 1392804) (lf 1392804)) (node (lf 1843353) (lf 134155384815676) (lf 1843353) (lf 1843353)) (node (lf 70926889492573) (lf 945853785531105330) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 10268876947) (lf 107215269298240) (lf 10268876947) (lf 10268876947)) (node (lf 9076653869361651925158) (lf 9298167921729048674362) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 17248821409) (lf 134148204101727) (lf 17248821409) (lf 17248821409)) (node (lf 3326211) (lf 1098986069003206724) (lf 3326211) (lf 3326211))) (node (node (lf 33537050976269) (lf 783705505637187600) (lf 33537050976269) (lf 33537050976269)) (node (lf 1153027620231119008) (lf 1099000913752653832) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 8255266891) (lf 76973062357004) (lf 8255266891) (lf 8255266891)) (lf 3391803))) (node (node (node (lf 13356032135) (lf 3252619) (lf 13356032135) (lf 13356032135)) (node (lf 11342749829) (lf 783712102706954268) (lf 11342749829) (lf 11342749829)) (node (lf 6510223439) (lf 882810541734133802) (lf 6510223439) (lf 6510223439)) (node (lf 16577781975) (lf 990882084149657636) (lf 16577781975) (lf 16577781975))) (node (node (lf 13892722831) (lf 878307490923020316) (lf 13892722831) (lf 13892722831)) (node (lf 8781505959233624260750) (lf 1135030262674980960) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 9224371956933029675210) (lf 107759388057668) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 140754468896988) (lf 9002893914660080746552) (lf 140754468896988) (lf 140754468896988))) (node (node (lf 10268893319) (lf 981902379597906006) (lf 10268893319) (lf 10268893319)) (node (lf 106115288719513) (lf 1135020364117213262) (lf 106115288719513) (lf 106115288719513)) (node (lf 1990851) (lf 738665112927502344) (lf 1990851) (lf 1990851)) (node (lf 3277077) (lf 1098987168514834502) (lf 3277077) (lf 3277077))) (node (node (lf 990879889489084556) (lf 9298023783451228373008) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 11953940565910645915652) (lf 122604942393356) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 7449731119) (lf 765693305882492948) (lf 7449731119) (lf 7449731119)) (lf 3227973)))) (node (node (node (node (lf 1138821) (lf 3162451) (lf 1138821) (lf 1138821)) (node (lf 1564827) (lf 819747501359153176) (lf 1564827) (lf 1564827)) (node (lf 1630345) (lf 81370236452884) (lf 1630345) (lf 1630345)) (node (lf 7852679219) (lf 81371108704276) (lf 7852679219) (lf 7852679219))) (node (node (lf 92919001391241) (lf 13087604771) (lf 92919001391241) (lf 92919001391241)) (node (lf 8486322021408760414342) (lf 8043744272225569259548) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 64327672045651) (lf 105015708975160) (lf 64327672045651) (lf 64327672045651)) (node (lf 16712114361) (lf 7748434245155675324458) (lf 16712114361) (lf 16712114361))) (node (node (lf 87970662170764) (lf 878304193596047406) (lf 87970662170764) (lf 87970662170764)) (node (lf 8929061901273685835922) (lf 1116988373153251374) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 15101305051) (lf 115455096930384) (lf 15101305051) (lf 15101305051)) (node (lf 2023615) (lf 108858899480636) (lf 2023615) (lf 2023615))) (node (node (lf 12416393367) (lf 7895891089861657165840) (lf 12416393367) (lf 12416393367)) (node (lf 94905178124558541550600218) (lf 9150593986731289870426) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 7047274535) (lf 990866690986868744) (lf 7047274535) (lf 7047274535)) (node (lf 3227941) (lf 1099005860212703312) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1409392645) (lf 3277149) (lf 1409392645) (lf 1409392645)) (node (lf 4362346513) (lf 9297942723055982067736) (lf 4362346513) (lf 4362346513)) (node (lf 13893197963) (lf 891817740586237988) (lf 13893197963) (lf 13893197963)) (node (lf 68727329415253) (lf 9002920916466635718676) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 11476787339) (lf 878307490117713936) (lf 11476787339) (lf 11476787339)) (node (lf 10994736881380318601250) (lf 100066833104950) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 12618104422856248672278) (lf 111063492804668) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 16980599003) (lf 97863783120946) (lf 16980599003) (lf 16980599003))) (node (node (lf 14161436819) (lf 981891933365026870) (lf 14161436819) (lf 14161436819)) (node (lf 134152767963284) (lf 1135007169977679926) (lf 134152767963284) (lf 134152767963284)) (node (lf 1843423) (lf 122609640243282) (lf 1843423) (lf 1843423)) (node (lf 17249050849) (lf 8117459212916736180292) (lf 17249050849) (lf 17249050849))) (node (node (lf 10537361547) (lf 837761899331797008) (lf 10537361547) (lf 10537361547)) (node (lf 516155) (lf 891787499385962504) (lf 516155) (lf 516155)) (node (lf 136904835915945) (lf 76971183144972) (lf 136904835915945) (lf 136904835915945)) (lf 3195187))) (node (node (node (lf 1006706695) (lf 3342697) (lf 1006706695) (lf 1006706695)) (node (lf 352291) (lf 819747501627588636) (lf 352291) (lf 352291)) (node (lf 43435743043599) (lf 1099000915631702052) (lf 43435743043599) (lf 43435743043599)) (node (lf 8121147507) (lf 90165322678308) (lf 8121147507) (lf 8121147507))) (node (node (lf 1187981) (lf 963859940656201752) (lf 1187981) (lf 1187981)) (node (lf 1433647) (lf 1008919577503727694) (lf 1433647) (lf 1433647)) (node (lf 51133398278219) (lf 1004413780731969604) (lf 51133398278219) (lf 51133398278219)) (node (lf 68726792364093) (lf 1044932977333436466) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 10268876933) (lf 1116999922857476160) (lf 10268876933) (lf 10268876933)) (node (lf 1515577) (lf 9150512907644345892928) (lf 1515577) (lf 1515577)) (node (lf 942187) (lf 6051198663690790535176) (lf 942187) (lf 942187)) (node (lf 3211529) (lf 9002956971651933814852) (lf 3211529) (lf 3211529))) (node (node (lf 85837127537679366701088780) (lf 9150368766067990708240) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 565315) (lf 860277698176778252) (lf 565315) (lf 565315)) (node (lf 16846250187) (lf 738671708118220820) (lf 16846250187) (lf 16846250187)) (lf 3178813))) (node (node (node (lf 13745036271621) (lf 3506553) (lf 13745036271621) (lf 13745036271621)) (node (lf 1368103) (lf 819740899725983772) (lf 1368103) (lf 1368103)) (node (lf 1513262256791076880) (lf 945860936517435434) (lf 1513262256791076880) (lf 1513262256791076880)) (node (lf 2039929) (lf 945846088949710884) (lf 2039929) (lf 2039929))) (node (node (lf 13892706439) (lf 981891931620196380) (lf 13892706439) (lf 13892706439)) (node (lf 532497) (lf 819750795330633774) (lf 532497) (lf 532497)) (node (lf 9224371956382669815962) (lf 1004413780866187334) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 1007735) (lf 9002956965054864048184) (lf 1007735) (lf 1007735))) (node (node (lf 12282159239) (lf 1008926174237950042) (lf 12282159239) (lf 12282159239)) (node (lf 12953526425) (lf 9298122896727891165262) (lf 12953526425) (lf 12953526425)) (node (lf 7315726437) (lf 9002812823478508863496) (lf 7315726437) (lf 7315726437)) (node (lf 3408153) (lf 1044946171204337738) (lf 3408153) (lf 3408153))) (node (node (lf 270351) (lf 9150512881256066826256) (lf 270351) (lf 270351)) (node (lf 15369543813) (lf 105012756578316) (lf 15369543813) (lf 15369543813)) (node (lf 16040911023) (lf 7231925398996240449556) (lf 16040911023) (lf 16040911023)) (lf 3162439)))) (node (node (node (node (lf 1204359) (lf 3424597) (lf 1204359) (lf 1204359)) (node (lf 1826967) (lf 92369177968664) (lf 1826967) (lf 1826967)) (node (lf 15637979273) (lf 1044916484390510612) (lf 15637979273) (lf 15637979273)) (node (lf 16577896691) (lf 882786896194338836) (lf 16577896691) (lf 16577896691))) (node (node (lf 6198790635083801870468) (lf 107215269134371) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 128104447402149) (lf 9298167905236374257692) (lf 128104447402149) (lf 128104447402149)) (node (lf 64327135158293) (lf 105015709139000) (lf 64327135158293) (lf 64327135158293)) (node (lf 9445854497302812360888) (lf 882798990822244394) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 1812111379) (lf 927848737299611694) (lf 1812111379) (lf 1812111379)) (node (lf 12013838485) (lf 9298140893534214635566) (lf 12013838485) (lf 12013838485)) (node (lf 14832853149) (lf 127556167467088) (lf 14832853149) (lf 14832853149)) (node (lf 2105473) (lf 115454224498748) (lf 2105473) (lf 2105473))) (node (node (lf 10268876937) (lf 9297843639466133225488) (lf 10268876937) (lf 10268876937)) (node (lf 1126004372998078618) (lf 1004379691844468744) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 16577798375) (lf 9002956938666584981512) (lf 16577798375) (lf 16577798375)) (node (lf 3162407) (lf 9003056058540317540434) (lf 3162407) (lf 3162407)))) (node (node (node (lf 4630683653) (lf 3440993) (lf 4630683653) (lf 4630683653)) (node (lf 10805813393) (lf 9297996766251510611992) (lf 10805813393) (lf 10805813393)) (node (lf 13624713357) (lf 1004413778584485924) (lf 13624713357) (lf 13624713357)) (node (lf 68727329300565) (lf 81371108868116) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 1155085) (lf 981891930814890000) (lf 1155085) (lf 1155085)) (node (lf 11745452171) (lf 1135007172930797622) (lf 11745452171) (lf 11745452171)) (node (lf 14430036119) (lf 115455096930364) (lf 14430036119) (lf 14430036119)) (node (lf 16846250203) (lf 9002893911361545863218) (lf 16846250203) (lf 16846250203))) (node (node (lf 46731190509587) (lf 878307492936286266) (lf 46731190509587) (lf 46731190509587)) (node (lf 65424767508531) (lf 864793388674187322) (lf 65424767508531) (lf 65424767508531)) (node (lf 1843297) (lf 1044956066809110620) (lf 1843297) (lf 1843297)) (node (lf 17248821441) (lf 7748542345840383574084) (lf 17248821441) (lf 17248821441))) (node (node (lf 14698111123) (lf 963862688898400272) (lf 14698111123) (lf 14698111123)) (node (lf 1564859) (lf 122604673957896) (lf 1564859) (lf 1564859)) (node (lf 15638241449) (lf 882782498147827724) (lf 15638241449) (lf 15638241449)) (lf 3326259))) (node (node (node (lf 4765048839) (lf 3309933) (lf 4765048839) (lf 4765048839)) (node (lf 1400995) (lf 963862689703706652) (lf 1400995) (lf 1400995)) (node (lf 113813078204559) (lf 105014501408806) (lf 113813078204559) (lf 113813078204559)) (node (lf 7986896983) (lf 7748515306650433257508) (lf 7986896983) (lf 7986896983))) (node (node (lf 1171471) (lf 1116999920173121560) (lf 1171471) (lf 1171471)) (node (lf 91277957943849737030778894) (lf 138549740404820) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 104576584825608357357961242) (lf 122608700489796) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 114852675792886373586534460) (lf 909828284765143096) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 1677910035) (lf 981897981551394894) (lf 1677910035) (lf 1677910035)) (node (lf 66524816023577) (lf 1135012667535818816) (lf 66524816023577) (lf 66524816023577)) (node (lf 1990885) (lf 666607517010395144) (lf 1990885) (lf 1990885)) (node (lf 3326217) (lf 1044942872938086468) (lf 3326217) (lf 3326217))) (node (node (lf 121506572230805) (lf 7084387473004291375120) (lf 121506572230805) (lf 121506572230805)) (node (lf 1614019) (lf 1004403881369075724) (lf 1614019) (lf 1614019)) (node (lf 1639378441399517284) (lf 7231871355800711905300) (lf 1639378441399517284) (lf 1639378441399517284)) (lf 3350935))) (node (node (node (lf 1188963496369373188) (lf 3375485) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 100617059377319) (lf 9150422815860589019164) (lf 100617059377319) (lf 100617059377319)) (node (lf 102158438020456222141603906) (lf 93465736896554) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 13872528070710259515448) (lf 1044925280752042020) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 9346855575561) (lf 107214062026798) (lf 9346855575561) (lf 9346855575561)) (node (lf 11289668611578869858322) (lf 7084387489496965791790) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 53332555816989) (lf 990900776048754758) (lf 53332555816989) (lf 53332555816989)) (node (lf 115457138689183988937637950) (lf 1044936275868319800) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 1253401) (lf 1117015865977405536) (lf 1253401) (lf 1253401)) (node (lf 16711622809) (lf 9150593980134220103758) (lf 16711622809) (lf 16711622809)) (node (lf 7852630117) (lf 990866690986704904) (lf 7852630117) (lf 7852630117)) (node (lf 3375389) (lf 9002956974950468698186) (lf 3375389) (lf 3375389))) (node (node (lf 516123) (lf 1134986279256752144) (lf 516123) (lf 516123)) (node (lf 12027736550504854511682) (lf 1099000914021089292) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 7449976913) (lf 8117369114535909539860) (lf 7449976913) (lf 7449976913)) (lf 3293511)))) (node (node (node (node (lf 1597579) (lf 3490135) (lf 1597579) (lf 1597579)) (node (lf 1318945) (lf 1116985076766146584) (lf 1318945) (lf 1318945)) (node (lf 58829979639883) (lf 1004396186398179364) (lf 58829979639883) (lf 58829979639883)) (node (lf 16577880243) (lf 882786898073387028) (lf 16577880243) (lf 16577880243))) (node (node (lf 5033271307) (lf 138551552344099) (lf 5033271307) (lf 5033271307)) (node (lf 128105521160357) (lf 864786797241565230) (lf 128105521160357) (lf 128105521160357)) (node (lf 64327135043605) (lf 105015709368376) (lf 64327135043605) (lf 64327135043605)) (node (lf 8389615707) (lf 9002956957358282653738) (lf 8389615707) (lf 8389615707))) (node (node (lf 10134659219) (lf 1008913530592428078) (lf 10134659219) (lf 10134659219)) (node (lf 16443187365) (lf 7084387493895012302902) (lf 16443187365) (lf 16443187365)) (node (lf 139103322218653) (lf 7248535632) (lf 139103322218653) (lf 139103322218653)) (node (lf 8658067521) (lf 134148203872316) (lf 8658067521) (lf 8658067521))) (node (node (lf 12416393353) (lf 7084252365015470014480) (lf 12416393353) (lf 12416393353)) (node (lf 68723570860061) (lf 860277697908342792) (lf 68723570860061) (lf 68723570860061)) (node (lf 16577781927) (lf 6567707499954620760076) (lf 16577781927) (lf 16577781927)) (node (lf 3162411) (lf 1098999263142969436) (lf 3162411) (lf 3162411)))) (node (node (node (lf 11074084997) (lf 3539297) (lf 11074084997) (lf 11074084997)) (node (lf 12953329817) (lf 7896134288639582126104) (lf 12953329817) (lf 12953329817)) (node (lf 120959836651660) (lf 945860936114782244) (lf 120959836651660) (lf 120959836651660)) (node (lf 13724936101522781798484) (lf 9002956945263654748180) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 1206973497100812292) (lf 878287699444989976) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 102816082649227) (lf 1135009371954053178) (lf 102816082649227) (lf 102816082649227)) (node (lf 15101255833) (lf 12818677820) (lf 15101255833) (lf 15101255833)) (node (lf 2072701) (lf 945853783786258482) (lf 2072701) (lf 2072701))) (node (node (lf 10182981046451145187346) (lf 981891933633462330) (lf 10182981046451145187346) (lf 10182981046451145187346)) (node (lf 101717107957927) (lf 8043744288718243676218) (lf 101717107957927) (lf 101717107957927)) (node (lf 106390194929471084095471648) (lf 127556167499880) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 3219847) (lf 945863679390908484) (lf 3219847) (lf 3219847))) (node (node (lf 8043618171440365453450) (lf 1134999474738790416) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 4362575929) (lf 1044909887320743944) (lf 4362575929) (lf 4362575929)) (node (lf 7449976939) (lf 909804095912099852) (lf 7449976939) (lf 7449976939)) (lf 3522871))) (node (node (node (lf 13355786375) (lf 3178869) (lf 13355786375) (lf 13355786375)) (node (lf 160535408844834) (lf 1134999475544096796) (lf 160535408844834) (lf 160535408844834)) (node (lf 999912930287337614) (lf 860288695306485802) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 16712130791) (lf 891802891542118436) (lf 16712130791) (lf 16712130791))) (node (node (lf 5301985295) (lf 783712101566103580) (lf 5301985295) (lf 5301985295)) (node (lf 855780147877691534) (lf 1135024765116842070) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 121510733439131) (lf 1044942872669356095) (lf 121510733439131) (lf 121510733439131)) (node (lf 140754468946164) (lf 101162318004280) (lf 140754468946164) (lf 140754468946164))) (node (node (lf 5838659603) (lf 119859854393428) (lf 5838659603) (lf 5838659603)) (node (lf 12416639145) (lf 9298276011418640646208) (lf 12416639145) (lf 12416639145)) (node (lf 1990887) (lf 738665109706276872) (lf 1990887) (lf 1990887)) (node (lf 3260685) (lf 945864778902536262) (lf 3260685) (lf 3260685))) (node (node (lf 121506840682637) (lf 7896071233846752313360) (lf 121506840682637) (lf 121506840682637)) (node (lf 1613893) (lf 1004410478438940684) (lf 1613893) (lf 1613893)) (node (lf 909391) (lf 9002758786880050085908) (lf 909391) (lf 909391)) (lf 3522881))) (node (node (node (lf 92919001325703) (lf 3506557) (lf 92919001325703) (lf 92919001325703)) (node (lf 127005875314855) (lf 8265006121918684200988) (lf 127005875314855) (lf 127005875314855)) (node (lf 120410953375891) (lf 882810542271004722) (lf 120410953375891) (lf 120410953375891)) (node (lf 136905775554793) (lf 91266713354278) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 44531361882121) (lf 113262785265742) (lf 44531361882121) (lf 44531361882121)) (node (lf 12550856883) (lf 7600923345159537033262) (lf 12550856883) (lf 12550856883)) (node (lf 68725987057749) (lf 122608834936902) (lf 68725987057749) (lf 68725987057749)) (node (lf 2105567) (lf 945863679390810172) (lf 2105567) (lf 2105567))) (node (node (lf 31337759285257) (lf 5756068777307456864272) (lf 31337759285257) (lf 31337759285257)) (node (lf 136901614182553) (lf 1008926169741606996) (lf 136901614182553) (lf 136901614182553)) (node (lf 7852564517) (lf 882780299124572168) (lf 7852564517) (lf 7852564517)) (node (lf 3359007) (lf 990907372917112912) (lf 3359007) (lf 3359007))) (node (node (lf 86441664369572614215221262) (lf 9298167898639304491024) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 14430101703) (lf 860288693830090772) (lf 14430101703) (lf 14430101703)) (node (lf 893033) (lf 7231952420594004721684) (lf 893033) (lf 893033)) (lf 3244363))))) (node (node (node (node (node (lf 155659) (lf 3490127) (lf 155659) (lf 155659)) (node (lf 1826977) (lf 702645110390882328) (lf 1826977) (lf 1826977)) (node (lf 8486466157489704943750) (lf 891817739512496148) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1056849) (lf 828743702544842772) (lf 1056849) (lf 1056849))) (node (node (lf 92919001325701) (lf 3441023) (lf 92919001325701) (lf 92919001325701)) (node (lf 6715398561535624495238) (lf 1008892084881096732) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 1089990970752647314) (lf 97863783407666) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 17249018101) (lf 891803992932794406) (lf 17249018101) (lf 17249018101))) (node (node (lf 720655664502898824) (lf 136352529449080) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 16308920467) (lf 9150449847353957941294) (lf 16308920467) (lf 16308920467)) (node (lf 12839366271999406669852) (lf 111057922941002) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 2056383) (lf 909835981346619452) (lf 2056383) (lf 2056383))) (node (node (lf 84122774184073) (lf 7084234350616960499728) (lf 84122774184073) (lf 84122774184073)) (node (lf 67624059232299) (lf 9298140915524447191126) (lf 67624059232299) (lf 67624059232299)) (node (lf 16443547813) (lf 891787500258377736) (lf 16443547813) (lf 16443547813)) (node (lf 3522847) (lf 120953527566416) (lf 3522847) (lf 3522847)))) (node (node (node (lf 1409359877) (lf 3539291) (lf 1409359877) (lf 1409359877)) (node (lf 2214797329) (lf 783709903683698712) (lf 2214797329) (lf 2214797329)) (node (lf 12175328519691862294538) (lf 105014366797860) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 2007157) (lf 9002902902068126203924) (lf 2007157) (lf 2007157))) (node (node (lf 10403029131) (lf 878297594512916496) (lf 10403029131) (lf 10403029131)) (node (lf 1044936279962468488) (lf 837769597523804214) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 1761367) (lf 107764957872188) (lf 1761367) (lf 1761367)) (node (lf 8255135803) (lf 882803388063383602) (lf 8255135803) (lf 8255135803))) (node (node (lf 14161207443) (lf 927848737836482614) (lf 14161207443) (lf 14161207443)) (node (lf 134152768077972) (lf 9298023804341949300790) (lf 134152768077972) (lf 134152768077972)) (node (lf 778331) (lf 1004423677276291154) (lf 778331) (lf 778331)) (node (lf 1056833) (lf 134148204101692) (lf 1056833) (lf 1056833))) (node (node (lf 6107127827) (lf 9297861653864642740240) (lf 6107127827) (lf 6107127827)) (node (lf 1423205656265465884) (lf 882810539452432392) (lf 1423205656265465884) (lf 1423205656265465884)) (node (lf 8121032805) (lf 801717706734059532) (lf 8121032805) (lf 8121032805)) (lf 3457327))) (node (node (node (lf 13221666949) (lf 3342691) (lf 13221666949) (lf 13221666949)) (node (lf 8265006124671490523280) (lf 8265105198911463276568) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 1695823) (lf 90167202013220) (lf 1695823) (lf 1695823)) (node (lf 16980549861) (lf 1098959680724369428) (lf 16980549861) (lf 16980549861))) (node (node (lf 1155211) (lf 878307490654584856) (lf 1155211) (lf 1155211)) (node (lf 11409850508) (lf 1008911880922333248) (lf 11409850508) (lf 11409850508)) (node (lf 2039961) (lf 891820484734795844) (lf 2039961) (lf 2039961)) (node (lf 68727329366109) (lf 9002956961756329164850) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 10537312403) (lf 963877535526600768) (lf 10537312403) (lf 10537312403)) (node (lf 9076653869361651925142) (lf 9298276008120105762874) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1153045214564941984) (lf 134155384815724) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3449251) (lf 8117513256112264724548) (lf 3449251) (lf 3449251))) (node (node (lf 51129237020685) (lf 7895990169053459496976) (lf 51129237020685) (lf 51129237020685)) (node (lf 140750441922720) (lf 860268902083624972) (lf 140750441922720) (lf 140750441922720)) (node (lf 7181262891) (lf 990868891083964428) (lf 7181262891) (lf 7181262891)) (lf 3440955))) (node (node (node (lf 7305658333200028598407) (lf 3375481) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 15369314469) (lf 8264925057125391384604) (lf 15369314469) (lf 15369314469)) (node (lf 53331750412305) (lf 1004410480452206634) (lf 53331750412305) (lf 53331750412305)) (node (lf 16577781943) (lf 1044925280483409956) (lf 16577781943) (lf 16577781943))) (node (node (lf 11745222795) (lf 927848736091652124) (lf 11745222795) (lf 11745222795)) (node (lf 4362461201) (lf 1135043456814514296) (lf 4362461201) (lf 4362461201)) (node (lf 8191345281055680184474) (lf 122608700719172) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 1056891) (lf 990893079265935416) (lf 1056891) (lf 1056891))) (node (node (lf 12282175639) (lf 1008923975214694486) (lf 12282175639) (lf 12282175639)) (node (lf 136902151184567) (lf 8043744299713359953998) (lf 136902151184567) (lf 136902151184567)) (node (lf 1990819) (lf 7231889363602151653384) (lf 1990819) (lf 1990819)) (node (lf 3293461) (lf 9002956972751445442630) (lf 3293461) (lf 3293461))) (node (node (lf 990878240020267148) (lf 927820693713305616) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 11953940565910645915652) (lf 945860934504169484) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 16040943823) (lf 8560054943508725055508) (lf 16040943823) (lf 16040943823)) (lf 3260741)))) (node (node (node (node (lf 1204357) (lf 3227987) (lf 1204357) (lf 1204357)) (node (lf 1826971) (lf 837761899868667928) (lf 1826971) (lf 1826971)) (node (lf 15637995657) (lf 122605479264276) (lf 15637995657) (lf 15637995657)) (node (lf 7986896947) (lf 1098959680723976212) (lf 7986896947) (lf 7986896947))) (node (node (lf 10268844169) (lf 107214061027363) (lf 10268844169) (lf 10268844169)) (node (lf 8486322024707295297670) (lf 8265105201110486532124) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 51132995624981) (lf 882810542673657912) (lf 51132995624981) (lf 51132995624981)) (node (lf 17249018089) (lf 9002812842170206535722) (lf 17249018089) (lf 17249018089))) (node (node (lf 87970662170760) (lf 864786790262095907) (lf 87970662170760) (lf 87970662170760)) (node (lf 12416606373) (lf 1135002771931168814) (lf 12416606373) (lf 12416606373)) (node (lf 139103322218715) (lf 122609640030288) (lf 139103322218715) (lf 139103322218715)) (node (lf 1958111) (lf 111056043720764) (lf 1958111) (lf 1958111))) (node (node (lf 88520954912905) (lf 8043465042451602014224) (lf 88520954912905) (lf 88520954912905)) (node (lf 102816351084699) (lf 9298167939321234718810) (lf 102816351084699) (lf 102816351084699)) (node (lf 7986798663) (lf 1044909887320621064) (lf 7986798663) (lf 7986798663)) (node (lf 3260709) (lf 134148204101712) (lf 3260709) (lf 3260709)))) (node (node (node (lf 2483134469) (lf 3318163) (lf 2483134469) (lf 2483134469)) (node (lf 6509830161) (lf 819738700702728216) (lf 6509830161) (lf 6509830161)) (node (lf 15772377291) (lf 1004411579561197604) (lf 15772377291) (lf 15772377291)) (node (lf 68727597867109) (lf 945837291111841812) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 11476885643) (lf 927848735286345744) (lf 11476885643) (lf 11476885643)) (node (lf 10994736874783047434250) (lf 963870387090407478) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 12618104422856248573974) (lf 6375997500) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 16980598971) (lf 882803388868755506) (lf 16980598971) (lf 16980598971))) (node (node (lf 7748434236364146507923) (lf 1008913531129298998) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1499191) (lf 8043744286519220420662) (lf 1499191) (lf 1499191)) (node (lf 1827035) (lf 1098993765584617535) (lf 1827035) (lf 1827035)) (node (lf 17249050817) (lf 891820485607211076) (lf 17249050817) (lf 17249050817))) (node (node (lf 12550643867) (lf 864783497096069136) (lf 12550643867) (lf 12550643867)) (node (lf 516151) (lf 909801897895477256) (lf 516151) (lf 516151)) (node (lf 15638257833) (lf 1044912086343712780) (lf 15638257833) (lf 15638257833)) (lf 3227955))) (node (node (node (lf 2617319431) (lf 3178861) (lf 2617319431) (lf 2617319431)) (node (lf 417827) (lf 837761900137103388) (lf 417827) (lf 417827)) (node (lf 100949364644900102929465358) (lf 1004410480183771174) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 8121147495) (lf 990882084149493796) (lf 8121147495) (lf 8121147495))) (node (node (lf 10537246853) (lf 963877532842246168) (lf 10537246853) (lf 10537246853)) (node (lf 3154468903) (lf 117659019165780) (lf 3154468903) (lf 3154468903)) (node (lf 67626072694859) (lf 107757508788287) (lf 67626072694859) (lf 67626072694859)) (node (lf 114852675792889672658419804) (lf 1098976173398786098) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 10537312389) (lf 1135014321366990912) (lf 10537312389) (lf 10537312389)) (node (lf 35737953558553) (lf 9298086860234290741312) (lf 35737953558553) (lf 35737953558553)) (node (lf 106994141370981130044981282) (lf 6272559592575707807752) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3227913) (lf 8560280149878373056580) (lf 3227913) (lf 3227913))) (node (node (lf 85837127663781805736280084) (lf 9297942718657935556624) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 581699) (lf 738667311078342668) (lf 581699) (lf 581699)) (node (lf 16846250155) (lf 7748371182666264117268) (lf 16846250155) (lf 16846250155)) (lf 3244349))) (node (node (node (lf 9739988966106397196292) (lf 3539321) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 30239724199943) (lf 9297978754052024352796) (lf 30239724199943) (lf 30239724199943)) (node (lf 1728595) (lf 1004418177033715754) (lf 1728595) (lf 1728595)) (node (lf 66528440393833) (lf 9002956954059747770404) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 13892968591) (lf 1008913529384468508) (lf 13892968591) (lf 13892968591)) (node (lf 167130062766096) (lf 8264961095818015064110) (lf 167130062766096) (lf 167130062766096)) (node (lf 1810525) (lf 108858027147334) (lf 1810525) (lf 1810525)) (node (lf 1007727) (lf 8560280143281303289912) (lf 1007727) (lf 1007727))) (node (node (lf 14429642887) (lf 1008926176385433690) (lf 14429642887) (lf 14429642887)) (node (lf 16711688377) (lf 8265123242996786741326) (lf 16711688377) (lf 16711688377)) (node (lf 7852597349) (lf 828737102253850632) (lf 7852597349) (lf 7852597349)) (node (lf 3424537) (lf 111057922818122) (lf 3424537) (lf 3424537))) (node (node (lf 778273) (lf 9298086833846011674640) (lf 778273) (lf 778273)) (node (lf 1630279) (lf 76973062479884) (lf 1630279) (lf 1630279)) (node (lf 16040714415) (lf 7453286327881157722132) (lf 16040714415) (lf 16040714415)) (lf 3211591)))) (node (node (node (node (lf 1335431) (lf 3359063) (lf 1335431) (lf 1335431)) (node (lf 1564815) (lf 963862689435271192) (lf 1564815) (lf 1564815)) (node (lf 1908873) (lf 81371108990996) (lf 1908873) (lf 1908873)) (node (lf 16846332147) (lf 7748515297854340235284) (lf 16846332147) (lf 16846332147))) (node (node (lf 1138699) (lf 13086916643) (lf 1138699) (lf 1138699)) (node (lf 128105521160359) (lf 9298275991627431346204) (lf 128105521160359) (lf 128105521160359)) (node (lf 64327672045637) (lf 122607895183416) (lf 64327672045637) (lf 64327672045637)) (node (lf 2056315) (lf 8560172049193664806954) (lf 2056315) (lf 2056315))) (node (node (lf 3422724115) (lf 107214061338670) (lf 3422724115) (lf 3422724115)) (node (lf 16443138213) (lf 9150593962542034059310) (lf 16443138213) (lf 16443138213)) (node (lf 139103053766813) (lf 127550328922192) (lf 139103053766813) (lf 139103053766813)) (node (lf 8658067577) (lf 120952453726268) (lf 8658067577) (lf 8658067577))) (node (node (lf 12416393365) (lf 756690508969115664) (lf 12416393365) (lf 12416393365)) (node (lf 1126004372998013082) (lf 860268901815189512) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 15638257863) (lf 990866692060708872) (lf 15638257863) (lf 15638257863)) (node (lf 3211559) (lf 1098993765584830546) (lf 3211559) (lf 3211559)))) (node (node (node (lf 4630814725) (lf 3473761) (lf 4630814725) (lf 4630814725)) (node (lf 12953329821) (lf 7600923333064909127704) (lf 12953329821) (lf 12953329821)) (node (lf 14832722061) (lf 105014366961700) (lf 14832722061) (lf 14832722061)) (node (lf 112434676557187077582389332) (lf 1098959680724140052) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 15944059559947) (lf 1008913528579162128) (lf 15944059559947) (lf 15944059559947)) (node (lf 15772016811) (lf 864793394311331898) (lf 15772016811) (lf 15772016811)) (node (lf 9076798001593970114710) (lf 122609640030268) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16846250171) (lf 7748524321546269409330) (lf 16846250171) (lf 16846250171))) (node (node (lf 15944596496389) (lf 927848738104918074) (lf 15944596496389) (lf 15944596496389)) (node (lf 30239992635415) (lf 8265006138411358617658) (lf 30239992635415) (lf 30239992635415)) (node (lf 12987084341976450695248) (lf 120953527591004) (lf 12987084341976450695248) (lf 12987084341976450695248)) (node (lf 1157563659344150720) (lf 8117477227315245695044) (lf 1157563659344150720) (lf 1157563659344150720))) (node (node (lf 12550627467) (lf 981877087407915024) (lf 12550627467) (lf 12550627467)) (node (lf 1564855) (lf 945830694914506760) (lf 1564855) (lf 1564855)) (node (lf 16712016041) (lf 8560172032700990390284) (lf 16712016041) (lf 16712016041)) (lf 3359031))) (node (node (node (lf 9597689991) (lf 3342701) (lf 9597689991) (lf 9597689991)) (node (lf 1466531) (lf 981877088213221404) (lf 1466531) (lf 1466531)) (node (lf 131405532717199) (lf 122606687453222) (lf 131405532717199) (lf 131405532717199)) (node (lf 7986798679) (lf 8560172045895129923620) (lf 7986798679) (lf 7986798679))) (node (node (lf 1140973575) (lf 1135014318682636312) (lf 1140973575) (lf 1140973575)) (node (lf 96218744414351) (lf 981902377785966678) (lf 96218744414351) (lf 96218744414351)) (node (lf 104576584825608357357895706) (lf 1004418178778546244) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 139105067245789) (lf 101160438956088) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 1677910023) (lf 1008919579315667022) (lf 1677910023) (lf 1677910023)) (node (lf 1405158271937331224) (lf 8043744292016778559552) (lf 1405158271937331224) (lf 1405158271937331224)) (node (lf 1876163) (lf 7748299118475156291592) (lf 1876163) (lf 1876163)) (node (lf 3178765) (lf 9003056050843736145988) (lf 3178765) (lf 3178765))) (node (node (lf 121506572230797) (lf 9297996761853464100880) (lf 121506572230797) (lf 121506572230797)) (node (lf 1630403) (lf 105012756185100) (lf 1630403) (lf 1630403)) (node (lf 1957999) (lf 747678907372978196) (lf 1957999) (lf 1957999)) (lf 3408193))) (node (node (node (lf 1188963496839159812) (lf 3391869) (lf 1188963496839159812) (lf 1188963496839159812)) (node (lf 96218610196615) (lf 9297996768450533867548) (lf 96218610196615) (lf 96218610196615)) (node (lf 102157552558725185994768402) (lf 122606955888682) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 13872496543863466164280) (lf 1098968476817391652) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 1140973581) (lf 107214598897718) (lf 1140973581) (lf 1140973581)) (node (lf 11289920813158002606098) (lf 837765193840148526) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 68725718605909) (lf 1004423676470984774) (lf 68725718605909) (lf 68725718605909)) (node (lf 2105595) (lf 9003056044246666379320) (lf 2105595) (lf 2105595))) (node (node (lf 13745439023113) (lf 1135030262339436640) (lf 13745439023113) (lf 13745439023113)) (node (lf 106115288604825) (lf 9298167932724164952142) (lf 106115288604825) (lf 106115288604825)) (node (lf 7315693637) (lf 1044909887320457224) (lf 7315693637) (lf 7315693637)) (node (lf 3391773) (lf 8560280153176907939914) (lf 3391773) (lf 3391773))) (node (node (lf 778267) (lf 8265105194513416765456) (lf 778267) (lf 778267)) (node (lf 12027664488512300269574) (lf 860277698713649172) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 909417) (lf 8560090972305744085012) (lf 909417) (lf 909417)) (lf 3342663)))) (node (node (node (node (lf 1335443) (lf 3539287) (lf 1335443) (lf 1335443)) (node (lf 2214830105) (lf 1134999475275661336) (lf 2214830105) (lf 2214830105)) (node (lf 50033081278475) (lf 860285396368900132) (lf 50033081278475) (lf 50033081278475)) (node (lf 16846315731) (lf 9002893894868871446548) (lf 16846315731) (lf 16846315731))) (node (node (lf 2885804043) (lf 878285499884830736) (lf 2885804043) (lf 2885804043)) (node (lf 128105521160329) (lf 95668786593838) (lf 128105521160329) (lf 128105521160329)) (node (lf 12544308438262509879364) (lf 101162318291000) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 8389615675) (lf 8560280135584721895466) (lf 8389615675) (lf 8389615675))) (node (node (lf 10403094675) (lf 1116999921649516590) (lf 10403094675) (lf 10403094675)) (node (lf 16443187349) (lf 837769591886659638) (lf 16443187349) (lf 16443187349)) (node (lf 16980353181) (lf 14966161488) (lf 16980353181) (lf 16980353181)) (node (lf 1056889) (lf 1098993765584617532) (lf 1056889) (lf 1056889))) (node (node (lf 6789122479188201341064) (lf 7600761199080276983824) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 68723839311901) (lf 738665112055087112) (lf 68723839311901) (lf 68723839311901)) (node (lf 15503777959) (lf 666609716033650700) (lf 15503777959) (lf 15503777959)) (node (lf 3244331) (lf 1099005860212736104) (lf 3244331) (lf 3244331)))) (node (node (node (lf 10000375941) (lf 3162467) (lf 10000375941) (lf 10000375941)) (node (lf 15100813465) (lf 8265069170114444247064) (lf 15100813465) (lf 15100813465)) (node (lf 13557596300) (lf 1004418176631062564) (lf 13557596300) (lf 13557596300)) (node (lf 16712114419) (lf 8560280123490093989908) (lf 16712114419) (lf 16712114419))) (node (node (lf 1206980094371930122) (lf 107213659242520) (lf 1206980094371930122) (lf 1206980094371930122)) (node (lf 8633913991695749628042) (lf 927847087629516864) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 2040023) (lf 7248535612) (lf 2040023) (lf 2040023)) (node (lf 68727732084845) (lf 990889780731052082) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 10182981044251920580612) (lf 1008913531397734458) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 101717107859607) (lf 8265105217603160948794) (lf 101717107859607) (lf 101717107859607)) (node (lf 12987084341976450596896) (lf 127550597431391) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 3260675) (lf 990899676335702084) (lf 3260675) (lf 3260675))) (node (node (lf 1286173) (lf 6715398548333900709904) (lf 1286173) (lf 1286173)) (node (lf 96718788228421268288241696) (lf 105012488142856) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 7315742795) (lf 7748542315054057996300) (lf 7315742795) (lf 7315742795)) (lf 3178809))) (node (node (node (lf 11208351879) (lf 3228021) (lf 11208351879) (lf 11208351879)) (node (lf 1315106069256880132) (lf 6715398554930970476572) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 1071978770998050958) (lf 1004403883382341674) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 16712130743) (lf 891802893421166628) (lf 16712130743) (lf 16712130743))) (node (node (lf 9731956875) (lf 878297595318222876) (lf 9731956875) (lf 9731956875)) (node (lf 1071961176664260774) (lf 1008926174573494362) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 138003542139083) (lf 1044942878508122180) (lf 138003542139083) (lf 138003542139083)) (node (lf 1153060609606975708) (lf 1098979471933276216) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 5838659591) (lf 123156241842260) (lf 5838659591) (lf 5838659591)) (node (lf 12416639129) (lf 963883575726997582) (lf 12416639129) (lf 12416639129)) (node (lf 1892547) (lf 7231862342004387381256) (lf 1892547) (lf 1892547)) (node (lf 3293453) (lf 990900775847329862) (lf 3293453) (lf 3293453))) (node (node (lf 121506572181645) (lf 8043645186436697161744) (lf 121506572181645) (lf 121506572181645)) (node (lf 1459221260487139394) (lf 891789698409218060) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 909359) (lf 6567806583544469602324) (lf 909359) (lf 909359)) (lf 3547567))) (node (node (node (lf 10268778631) (lf 3539325) (lf 10268778631) (lf 10268778631)) (node (lf 100617059360903) (lf 9150449837458353291292) (lf 100617059360903) (lf 100617059360903)) (node (lf 133605092909203) (lf 1004410480989077554) (lf 133605092909203) (lf 133605092909203)) (node (lf 16712130805) (lf 882796791798988838) (lf 16712130805) (lf 16712130805))) (node (node (lf 5435957261) (lf 13087604820) (lf 5435957261) (lf 5435957261)) (node (lf 12282388627) (lf 864786791604420654) (lf 12282388627) (lf 12282388627)) (node (lf 53332555767837) (lf 1099000917913403462) (lf 53332555767837) (lf 53332555767837)) (node (lf 2105535) (lf 990899676335603772) (lf 2105535) (lf 2105535))) (node (node (lf 10330320810210796666888) (lf 756688309945827344) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 9150449853405433495704) (lf 1135026961187029076) (lf 9150449853405433495704) (lf 9150449853405433495704)) (node (lf 6778560549) (lf 7748515291257270468616) (lf 6778560549) (lf 6778560549)) (node (lf 3408159) (lf 1044950569250865232) (lf 3408159) (lf 3408159))) (node (node (lf 1319067) (lf 756690509505986584) (lf 1319067) (lf 1319067)) (node (lf 15503843527) (lf 1004403881905946644) (lf 15503843527) (lf 15503843527)) (node (lf 8657936465) (lf 7305739396888977145876) (lf 8657936465) (lf 8657936465)) (lf 3342667))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3211601) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1269911) (lf 9297861658262689251352) (lf 1269911) (lf 1269911)) (node (lf 1630405) (lf 1004411578487455764) (lf 1630405) (lf 1630405)) (node (lf 1990771) (lf 9002839851673342902292) (lf 1990771) (lf 1990771))) (node (node (lf 10268778629) (lf 3506559) (lf 10268778629) (lf 10268778629)) (node (lf 8486322024707362447522) (lf 1116978477548601372) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 8929206034056095482002) (lf 122607492759602) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16712114409) (lf 9002956955159259398182) (lf 16712114409) (lf 16712114409))) (node (node (lf 720655664502898824) (lf 138551552704636) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 133602945163411) (lf 9298023799943902789678) (lf 133602945163411) (lf 133602945163411)) (node (lf 12839492374438441861148) (lf 122609103372362) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 2023663) (lf 108857020432444) (lf 2023663) (lf 2023663))) (node (node (lf 101715094462613) (lf 7600743184681767469072) (lf 101715094462613) (lf 101715094462613)) (node (lf 32439015923739) (lf 9150593984532266614870) (lf 32439015923739) (lf 32439015923739)) (node (lf 1099005867796758692) (lf 909801898767892488) (lf 1099005867796758692) (lf 1099005867796758692)) (node (lf 3178789) (lf 1098999263142838352) (lf 3178789) (lf 3178789)))) (node (node (node (lf 2483101701) (lf 3178845) (lf 2483101701) (lf 2483101701)) (node (lf 4362346521) (lf 8264925054926368129048) (lf 4362346521) (lf 4362346521)) (node (lf 14698537163) (lf 882810541331480612) (lf 14698537163) (lf 14698537163)) (node (lf 68727597867123) (lf 909808493958610964) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 11476770955) (lf 878301992559493136) (lf 11476770955) (lf 11476770955)) (node (lf 1044936279962452104) (lf 864791195288076342) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 12618104422856248672326) (lf 107758515421244) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 16980599027) (lf 97861904072754) (lf 16980599027) (lf 16980599027))) (node (node (lf 12013756563) (lf 107214598209590) (lf 12013756563) (lf 12013756563)) (node (lf 1098979476094877844) (lf 8265069186607118663734) (lf 1098979476094877844) (lf 1098979476094877844)) (node (lf 778327) (lf 1044950569250971730) (lf 778327) (lf 778327)) (node (lf 8657838145) (lf 891820483728162884) (lf 8657838145) (lf 8657838145))) (node (node (lf 6107389979) (lf 783718703803252752) (lf 6107389979) (lf 6107389979)) (node (lf 1564735) (lf 882780300131205128) (lf 1564735) (lf 1564735)) (node (lf 1621361843598311524) (lf 828739301277106188) (lf 1621361843598311524) (lf 1621361843598311524)) (lf 3244337))) (node (node (node (lf 7231862348606289805445) (lf 3211625) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 303139) (lf 8265123213309972791320) (lf 303139) (lf 303139)) (node (lf 44535523139655) (lf 122606553235492) (lf 44535523139655) (lf 44535523139655)) (node (lf 1135043461982863588) (lf 747687703466000420) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 10537279629) (lf 927848735823216664) (lf 10537279629) (lf 10537279629)) (node (lf 1392780) (lf 1116998271979421760) (lf 1392780) (lf 1392780)) (node (lf 136354475983000) (lf 1004411581708681284) (lf 136354475983000) (lf 136354475983000)) (node (lf 68727329366077) (lf 8560280139982768406578) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 86321931657349) (lf 981891934036115520) (lf 86321931657349) (lf 86321931657349)) (node (lf 9076653869361651826838) (lf 7896134310629814681664) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 843877) (lf 5460866824533992112136) (lf 843877) (lf 843877)) (node (lf 3383707) (lf 8560235113882099269700) (lf 3383707) (lf 3383707))) (node (node (lf 51131384569877) (lf 8043564121643404345360) (lf 51131384569877) (lf 51131384569877)) (node (lf 1153027620231119008) (lf 666609717040283660) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 16040943819) (lf 1044912086612508684) (lf 16040943819) (lf 16040943819)) (lf 3506491))) (node (node (node (lf 1122313) (lf 3424633) (lf 1122313) (lf 1122313)) (node (lf 1351813) (lf 9150368772665060474908) (lf 1351813) (lf 1351813)) (node (lf 5436465169) (lf 93464864358442) (lf 5436465169) (lf 5436465169)) (node (lf 16577650871) (lf 90167201890340) (lf 16577650871) (lf 16577650871))) (node (node (lf 13892706443) (lf 107212853379100) (lf 13892706443) (lf 13892706443)) (node (lf 532527) (lf 6863008546213539004462) (lf 532527) (lf 532527)) (node (lf 9224371956933029675162) (lf 1098986074036666436) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 1056887) (lf 1044936275599687736) (lf 1056887) (lf 1056887))) (node (node (lf 12282159251) (lf 1008923977362178134) (lf 12282159251) (lf 12282159251)) (node (lf 136901614297241) (lf 8265105228598277226574) (lf 136901614297241) (lf 136901614297241)) (node (lf 8929278100447367282850) (lf 801715504489578504) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3326229) (lf 1044943972449714246) (lf 3326229) (lf 3326229))) (node (node (lf 990879889489035404) (lf 7896134284241535614992) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 1876165) (lf 945832893937762316) (lf 1876165) (lf 1876165)) (node (lf 16040943791) (lf 765693307761541140) (lf 16040943791) (lf 16040943791)) (lf 3293509)))) (node (node (node (node (lf 1597573) (lf 3277139) (lf 1597573) (lf 1597573)) (node (lf 1237135) (lf 864783497632940056) (lf 1237135) (lf 1237135)) (node (lf 1908933) (lf 945837291984273428) (lf 1908933) (lf 1908933)) (node (lf 8255332403) (lf 7305793440084505690132) (lf 8255332403) (lf 8255332403))) (node (node (lf 11342585993) (lf 107214597963811) (lf 11342585993) (lf 11342585993)) (node (lf 101716168335525) (lf 8265123215508996046876) (lf 101716168335525) (lf 101716168335525)) (node (lf 64327135158341) (lf 1004410481391730744) (lf 64327135158341) (lf 64327135158341)) (node (lf 17249018041) (lf 828755793951522858) (lf 17249018041) (lf 17249018041))) (node (node (lf 87970662154376) (lf 864786790463569966) (lf 87970662154376) (lf 87970662154376)) (node (lf 12416606357) (lf 8265105211006091182126) (lf 12416606357) (lf 12416606357)) (node (lf 123709890977949) (lf 120952655151184) (lf 123709890977949) (lf 123709890977949)) (node (lf 1958079) (lf 1044946171204288572) (lf 1958079) (lf 1958079))) (node (node (lf 101715631349909) (lf 8264825971336519286800) (lf 101715631349909) (lf 101715631349909)) (node (lf 855786745484361882) (lf 107764958093380) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 6912794663) (lf 74774039101448) (lf 6912794663) (lf 6912794663)) (node (lf 3309861) (lf 9003002015344788996178) (lf 3309861) (lf 3309861)))) (node (node (node (lf 4630618117) (lf 3375457) (lf 4630618117) (lf 4630618117)) (node (lf 6510092321) (lf 7084387477402337886232) (lf 6510092321) (lf 6510092321)) (node (lf 8634058124478159274122) (lf 909832139095752740) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 68727597867093) (lf 990873288056635412) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 13624369291) (lf 107212048072720) (lf 13624369291) (lf 13624369291)) (node (lf 10994736881380117200906) (lf 1008906383364194358) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 14430134471) (lf 14965932092) (lf 14430134471) (lf 14430134471)) (node (lf 16846315739) (lf 8560172053591711318066) (lf 16846315739) (lf 16846315739))) (node (node (lf 1220629) (lf 1116999922186387510) (lf 1220629) (lf 1220629)) (node (lf 31339772796967) (lf 8265123229802647207990) (lf 31339772796967) (lf 31339772796967)) (node (lf 1827031) (lf 1098993770618060882) (lf 1827031) (lf 1827031)) (node (lf 17249018081) (lf 9002902928456405270596) (lf 17249018081) (lf 17249018081))) (node (node (lf 14698127515) (lf 927833891879370768) (lf 14698127515) (lf 14698127515)) (node (lf 516143) (lf 1004413776705437704) (lf 516143) (lf 516143)) (node (lf 16712016101) (lf 76973062193164) (lf 16712016101) (lf 16712016101)) (lf 3277107))) (node (node (node (lf 4764803079) (lf 3244397) (lf 4764803079) (lf 4764803079)) (node (lf 1351843) (lf 864783497901375516) (lf 1351843) (lf 1351843)) (node (lf 100949364644900102929432590) (lf 105014501179430) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 8121147479) (lf 90167201726500) (lf 8121147479) (lf 8121147479))) (node (node (lf 1155205) (lf 981891931351760920) (lf 1155205) (lf 1155205)) (node (lf 25841409253391) (lf 123156577386580) (lf 25841409253391) (lf 25841409253391)) (node (lf 50033349713947) (lf 107764957970500) (lf 50033349713947) (lf 50033349713947)) (node (lf 114852675792889672658288700) (lf 882806686598266936) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 702645114753925252) (lf 113262784577614) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 66524816023607) (lf 981890277923520576) (lf 66524816023607) (lf 66524816023607)) (node (lf 1892581) (lf 6567707497755597504520) (lf 1892581) (lf 1892581)) (node (lf 3260681) (lf 990899677409542212) (lf 3260681) (lf 3260681))) (node (node (lf 85837127663781805736280076) (lf 7084369458605781860368) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 614467) (lf 1004392886252634124) (lf 614467) (lf 614467)) (node (lf 15772246187) (lf 9002749779680795328532) (lf 15772246187) (lf 15772246187)) (lf 3277117))) (node (node (node (lf 9739988966106397196292) (lf 3187075) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 10847144907794593103878) (lf 837755298235498524) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 50033618231379) (lf 1004423674591936554) (lf 50033618231379) (lf 50033618231379)) (node (lf 66528306077753) (lf 8560280132286187012132) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 7600842263877932630150) (lf 1116999920441557020) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 1466419) (lf 9150404811357684154414) (lf 1466419) (lf 1466419)) (node (lf 53332555817045) (lf 122608834707526) (lf 53332555817045) (lf 53332555817045)) (node (lf 1007711) (lf 990893080339775544) (lf 1007711) (lf 1007711))) (node (node (lf 14429905047) (lf 1135026965952036954) (lf 14429905047) (lf 14429905047)) (node (lf 12416524441) (lf 9150566958536455831630) (lf 12416524441) (lf 12416524441)) (node (lf 7047258181) (lf 882780298319200264) (lf 7047258181) (lf 7047258181)) (node (lf 3490073) (lf 1098989367538090058) (lf 3490073) (lf 3490073))) (node (node (lf 221207) (lf 981863889644453904) (lf 221207) (lf 221207)) (node (lf 56630687948871) (lf 122604942622732) (lf 56630687948871) (lf 56630687948871)) (node (lf 1076488969238724782) (lf 801722102901522452) (lf 1076488969238724782) (lf 1076488969238724782)) (lf 3227975)))) (node (node (node (node (lf 1597575) (lf 3408215) (lf 1597575) (lf 1597575)) (node (lf 1826959) (lf 981877087944785944) (lf 1826959) (lf 1826959)) (node (lf 127556637982856) (lf 122605479493652) (lf 127556637982856) (lf 127556637982856)) (node (lf 16443662547) (lf 8117450179329202356244) (lf 16443662547) (lf 16443662547))) (node (node (lf 1812045835) (lf 117660831105059) (lf 1812045835) (lf 1812045835)) (node (lf 128104447402121) (lf 819750800967778350) (lf 128104447402121) (lf 128104447402121)) (node (lf 51132995510293) (lf 945860937456959544) (lf 51132995510293) (lf 51132995510293)) (node (lf 8389615731) (lf 9002893906963499352106) (lf 8389615731) (lf 8389615731))) (node (node (lf 5570207763) (lf 963877534318641198) (lf 5570207763) (lf 5570207763)) (node (lf 16443138197) (lf 9298167915131978907694) (lf 16443138197) (lf 16443138197)) (node (lf 16980386013) (lf 127558314950736) (lf 16980386013) (lf 16980386013)) (node (lf 1056893) (lf 127550328799292) (lf 1056893) (lf 1056893))) (node (node (lf 10805780617) (lf 6420169578360718196752) (lf 10805780617) (lf 10805780617)) (node (lf 35738222026781) (lf 666607518017028104) (lf 35738222026781) (lf 35738222026781)) (node (lf 15638257831) (lf 1044909887589253128) (lf 15638257831) (lf 15638257831)) (node (lf 3260711) (lf 1044956067077619804) (lf 3260711) (lf 3260711)))) (node (node (node (lf 9463472261) (lf 3490145) (lf 9463472261) (lf 9463472261)) (node (lf 15100813469) (lf 8265006119719660945432) (lf 15100813469) (lf 15100813469)) (node (lf 14832672909) (lf 90166329475108) (lf 14832672909) (lf 14832672909)) (node (lf 13724936103172250681444) (lf 8117513229723985657876) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 15944059559941) (lf 1116999919636250640) (lf 15944059559941) (lf 15944059559941)) (node (lf 12550758539) (lf 1008908582387449914) (lf 12550758539) (lf 12550758539)) (node (lf 1843415) (lf 120959097602108) (lf 1843415) (lf 1843415)) (node (lf 16846119099) (lf 891810590002561074) (lf 16846119099) (lf 16846119099))) (node (node (lf 46731190542357) (lf 107214866645050) (lf 46731190542357) (lf 46731190542357)) (node (lf 93696104730989123407855638) (lf 9150449853951027707962) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 12986944728738600452128) (lf 122610311331932) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 3162371) (lf 8560199085085080240196) (lf 3162371) (lf 3162371))) (node (node (lf 14698111115) (lf 1008898685172187152) (lf 14698111115) (lf 14698111115)) (node (lf 1564847) (lf 1004418174752014344) (lf 1564847) (lf 1564847)) (node (lf 1117020816129425576) (lf 882782500026875916) (lf 1117020816129425576) (lf 1117020816129425576)) (lf 3424567))) (node (node (node (lf 10134560903) (lf 3285391) (lf 10134560903) (lf 10134560903)) (node (lf 1351717) (lf 1008898685977493532) (lf 1351717) (lf 1351717)) (node (lf 131405532684431) (lf 1099000915765919782) (lf 131405532684431) (lf 131405532684431)) (node (lf 7986667575) (lf 882795694166409252) (lf 7986667575) (lf 7986667575))) (node (node (lf 3154255887) (lf 107213659275292) (lf 3154255887) (lf 3154255887)) (node (lf 131403384971431) (lf 1008923975550238806) (lf 131403384971431) (lf 131403384971431)) (node (lf 121510733439179) (lf 990899676537126980) (lf 121510733439179) (lf 121510733439179)) (node (lf 141304224719069) (lf 945857082320977976) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 3691192343) (lf 1135020368882270286) (lf 3691192343) (lf 3691192343)) (node (lf 1405189058732695606) (lf 8265105220901695832128) (lf 1405189058732695606) (lf 1405189058732695606)) (node (lf 1876131) (lf 666607518889443336) (lf 1876131) (lf 1876131)) (node (lf 3195149) (lf 1098986069003436100) (lf 3195149) (lf 3195149))) (node (node (lf 88521223348365) (lf 7600923328666862616592) (lf 88521223348365) (lf 88521223348365)) (node (lf 1663171) (lf 882810539720867852) (lf 1663171) (lf 1663171)) (node (lf 909419) (lf 7748380189865518874644) (lf 909419) (lf 909419)) (lf 3440961))) (node (node (node (lf 92918464454791) (lf 3416479) (lf 92918464454791) (lf 92918464454791)) (node (lf 127005338443943) (lf 7600923335263932383260) (lf 127005338443943) (lf 127005338443943)) (node (lf 102158438002440724053245970) (lf 1098983323848310826) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 13872528070710259417144) (lf 801732000385220646) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 1140973577) (lf 107214867333178) (lf 1140973577) (lf 1140973577)) (node (lf 11289920815357025861650) (lf 8264979110216524578862) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 51133398294557) (lf 1044943972181205062) (lf 51133398294557) (lf 51133398294557)) (node (lf 2105591) (lf 1098979471933669432) (lf 2105591) (lf 2105591))) (node (node (lf 31337759301641) (lf 1135030264486920288) (lf 31337759301641) (lf 31337759301641)) (node (lf 136902151184553) (lf 981902372551442516) (lf 136902151184553) (lf 136902151184553)) (node (lf 7315693605) (lf 74774038937608) (lf 7315693605) (lf 7315693605)) (node (lf 3490077) (lf 9003002010946742485066) (lf 3490077) (lf 3490077))) (node (node (lf 188431) (lf 8265123208911926280208) (lf 188431) (lf 188431)) (node (lf 12027736546106338197510) (lf 1004392886789505044) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 8657936489) (lf 9002812830075578630164) (lf 8657936489) (lf 8657936489)) (lf 3162443)))) (node (node (node (node (lf 1597587) (lf 3359067) (lf 1597587) (lf 1597587)) (node (lf 2214830097) (lf 6715398552731947221016) (lf 2214830097) (lf 2214830097)) (node (lf 12175328519692063694914) (lf 1004400584444756004) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 16846315699) (lf 891794095449096212) (lf 16846315699) (lf 16846315699))) (node (node (lf 2885902347) (lf 878287698908119056) (lf 2885902347) (lf 2885902347)) (node (lf 828755251310133384) (lf 1008901985317683246) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 12544200348022960848916) (lf 122607895412792) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 8255332443) (lf 9003001993354556440618) (lf 8255332443) (lf 8255332443))) (node (node (lf 12013707411) (lf 1135014320159031342) (lf 12013707411) (lf 12013707411)) (node (lf 16443023509) (lf 9297996782744185028662) (lf 16443023509) (lf 16443023509)) (node (lf 1135030266232520860) (lf 134148203995216) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 8658034785) (lf 1044956066809086012) (lf 8658034785) (lf 8658034785))) (node (node (lf 1269787) (lf 702640712344371216) (lf 1269787) (lf 1269787)) (node (lf 1423172670715281436) (lf 1004392885984198664) (lf 1423172670715281436) (lf 1423172670715281436)) (node (lf 9076870068535266164902) (lf 666609717912698892) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3309867))) (node (node (node (lf 11074117765) (lf 3195235) (lf 11074117765) (lf 11074117765)) (node (lf 12953329809) (lf 1008889885857841176) (lf 12953329809) (lf 12953329809)) (node (lf 14765605004) (lf 990896932388569124) (lf 14765605004) (lf 14765605004)) (node (lf 16980549875) (lf 9003001981259928535060) (lf 16980549875) (lf 16980549875))) (node (node (lf 1206980094170578948) (lf 878297595049787416) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 11476967565) (lf 105564391243840) (lf 11476967565) (lf 11476967565)) (node (lf 1761433) (lf 14966161468) (lf 1761433) (lf 1761433)) (node (lf 68727732019293) (lf 97863783284786) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 10182981046450943836164) (lf 1135014320964337722) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 135801968418983) (lf 8265123232001670463546) (lf 135801968418983) (lf 135801968418983)) (node (lf 17248821469) (lf 127558314983528) (lf 17248821469) (lf 17248821469)) (node (lf 3285391) (lf 1044942872669454404) (lf 3285391) (lf 3285391))) (node (node (lf 33537051025429) (lf 6862972500923845558288) (lf 33537051025429) (lf 33537051025429)) (node (lf 106115624272032) (lf 74774039224328) (lf 106115624272032) (lf 106115624272032)) (node (lf 7315742763) (lf 990868890010124300) (lf 7315742763) (lf 7315742763)) (lf 3211577))) (node (node (node (lf 13355835527) (lf 3277173) (lf 13355835527) (lf 13355835527)) (node (lf 1315106069256880132) (lf 6862972507520915324956) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 1071978770998018190) (lf 105014769451050) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 16577880279) (lf 909817290051633188) (lf 16577880279) (lf 16577880279))) (node (node (lf 9731956871) (lf 878301993364799516) (lf 9731956871) (lf 9731956871)) (node (lf 1071961176664260750) (lf 1135026964140097626) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 121510733373595) (lf 1044942872669577284) (lf 121510733373595) (lf 121510733373595)) (node (lf 140754468946140) (lf 882806687403638840) (lf 140754468946140) (lf 140754468946140))) (node (node (lf 5838921751) (lf 123158389325908) (lf 5838921751) (lf 5838921751)) (node (lf 16711622839) (lf 981897974504915022) (lf 16711622839) (lf 16711622839)) (node (lf 1990891) (lf 738665111048454152) (lf 1990891) (lf 1990891)) (node (lf 3326221) (lf 1044943972181082182) (lf 3326221) (lf 3326221))) (node (node (lf 720662262378037388) (lf 8265006115321614434320) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 1459212463387459588) (lf 1004411577950584844) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 7449960527) (lf 7231889370199221420052) (lf 7449960527) (lf 7449960527)) (lf 3178821))) (node (node (node (lf 11342520455) (lf 3359103) (lf 11342520455) (lf 11342520455)) (node (lf 127005875364007) (lf 7896134290838605381660) (lf 127005875364007) (lf 127005875364007)) (node (lf 1089990970954113218) (lf 97862910869554) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 16712130793) (lf 7748515307749944885286) (lf 16712130793) (lf 16712130793))) (node (node (lf 2214731785) (lf 117660831776854) (lf 2214731785) (lf 2214731785)) (node (lf 16308953267) (lf 7896071250339426730030) (lf 16308953267) (lf 16308953267)) (node (lf 68725987057693) (lf 111057050402890) (lf 68725987057693) (lf 68725987057693)) (node (lf 2056439) (lf 1044942872669356092) (lf 2056439) (lf 2056439))) (node (node (lf 10330428900450345598996) (lf 6420151563962208682000) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 1531963) (lf 1135030259721961556) (lf 1531963) (lf 1531963)) (node (lf 16443580645) (lf 8560172030501967134728) (lf 16443580645) (lf 16443580645)) (node (lf 3440927) (lf 115455969345616) (lf 3440927) (lf 3440927))) (node (node (lf 1319063) (lf 6420169582758764707864) (lf 1319063) (lf 1319063)) (node (lf 13893165191) (lf 105013293056020) (lf 13893165191) (lf 13893165191)) (node (lf 1056877) (lf 828743700665794580) (lf 1056877) (lf 1056877)) (lf 3359055))))))
set_option maxRecDepth 524288 in
private def p27954 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x41aa85dc36b20994076116901ca06717148195023847e408a243c621090d3f861e58fe0a13f15dc12f5003879a400a7e4c3b31f913ed628a8fb485bb0edc16e42e3876e0b8a230c53108c1138e29684e2885f0f5c217445b8a62116a22cc53108b1117e298845e86870ed41a14347876a0d1a1a4c3b5069111fe1ec847e87230ecc1c8438f87660e3a145c25105150a36128828c89030f64240428584a20a1225ac52f09690d061da8340868b0ed41a2430b84aa0c2a15ec253057910161ea8404890b0f6424243c187620f021dfc3b1077d13ae29684ea89cf14b427344e58a5a1392274c52d09d115162958544a1330f5484f436786ce426282fc3d920bd42e611a90209fd30ed47f4433d84a20cf285bc17f216b20cc3b6c8690ed942ce16d80e901c2024a3bec77d03f542c681783e28ecb20b43b2813c903720e440d47b790d21eda857c2b1071d42b60d681dea15718e4854c3e3214f1f9c43050a5822a3a0a6edcdd31bb5428e11a83c4a14340c4430509f80c61674202509d81d2039401043e387960f8a84dc55d002e0a2284cc3b50cba05941a24e7f8a461c9c29c4dd78e4e13f409b907d201e425a241c3d90905374e6e98dd7093639fa6e9c493091e374a84bc221072e42560d081cca127124c7a250918936124c7a3508f8e3e149c844846f103e20844408877105e205c29c81e90955423638f84fd20fa422e111883b039a1de63ee8778a113069c352846f09a5421e35683908a7b148c29e5085876a05941a05083844613f4840c5230e3e14e4338907f9066219e4348866a0fb148c11184fd0a7141ee83d8a0f069e282a83dc35306a22a9a83cc8bd06a623e283bc5970b6d3e3e71f8f5109223e3a741c3cb006604f481783e2890718842414ab19562286a6edcddb1d0e12447414e0d9c1a3c742488f02890704ac2415075834611bc268507387ae173c2b3439387660e4a838c1fd040e0672837c03b00b2024a3d0c7d30f412ac6563834d156141b61028213033941ae0908484a0d3003c00b8092a0cf00e40a790658026024a831c52f0a56131a830c0590515417e296852f08fd41762cd85990e21416e158839085eb093417a50598462067282bc2e9160941561ec81210905414e356839287871cb41e1505187b2120a827c589009e169c03988490ea320b43a84f2f9e5e3ce42238f42850f09442cb8286a09b0ec411d83c2a09708cc28e9046872b0ecc1ca504987661ab41ca5047835a078a822c233018e042a170c3b705c1410e1d88235077d41062b785a6a07f0b7481ec5eb0bce159a1efc3cb07bd40ee1258099055d40e62b783e2a06f1c5c3675035805e0f92819c24b01420aba1f2c57507c91f9e41687e6a06320b43b2502f8fd21d9e3e98766a05b15642ad86b89f6716747d9502b87621ccc12183c2a0531ccc2a250278e5a1b7a812c73304860f12811c0e10215408639683c4a03f1c6c1de501d8a461c8c234853aa03708fc1e25019879615d41f04ff5804e3ec2423c0991fe920062b988468f531804728474781420ab2087c86f0f510426087820102111d163a2857b0aee3d5a3a2ce570ae639620f5c523102a20643a38745105e200429d81eb089d121e0958486866f0eb419b406f80520f8403790178e961f8280ac029004636ca809c02907c1017e1ea805f01da1012183c0211f720c1c1a247a391021e8a808c5230a76072c807c8310eeb21dc3ba500d8d521a9c2b3428984a20a227d9c2511f650f1e1d883c6a017068c26a445d8a6203b422e50098fb220de41c8836a00f00f47e2802083cf14b41d986b70e2107960f281fd03cd3fc62a68ff10ba5401624d8115027d400e2c7805307f140067d88fff80e23ff63c4874b90e21d2a7fdc17300e53fe6427878a9fef1b142e94ff5804603ec05d4ff38e721f7a7f8c84d10de20f212dc24704b5097e123825e9fdf0f842e98fed8fc6213e431884e9fd71b1c31d4fe5837a053a3cdcfe50f351cfe39f885f0c753fa6333816f06893f9e07c80ba8fef1fdc7f2c86f0fbd097e016825e9fc71fdc437878684bb00bc125857d04b93f862bc803309360f927efc493022e04fa7eec57b04bd3f6e11181fb0a721dec440882e9fb31e343b1c8570ec53f5e0fd882110ee1df233dc67b0d061c427eac1810cee3f4e3b7883910d53f4610081ff05c21c1c1a34fcf875a055c32883390cee3f363da888110c91a3635584e68cff19fc3468710867b165c14a833d00c20a2a7e5c5bd0ba537e6706831b1bf13f2635a83909f8f159c2f786150e213f1608e811b043111762f6845c85bf0edc16f46e38a6217b423046e18dc21bd43714fc38a6211723f9c82d0fe53eee7dd879a8fd721bc3fb47398e721faa7e0c86f0f35211e36385d2901f1cfc407473b8e76211a3d7c73f0f5d1fb639d87ec8f2b1e5443887aa9f7f174c7dec7f71f7721bc42642db876e0b6a3cec71d0ce51e4e43787928ec31eb4431879c82db20d442c876082d305a40b680209f7305ac0b380209f6f058c0b08020878b0ec41e24fb58d5606bc2734fb380c60a2a040c7c1110221ca03bc07701020082779c6030c023bca7d8c24704b93ebe37e86f5035a0e4a7d6cfa711560ba44884fab85ce0bac4df4fa98c02180c7914fa785ce0bac4524fa580ba018410c4fa385ce0bac4e54fa1851e0b227cfc22f0779) (ReplayFast.packedGroup 6 0x433c843518986a246228c9c35102ae194419c5191844613f4317908083d3193c8c5886b106e206c29e81e90955463e0b784b4a31b08a40c0518b8c9e19ca8c4c1572311049609481250431462638f9111845244428c3c36b0339461634d84f5206d460e2f680ed08bd45c60af91708f871f0c3ea51818d4a43ba8bfc427087145f6074827d05c141d6291815920ea14f28b9c04d04e145a62f69172906b45a40e64803900620d2823c0d1208d45ee06881dea2f313ec11490afa10e42bc36750bd8e3242f28bbd09d05c145d61ec83d709c945ce07682e0a2e3195c19b516f884e1bd437c84e922db08247e1516b86c20f1c8acc6f70df2456243ec87d039d45a63bb87c6a1e7068434e90f3039d459e3b6877aa2cb21f4367516385660b7a8b0c3ab0f821d0c1c4815122bf0bbc1a2515d8346134a8adc20909d1455e13982dd05b61c1c8ab515984e60b848abc20f068d455615890c381da430a3a0c7410f3d454e033826b0b420a928a8c6b505720e528a7c3fb08b1453681f8092a29742bc84350dd8d5643728a4c3ff08b5060e1118137030641f28a3c1af0a1e078a8a2c1b90725450e09b81caa2832084418513f8eee1f6289ec5a100ce105a89dd12105620f140fe8201223543e638090f882ab2054417853c82a705540a982f50e7b1ebc39e5119834244620d4c1a90356008288cc39b2231408611f9020830742d40c151398dee1bfc36f51378ebe215289ac65f0e2111362f1844c8c37186c38851338b4e1cee39d8788a2631be4170512f8fb244b641b853ca23b06b488e512b805e02fa894c6ab0a1a1b7a893c7370f0e3ec2824c2b121f20824824512583420e5c0e7512389fe1c6429d512185621bd437c8395041243e288fc5170dbd4476158911ba1f21c041ca51198d3a0e2a88bc85f0fa9445640288448a371cac28d5113835e4372888c53d216a0602887c06704d60a8a886c72b0a2e432286dc5170e56436a885c57d006a0f747d891098f221fa2883c20f0339431e1de90c7030144167dc8346a207036c22751018d6e13aa87fc23b06ea0f1a11cc13702fd022e0458239020943f60b28344a197176c86550fb81c243e615882dea1ef1dd43be50f5885e10f2879c6d110fb1de443e50f1834e1a941c550ef834e1352876c2a9058943ae0b28346a17b42f429d451b846e146c2a250e98a2e1512873c1af09d143962ed844ca1c7082408350e18d36135286fc7d310f5437621384e89ff315dc84f8ff90ba5434611190d0a1b7090c2a250d9884e1172847c237211d435e21381b90d6e13a286ac1370399434e071810aa1a34074867d00f039d4336804853aa197036422650c984821512863c76f0fb143160d1869b08de134a861c5ed05bd430640787e4a17f1a6c26950bd8da242be42f8830a11f14642a2508987c21e0e3f387828f431e843c25079908220ba83ac743105d416e11a83c6a07f015402b8218a0731d043c1502983f6211280fc0110125404e2bc90aa90c71a6c43150118e32402e27f9086a00b1f2441d50018d9e15cc3684307876a0c1a7edc5231fb53fbe1e58fee9fef193c8474fdd876e40fa7e8c223202101be1e5806e9f9f009c8004f9f8a4a41d229cc71f0a712ac62b98ff691130d447e74887876642ba442c5252111220e0149038910341e44824877876e416a43ad07b156121c6295902890df0ea480f43e587960f92434c3cb20251d1e2e2874690c71494805485984063f4241cc0311fb920b60199004904715c47d842f3849a0bca12cc24704b10aae12582aa855f092c15742ad84960ab229dc5230a750fce1e683f287f30f341fc4339875a0ce2138c24904e109be124826e88470f3c21142d3875e0b4a17cc24d05f10bde12682f68fbb0ea47cf43bd87520ef21f0c3cb07c10f761e583dc88ef0f4423b43f5879a0fd21fbc3cd07ed11ce1e8847288eb0f4423a44d18a4a134226ac52509a91136294844c8eff1f743bf47db8fba1f6a3e4c7dd0f911eee3ee87ba8ee31f743b841fb907207ea3bbc8390eed201641c88048fa720e4411476f90721dba003c7d3000d1f463e987d08f231f4c3c8475f8fa61d7a3a9c7d30ea51ece3e987b28e8320b43a0475d905a1d72401c85910051e9642c87a4902721a4409481990d2206242fc87710e9208643b8820902321dc40847c390ee1f0a420c88110811d0e4408742903f220440f4815910220523ffc8810ffd1f0644087c08f6b22043da485790ae217a415c85710551f3e42b87ce9053218c414480990c620223fdc8630ff51f3643187cc8f4f218c3d3475990c61d62403c871100d1efe43887be907b21bc41e473790de1cda405c86f10151bce44486f290ff220c3794845910e1bca421c8850de5210643f86f28a9b21042a6483f907e153241ec83d0a991e16422854c8f07210c2a641fb8f0607ea3c0c78103f51dfe3c281fa8ef71dfc0fd47438ef607ea003c743000d1d063a080068e7b1cf400347378e6e001a1c4c3ab07110e2e1d5838a89a7149426944a78a4e129a255c527095512a629384a8895b149c256444f8a52113a210c3cf084110961e78424883f0f3c20f50878a4614e229ac5230a6914de29185369cff08bc73f506f8766421a346c52d0d190a46148906e87870ec41e1506184a24182839c25320e5414e1d99052a0970324825506b87b2)) (q (ReplayFast.packedGroup 6 0x47bc3cc421180ea04bc1a5826b0422080c1da8b9b033a0a7c0bd8a0a978b478c6898ce7178a309c5e58c3b17ca312418b831117ea30846128cc909222fc460c8075076e0ec416683bb15f92fe601983b307620f8c3f487e30ece213c09f85d3073a2faa5f8c03307660ec45d08c430b720eec1f187e90fc61d9c427813f0ba62fae1cd8b3297cb344c5e28c2719ce2f2c5f2922117ea478c61d8c6b18862ef46124be59886157c5d08c190b7e478c61d848f0c12309442ec6c70c7621744278800978b2fac1898ce723c60c345f88bc5191a2fec64b8c7119152f165f88beb062a0c4c67391e3178a2f5c65282bf1a76318a5e2cbe5178a2ffc15f8d3b17f12f9637e87050db62f9463b8c7117a931de1d882bf18ee317c36383bb04c22b2263bc1170c12126c0198075076e0ec41668c7723ba346263bc3b5076e098454b4c71977a31ae649886097cb2f9465882bf1a7631aa5f8c30d062a2fc46608ca1057e34ec63b4beb97d60c3464d8cbb057e31c469dc3bb00ea0edc1d882cd1a3134be3c9826e9a33098454d4ce799ce15e42b98ce099cf344c67385751a8215d418a8c4299cf309c18a8ce69a27344c2be857719c1344e8fb8c4e999f01348dd4cc9822234ba649c7e71fc1313e6708601199d2ef624986091fd52e9615482c2943f0d3c1a98a1e97430ecc1db920c8c7319bc31c4ab18b7e2ac25cac4bd0c8d01d603a85fb00ea180c68c481d8efe20748d347578eae02ea03ac0751a26180469d47578eae1d2c038474f85d20bac5114075989e0ed41db828705260a5466480751842103c3a78c2680eb332462783b5076e0a1c14b8293172a01d42be82591742103c6004ba1989e33241da83b7050e01d45d0857705260a5c5ca8597051a01243c78bbd0ea2483a5d0c3b5076e0a1c14a82971742324c7fe91c680eb0ed462783b7050e0a4c14b8cc9172a01d47d84b95806244b45ca40759992313c1da83b7050e0a5c3c787e700ea2e5401883e11749302630b905080eb313c664878f0ea2324c1da83b7050e0a4c8968597051a01248fe921100ea04046044c93876a0edc1438293225a165c1468049052a324c0384ba5881e2e92664c3b5189e0edc143829705263324916857b081e48bc8eb8ba4a45f48b4013840f199215ec62783b5076e165c14680491f621e3c3a887e700e221a491a522d9992313c1da83b70b2e0a340248287052e0a4c916840f184d48b65cd8579245a0f843f4875300e2040461a4cc9881e48bc62783b5076e165c1468011050e0a5414b8293184e2e946468ce7004e0c5c63d82590f1e1e2c3ae884f194a0eec66482c924620ecc1d880cb2466274c91ac101199d48ce1d983b707020e6c63182bd0b7233842bb85d2a4630edc1d88a6101960ba44cd4cc9837a33240688bd6999303e466480bca45f48bc2be83b5189e0edc1438293052e475e91691d6a45f0ed462783b7050e0a4c62483b5189e0edc1438293062e307461283b5189e0edc143829705262e6c8fe8c2b052a30841d9870f042a080c1d883bb08be30d4086810113a6275c1c0844718324824617522d806a00a45cd522b8d760e92914c55f057934be08b83b3076a478c18586191a5d1d3e1da83b7050e0a5c14a829323fa30ac5cd8bf5005205ec909874f0ec648a409e84911876478c1905229822a045c60e91e31875332604c809b18c64824664522780520f8c80b8070992704046494c058b8a1e84819479b8f360f8203ac07100ea013c0bd8c04a44b1edc3bd522382321cda910c3b3076a487e08f830aa43b05648c5921b9fa605fa90cc2eb05d22bf290bc1dd029d485626b847ea14b126c8525213809e01ca908c03102f646ea82ac61720a9483e0bd8072a41b029c15e520b813202ea904c3b3076e481e2e780b10579481640d8844a407009c411512d804e00945fa47b9a25a1ee2899c5712266208a900c52901b607ea8ffc981069e26128fec3b5076e314e2ce80630519313e6278c52a3f71e1c3c787eb0eba108c23380baa3f315f48fbc03523ad47ae04d91eaa3eb16241f951f38142171421251f1813602fa8f7c7e707c547b63dc876f02fd47ae3c7875d017d47a63c688570c6d479e57483511445479630b8646a3c70ecc1da91e18256188418550ed816643b2627c601189d477e305811523ba0bd43d8810f2062216c09e83530c7147761a7834d027a428431c51db813202fa8ecc381207716fc81d51d79f621e3c8eac7e707c10fe62c4804f07f13f66018813d1fb23ec28e9c4af20a94746308811908ed473e3058638a39b016414251cb87561a7442051c9840208248bd461f84a6094416e461b8c3e186a368c69d0da1458e010909d22c5471e0188258a38b0b7c17082b504ee159a8e1c0db08994706064823303c546fe11d83bea37b009c2bd91bb80e646e67fe8fb0a36f01340148073202e0f7a8dac5a1082d46ce0dc86b709cd42be38c90ae81bf037406f8020a36308f4874c72b21d146be0d0869d071146b628b91ac90e3090c43851ad8e561b7a8d5c66506910ce632b815f067146761bb919ca35313fc0e751a782b2193c25551a58f221e128d1c2ef0c4a0ca28d0c4ff15a5467e2be83e2a33b1cc41e350f3873643ca8cdc7bb107546667dc802105fa0d128cbc3010725408e0659022a00f029c1299006a32b13e427b8b7ea19f) (ReplayFast.packedGroup 6 0x31d231ccc250eae305c63d8c47187602cc31c83e118eb33942188d3718ea1c0c37d852b040a0834296831f1a8a1b641898395197e078c64383810d920d5a31ccc17188e2ffc69587e510ae32dc2188d37063e0c646a28c9f0c12122c31c4cb7982e311c6728bff1a560c7c6a28609091e0c64855866f193d32ae0268fce991b18443048c7d062e33a263dc7571876095c05982c498bf17ec6724757984a1d5c0168c7b0f1e1d746558d07013602ec07e8d1c8eaf1d5c011802f195633942088bc08eaf32346558cb70c4a1d5c62349b38c0634723abcd0701362ffc69580b30eae26cc208843c936702cc10b852f040a14b45e0810501f226cc4da846f13611d5e62f8bc101f231543ab4c5f8df61c2414c819318bd32de6468cab188e32c618f8d4498af162c2c4831f18ad32ae2fd8c24994b1b6c28f4ca18a5614b43f487e30ebe213c05f85d3193706f4615476187021d8264bc58b009a09ba62ac52f0a62013c0268cfb21323152649c19520c532366128c17191717e46064c4d8a5e14c42c58589189a42646634c578a5e14c462b909919f9314629785310b161624628909919e931ee2b8825e97bf0f7c5ef87e898ef219c4214c7180a6163c1fb4c198c1230647ef4c6b84521c7c8438c63a0fe19da3bdc8190ef5317e34990628e9b1f7c1ee45478e921d3439c884f07ee151c2e94c49804e46e4909473f8e7e1f92617cc2f0279310e059843a988314ac2968a8916fa13cc5bf4c3f8aea3fba61dc52d0a6230d605885cf085d30be3b187e507bd30ae35d851e984f03ec2238986984b34fc3008d169843219c33b4c1d8d26131a243c52f0a5a121a60cd0a10c75300601791d497ff14bc2968bf097f7098443a4bf9893612445f98be917eb185c82f4bf1824212025efc767027d121e1ec848697a32f7c84c8bd08da71c643694be595122a0e2788a8297af1adc0dc8394945f0e741cd8a2e8c1f183c34e82f686f308ec1bc83c697ab094412782a09797148c27d862f0a7241fc3394bbd83fa438a5d0c05304dd1d8617b876120752e3e04d85bd23f52d0e09f8b418ec61d6a599c6ab09c52ca60b984c68e7b1cf417b4b2181f6030258ec09b0175062e0cc818b043129d60d784ea94d7026c2de842290c32ef40e1886120623f7a534c33b0515297e35686da945b162c8b945a78b12169a436c6ff0dee217632286da9093199c8c747cb813616f47df84228f370adc0da838e8d1300d48cf460d85ee20b41cd863a874f1c8419ac3bd042219ca179c10f0f0d0aae2be80351f61027e04e8bc5013e32945ea80350afa3ec43c787e719760f9465d80350afa2ffc7d8878b109e124424d8cb11982185c1558c5f174216e42a8879b06410aae5ff80350afa3ec43c38fc100ea09241558cab05a30b343a342cfa4022112155c497086a32da04fc09d013e47e45eb409f813a2f148fc8c01006231ec1908329013e33842bb8fb10f0e3f041558c63174215442af86470d1217ec66e42ab80ea0e042df82cd0555027e60086bb19c200c45c785771f621e1c3c6878b1f82043c3e7884f013e2c84631409f822a01d41d383810b7e0aac15782f707420e8c17982d1059e027c306860f0e4a070419a90288f67001417b479b8ba61aec34586468dfb15f401a83e084231f6c436409d978a309c5e5821101390d5e5a08b4309e629d2105d04110921f9c1ee409d984a308460e820b17ea0c7462485790c161bf404e8c191742310c2dc885c813b308418e8c490dfa182c2bc8c2507020d5c001809d07660ec43648c3f03ba29bc1ce8b3286af0e0430582f7021e216c1ab46fd807a123c24a8c3b187e04840ca921686af18ec3638c42841730946108c1d0406082c097832906ae078434586fd0d762f94621857500660e0421a8c2f0f3640ca3d5c2f70f661e1237ec6fd18851c1608787ca8dfb1bf42dc85bf16391bf62ba80331fdd0d5e0198c2518420d5c2488c3b0c2e1a2c37e8c191742310c2dc85510aea191c35d8fee8dfb01d41d983b707021bf41668a5e8dfb0e0461083b3076e04dc37e8a2106de2a6237ec2cd00e90d5e08a8c2500ea0ecc1db835718320e041668af486af2e8462185b90aea2fe204ed0a90c750146124809d00a2001a108cbcb04221bf460e8075065e0d2c1d983b507623094190832306ae30ec1ec81210c2e12143828a2d18311c1601e834b00ea09ac382820b076a0ec41299209014e13a401081dd0776053c553807b053d0d5e03a832f0c22046417a87ab0f7e0eec1ab46fd8cd629ac60e8075065e0d2c1918c430dfa30ec308811909120bd461f87ad03ba213c5948c2514d20e045f2cc1917422e6e2a8855f0c8d29a61d983b507622c6c58f839d14d12ca62ba86bb16523064595c5bf0ba52ca62ba8b21974216e42e946fd98861c1437e820b0242185c2428b21187e13a49048c190dbe0ecc1da8c250d960e0458f4b218c2e04842428c430a2230d4323857f0bf2310258ecba1183129ae1a58320945b0e041dd8b1a842308442ba8c428423307403a832f07660ed41d88211145a2c8458e8353165229ac3208c2507322caa535c34b064528b65fa8075065e0ecc1da83b1164228b458e8149184a0e5c5354211983a2f2c0658bcb0066045403a832f042200dc7418b9b02e60d2c03a826b012610541504b9b8092016c615858f04e2))) (q (q (ReplayFast.packedGroup 6 0xd3c610524f8a16138a926c2ff21f9492e1148137216e41f27f7c6a5034e134a33cc25304a23fba33ac6790dce19d291ed23d160d09961b78264a49318bc367524781220a9a922c0ef0431490e111899a980b3014169524189d6081c25a523f8452055c91b523d960a18bc57e511180ce4442873c46f1f01145628a90e6a477486c33952398e3e14f291bd0b70a6d452e07c81828da7452c369523582be12aa887d10f2311422e845853aa467055c0ac8aaca46308a411289b6a45f403c8434757809e0fe43ab80708fe71fcc5d0522d82ae1c748c4918d0c061dbc4358c20a4431c6427d9086a42f11bc255520f89fe0e74804520b86b60a82904c2fb20a548060f78fd0a3fb055c19b51fb89d2138c0d99050a19b1c9c86687dca3df1c7c3dc51e38c9e12b23dcc2290f71477628684e88f731ee48c951d78b1244ca8eacfc502e1471632883510ced459e8b3817ea3733f4c0c04ef18d961b1c77851ad8d7a210262ec5570aaa31728d4c1b9036212128cfc0272406013c7ff51958e3e463e0c08fd30ce534be3c98ba082df05bc1a3416d9a5e1e1a081c16d02052e862c78ba0a30f08841ce886ea2f320843ea5173886a116a8b1c1ef0399451e24d910a80bf426402f82da8f6b1ed419c50c78e42431a4d7c9af1de7118c4db426584ca0a9a773cef31dd217ec773512f80c20a2a863c227218d1b6628886d8a25b018c144512584220ef2891c3bd042219da88ac6511795444e7c585fb1f1943762fd8f409c83390486e50e39c3232247214e418c06180472050dd9c6617ec71850c58ca2055c81450bb80b2015c1a450ab8e3e08a429e47f38f321fcc80150a1805230fa820c22f214135760128d5c9fdb3fb48208e729fdb17ec7f650a9a16e14f2082c20f0209402673f90090fb94286393912f0fb941d635290789843194433b40c18ca2308205ec0c1000202f2820c6011cc940ee0148071202f405c4345035835a0e4a7fecc770ced3fbe07082da9fdb180c7334feb85ae17ba119c23303bd3f2e305811505ed30066008852982f045460b485d8e021be442e4a698aa6153c19d8a6900260c2a60cc493183130161e78c049f7f187c8b14fb5a07a47127cfc22920e90c1e2b1830698af13bc62b4d41805e0f825e5c715179521862b988609643008c5904d3f844646a269dc71922f1233611188cc9a7300bc1f14d318aea3f2a695c4f32329349611d91869a3313dc8624d1789ee3e7a29cc5230a71341e38f8888991705ac6454cf5873646ba673c6ad2359338611b914699bb088c8914cd98a22437266ac513222533261e5903491070f2c441474784961d1a41cc24710711f7639387dc99871cb485d4cc18a5a3ed265fc1fd0412042a65dc56f10d10ab604c85bf055932de2bc83e2996b13bc73f4cb18b22164c38843378ca20cda657c2b117ad328605380a305bd113e29d8803089d327e0d784e6991b144c2424c8b84f20d1a644c495093638f2643c22702fd233627990869197232c466856698f70884115822712f52036414880c98f3148c2938b8698eb17942b34c6f8a16109c8b7854503fa080427487011f8531b606c84670bb6113a634c6190c8d0de6398837898c309040854c5f8d5a0bec1c98207068131767db819c98af22148a0853698a3088c0e64c4d8442449260ec71f2315305e30582f482ab1c7c1148155234d27c623189f097cb2f945424be38bf22f8a226c44d188d2f4600c842e95631fa43c888229367040491347f58a5614bc097906d098d1e0e37d852b0a5e1c2460e47618a5e14c45e842d184960b423acc68b19251d5e3a987f48d871c0c37d852b0a5a329235fc5891fe118e610b8205021918d6612854d8bf626ca1abcc250c72322c31c8c7b06ae3094226c5f918710d5e61287570c720d5c2268bff1876153435f86c30c6a31b2361cc3b0c120c7c31a8c788d7f2ffc6468cd48a9b15342fc8cd28a9b30ec31a854d0cd6418c0ca8c5d0cde1b0a31ac02f0ad60f842df8099005e32822a6c56b0d862ffc63683cb091e40d43f288570c6a1b1c630444d86ae30942b58c3b089a15346378c6507962ffc6368489206a1f9442b87590c121afa3accc3b0d870c7c63c46bf8d8a18d22a6c357184a317c612835717fe1afc361856b18d2153418f8d310c220c4c64446c398ae30922a6c02f079616fc125854d107a3fc43ac87df23b6140481a46bf8b7e092c2b586bf07962ac46288d25091e18243c190348d7f16fc125856b19aa313435f8cd8889b0d5c612856b18762ffc18f844d18ca33546268cd919d2092c2df86bf87a21b143048ff0889b30ec20c844d18f219bc60b444d98ea31a42df8099005e15ac29585210a5a14c47f7876107c21b0c35f864b0fbe1fa47e0875f20760ab48ed920b0bf20eac27c84ff01ae17c45b69115089931d60178bff15623494304876095630f2c24a8ab11fda40d2634c31f1a71305e18c8c5c8ec316fc125856b07960f843ef85a310790d5e18f8bff187602cc61287030df614ac102820d0a5a10c436c8313072a078c3b08c17049616fc6348cb51a4a320c363838106ad31a62b583d10c1231a440086c710a23fc442b8c51091618ea634c5f9195d1d8663c8d311986322430881190ec1305e2fc8c688c7331ec6128c17188e18e42b68cb08c731d5c61d8c7b188e305c0598639005e) (ReplayFast.packedGroup 6 0x3084135886b03020a8a91bc6030c023e72052c0a5232b4b3c37c90ff066e130c96b40a581a20cdc96780a522e71be492a911f25ad4516113821d1335029637c92cf2322164405286f924aa17be7d6874f018a033c4ed834b06b63f1c17582e922c617bc95840a58df2495437c92cf2322164405249d9a2e62762052cfad0e0e09848a280a4a2e70b9c4e151458e9e0d6c1a592c122e60b9c8a25191a4aa3e8a887c14f0641415e04892ac8f730aa41694337a59e0cdc2c890570df243fc3dc505786de0cda5ead2db13c50cde37c9255066d029695b80a493b72f5438382611916029219bc337259e16443dcc70725720984052c2a705420164052433781a20d6c82b85d5259e16444ed833706963eb43a787b91f8d415e1ad85d5259e16444ed833706961d3c7d689cf0f7319440ab826104524a44947885d0c4a49b40339194866f1d3c19b835b04c23f1c23487b89f8f0bac94a433786b61d3c1a58337139e098430187b98e3e443c3dc49e1845214dc94b923693b71be492a92cf1f45040e081853a8f6b0b9c4cb45e5825612122c8c6f924aa278426182610bca2784048829f259e3eb42d985910b421c1c96b92b704d63eb495a84bf25ba3f1c7d1871f0f6a08b482b82eb2562193c8b184ff210e20cc433867105d248f23dac71f13b6193c3da89e313b246444cd52dd829241623dad2dd069e1ed492852df825e0c9a35ec8410d7a19c24f0c5e5259e1c1c7d692b713c14ac61748a60a5471c04383903585f64a8c1c949e1a59e1d3c7d18fad0b6609842c8903513c20bac95885911f8e458c1748ae90bde29828b1c2e9160d27862c882610b663eb481a8fc70e9e27848b9874f04c216cc8b150358e0240d28b1cfad0b221684380903513c20b9c8b1511f8e021be488f41818ede0602958c351252940d69589034a5733eb495bd271018a033c64549cfa5ba273a8ffc62f1f0d27464e891ff13c30d4c1a889ce93a327844c8834d13a14a561748ae8a2e7273c4f189d9252a266a8a2c997073a273288ac1fd0a89179606885b305364b3c1b7835b06d23e8c7d68409069616442d085d51f8e445425b85e48bdf4a5457e45e58b223eb42f292b10bdd179637c85e506220b0c05392b703fa08248b985448bcb179438087070586094c9068c75228a0c0c3118bf10651445696b833705d60ba488a4fc78e1e1c0438686f90e0e0b0c36d82530c7e31d42e48fc6866f1d3c95c82e71336273c19b89e2a5bb0b9c4de5035a06a0b0a96dc2e7139940d6129920d206a159a8b1c1731382265c4de92b922c604dc4e152b99382265c4de89cd257219441ce9122a5b3415c4edc9db13894b5e96b92d8a0af0ba482b52d785d64b6a82bc2eb15fd276e17389da9f474b5c7d190568e9f1d3c4c282e712fd4b6e1748b02a5b3272417389dea5af3e8c4f04d078c06341a96ac1c913494b4e0a281dea4831c043839240a5a34a241a788c0925f252c1a6892ea59f023c955520b84c2482a966c2fb0f354b2e13082c8a1a7090486952b3815a4aca964c6011f2d4b1e39083bca58b04840a752c3895e105a936c70f0e021c3437c82a30586094493652c19e324afe2fd8f16a57b4af430185fb1b1d4af66c686011b2d4aee071845aa2471c8489152b985ce089c11089fea56f1c041c992b2a5270c149494fff804e3ffc12c52b580c20292645cc8b23314ace2e482bc820b07fc08252b18b920b0a957c253049e0b12956c26106de0a9a955c0cb02114aa616383930579029638787010e1a1be495440a3814a028c10c4405882e12fc20252a9a0ba0a32942cfb7250a008288ac9c1160e2ba488a8afca54f057c91752a585f6414c951c20706894a8600c814ea53f0d4494a515383fe454a94ec3530fad4a069408768a5370204368529989fa48da937c46f24dd41d62919075119948be27981a31fb506060338180a3670f648d9896e9a7f13fc9178d3ea22b08b488a507f86d241fa94bc83103de1dd40e5521ba43619da94ac715043a04dc317927c8473087411c529383fe07f438087070c460c7409652918c7e4a3e38086f90db540d61819034866f0cdc916528d8c7e188a846c13721194a2e1a8907ea51323141a88922a50f019c0be528582860672926c35d24994a0e23c862290df08b4232853c842308841ce886f0422497a940c1a30e8549fe2ad855f0bdd458e11387210e021be493e86250db51f5e09b8227073a140443787d70fb21db43bb9162a4fb055c328923a8e0b1c141d151458606451291cc345068605ac1445153841e042a83fc229247241fc38f9152a4f707f41e2527982a212d293bc15724952f2e1148bcaa4eb04dc91d43378452148c3288157075a1c7427f9087106620bc3b687b7239621040bf833723261a5c098802505ee013403887510f6149ce17d8392a4e3094412a8342a2c7458c0bf526fa34e12844088816a4db41742e48566a4d7472c34e839b24d321cc36752678a4e346434d887f904221fa932c5910b6d498e67a839b034220d263ac5e918e949861818392a4bf1c543178672a4bb13f409b8537216a05f27e9c5192191321e7e98c86a4b70da4815525984ea01923dac7b510c9495e01e814e8f2b1e5417b518984aa0f643108566a2d70f6c21e436186c245ac42cc27310b1454e3dc918922a6308292ac3690781494e17f8344a4a3)) (q (ReplayFast.packedGroup 6 0x2ee63f691f4975b14a429285270a462e041fd8b6c973b107c9898094972f004c0a7405b87ce016a403c111029d15a63c8909e80b7016c3008ce280b7350c2a9856900b6201c5ce849507ba1f7c5cb880b08e52e762fc8d34972f1f7c39c91f50bf234d46948cf9092a12bc23f880d8a52149c21c842716b9201e02d8d430aa615a4403802f21820f843ef87390fd647d43f085f91a5233e468284d7095e11fa403cd430ad2201c2478473101e1f941ee40018fde1ce43fd87df084200041f048079a86016c27685530a4e148c40691f5100e126c2fc8d2919f212bc23f88398a162de2406c5690a5214943f787390ff61f7c1f085f90002108497f48078aa617e46948c1523a633e23f0c5290a4a4c5202dcd430aa6016c609858117721f7c3f4880d0fd61e443f08bbf173a107c01a9319175a2ed426b906b10722e5a3f0c7e1100e1f7c3f585290a46311420f846b01f644245e6843518612ee62b48869177e2e7401a9018901b1f94415880d177e2ee424a8094901b1f7c39c85530ad214a429380292182203424a849b1a4630448e9930b19e520362b4880c988b31140809308982715a45dd8c131a661254406c1011019304e2b480292182349c2a98d0320d6304c24d8c729a07135c68188690fbe1fac20f8d3c80b7016c6a14c738a4a149c2918bed96ee097625b8b7a812b1494291931a80b718042b48c45006a430437e87df0fd21fac3c887391a52016c04a8839182902562ab85550a52149401c8121004202542108d05015202c45f6825d18e5016e29485270092016c1fa8cf8a183123c8604c45988a34f2860c3e3218211ca97fcd3517da10d468244738a4a149c3048472988b1604622480d8a52148c23592ff07b9140e29285270c12122c281880d08e5140e29285230d8a122c28153198a4a149c247860926320f9298dc6c50a054c668608472883f14a429285bd083d4c5e3f78809020211aa8fac5290a4e47d298ac09b084111d62928527022e11d2989c7eb104d4c460908020a61f1ce41fc530d86a648ea5b2c4b716c94c2e02783f4a61314a429186fd25fe11aa6a1c6011a854c1e30882f4a60b147437053038e5a0f02980c02300e1171612585c4a19b08bc8664fa59f4a0a3241ac1a1106a4462040c69d2232020436752ff90121f8a97ec6150c261c4297dc69b09ea1b3232dc145029a427232cc65b0cb2159a97cc26106554b4e2da837104c20a9a82dc73106da416a120c36b04821ccc1e351e382b2478a90cc5a9243114f6391853ca43316bc806482987f6460a29ec22d08d214f2284c4991fc220a428449d9a43227628cbd19705d60b9c4d3519795360ba44d64fd98c3e008484e805905c139b656382eb1371277603d92588467185c23f40df9cda3d52063c2010412031c11992d3029a037a4dac36d07810506355814113ba1bd492a89b4984303440f24b4d84ae0b220a0c6ab184104ee2be8491022e3f62001c141000604ea526c39914992cc60589207232e008253bca7716620e6c5a652f7949e2b241cd8ab485130b5c14452f195c613e452b4861805621827fbc4ef1fed373e15b8dce8b3317242cc4e738afa39ca972c1dd25c945161129144a3bb1aac8ee52538e5a4952926c66124a547f61a891fca207178c88146678cc2493228ac6ab0a2905be333816ea25b167489647ab849a1eaa0a9c15702a524be1eb926c8cf34aac208892f25e2032c1638cbf20a649b41eb8679240d4bd621b82c8a32b465481e428980b20a227c9c503105320a43f14e6d9f2612447214dcf836a0e526e6cdcd1cda373a6e6c48f093637323d0c2b1072917162e287a10e8d3fae17d906e8b3316647f552f38b024992978c7010df20c5436d5299844604dc94c52ef958a2abc1a78ae0a21344241554e0780a640e2700cdfb1c0e123c7004e83822e124474152ed86564acc19152eb86560cec19452e9891e404a973c5711f3919e633c8b449ce715d42b78e729dd715c42bb857d1ea50a262cc82889dc700a48094d839b06126c2488eea9b073b8c2498ee09aab360c6a88d55091e35626c1cd83093612446c94d839b06124c6be4e6d892239b2972c03d25893966304863a9ca7394c6e484931cb14b8e23781371c594b865628a57072e2ada742c04f009a3a1296dc0330936404a2f2c6210bc94b460188d50a57315dc7d852b78aea1d12558c029156232ea95ac6450b0d4a261a8927c9c6f049424048d3a512234a70bce37091e385a946c7010e0e4a32944d2d106a64a22959c11f029d4a6e10e9142a52f19043495295884e116a948c64f094d49b6065843ca3730ac40d68394a32b0ac4181906ea323032c630518b85620b0a802c1210c452d1638086f90db6217431f903c952b33748029118925f032c16448d3925e234a539ca9507320e745394a95952a0e5c5a249e38302278a386c70f0e1a172415e92b3015608628b1c2eb22c545ce31784fb215d458625a8944a1ab145c221427180a609c2805d161105d3f1e0ac91b92315308617389c693b7140486a49cf8e2a402a0c0c18113360e6c4e945efa5364462052c0a5259516467e389ce866f22d448d82e5129106061cc839d133102968ca80d10df24954967833722e64b3c37c91910b2217bc967874f0df246440528591018a033c8a2871d1f5a09844ed834b06b6273c30181571112) (ReplayFast.packedGroup 6 0x148c07e89f515ae038c045455788ae148c22a852718f225944b385251702155c00041e788aa115c63c80010a4e148c0f38a8d12ca259c2928b810aaf190c31e8c7512ca259c2138cd508b20ff423541e78a4e148c4b289670a4a2e0431286ef03ea07b437486430c8218f45c48c750ede0e6c59e81e717ad115e22a845683cf0ae432c81e688af149429384c118de2e0a22ac45508ae12dc2928523097a2e2a22bc5230a4a18cc22a84b707f6038c4fb84bf00021894378852503da07e43748523148e115c59783510202463a22bc8490bca3fa41ad8adc88ab1154213914e88ab12f43838633041e115c25a847b0002185c1ec845501d6039c1048cd90aae191c01085830afe10f401b84168c6718cc1fd92948aaf155c2b286468edf14048b289da8ed715fc32346338a4a148c25b84bd07f6460c22f80a515b904161eb810488f306cc010442d885a144421c43bd8412114c275425da27e0ef2121c3fd0bd2117a082c4290acd000629485250a4e148c082824300022e045b6845d16220974257845908b61be410082e7078a2d6212ec105048614a4292852300022db42938b81175a05f622c845b0e0e016e10784b4800304140008d430ed6016c0be845908b61c0410484ea80b71dac082825d08b204143b5825d1012144402d425d84ba00046a18409080e102c66f8bbb0af212546818d3280b71dac12e8243020a000402d8d430a4e148c23c8b890c6625c4204840719be1dbc24a8d3292e3149c291845d161e4aec17489f488f30f6423c84bd18ea25c431789749013116422d870122b5139627184e50e0245b23b5c25d0486350c29485270a462d9c3b58b750c5e20224b5cb8f213d20e60dc91008ed7090c12e81050002144429185290a2a2a04355852716ce13a40fe84bf0a4e148c2948b67147a04dc25e8b730ed60d2c1a983c31691143628884e284bb090c082805b0a1a0972406d1c51f9a47f2286c5290a4a148c5b0895d16f6257c1fd8403248211e463a425d8486149c2918b788487130425b80011a86149429384c304ba2e0c6088a430c5e2e1428d872b151604dc3b5834b06a62d5412183c684bb12dc0828d430a1a31bc294852704b91436395850c8edf00046a18409081605f466f8d0317751436286911523b9100e22c8fc3095e100c104846b09d51abe920845888d71abc359856687eb15ec24586c91cb1041629485270a460fd4213876f16ce04142608b68820b0414000846b1a660fd421385270ede14a42918b6710e22d1c6a1883916b911ae1fa84270a4e1dbc29481050a462d9c4388b470002350c4b58b690986103c5ae8a3b08d620324b5c5270a4614a42608b669073149c291852916ce18bc24c8b6b236228ec406c3530ed51dbe3b783f5084e14a429184b7101312f45b9476f87ea109c0828d43096e14a42918b610c5e1b845ba446b8936126466b43f5820a0fd425b846a8ed71bc40f681f90dd2486a235c5250a462dec292852308d62e2c0828d430c5e1b845c6447381c6117a235c105097a0fd629385250a462e044388b550002350c1fa8b8318221494291852717021bc40fc86e90c5e2e148d8851b14862a2c09b8353190e19da1fac5250a46149c2608b80820b350c29285270a4604141fa8b810a2e2ddc5c2862f09822e0a1fac5290a4e148c285842716cd09765ae8b690c5e2daa0bec407081610245dd8cdf1a4e00a42bc90c0820b041400085290a4e148c218843519be2f642048415198a2e9c07d804f08d620241fa4105896e12fc5b78473020a10d46a18579000214a429285270a46291c0be806710d22ef43ef89f7175a1ce403483f504b905f6292852316de291c2398105040e00046a181ed03f21ba43b5812916f6121424d817d0ede21ac25e8b8b107247141a5924d165d1dae5b7880d08e60414057842f0412081c3b5447396de14a4292852303fe08042a08b6d08e61dae3b58bad08bd20e637881ed03f21ba47ea476b8e0e114425a447396de14a429285230a822db410084af08be350c25e87010df21494291854116f62e2c31786db171904165b781050bca13b40008d430a4a07b40fc8523096e2dec24d84bf097a291c5c5862f171a14748298a8f167e11cc0bf834b09670d447f48b2e88e71bc429286e90a461dac3b7877510d6425c33b8b5906960f0a12eccf717ba105407d8baa820b11cc5b7880d07ae000402d8d430a5214942908523086a09742478d2717222f9c25b896b16da20e421584b3096a05a401c8105176a03ec4fb44b38966114c10c425d8a4a148c12e44739a8615e421a8b71091e11cc40787e51fc20f8c0178bc696e32dbc6a185250a46303c24d825c96df350c5b784d70a52148c2858511084e2d845ba848f1a521b1c6594b6f9a8614a429184310a1614442138ce316ea1b1c6534b5f80164a8241cc5930cbe159a406c42d1a8614a4292852308522db425c851716be2dbc3178b70800317e46a1856d177e338c40684950936123c69a8c151a5220e42578cf923ea1ce400087df1a0a0f840178bcc9073048429385230902135c2858511087a2e2497284c50c5e2e1a406c56d19c6149c29183dd0fbe1ce440591f508e633e469484af182220e44064c118a4a149c5bb40018a5214940004505905614125dfc5290a4610445df840719f24c5c8fa480990121fba5e6c41925fd)))) (q (q (q (ReplayFast.packedGroup 6 0x13cc29d4003a162000a5b4c4d70bc92d9e15a8fdc850f0a2c143805d05bd2d960ab922523f90dd61ba91be96bb174c7dd903296ab06841cd81ce968326ec1758ac883c703440f14b3f892a34e259ed1d91f821e1c84f4b3b857e027a4c8c991259e286a597c52f22692cb606892ca964f0aa405982c68c37186c1854b1181c2464242ec85d23292c3e130918a951b02cc6264a8b80724c42522c3ad02ae1dfa408c2070725128e84384a3102220c2521c66105fe0d2226ac53b228213521bbc73106ee0f024dac7311369290638f92a6940b28145094a3f88ca3372518c6b124c128161b48a4313122914502902b147e4c0c520826108d22a2c5188ba515292a2e521898922760ba45124a43847e290a53fc359077d291e1b483be948b08d4521c3bf06d2284a36ec6250db9136626c847e9477360c70049f78bca21224fac46f234d25d608c930685e70464179930692d715c412d49658b5616c42b3495d8dfe0e4a43ed1d504311cee2ba856f0af23e72399c02d12d51bc62ac85510b6d1bbe32e834485fb0bf41a046e98352077a373c02b038602fa369c2270456263a357c411088518ce69b86011a2117ae12580990e6d04f65a0813c8a43092470345158e321b4a272c4e51bee123c6f844e58936124476244b38ae2480c39d85a682db05b47d8447989fe088c857445789de32d48a08884877b13dc8ae421183fe0f1a0fcc6e70dca11bc25584d303db208440b41e7a50205fa045c3b70bd61c4200ec223219d00062948001003a1494045852716c9031e06390448003022c00e80010c4a1bc429481ed03f21ba4293850b10e212dc26084c316ba2d1c5b48a3b06a649d491d8a7f025e08dc0d781e08117007429485230a4e2d9c25e85270a4614a400e8b6703ce2a0404580010de207b40fc86e916e62d841de86250c3212fc51e821124e906de0db8478877b149c291852916ce189437881ed03f21ba425e84bf16c2191c5b98a3d026e48ec1a98acb24a62d22108c34b06a23fa459341e7803a14a4292852316da144c000801d0a5214942918b6d0a4e2d9c04580e30de207b40fc86e909ca12fc51e81e70c4a12f43238b730d560794813812f261a2d220f3c4e5086614545ca40e381a2110a045c0010afe18043018d3c80b721f4367401d81c6016c0f3801d0df21bd400086f10a4e148c342916f084e335436b84591f86022c3238201041e039c25791d316f22a342638b8717124144205800d18ba34941a5821116ad07d60fa84c681c731bc02dc01d00b61ccc07183bd096e130c5224335847e0efa02dc01d077a038c29285230a4e2e041a586f90dee0fec25f805b148e179425940e3877a007437c80010c4a1bc429281ed03f21ba42938523066a2e041fd84bf08be291c071918f020227da19ac3bd003a12dc39986010e5619ac0008625066a0c4464e43bd803a0ef429285270a462e043978b82877b12dc00e80010a4a148c3428b8a83cf007437c86f70002189430c861703ce0ef4397872b0e6607d419ac6f70de214940f686e90a4e2e145aa8b8308ae0cd4293852516aa0d2c522834f21fa2cb222bc5250a4e0e741cc8a8b1f5e2cea201c6cf222e4b1a1dec1e70002185c00e86f90dee14942938523170207d61fd805a83cf000430b801d0df21bd4213808b88b20ef47e1405b80b6117a00ec00103ce07d430b801d07f605f200ec08b003a1494291842716f507d60f3808b003a148c290863312ba07d463a8427080507d6045801d08ae148421380010b0613b431286ef03ea07b429185130a2210f45428b7f016625941ce8b5124aa2b3a319c3d907ae0f5435745218116148222bc08b08ae1486292801d0a462dea22bc1e708ab109c1fd880883cf022c2938523003a2de2045c4b7003a31bc608401d88aa022c319851b08ae11540f3808b0c66000431285210e0225d42a2887103fa08f4521917509ce185c828801d18ea160c2bf89f494871bc429281ed03f21ba42938a4524ea290a522c5250a4e2d541a98a4293eb00042c292b48a43148431980010b0a15fc2c192b48a4318cc04590db0002115404585210a4e25d42a290c90402080c7e1845f07fa4b6497e9073218525d63198517011518ce045908f0116115422b808b18de079c04584550a4a149c5c2863316aa130c521929f165a25c61ac902a8c674a742618a4288af14942938c6f1515022e0f3866b08aa000429285270a462e04319808b08ae2a3427286470b0645fa272c6150c2e327a22bc5270a462e2428085270a4614945c086ef03ea07b45c48625084e435c2728b3d0c2e0e6c32389650b06310a045c4550a4e148c3198b890a4a2e0400086250dde07d40f6808b0b0613b42138513087a2a34059896507362cf40dc88390906115a4b2c87d206d022e27681e70cd6000431984550a4e148c5c485251702189437781f503da1ba43238617084e144c41c8a8d167a0e6c3b7903701162912319c5250a46149c22a8b810002144429285230a4e2e04355842723f6185c27245578372115e35b839283cf115c29384550a46155c54681e7148a31e4000864106e62e24319839d209a2d5a319c45508ae31e429185270aae2a340008641171214044b3863d12ca190c63a85251702189437781f503da1ba4367887b0eee109c0e78fc301c603f44fa408b90f61ddc0e780b30a4e) (ReplayFast.packedGroup 6 0x684424846512d21c8c7cf4b27998a2c9c492836111f52c9e5939025172224b41b089029723087c2328cdd152a20c41548775058e2dde0598b54964f44ec490836111ed03d6502913b046a087c2768cc5002e15741eb83d9065a0eb40ab9025172203d449a893d0a5203642328cdd105e1d0c0cf81a3127613ac37a870124aa0f141458b7681eb055c1d6821f09da33140d0839b164e255438c8fdb01ea34fa593c1a102ae0eb410f852901b21d0c0fd87730f8e2d54593911899670aa41634b91843e255c49f89770a5203640d08a4510764072502c235198a281406c8b7f118d28166628a3f227608d410f84ed140a2dfc46a88c111861a741cd81a1204a0d641e088d10dee402c80e4a05998a28fc89d8a0503422dfc4614a3f8a46149c2948955118e12ec4a84a05998a281441d8b7f118e23548128a3f11a128161d6832d2276087c2b180170aaa15842ae83d507b21f243bf815102be28141458b9116fe230c4659119096a0aa438382dc9723235425f8968940b158c2aa85610aba0f541ec8b7f11962e4425a49e1919e20e4461436580b61cb41e281ff26060d2c661913b0b8a145c11a821f09da33142b185550ac215741ea83d9196602cc2888eeb0a4611a41b280d913c2233c50288c318ae1a9439185db203a0eac70349e193c2256c49b8ca703461c8c1d58fda93c304dc4f04eeb843e255449e88d112be14a406c83ab034239cc762d0f7228539ce1ea83d902ae056472cc92d1092259a703c8cb105e12d4324884086cb0f541ec893512aa254c463894f18ae04dc4a8923f1092249211ac235204a22d211ac235113e088c66288ad09da176c39184630a7620dc72c88b70e623314456852907aa0f6489d88a90756381c422864906ca0f1445381ff0cae12d44584e598e4613b411a889f0446331445684630a7620dc2ed852907aa0f6489d88a90756381c42286510c9e395645388491161381e1eb83d90d2a1a7435288b911661cb493d84ea9c0307f41e34235998a22b429484ed07ae0f6411a88a7075a416c45b871f0ca2176c2318df7105e210434a8a7511661a6c28e88b89bef1c7c29a4235846a29fa6f8c7b7232525ce38e872312e5350e06882c89a7b08d41e14979927e255c4b7897911aa24c42ed871d0756069c29480d90d4a08948624d37846a291a69ac5630aaa26d43234cf399e625da477c37711dd34ce5bf88ba9a530d4483f4d1191be21244744d058dea0f12679c4f312dd23e647c84f909fe25b247cc8ed09e223aa449c8930a0213fc4af489391ce13ec476405b87ae016c1e984388b1b0344220405b8b1a22ac47c87010e0e33144a080d90a520f541ec84ed00b62524116901d105e20ec40f889311c6144c8dc8947128624cc1d581a7110a34443bf4893998a25042c688ab08ce036427688f900b6252480e882f0ffe43944188775045a1754391844f11260f24679894d0a22251c4a1841d03464b2c05981032286072c027802502661cdc3a480729a070ac41634cf3915613b447c805b129240744188775045a341202dccc512820b2c1e48cf30a32145c471894d128632cc059805b1a05348e1ea83d90ca2193c4918849128918ae17d83228ba302cc21e45c587a60f5c21c458d915623e42e28d2280b70e6c0d0869d07561c5c2ed846701b214a42808b5521e6016c3b985d10b1917166798cc51282176c23380d90a520b2c1e483d307ae10e421e84ed0a16146428b80b3128e238c4a6894303461a6c38b8d290ba209848c5893307562d541cd877300b616363e087ff108218ac88c90e518da16342e24d298e2e43cc6814d23915623e4662894108ce25241168cf911c6348c4a68cdd10621dd46824d279e7a47e47314d0589fe0f4c1eb8d050879348e391822d198a250423380d90ac6007c1e983d7087210f42768511016614ec4a38943020620c40d180670eea3f448a1812f118a41241b7826106420a7c139830a9a2305448b04d0581662d54681cb0f126533e60688cb387a60f5c21e450f8a1e32ca67bc39b0da133ce1128ce389862312286c3d707b21aac2864cd78a2632ca662c5ed19893356499869b1072251a662c3d507ae03b423041e1840e07fc0f04cb3835e45d221dc0d108751b8e1ea83d701ae03643714ca787aa0f640ab81591939327e17d86ee88770f4c1eb843a993b249c42489588dc7253c371891486cb0d941e04c878d36346438a862f103e49a263cc61d08fd31ce11489cf233647f2622cfb322d1310e1cc91728f8744643e1918698630bac56245ef873617ba00ec4fd0039305671a84911f01304e27f822321793046057842e981f0c2c1904be7936e0ba454f4bdd82ae0d448c64bd9a41e26525e6c0a32489282650482e912f92f1e5bb83c4977f07fc107913107892ef623489a097771bd43114bb589ae147a5d6c2010df20b7a346c5110d192eae15a82c2974f25f41758a0e974b185c2424b959dd639cc72b856b1ca92e4637b9254971f3fb477591f717172e2c30190dc97173cfc3008f5297130bac55f4b879f524b025c2caa117070ba44dc4a5f8e5a297a5c0c0fd038602f25bfc36b237d2de62bc90a496cf157c5b34b7784020b825b9cc6906412dc601983e096df00ec130809296db26b41a789a8837f0b2405382c2822706fc089813e8f67098419142af87021ecc1574b6b8446)) (q (ReplayFast.packedGroup 6 0xeac45b894f1fee3eec3289075080a2392593c6a50a4a0eac45b83d507ae0f644578ff709de22c472a8651164e21044178df708c605f44564b278bb617744568cc5114924160d386a50a4a0eac45b822d08d214f441789050c9e315c5934905920a22da593c8410bb61774593894e920b14945c8853d107620bc11683d507b2241486b88410c9212d40a8877f01ae036486750d78bb61774867cfbb198a245a482c53d105e194442085db0bba241448ec2eb00b524161ea83d707b205f448948b7a19e247448282e9116d433e02d82eb116e24169678904a19315ac7f84e0f888e383a863c3d307ae17440e550c587a60f6479d849b1f0143060ee843ca17b38d42478e129c1f0f4c1ea8e25091e383a710c3d507ae0f647148e2d088e38826dec49b1b7a077471450b58976053a858c72d21fd42a611490a89a7b34f40fc48cd8e3e2332857c34b2605429685a853892170eac1d7890a91bb20cc3db882f113e4294857874301b2035c4728cc511b942be0cf81a711c2414c90482ef23fa237a852c3a9075e016c46e50a3843a089444f4ec587aa0f643278ec49a470f5c1ec884123961a6c69150958ac615542b0855d07aa0f64327865111962124460507f85f60c82835c3d707b221048e5869b121620e448c4e5987aa0f6432786511cb1258e293852512c541361e983d7088140ce89e90c6a02f0d4c8c348bf81b2035c45f49e187ae0f644f0500b86b20bec1924fd586960d44480892b0f670bec3d94fcd873642527ddc3d507b2249442489509cab0f541ec8e549f5f116c4564fad85d2245a79ed1b50ced3bae1ea83d902b2055c4624ee18e3e0f541ec8673183a3b1632888c48883032c220491787aa0f644848849122d34461ea83d90c9e194468842cf8bc60b3a703c3d507b2487493e8dd392c62124495447988f242bc11488ba9a7f42e40fc4d338e4e1c6c4bb4d2987520ebc02d891a9a4725b441c893c99e7176c2ee88bf92aa331448d437985d60ba402d81f9117e0de448e4b6b8e46118c2ed8845106e2daa671c0d9115d2e4617582e91721335628e88ec98a323b449e8231029242b25dfcb7f03f12e4602d8916964f331448a494d8986053a4a5c9391072258a4a4c221034607324a3c69b0e361b3a440c34b210a22044a2c65d0685250e02d8914928300ac8ef43dd8e7e0f72123c247005a026c8934933848e15dc2de91a51f610fc61dd91bf03f10f7e08c83df0fbe1fac405873708460fc48e8492f804e163c0b649238e3234fa488c7310781204617d834306821bfc40848f9951a07e2477d01700e509c62c7827091c71bfc36d48c5926221244b44367875a0ebc48441f9925e252429188f906ce253402d8911075e0f4c1eb89db1282036c49988ef080a238c11181f9087a251405984bf1246250c76288c4880b0f4c28e80c9088507e64778405105e07e2477c367129a23e42868947125e25241e984ed09e623bc22141f9925e25244a588c502b224cc1b3894d0a1a251c84381f91285252e1b3894d0a1a251c4978949098a250c4a584ef0a71101647c89db1266016c488894101b624bc4a48523075e10143a18159118924ce1b3894d0a1a251c47c819f0346238c28e91c0880b207c40a8367129a005c47c89db0a1a251c02d89111282036c497894901e20ebc1e9855d02e6023420285a1098a250c4a58d230e3e11bc7fb84ef252224cc840904b11c648bc1e983d903de057426884471efe15cc6c4806f1e75276e1ea83d72575248e1ea83d9109212fc491492f91f20d9c886894c91f3016c7d6436786ce33e447148ef8192238a455c0c9087919e60a481de8b1b0f4c1eb85190b190d9e1e983d706ce087c93688aa86cf016c48883af06ce252c6918715125e23bc47c894917221bcc59381a10cf21dfc47c894913b625140ac8ce297231494294894718de2502593c8f912922e4410e88c5164e12ec4a24b2786ce252c38a88ef00b624441d78d2307b20f5c4998839164e251a5c8c92f07b20f5c4998839128e068c1b3894b0e2a348c02d8911075e23bc29286f311f2252433c877f13b62514593d2671285276e1ea83d9109212ec491c92302ae2312497c3d707b21a7466a48f991de0d9c4a587151a46016c48883af07ae0f64291822309fe421c4178837108a472c66a48ef80b624441ea83d70baa178c22c89408cf3016c48883d507ae035c06d88ab257625021b3c4c1129213fc111871900b6005c1e9855d07ae0f644a18679107224cc0d0839b0d3a421c857882f10621f043ba8cf513b6314417788c5025e124c24d836706e63b841468923065e374a33cc943098225244a38679097a251233cc4ff04461c6468c9141210d0b0613080cb058114ee47c8cf311e10d860478416846b192493c405b80b605561e9892e81eb19e487d405b80b6171407a8361046a2c9c0aa88d7198a23942338369205623b469488ee82ab08d4276905b02ae08941d6832d198a005c2ae83d507ae0f648129043214625cc1b486f70dea1be41458a75177e0b8425a80d31206148c234853b105e1ffc3a188fb11fe240448290e5099e0552593cd3306ca410c502c36911790d8607a805b140a0d841ac904311ad281646f904306d223d21b2c36b208503d602d85c5046a13b41b28a0501ea44ec66283d507b240945938957127e24c44bb80d90756) (ReplayFast.packedGroup 6 0x22dc00f800f07aa0f5c1ec862f092624fc41c896f0a3e11bc4b4817d0976255c0a78e0e88f3158c2aa8647003622dc00f83d3001e0f5c1ec84e51e663ce4317848b092624fc23c8e11107225bc2378969048242d428f424187aa0f6442489310a3205244bb88d5048208a47758351216d13962b185550c8e0f5c272850f07b23dcc2448479092238ac0ee83d30879138e32884e289cb143c2b185550c8e22dc1ea83d707b218bc3188495091e126c23c8f591c521464272814912ee350446a84c70fbe129442482410e7224c441990031be1143e2b185550c8e007c00783d707b2143c2e88495091e126c23c85c11c51174628785630aaa191c00f800f07ae0f647b98489092211e471585c1929a147a287c5630aaa191c00d88b7003e0f4c00783d507ae0f6441c893f11c218bc2808f771ee6142c248893d1c56088c0a78193097e105c49c85a10c9e4202272c3d707b2123c6de447987a60f5c1ec8f351ee2123c7bb41cd87a60f5c1ec8f31091e3da20d3c651069e19ca060c3d507b224e442489208037006c2c6801b116e069c38a81cd11ce344406081f90732130c45d8353044e449492f40c1803e003c4a684c3039a239c2b185550182191c45b83d307b222ec4b888df06a228ec1b488d6803733e40e688b7034e23b4473838500b6006c1bf8561057a07e431785630aaa0304323801f07a6003c1ec84791d363a5c2488de916fe053a23cc1cd116e069c47688e7070a07e431788930d3a158c2aa80c10c8e0dfc00f83d3001e0f541ec8b7f029e131c23c884907020c2c2728eb289c70d445e544718bb6177448943858d3a08bc6214239998a276c48a88af0a7a177483c41a7839a030445b83d507b2258447881a7109225a42c689771fee335c4b741a7916e0eac0608961039a23c411c8931034e25dc287896f070a0dfc2618519209a25e445c43858a4a3b141ea83d707b2331448f85dd0e3a211440d840502fa25a20d3c0c1126207344788239116e3b144b083ab0a461c7c271896f034e13bc7fb8969048220bc40f884121de134c2388957198a0e12238c4710b8213bc7fb8969048220cc433889b07920f4c1ea85e30bc2112448f805b069e3b84318848f1fe23cb2271c0c1039a335c47843858bba247a120c539045212fc46a423987ae0f6434a86a514ea25ba0e6c5630aaa0304323837f116e007c00d856107ae0f640d0824112c2138c11c89770e3e088c843882f106220ec3ba87db0ba21a54352896f09d6081c3ee805b03f20af443f830b070a0734846812f11aa1dc4692438587a60f641c283831d123a342478e8a90ff090406087dd03f222dc11c897704461c7c4b084e3210e20bc41d87db0ba21a541eb83d90d4a25bc27581fd14fd1f7645b80c1048208e44bb82230e3e25842719087105e20ec3ed85d10d2a0f5c1ec86a512de13ac4188775072e375c3ee909711aa0d2c09790710ee3024448345d18f821c7c2918ec503420eac42085dd123e016c1cb87dd069e0e2c1a589310552455c4834239916e030412085d10e3a08e22e8c3d707b21a54352924f12dd08e645b83ab018209044b084e31d8a0f541eb83d90472255c6628c6f123e05f44b1896f0bba21fc4b442398a5222dc1d580c1048225842718ec507aa0f642ed86f3108a1dc43e985d111724134285896f110a25a442484bb126223541a88eeb0471174629488b70182090476283ab0bb6068410f80d920523bac26188d489c70f5c1ec84ed09ee13f44b784e312ed09060de83d707b20904276889309f214044ad84e3a2ea138c0fe86f50a89090647c8973119217441118221043e257c0fc8241115d17464b98a45147e23e44a788cf116e1c542e8891500b6176c1cd87150d3a06841d586f324d61de43ed87c90c5a073c7e69187128233d22e8c39b0d3a06841d583d307ae178c37987790ba2073a522c8f9198a276c48a82e9115d25ce47c88cf073622dc38a869d03420eac10e8ca712e62454522894f1622276c06b88ae96230f541eb83d91fb6257c637817d08b2258c2ea9028948b14a41674973994e087445b8cc500b6253c1a99009202e14a44af87d903f62c446714905929e276c45748f9873622dc0de85630aaa0304323801f07a6003c1ec862f11f2053c70648f98ac615540608647116e23e41e9839b0c5e0f6470648f98d3a22dc38a839b0c5e1b3c43d8777025e425c5df40c18a1a030243fc87f1109233e45b83d507b22e42060c0c10ed30f4c1eb8517087103064b980c112b625b43b48953198a276c48c82e911651da629183ab07aa0f64231876911d6088c0d0907d106220ec3ba88f900b607e448c8cc301b6233c7cf8a451ba523e627e8c4d01664b2c48047698a3a34fc175904d116503064b983ab116e0f541ec85250d4a030472c895f19e621143e98769125a21244b3846f077a17d23b4c52512e633cc45b8e59108a206c420876912be10144b385f5097e23441a88157047117d666a85c4880b11bc91a40c192e622dc4828b2713b610142ed85dd129e244c7fb84ef00b63eec1a78e7f106617d4060440592e622dc1ea83d9080a23e45c8c64f0ca2327247cc3ab20ea239c29ac51d087510164b98905164e2e4423186a50a4a0eac45b84ef0a6a20bc420840511f234421b0c3d307aa0d8247cc53510621dd41e983d7204223e421e4b9193b6))) (q (q (ReplayFast.packedGroup 6 0x211420e841b0c92193c325864d125212fc25a88c102a208a43bf84cf034a12742508e870aea00cc2904241839a22dc064823907b20f5c00d893f107225bc2778df71066219c77085630aaa191c1ea824112622124873896884830d441a788d503f20dd448341cd916e1c7c299817d0a5208e4064801b07a60f541eb83d90c5e18c4314893f1d8a20e44b784ef1bee20cc41b8819039a106c1f78931075a10144b48241091e13347938449108909061ec83d7003624fc41c817d047203242b185550c8e22dc7bd90c50a3e090471043ef87b20f5c49f883912de0f241ea884905f625a42378f5b09563aec1f7815b0f5506b623784ab03de42fa0bec1ad047203242b185550c8e006c1e983d707b211947a18f81091212447c390bd02fa24d441c90c10a3d05f61ea83d707b2116c22c817d0412083c38084c709d6064c0ca92dd0a3d119611c88b70c5e255c66289db123e0ba445c41ad847222dc1ea83d707b20fc40be850f046e14640d643f1898608e4064801b116e007c00783d707b20fc4317893f12d2235441c858d12de053c97188f087e308e406485630aaa191c00f83d3001e0f647a18f810922122485e8f870a32053a11cc01b116e0f5c1ec88cf126e258441c871512b6149434d844108ca253c11c83f112bd11964b083d907ae006c49b883912b614941f883d701920f4c2328f3108ca032445b896107b20f5c00d89371072256c4af84f11bee20bc34d85250e2a233c22088410bc2177c44a83c9099603242b185550c8e0f5c7b7446592be22dc064896107b20f5c00d89371072256c2788df70a4a1c54417869b119e110442085e10bbe158c2aa864707aa11242328f63116e22541e484cb8c5a189c23cc83d0e9911961e983d51e4d11061d483af1285032600d88b707a60f5c1ec80010192233c49b896110721c544ad869b08f2257c272894f08ca132c457851f088113966628239075e2452265c3d707a6119445588ae88f303244b0800107e3163447383d907ae006c49b883912b6068c27c869b116e1c5446783d307aa130c4648ca7043a0fc44a782cf122a016c1ce83532066448a167c3af059d0fc610e8ca707aa0f5c662845b122a034c1d78b108193158c2aa8647116e11e426580c90b8a13941f884910b82142c2e884470a1e130c38e85630aaa191c00d88b707aa0f5c2ea89531276278495d90a31faa381a2eac01f001e053c2b185550c8e006c45b85610aba11bc4b4893911d2232c94e929f03f2402c49445d18922007c00783d5129a38922e0c4cb07e2124427285c5019211e42b185550c8e006c45b801f07a6003c1ea83d707b2147c41c88e1127a1dc449a84471c4a053c0c984bf082e24e42d0864f21050fc627285c5019211e42b185550c8e006c1ea83d707b23d9422383f10a3e20e449e8935257617421f8c8b707e20f5427285630aaa191c1ec8f6508f2111c06485c50a1e130c1ec801f001e053c71d88b70e2a0f547b284471a5a13b400d850b0baa1a6c2e084d3103e21cc30092fa8bab23ac09b89e08b831c5400083d507ae068c34d88e5117634444748459234e175490243f187aa13942b185550c8e0f647b28479088e1714064801b116e0f5c49f88f11072147c4b781a307e1139606488b70c5e23c41ec83d7003624fc41c896f0346171428f84cb0936123c00f800f07e2253471043f191e200041ea83d70a1e255c4b48cc52576116c48f88b901a60ebc10f84c311aa3bac40e41ad8036411c49a40c98876132c00d88b709da14641f8862f091e126c49f8977035a139446a82310292077c064889289cb3b141ea83d904523bac29c88330eda20640bf84ab06a223121f8c519099611e42b185550c8e22dc1ea83d707b213947b284470b820fc426384a502fa3eec4ab895509c6231a1f8c12f07b20f4c0b987db1b26066c51d83d907e23c723edc3d507b23d940278f950aea040403745c18ac6155432383d909ca0f4c1eb90c11c7513962898519099611e42b185550c8e124427285c108de1f6a272c3d307aa0f5c22390c11c49132e26584e50a26139426584790ac6155432388b707a60f541ec87dd0c5e25bc28c897710fe3ca4223895713b6224e23488b890ff18bc27683d507ae0f64249846f12d205f41208e0f12ad1f762b185550c8e0f4c1ec8f4b099613941eb83d51e5e170423785190fb722dc3ed89571f7625444aa84e3097e231a3edc3d507ae0f644ed817d116211a44b345c192a614644ed896d08d222ca272c43b099711e42b185550c8e22dc1e983d507ae0f6427285c10fb6132c31788f1236613dc7a28f2b08de111c4b4817d12ad132e1e983d91ea23d2c26588eb0a0246ca3edc5630aaa191c00d88b707a624fc49d862f09ea3d422e0c5630aaa191c00d88b707a60f541eb83d91072202449f89350c5e3cba272c5630aaa191c00d88b7003e0f4c00783d707b213947a5862f127e23c441c851f0986053c46a81371c2913962b185550c8e006c1e983d507ae0f642728f2f0b82147c41c8935127a1dc64ed85d188d222a22e0c3d30ac6155432384e507ae0f54797801b116e007c007850b0a1e174423788eb0986053c2e089e08ba30f4c2b1801f0aaa15842ae800f11d2130c0a788cb0b8304dc70e450f87aa0f5c1ec84a502fa12ec7dd895711ca4a7c46344e588f2158c2aa86470036) (ReplayFast.packedGroup 6 0x2dc099883310ce006c0ae84bf06ce056c4ac415d916e05f411c871f0192158c00f85550ac2157400783d507b2092a0adc8b702fa08e438f80b7026620c43ba883310ce032425f88b111d2068c0ad815d025e330c0fc88ff01220dbc8389209034e24a20aec17d047208b44188775218d056e1168493218d04ce064850d003624dc49d88c308de12fc49c40b790621dd4417881f10662064064850d02fa1aec00d88b707920f640998937112224f4470893b1152230c38f822303460ef425f84d10dd61a7c3508939094e12ac0ad815d039a18c4120849b039602dc61f824711ee098473541cd90ce204c45b83c9049104ce419886702fa032445b8563003e15542b0855d001e0f541ec81cd04721c7c099824b919642540a78849049619cc1a5930311a5092e44e88c90c4a092c50281ee8497032435683d307b228ec469872d0db504ce45b817d039a08e438f88310eea20bc40f88330192006c1e983d9097e22c44ac836711d208b40d183bd0dd61a7c35081330c4a330c0fc88ff06de1ecc494834f1b06431a099c89712b2219c40980c9003622dc1e483d507b219c433984a1093a15bc099803307c2330c3ef81f9021e20f41a782f90b1224a417d8eb4847309c446841cd905e207c419886710262064064850d02fa22dc1e4864f094e12ac0af81cd12be226446888ed12da24b468b83bd0b861b9434f8239049319c4250849d0b1215bc019908884730324356862506ba4a9437b86da839b032400d81cd06aa278466181ef85d607e20f3c417012224020e6c1cd03ce20cc40c88b70c9e12ac0f7882f103e1344120849b0c621c7c0ae84a510ce05f41e983d5098e092433b85a10472064c20b4249916e19bc0be83d9098e092420a81931c7109261ec91f90492362401488ee84930f64234806f114609846b042418c4a22dc38f88190c9e12ac0a884a7094a219c409817d07a60f541eb83d9093e131c09790c5088e08e433b8f47069610540ce820108b611a445642398c4a0f4c1ea83d90b4219bc20b819b1475079e417881f1066206445b864f095607bc269869f07a60f6445781e708d23cea0f3c0c90d7615e41ee41cd905e207c4198819116e193c25581ef09a61a7c26885c30e3e129c43383c90ce216240e6889503ce15bc23c41e781921aec1e483d307b243247a441cd916e193c41988670e3e19cc1a58819094e19c42c4882f103e12ac0f784d30d3e1bb426885c302be07dc3d1881301920f24250849d006615bc1f087df107a0924125888f05a6223462f82731115069609b81e682fb1da4064c1cd019206941f889768193073412088f1034a25dc0be82390192158c2aa8647003e0f4c00784bb11aa053c09b90bd1c4109060d281cd0b1a25da0e6c241039a08e445b862f0e2a06940be85290192158c2aa864700360f541eb83d9127a34a472c883912da4bec7b188731a4611247b741cd87ae0f4c0e684ed08710d561eb83d9116620e445441cd839a09041aa436787ae0f644a54355847222dc3178715034a05f4294801b07ae0f6449e8d291cb220e44b6869b0d9e21e443988671a46497c2f1834b1236016c1a78353125a234448182fb04e642120e6c239116e18bc38a81a502fa14a406485630aaa191c1ea83d70d8207341208d291cb224b41aa88d106a2497c4328f6f1ec611246914355834a006c1aa81f9073a23b40688c5086ab06941ec83d7003624f441c896d116e3964694871502fa14a411c83b900b6246c2f1884510361014138c4bf12cd090625b83f0839b0f541ec884907e20f541ec8849047222dc31781a50192158c2aa864700360f5c49e89671072439c4b641a587aa0f6429981a5109207341aa835d098d0736138805b07aa0f6445b80c90472090427d8df71066219c0e6871f0ac61554323801b07a619c492f85a106a60d9c34d89e11e863e0420b8491032638d21b3c8b704e2016c12080c9047213ec6fb871f075220bc0be85290bb62102138c8b70e3e032411c824109f637dc4198867039a158c2aa86470a6606941b3834b06aa19c42d0827106a60ee400d83750f66415c4614375a13623dc17d888086cf0f541ec81a5109222dc0648239048213ec6fb883310ce0734299925f183a0d541ad88fe84e3069445b80c90472090427d8df71066219c29981f904e2497c1ac835484e314cc0d2834b04e20d561ea83d91092006c45b86490c9e24e417d90fd098d09c61ea83d9034a2124196853304e22ca41aa4271916e1c7c0648239048213ec6fb883310ce0734338817d088a11c40d2832d105e1ffc3d188370a52158c2aa864707ae0f643de87bf0f261fac1b3883906ea41ac42280db2386440c34d91f304e20b4a1bac3d9075e34b448c846f122d0d9e00d88b70792224448588450b4a168c34c8697107d069645b80c90472090427d8df71066219c00d81a512421944271925f11860d3c5df41a5916e032411c824109f637dc4198867106e1c7c0be8529003606941d6865109c6497c1a5834f03f2176c422869b237e27820d2c3d907ae20e445b80c90472090427d8df71062217c0e6871f12561a6c36781a500b60e7446f80d11a0506962b185550c8e073445b871f048208e406484fb1bee20c442f92fb0d3620bc3ff8833102620dc41d817d0a52005c1e4855d07aa0f641b3828d1212178c06d91c32206)) (q (ReplayFast.packedGroup 6 0x60e37f86f71c020e4a0bec00f10b9031e00780c682ab19440ab876d0f6e219c0bf91fd0ce604bc8d140c18b2e0a5c830405b8cfa1a14388401f89ee140427e8b8c8037088c110821f13bd005e5c489b0801f005c00f800f03f20bac392801b098a03040aa889d11623e9c0ac8cc5114622b496984632221007e00d84c1003e22d40be8902803f07bc007c01b0982003c1bb8902801f006c007837711f9003e00d84c5001e0ddc45e400f8e460ee402d801b098a005c00f83d3001e0f541ec836d20b6053c51d8687034a04dc0c1924b1bfa37ec701815702b200a47d68756834b006c82d837711ad05f604792d282bb195c202415b846219e2099c2bf054d005e00b813302b5005e00d84c5002e227400d866b06f1056e00b88bd098a006a00bc155002d030625e801a816f1ca494b4017802e03041a580b703f2006c26084bd25a623dc47f88fd1206375c22b88d719ae240200bc01b02e60d2c8348415002e19740ad8fa703f21cc49818d350d25005e20a817306960574453891d002d05760b9906900360d341bb81f8802f41a400b855d051a2dbc150415b84e6482a07ac261053d0306060834d01ea056c17588a682b703041a680f511ea05741738908826705f400d40f58266006c32e80f50182089c1a683a907b20f5c41c834b07aa327c9528151041e056c0d28d3325461184456904512a6255491788e4834b0d2c0d389db034a253a0d3c01b193e083c1ea83d71f5d069600d834b0cba1cbc64f8151254a0f641eb883907aa21244b183a913b6254c7dd89571fa6239468c81a31fad056e00d834b018203d4099815b0982006c1ec83d7107206940be88b2834b006c17d894504e609ac64f82070cba4a940d288b9114a22d427885e31cfe20bc3d187b9071d069600d865d254a34cc17d894504e609ac64f820f02a20f641eb883907aa21244b1822707520dfc0d28967123622644bb85e30d364114476853b03460e743a1877d0f020b3c43988210f4a194c32a9001180a218a0d2c01b0cba4a94699822707b20f5c41c81a5210e13b421d853a834b006c17d8c9f02a2089c419876d04c241fc1918687025e4a1c153415b80360d2c17d8c9f040e0ee41bf888706e904ce00d834b0266327c17d8207110d04ce09980c1069a0ee41bf834b06ea056c172891682b7006c17d865d254a0f641eb883902b634cc0d2886f1066204c1728919123e13c4130907f064604bc312891508de12820d2c0f107720cda0adc4c1003504ce060834b02b6006c1ea83d7193e083c09982e51225056e00d8cc5034903d6060834d0696006c07a8cc502b6036449281a591f609cc17d894482b703041a6801b02b623d4453817d8b6a0d820aec2b10581056e060822701ea33141a5801b0cba0bec952894504e623ec483871b07aa0f64424801b05f6251413988ff07ae20e4480865d254a241c2ed869b03ee07c400d84c1120623f4278846309aa11bc22581eb095104ce951846081eb3e9c17392cf11e5036e32e834681931c6484340c1869607e405bc911003722dc05b801b06a6057200dc3d907ae006c41c80db016e03d411488b70e3e148c0b9817d01920f5406088e71a2223ac0ad85391066219c33b85a1098e212446f815711ba0d8446b40c18a6a032200dc0db016e03d411488b70e3e05cc0be80c900360f541ec893711c204cc286851d127613bc29c88330eda219c0d2817f025e131c25281e1018212d432886f70dfe1b7433941a5816e032445b834b06a634f206dc8b701ea1c7c05b80c90036036c49b907d0a1a20cc49d88190266492c1a889f5018104ce05b801b02ae056406040db87b20f5c41c88b7016e036c1a981a5116e02dc1a983a9037a03d438f895b194e04cc9178833034e1db4457918d00ce4aaa06dc3d907ae20e445b80f50e3e02dc02d815d034a11044ad8ca7122a48bc06b80db1209069645b80f50e3e02dc0b9817d07a60f541ec907d1066219c925818302a2019c26384b50c923cf20aec0c9215e07e207ac0b702fa032400d88b712be24f46948e730a1a25b407a88b5044a22fc0d281f90e5a07340ae834b06a20f1c49681fd241107360be85f5019106960be80f5116a22fc05b8225019214344b68e73116e34a44af83530bea057629281a481eb05f4064850d12da149405b8e731a52006c49e895f116e276c825895511da087409b81a302ba0d4c8b380db01ea246a0aec17d019214344b6801b127a412c47681a3016e257c09b821d13b625542928e731a52016c0fc891b0e5a08fc06d83c70696459a05bc155019214d4064850d02fa02dc0ad895b11ce13cc4af415b82b613bc27e88ea82b723b427b896c816f0324286817d116e02dc099815b1a52396446888b511da25b445f82390346087c292815d125a10140af877a82bb0d740be890302fa032400d893d18be0734139833682b71c7c29c907d045a227a099c17d116e256c47388cd12bd02de064850d02fa22dc05b813302b60574220895b115e239c464895f034e290449381cd03f223f41ae8c5f04e60b9448a41cd84760d8c1e141a781a61b8a0aec15b016e04cc4198867019214340be801b116e11bc4b689e10e3e05743128cc303f22404048836f0f6624ac92885a12559057645b817d019214344b6871f0c9e20cc43386710b420324286801b13c20f4c1ea81e682b7) (ReplayFast.packedGroup 6 0x14ac296806f179e077428f8c470d7618a461f4357800a0d2c3fa4005841a00141ab8c29081e1134612435787a608340028bcf173e194c361866b0d221a2c1ab8c4b0bc2126c77146c387a608340028bcf173e194c64986c3184a1024616804f0da61b762ba8c468d87324c5fb83db0a5614bc59486e2800b194c36e80050dca1b0c3768c930afa1024381804f0da7418c0b9806f0da63032037c0fb00dd1c0e8858c070936124467e8bf519e11b961e986530dba00143728bc917f2442a372cbff0eb206548318be917e619ac32bc48f0c123b8a002c653000a18d4348840f1926300a002c6dd07a6194c0028bdb17de103c5f18c24800b0014672840f080e309467d86571a390016013852b0a5e427c3c790310eba1b940de80bf000a04e40b984c70ddb1a4431a46e583c618cc295852d0dca103c2188c250a3e1aec2fc8ff90b7a3402372c1e30c6614ac2968c2b0dc91ba661d8c65108e334a372d09f0f16213c2bb8b2b1ff231942de8c3b19951b761e981e30c662e4c36e8ba908622ebc5e0873317651b7637286dd22151b961e98b930ca62e641ab81950d22418a36ec49b09222f0c5fa8bb687a70f4c329820d0dba18d2371cc290ade3a0c61e8bf5090e312c5bc8c1e8dbb30e40f18633086e334c2be869119263034369817320c51b4e7418d0d17ea121c6908b7919011b0e5588c2487a70f4c31c820d1866078c31984370c7247e4665463983c610d431943d38c6a078c3198437041a10241e98ba91852331c02781011ffd0f4e10683d323f22e7a1e9c20d0ca618e40808691081216840f1852b0a5e14c48fc8c2d009e111c4f389e913d6193c38f8677188e21ac1e988370452421a32ac20d173e2ea401a86548d83154c2db46a19a4234245f987331a891a7e61e8bff17ed19e601391328ca7194c5d1820d184618d433c8c8f025e17448a38ca28cf3078c319840f080e10dc6128c91192a2f4c32bc0fb233d194e1068c231746009c295852f0cae131c0b98653191e18d42048c9124261d2c3c482aa8cb7009c667465383c618cc20786528caf2ff45ff8c99004e19ac31a8687081e328c647860925d1083632b82130a5614bc102820d0cb60674263465b841a196c0f186330e061bec295852d20c60524652420d841a1bec32b81e30c661c2432d87030d26103c295852d0db6147c0ee843d18760b1a32ccbc3176e123c5d4420d8cb61bec38186db03c618cc2958205041a14b432c465b8a9a309432b831f0ba119668bd851e8caf0c6c0f186330e061bec295852d0cae1b6c068851e8caf081418c820d03be0c6c0f186c30c6519565d490131785194e1ab843717a5193619789748c97013c31644f189e22952001c033000518c60198bde8c5b04047e745e18c12182c2f08c3c8c5316f42df8c331876306a2fac60b0ab9178e31d854b100117862438c1e8bbf16b41ea45d588ce2d820f1c70303c61bec27686de83c7078c2ef85d51881177e295852d003e177c27784f51525177e296852b003e2a4427d8a8e8bab078c295852d0baa2a0c54245d58a5614b427f84f916f5174610982050d0e418c20a819c8b8b181c304860b20be320a0f1c4ed040a08340f145c3825e0d5a256c65722e2159c25686110f2a2e822e0ca2f14020e6450145af87e212ea2c6c87b0fa621e440c81ac8acf195c91a4211873240220c1c359030640d41a286f50421158e321863d07a9158630585730d8e16fc31d885b1f82043c1574477822e124423b455d8af21254362873f07c9155635586d88a771cbc84744d189f2134229ccb2b1f7a47ca29ac5af0b520f52290c1b90d6e49ca0a8c4fd09f6294c56d851d02a2308228dc23120e2077a0a8d30502a2146c56b41518c82052456c8a15063a42e4560822f0e4e04bc3129289155a0d4c82a8cc115aa14d433986490a421db40bf8151062e0d12290d0b9158220cc2904535a1722b0443588370a4332d4566450f81d60082286c22d22e513961a792c689b30ae443683d489ab46a482944d1834642fc8bc9186899f119c77944cd8d3613c4420882f0191079e38386f90d2505760f3815c89970244969400f801e2cc225dc00f22ed12ae0078b448953003c5b344a7801e2a2a24fc00f12c911ae007846a836f003c0db449d801e1ba223cc00f1fb106a600781a888e3003c90c4465801e1962230c00f0cb5115e00791048897003c6454449801e4a12220c00f18e910ee0078fbe883b003c7da441b801e4662202c00f200d0fc6007903c87df003c7ee43dd801e40321ecc00f1f710f5e0078fb682d3003c0b44077801e01da010c00f00410f56007856687a715d403743c9822a182c3d541f183e210f21e1c22312450ef61a8922c86f303a44ee41f98aca07e21bac61d09b10d9e2bc8b3e86c708bc36942fd82ce0bf2000c00118150d860008cd086ab00045d8433780023452183c0011a1d0be60008c7e85cb000463342d3800230da167c00117c10b060008d1a84e3000467f424b8002342a124c0011a3d09060008cec847f003c0e6909c8477088c8454103845a040a11cc21d24b9054e126815283d31c7c0f441f98cc20c1a0fbc21d139d017e861805e83e3110c289842e83df0d440aa883283db1cac89441eb800232b20f3c1ed110907860688ce0839b093c12982c2834f0e3c0fe8d050721069612a825320dd))))) (q (q (q (q (ReplayFast.packedGroup 6 0x23560ff81de840b0874102461f809a26ca2c6c4f50b1912760e6849c891700cc245417d834a05f225dc61f097512ae0e684aa89531544254441d839a10721f7c1cd07dd22d635888b48bc3088c80842bb81ca0aea0b2c1650bc1234e38f907c91a3119c865437982c60de203fc08900fe0734010435784d60d5a3b7c21d0edd091e1e78246919f14945b548cd875a2d92465c4f7190d20d61cd8834883749c420d48c988ba44b2463c1cd06fa1d341be88c5039a00ec148888f06912316005901e9187029c9068021061306c418448c18a3e10f40db800e917f00cc61748bda3c20ae48c448bba40e10f2446c88d087922b630c88ac91730d1493883d890fb21f412883408f4b12343d28f4a88af2b1457083531431100e38a8402872b49c422b4309839a0c241ca48b7824e084a45ac3030721226645b88b48f7b1ef450e47d791321f5a45bd2f7073a0e5c55d48b594b6293452748b386020e3a3ebcae314322b3c56287d714ad0c2615c8309072522c69038a3120e51e8e7c787a321261222457c169095e0192331c663042d22b630b812c91571aac10b414d828a053401048a99ab647e46b748a78936124c77d414b8296050c01048a5a39a102c2cf435780ea0d5a451c3cf1265227e8d08a50913b478c560489b86fa303a44cca19158a0d34557417187a605c244bc2fb0fb5225627e84fb14b5224e27f8514912313bc5484349868e0c341a4488f87b20f5c1be454f8a9e156c323488d885e137c22140af815e06dc217488b809e013473c48879e4a3c047058b791d5522062e08a0690ff08944d1487d8e9a0d1243cc15723da464a437c4150c35218e107833d05c121763ab84429093142c87a4847887a110c420c50b186920fe3a68348889b113414f482d956e1a74571457d8af215f495b8e74889b165c226481d85ae0a7a215c42b1f85206e5d08e808dbb0a8c36e82a68fff1d3410b47b9876e0b7416f805d0f711fd602e828a8dcb004437247dd839a0edc10b82e10e9a166c14547bf8f7e25f23edc35d21f91efe1a689a88f7b0d3455947b986ae0a2a3d9c21706ae1d3414547ab809e162481c473f8e7e3e6a3d2c49709111e8e244849b1f1d1e5609680208dcb00243724663965e198c1ea4789969628d47e38b4688fb11f426347838452261235ac6b507a91e064f889e48efb3e343378f888ef711ac94145d18abe17423b8c4d718691da661a85110885049609290508ec34b0c2634759a0e610e23abcbb508791d36332866107a913a623581b709d11d2e39785448e7f126c24c8f4e8d1f341c8f746818d021a3c10b42158402083c304819c840707341ee86ec821b080c10a810c81df02ac07747338462077a393caef069a28a2349c4650d251c6e0c4819104251c461df83c1040244c21e1c1a107851c2637680b78dfe02da381c3cd079e3c1207ec0fd01f235c237dc1cd0412080423081de8ddb1904374c7290db506a614581a907b2084a372c01308f1076e37f86f50d2507560ed81d5042505c60b8821286130c241ea46e38e5a2f1a36ec41706b6314a369c1a904251b0e08f80208d433e0c2fd8f848d3f0ecc18080a30041042e1018215021519fe36586c91f1919ee31a92a88cb700ac5a180bc8cb3172c21746558b7e2d72329cee51daa1b2c77446399cce398c3658e4a827b00ac09e8b1c8c6b0c3416441b5836a18ce0d880208c53008c7f3416782ce04b230dc201220d18260a1814b047d17861ae92dc83070bec0c145d1a0e610f215dc2bb036a446a106c50104191716030805d0425170e231898e88ef182423b448b893620b48178cb68913170c2448e3b092a3852244c489091638722e1ce171c7d1536056821288970d6c22545498aee096a002c0052299016e002805a8a8f00145e64531800a21f2297c0050cfd062e002818a8a5b001430d408b800a022a295c0051c6d028e00280a2890f001497e444d800a3e92211c005196110160028404824b001409243d3800a40fa1abc00520b90976002867a843300147e24217800a1c42109c0050431083638a9248840b04dc94441e384420e5c12e9096820f1524211406f88d22b2a002c635082a041c0028ba923f201ba002c205020e00141a581e30c6610dc8318b93081e170c8364205840a1a1c31a42058cd6041c002834b0df61c245e18693081e2ea41028bff090e2e642e292da840b041c5e18bb70cb2182432a410780de47e41028027020e33a42bd8fb10f16213c3c7875d19ca083431c8ccb0b7a2004654420d97b61ba421e4205820e01bc00281e30c6610dc2188407041a0814350420d869605cc2078782840b01bc013857b1f621e3c3a891bd0cb6484c62a876119de1ccc675410780de041c10281e30c6614ac296820d0c72077428f86bb0c6a009c295852f08121a1c263817323f233946658cc719a616f4223804f0a8e484a106c06f020e081418b843d187647e46328ca919ca2f6c59e8c7c840b103c31a4107800a0d2c2e8863480df08345cf80050696078c319821704260814298806f06ae04bc0bd819d07a6101c21b8431185a2f3c0838c33184e30e21e9c66b18521b8c61286871896178496d435780de19ac1068b9f0d3e15346128687081e312c61485e1091e3b8a037c20d173e15346128409185a013c1ab8bf720c6103c0b98c2918721b7401481e30c66) (ReplayFast.packedGroup 6 0x1c7c3394237846e146482349238a323082091c123082d05f60be9048924300a40198d4a91af2c7c592839714d9074e0e9890880bf235c02f491f892e12546fc405f87de156c02f41df841208040ef491d85ba0fbc16d87070e0208fc08f9004923708fc16f446388c611a44eb484588ce2d222e1c5c308ce28f2287c5dd1089039e073850e923301542964907920e26520ecc4631339074e0ec81d30425245e94683f0922b1aac63c49139c96442c77c48fd9c9a47e477e489f913e2b3a30ecae311fa2b121c8cbd70bca0e441c7861d2351242e54984f5151d24260048b96920f26ec1cd89aa920b268c2338a808e171bfc383870b0cc523e61ae8004912f0bec44b86ff0721037e06f90911c72123c70c446b88d613aa47bc50114ad19c66b680f91b4d153638f86708187030c2a648f587ba1b6a061c149018515360a4851a8187033406183d720b102ae055854c827738247258ef902763c4a479ca79169e13e45a948f1933e27bc27c89f291cf34ec3eb48e59de23bdc3648eee91c326ec4d6839913551efe3df89ac91bf033c20d4211936e26b44dd82111355237608089a691ab26b482089b6919326b44db8bd91375231e3288c6a918b29641a88a4a9183100426348b7843e263a458c22d044625ea432c8650ce113c627f84f0915726b486689b6914b0c8c90f832a808f033c02348819d9e47e472445c18b82220451c839714650a26539828891372db44dc489184a60972341c42307a919664be89b906a626b2143c597050d173605486588b8b00440dd85c486871d341a1425d8d0618f42e6825d084617242b145cd84a6173429a488f8a6a21762e485cd04b90b8e10482e29093015418547ff8432495a3eec8c921311ef622084588f4b007c27d889085130a2459b839b16b51e8e9668633071d1376221843d09ba19623abc75711e62fac5a9479583e221723b4c4911b951d5e479839d072e2ce2387c6c51e0517464708e52888b11144fd846716e91116231846913d90d265918b5916ae057459a434789061222144ca7314f9075e3b4843c820b0ff408241d1840e2352091c45d2131001620a8004812706dc275407988d2170a002c093000a26d403c8123057e2392091c411171d024e0658078800b10440024057888a31c2002c0790196001202ac123116d00160028079006e024c02c805700ce409402a871107822e1437b834711e1015603c80370126016402a8005204a0d645c782bf05b62e1403388f0801b10e422f8c10800b003403c9197076e419c01b81d103ae0012006c079006e024c02a805900ae0034144870f068e465c16d82bf05620cac190861911350a2603c80370126016402b837d0e1e0a241a483110b0e1742387c079006e1c1c47b428980f200dc14444898f46122424c87a4866b438c19a88e68e1b1cb445546e5a4fe121a334cacf08d226c2240c4d7090118d628584808b87170c4c345ed88b611648c18201041e1c322e8c09300b2015c0e6837d148623e219ad0e31912125c7cc4167876a1ffa070cc45230501e6208816700f20cd4164803b081610540b38079118a0a44049805507820b1c38886f70df203822e5c7bd159105c61c680c7a4520c2a041c2b511bd01e604181670982105420881cd059200ec0b88079197e031c3848443087a147c26e82c711821e842e3c899170d11ce32e841a8217084c16a80da81c310f42e7859f08be223423940dd8ab215442e840838bda042c03c8083082207340b382c9088610f407090d3096e037429f85590abe171c2e582170c6a19a2070c411087a0b240b384150bda32fc03c8083039a102c1348635058e038400784730dfe2292070c43d0b9e110c8a9918301c230d43b884dd0a22131c39a84b50e0e1f7231ac269058e02c42e7874d083517b61648171882210f4221840b232e460c46281cd02ce00ec472829116de09a447b85cf0ee2210402b88dd0e0e12d40b8447384d222c206ec44318c203744244375a0e60b1a0b3c4110dca059c163863506da07341af84c1097a11cc0b8808300f232fc8a98443087a0dd4058879482e3172438788c5001a465c16c85ed111a05c40f8824488e70b1c205836d08e6465c1db91830ead11ce08584730eaf1a04221843d09ba30d2372c31905910dd695784c1097a0dd406386ed0ead19ee482920682cf10440b34479849a3fc2144c479232d059e164831904d200ec1638635081607340b3843d051201e48118cbf20361bd40074289858e10f42e780b105920c6c1348635039a0a445b780550512481c2ab842f08be1be438083c503fa19ea144c05523061b9447587710e0e23d20b3c40b06fa00ec21e80b10b9e223c463874d00f232fc1a480210512059c2398770920b155c61a490391760b123b8c43d0ee2110a23cc00d118a024c23c87072175240642484428d83156c36048ff94222aa41a68abc91fb0e6455b48fb9c9647e477c48f9a32e0fc447bc8c5001a11e48cb48a58e022292472c03b11ca465a47ac7010c450ade129812b23c20adc01048f394de2a241cc8a7891e328245f383bd11df26a4267c2e9152d01be4d784cf00dd23b6220845e91d70fc4170439f8fa20e7a474d17d0875239e7aa84991e990d5e285853f205a0d5a472c291216523868fc8dcc91bf09fc1ea48dd8e9a0e52006c00d20c9235e896859d00bd)) (q (ReplayFast.packedGroup 6 0x3b4c76b8999005202841ef44bb8782255c18986f72471017e18c91bf057e017c25a8581098a253202fc4bb00bd171631980e900c912ee06281cd00fa052a152c7a31335027605982a509760274086c10d0a630edc1d884b489770a9468944b584c2465a152c8af076e0ec48cb82a50632103c03a826b127d0a96208807504d6103c1524493915e465a1ffc8e51dba3b643628eda85b33d247ab84931c350436047810c843315e431d41918516156c424414590da1d32091c1910246465c134831f0086247415882b3057e028c18c8313049e12a41a18ba7000a04bc00b8219028a118425d85af00421c1c380862305b2465c8b4806f0c3a1c8c854869f24650b668cb91690ce2259403788aa8433001444c867111910646091919704d20c7c021891d0562028c15483190626093c2548343025e21d40c8919704d20c7c021891d05660afc25491690632051425d81e7081e07c20c8c5cb174e45143df889505d6293c41a8ab48247465c13483190626093c25483430246130443a4123a32e09a418f8043123a0ac415982bf014600141898319049e005c09184bb028a048444c89990313103c5c341238e0e1c041f882d90c460484962802119c21a7c5f840a3863e1b8428b831f0d06048c4719197049e010c18982690146064425d811b258a0ad40c483d50432165425a8535098d0866127919706321a0c09182b504d20c7c021831301464b140c483d511c61b840c887090b3e145c46041918246010c18c831f232e2d7c48492c511c6106c370814f023a046c1db8fb305aa12d410c85410a61048e0218319063e465c127831304d2028c5af8909000a4b14471841b0dc2053c08d891d058e0a1c7d989a1086a12d409141898d4e26bc36d40a387e24b149464065a1f221da02fc31304d20c7c0a48143115e2dfc0e681890322017c2039197076e1824051814b00ca0a041ff89a1057e25e42e343ffa32e0edc16382b10b8a2e1c44c85110dc1017e0c88189097e09a44578b7f039a465c1db86090146084c0a5841700c6017c1ff84a9057e2232051c0a301560b1a238c64108e21c222d5c5ab0e1110962eb8800805b427c3c7875d0f0e1fac01685bd013610947fc80bf0992326a351c57b1fe90bc61d5824d05e2464c328883d0f761a8c37940398072064c96249db809e4c02377c57118910d7e1af86ee83f3093c1348267056607e404146c39d82180476642998532066a142c2990d860a124ebc69d0736304a4b4c3e110d225a24e9c09b1a6244dc89549cf837e01fa2d8c2d5058516ae0e687290b5616c447a430b804209e418548e38dee238a238c1cd08e12546118808712a1210e36b86d50c82108c2db46839a860344982831f0a39121e36b86d5090e1a0a12fc02d23d6097a410d1db226e2caa40bcd691ace1b1c6b547ff83ba1ffa0f9c64f0d3611bc8d388171032208442181f3217d1ba6391871d15c105fe11490a502fd11c623886e8926f15ec49b4531848a14c244fc5a30c6d225644a889e9367009c8dd451d8a3a07924bbc20912ed26be37b8bba934310dc370499f9c82126491b44b18c064b22092c4b1024926767a685fb1e9d1d164fb8fe8889b1134153457d8afa1d124ccced71dba123c767470b8e1612d24c3c73b130e3d542b98f52930f15ac2b68f5692f33f2445a83d48f0717c48d6436386c61e0a4b7c36312de08944ef4977841e04b40734941928248c450c48b7843a22da4b9ca9905d226aa4b8c2b9058525be1b18783146d25b66e18e3303863c624b4c02f1a8d259e78a8f871f0a3af42b08e98908b09cc8b4446388c611a44224783845a1e0a4b2c9b709f626ea4b1cc7b140523de4ec89330c5e3e8a44ac89511ee2b8a184c01906120af24b0c9b5232d1e6e27a89a08d9b1c543664633871e1e6c31940ef85aa03ba4afcb7306550ff61fe88ec92173d746c58e6309663e0a47cc6b1072505c6056817088e70d7c23948eb839a23aa461c0eb22911c361d8870c8953073425448af811e4aaa361c35b11f112b612a86c282bf057c25643df879a0f7a35ec7150d791e9612988c2835309440d4415586a2055234fc009115d133629284cc801f094c00744d984aa1a7a0d2c1a509b11e065f287a5121517662eb85d9107917562ea878088572564215495b81a2495a393c727160925661ff893a92af0f045d683be92a744ec5c2492b933211a453848c5918a27f2310c12b0c42254a482d07712550766482846903b22412277c4fd09de2ef22eac4690ba9255608d84b4916308a4458416f84e605ba4a9c23f07e20b7a1cad17d04fa1c1c1ca495180fa12724a7c2e913a51c2e37b870a929b41dc36083ee929718bc7364945845a490a466c0d71199250e2078411054d0aee18582bb0519245e48b82de928348c4458418193c606044ea83971349116622c845b0df224b22f4c3fd0bd211621a4c34916a11e8e17592b0850722d43d1828307a911062208fc2927f1044151492784ea249a251c4fb0945066e0cd8004927b2dfc002420b8ade082a49dc0e708bd0226044807f12730acc494442b8042039c2154937a3d2096a047c08f011b0234002493595460ba44dd4933a2c62f52498c101195524b610085449257499416e91968bdb481c2f6446388c6277a44ac895113d24a611f82da924f0b5c21d492595ca2b8427f8a588ce7) (ReplayFast.packedGroup 6 0x16044a6907725e6093c3708391066224d433f8b8523fe259a198c6e1126a0cc42ca81d9125610ac08885d30d8e1b0c1c08e9e8ba71cfc3188f4e8b2b071c36586c912563a841c086c287231654370893507221804790439187221c3c7804391923e0e442dfc6011e490e461c886c51aee187c73d45958dc23be478d8f151e322e1449a80330c4e15722b0c691053616040b380cb057e24120b3c40f02cd14e601280331a91137e4538e0c82cf1a440b344dd94122f9c46388ee866b460c26e41678536059c2c0907725e61b0419a830d0632093c133843d058e481c8c185af10c61dc40964167853616043608167066a0c3418c843d0aae0e3c2219053049e30d447691c90a3d0e462b985791e01059e81283350b020a6c186824f0d221bc436085b725e641dc22190d5098614fc285837d107e059c107902d07fa211c1c743358b020a6c19a855b0d2216da19ac581088610f426f8209049e23b4168cc35058d0b3636385730bc504262bc81150c161832078c111004101662b6805880af0c6402b8e4080b31b2424a85d680af0c6402b8059081e386a02cc31900ae0c6c1a185790812016434884150b020a6c83b80f11aae38cc6cf8dd9057e25346f382cd11b903c6348829b0b0241dc204841501e2355c742903a80b310541a18579016625a43f487531aae388c71980fb13b5015e02b83191c81015e300831b06320d0c08486570d8e0b4419a8391091e00bc1ed80590ae60a6c2c08c3f07c216fc3ef87e50e72215c31b866b0b6e41dc2ca8e2d1bc6375470f80570ee10e462b9863b214e332219ac3190669042618c8109066b01643008d9c82130cd42b084310822103c29c80f906361b8402c831903ca0d0c32b86c702124b541c84561863218047094539863218046a943918bf638f2168c54b06360c641a185730cae1b1c18680590c16366c2e988530eba0cd41c88deb086237cc6f781c916420b421c8c54b06360c641a185730cae1b1c18680590c16366c60085d2866b016418d83190686195c3638299066a0d0c30085bd0ae6174c429875d1b3a026c3148d52866b0c643008e2685a310446a74059872210dc19a831b06320d0c32b86c70ae60c3429c82bf0ac237b46f58ddd1a6221344298fc10fce1d1c16882cb1ba201644348d4e8ac31b1c2b982af1bc2377c69888530fce10544348d4c8a730c6c18c83430cae14e4157869f06360c641a186570a720abc2b082bf1bbd158618d83190686195c19a8539055e158415f8de08ac30f2c305824d0d8e15cc2de8d311fe2214442b889e8a730c641868df50bf237ba157c6c70ae616fc595884d1f82043c15744f7870219521c8c2bf06360cd418c83430cae0c341c8865f0d8e15cc2df8b2b109a3f0408782af1bda13dc6f942af8c160aba27bcb2b10aa1f444268fc10a721d1c27b82e707490e4618d83190686195c18686011bc615846f7433586320c3419a86011bdd0cd618d84350dc210cc18c83430cae1b1c33884890d4e0cd415f839101961b6c24a86011c5d1b6e7098ddf082a0e046a8810113a91a9e18c84330d4e17e470946a786360c6421a8671068612542fc8e2e8ce30c6c18c83430cae1584338469f857e3792338c2bf0cbf18046f1465786321804704463391e2269427b89f88baf18ec85388828acb355c6b48d99091636021e1c3c31b9600946af44eb87ba1b7a202c26111310f4600b894b16810d8e32084ea81470f440514015802a175a0b5c56502d50a1604e8404819313ec064405980b20a120d8c1b1116505c64b7853306c503be11188b680bb01740774127824e05c219cc22f115e25120afc15f067118864808794801b0824006461d839a245a15dc0110575042e1db810a899b1c6426645df84aa18822ebc00912b1172e1a8887882d7156c0b545c5839a23d2041c25301050d5e28b83568b57098450745598a2e1b82275c3710b5512ee27f84b599ba2a5441882a90eea2ddc16243ff84c20d6c83f40c9845203221efc5b30bbd087e10e821f044226121e1c0270062354a1a1c3430786102472143439c8a0f7c70e8e350aea38941a18d5907ef00a4434804f0fd21d4c080807087bf103c72183c38bf639121c3c04f004e26cc7d88fcf096608943c3871d243a4c3a1a1c4150c06390a199cb7f09250a0e7578f551f9638620b5c65f0ef5041e3f58739009e111c08383f682d3083c1a287f4824705a438540a3849a488a050c16b0681017e13082bf063209a418980a100be048c14180a316810a0e01e831906260284068805f050619745af88b885071aec01e81cd057e0c64134831301420a0c06881231132073418c8269062602845c390770de20d0a141cfc905062042091c4bb077e15640ff887c81430c4c18c805f063e0afc0509043204a26d498181a712ae0efc1e081fd0dea02cc49a812307fe10d497284eb0a3d048e09188c506630e6c4b94123918a25cc1e18be681430c4c18c805f000a0c7c15f81cd007a034409180a3096a3ecc86185c511322d0405083311af21efc0808f1a86630cc41998d730f7e040478a43338d8a35dc3df81011e310cc683d812f09da10dc9728331102e3a9432b8ea886632e9c8a287bf11fe0bac38b85290bb603645538ab5149e0eb419883330d3a40a41c3883481433a8c74783ff1db616fc1268d6d1da210dc21a92e51d9e))) (q (q (ReplayFast.packedGroup 6 0x3c60e683d5057a1ac418440e79c12180470540bf852641da05ec60b01e20bd205dc1cd0cba2044315903504f6190c31e86b4817301ec0ce409f89f21a6c0d182210fb21ddc3e98949039e43842698117027902761d7850e80cb0ac41c7820900c901d6337834280e3087c8a2896280a301c4086805100ea09ac49f83b70762124a038c40f00a101a6208819c80b31944339405780060b22028c05700a20164059809d167501661db83b31175014616380b3013a2f1404f80cb00a1015e15482c305520b1c065853080a3000c62c8c5b00ea0ed41db83b1065e1642025c0e708b5001e065805e8007015c18d8167017e001c39d8b7109361f943f18857109e000c16680f28007059c18d80070e76015c5b887e510ae1f7c08780bf093600cc1ed83cb05320c3418c8003197a3aac65c8d77110e0454245860b1f96473c10e817504321c54025838100a20afc748405186360c3402b8299000e0f6c05f80031d56122c1e5803302ce1cec5b887df197a32e46bb8115021e3f2c18c8887043a05d424d87e510ae182c10c91cf0e2a1fa460b8f230c1e19440d0824d0b461764814805105e1012e0d086d121e617bc43d85eb009607ea001c1670636001c39d805716e21f9442b87e90ece1f7c405810f017e126c01983db05320c3408481131d9635a46428003038e07041c88ec900e210d473b84170272129425784771d85000e5b887e510ae1fa43b387df021e042439c849b006618c40018fdf022205cc76180591d9201a405c92db0cd602ec31a84c68177129425783f91d6d02e63038627191a414425e8a8680d3175c3038c8d090a14445444059893618c408886c900b2142430384c90909001e18d800709da1b8405f805709320c6407986c9038e308454440259e0210dc7904007804a001c03484370bf6180c7c2406982ce2e2a012c007017e059c186831b004a02e44c38f4d1ea63abc21a86c700d102e605f8167061a0c6c21984371f2e0cc47638f750ae613dc15f8e9c804b3bfc21b8f1e800f059c0038025170e015c0b381c3020d00960038057061a009405c81c3017602f421880fb0bf2368a07dc40700ae02fc30586c7038615b407d85f91b7103ee1e6858908f216f43018dba817b070c3018dbe8177015c0e1818b004902e60038025034e02f405f829900ae0c3405c85f91e2a10c478640b9880e02e42fc8d708173026c2de83cf005615b42fc8ea71e0e093408a860b0f55009614c8057063210ac0128f011b5e35dc218802b12da3c4407d809b041602ea012c05703860a3a003c025000e059c14180b9020f371c3008dc08173059c14c8057005605e46cb8f891f2e03ec2188f79013602e42038755020e3d9a0bcc05702ce0cdc05f830d069605e416c842107461d543ad875f021e215c42a84250ae61b1c305863707e60eac1c18c170ca217f47fe44219d8e10c475c42d99ed610c47c14283800e0a0c2fd82d887e71c147e542d980ae00ac05f8299061a0b646b48d8f1b2a04542188d8701360e8c3aa875b0e72043c3f587631f96305c09f84071b1e36142c4844707e6057421043a39702015a16cc05700560c343018ebf1f0a093408a84311eda0f3c04d84071ec2013c39b87550dcd0a0e141828f8c06370a141c283086217e46df4283817e001c363856d061a17e46d18dbb049a182c1e785bd080e1afc6dc400782ce001c6d78dad017b17e46d540078532001c7908d7708623c6478880fb017a026c105c755020e101c785400782ce001c2188f1f0bf23c52003c0570056059c14c80071e2e35d478780fb013602e43aa8107080e3c22003c0bf0ae6015c0158299061a101c38185f91ae23a9c7868f07049a04543058006804b009410540078b7a026c2c480070f09082e0b38eff1e02069e2fc8ef8804b059c0128db51b6e062e2fc8db2804b015c14c80bf02ce0c3418d8319004a15947a78eb1087a04540d38987082e3d0407d820b0d76196c62782d909ae12bc63c847f0902157c00c812903161882105cc4f18323d2426b84af18f211fc240855f003204a4217818b88a61144295818b0d0215043b0402580ae0a6418d8167017e0c3418c834b004a337c6bf820b1e7d05e62de809b100244dc37340258636059c4c380570532069c05f86c710422184627830d087a105c22180251afa35943b884d7095e114c228852b18f211fc24081990a821a0423e4139851e1f7205fc167063602fc7ce86031f1903ce0b38b86817f0c6c0b392370636059c04bc5fb1f15009621e80250ada1b1c60c8361104217e46668ead1e763a4c08a860b01ba1dc414187b10f5a043c818875d0f9a216c09c80bd017e0e8c1d2863702ea05e4079809707061c942f8866d20510a0e0588fcb182e0dfc19682bd04c20382105ceaf0c161b1c66d857316421d543ad875f021e215c42a8283182e18dc40083830ca21c7433b85bb18ed01c665d87e90ea61f7c3c9858b009a325c516820b236e2334038410989360422215c42b038e070c6e2442b9b5e071479040699e6e13dc15f8e94800f1d9c3af8139000e01a405c43919d56070c6d24381838a071c0d38da91b6236bc2fa8da086633c7c7cc86c71f2d069e015853882cf10242c0829b0b420a6402b830d06360c641a58167007e0afc06880cb0ac20db41ac836b204a069c4a6840f066213b426e8b848663) (ReplayFast.packedGroup 6 0x9c968424f8eaa47c2125c2f30a9109263d187b48483462c8cb41fb88521ef203dc07b25b907ce0e683f0800300040f941eb80021e0a0eec0010d7907260009166838b00040fd41c380021d0a054c0010efd0256068851c811b12b445c40779dca3bbc2fc8eec80731c8c9009298805f37042fd8dc2800300bc2048000805f0cdc2fd82c0800309040178361000200e420a808f066e15bc8fa87390fbe1bf45b8828e807300bc1b0835500520a0c39c87df07c215d4160402f800200e42098337005e47d201cc00106aa0a0c017c4330fde0b0403b82708003023400091f905a5000601c802f063e0002017c2cf011a00bc2928523058202541838497038a0f9204ac2c101520cdc0e1824100720254125808d0c2e0f6c25792150879070e167808d005e0a4a054c039012a092c167808d058215d430b802f0afe1a1c8f286bb0daa1b5c0ba81cd03d60f540e1882113a60b942e78270812b0b3c046849108ea203c3f28cc905810236167808d080e0d82046c24106c2025419b808d23e902562098355050602363f887ef10561fec3f082c104e210c418381eb0a4a148c0e486cb0a0d01de3fd841e80730a6412482c1059e01dc0468095049602a41b0849b0002077401c88af06aa017c21a82d304e2107c7f186a281530a64167843700ed02562478094811b01dc14c82cf011a025621b8360811b01dc12482c10ae60a64167808d05a600d404a408d80ee0a6416782c1049202341aa80290ae6025604a83e2811b0a64167807704920b0404680011fc202563ef87eb083e10d4138408d85320b3c047805e80ef0924160857305320b3c18382a1055e0d8428180950496209c41587eb0fca107c1f186891fc209c401482d3000202a41aa824f00be048403b808c855f0a64167830705420b041248433173a09c2150c2c104921254157429984920b0414c83070d8a0a84157c361081e17ec19b429985820a6416982af23f20d82157c431059a09c214cc249058214a4157829906c210c42038271081e0904535833717721fe214cc2d1049602cc29285270a460f6c24d829909ae2fb2157c24f04920b04168824b0ae602cc29485250002048402181eb0d8e1f2c138843109ae2da424082f9095e0abc17287711276460c9478b13115e0ba44fc42cd8a520b32168c2d106c20b64138850308620c1a16cc2d106c214a453587f90fda103c19b840723ea0902168c02f26310b3653585690ff90a4e1499018838b1f940e2850485330b3c13883610af2126c14c42a18a4a148c1b384951f250a663f087f71a710a4e7f991f4851f0b4c02f8000850714a4293930a830b15fc34385b6828f0984161413d839a051c0c2813c80f70734042807b0279005e45780168227044c13dc8af13b1044e4da8112844b0db498141e3825e13b40f14113915e044c57e82eb1385044e0898b7f1449044e45789c3153a2c2c1129025161211a429e83692606410c9458b0d14c62bac27f818304c2044c57a42658c8a18fc20e425d8672420211ec40f0ab20f9c88681cd0a2e436c395863f03da13ac11e831504c243a410084b707fa08cc12982bf0c3a465a129c2d1087d08f628b872b0dbe1aa40e685590c7e0f9c275911f0c82339c86d82c9098615142038201047a0b0c906841d04fe0df443a8ee6847b44e42cf84ea832324b4476405180a2064210fc0510ffd02ae02880aa84330144243421780a2210a092c0510249084e028844c83a701440e9420b80a224620eac05103a907d602886e48383014433141a980a21c6a0d3c0510351016e028805a833b01442a3419780a214ba0c5c0510a5905d602884228277014410b410d80a2084a076c0510f65018e099840f00c616d4028876b0c2618542bf91e518d22e6c2a780630042029c12982bf01ea257c01e80d1221e242408d811d01e2207416a8217042603b4815805d09ce10e40fa8c3481db150c39a40938c7a024a031c051112201562bf854f0b6d00860538253115e0afc8df80d1004203b40a58063021a0ac403e80550ed6199c20788991152220447d81011135015612980a700420afc06888af0296018c08682b100fa130c02491bf02e6226402a8895086e3c7c7268d730ae226ca086c10d00c7008412980a701da052c5cd80d1062e01ec95680f50ed609d4031920d0aae23e420784c30a3e029400640ed857e03b4923805104a6217431e849e81db0144129825d01da043645791bf232d03b606882b1237e171a049c05104a6223a010c4c50041017628f84350125008601080d1057e257c2c1857f047a065c15f895f237e22bc132919700ab225415f82b1113223f428f90d900de23ea010c2bf12be15fc2c18b9b01a2033c0288321237e22bc0b980a704a60f5c62e810d02ea01f40108055025603b402e82a109862264037813a821b0144086401f8f0234ac00f8b7d09fe2dea0bfc2ef0c4a04bc079417989fe088c66e900f16a905d602880ab057904e6727910b1e01002e0058138822720c43ba882f0f82044c5aa41678c7e19141ea413d80a208c43694139803224e204ec5e11066219c2ee8837105e13fc291871d06a231cc32881570d1e47148e5879d013a05fc2c585a50d320f22089d0ed223102ee1308371017504361c683d309b104160828440821301f407d4107897e120a07dc231093903ce19480030649)) (q (ReplayFast.packedGroup 6 0x1e4c5d08e7d025e1a448c5800d05f241da082cd7b1e823c9c72885771fea1e3c3a8804f004e3fea075c9751e7502c62bb8f40815f3f3c02784091e4d00ce16581cd1ca239f476f829f081a3c9c5d087970f261ebc3c391c71c260cbc01984a71d5a193479d40ab91a2200c80e40a7a1be251a052cfab129e2bca03dc4a517e100ce08f84ad015624a200ac6c721410036006807b063a00cc2bf81cd0812029c05786150abe460c2d68415081e1a1c00a804705921e941614015a306029400a407b806615fc0e6800d0812029c057863f082a01ec03182c8806715fc0e6800d0812029c0578619230600cc3438263063e25dc052845e815f07ec1ef40a780aa01ee0a3800c80ab01ec02a8415001a1a1c2bf80a70c8e07d429f873525960da403140a780f6015400685ad115e0734343857f0c4a168434183dd0dae145c92a830b0b9204ec32492d71f4606bc84189d880f700342d684150066103c20488af039a1a1c2bf85a1015e10f405380b101a2033c15882b5057e048c1ef860702ce0a7c18e834b0c4a0da41b780eb11f60f0c19a807b051206043ab867505d621ac53b880511a231b408291f91146163c73e41058ed21ea2075c0eb115204044458fff0c02393a075c0710302181423382eb02021e22058c00d081e02bc21e8055082a07343438295017e16640318bab043102be02a800d086a4b2a02ac4150066103c0068409039a15fc10b84430872157c30a8619014e19ec21784e7019e081c1049259015d00ce207857f0c2e00340198055042e051a02ac57f0c2e003421a85ad06e900ce2bf868723ca1a0c30b800d04c2049420488af039a1ef421e84390dae144428b823307be12fc92a8ba51756091400981290339003e0198dc8801b003430b86870afe4794204821f039a003c3de82d3084e0c32007c57f0d0e00348f286830c2e22bc0e6846d0812103c10f86250ee2029c15f80cf031e499483b86f1087244e421781910d56138411882510f420e8c095812108f60c841a5836700de005c47d92e11a4e07a40a8400d8812103c10f88af0d0e15fc0c7818524ca1b0483b86f10b2610e422180b100aa033c0068251085e0e8c0d9868c801b10e40e69183084e041416980eb001a1ab4007421f843e0152128c42f0e1a465a10fc8af0d0e15fc4a682c300064c0c8cb419183da1cac0c8842e828706a40a181ba842f16b43ac41659af605ec709410d826e0aba065c5b30dc2238c94782510b02154c2a885970d060b2416181bf241a0b5428885590196085c19e8a6901e605940a181bb021905960e9821f05160a840b24217914a45f410b92ea84a322bc2c0918b04a215442a983df14be465a124c65106a219ca118c6ab204d03ee09b80e6817326544db84ff1375021e07788b110fd02160a482310172146c042849c80fb01f404380fa843b40941be4217865e02320f7c32100ca1012047c4bf011d07260ab81c883cb4a7c4da836683bf0ac444b41d58e2a08740f781f6805f4af407c802e83a3425c8078e7e835f092415241ab80b6191a0d3c96b0556471c70c418f8afe085c02a4165831e0912066c0cd047e07520afc261127904662bb92e680ab1a1c02a4105820a23b2084d1710ace04640af407b9cce47e47a0403b81a200ec084831100f504260a481d112a2416201dc14903a2059482c832b007604220b2c1490e6607942768231215a0d7426181af097e0d2203dc14903a2077c261807b0e6606ac0d781e509da08c485684bf06920d740b287db210a021c03e859b034d028617d83ff259a028401e81b512ba106a168c2d11e3509c62a5855c80f70dbc03d416380120e5205cc163017100d601a8270817f160405f4125841e049200ac013002905ae2a9816a861707d41ea400189ea000212ac255061507ae2fb81ea8577006415d4145839a051210cc57f043107e600181f8874707342d7412583fe04921c6c4c300090d9e1b38ae1204a0e021b3c38d14b20e8c5728533124a0ea455c836703420e6c8688469016632cc54a43a987520ec655088af17050ea689d838087470e8c1d489531cd90ea61d19021158e0b9c0be8aa0834b4a947f586650cc206921d1c8af1cda0e3452c8ad109fa2ae445789b9203a20c43ba81a11986286c94d80b30723015c981438f8d561444813438d87020e1e821838381a2015a1c0cac705d60d9e45789b886c30cac19792ec866b3cec8fc8e60832f0cd40cb435580e2005c5a0834306aa293c175899486ab140441a434393560bac55a433784e603d2197c043007a0b220c3caaf15662a54552410d830e063c086404b839a012a0bac58102ea16da194cfb311d244b2171c7a105620b8a192c1d9026e01e2179c82323ae0a46377835105e5023e0478290861b179426a42cd8672006c53d41f984fa07e211fc209047e22b4166407980f2170a184c1f305bd0c1e01a8920806700cc0188d5c860736447b18e69070e3e2a17cca6901e50bd647886330a021e6a178c46716c50b9610a82e085b3120c079428785060a1a169d1830bd90b4678c82cf8d8a3c52166c30501e507160d081c50f8e0e2a09ec3ad07520eac58d40fb827a03ea160c5fb1ded0abe6ff86011c090a861ac9302807304dc27e803885333e143638f8682b3056490b40a184f20282149c727143e479a147c30301e50a0e13e847284e3) (ReplayFast.packedGroup 6 0x734275433d915e0f420dac1cd03690cee45788ee835f22bc0d74123839a048a0a5c1cd02950cd60e6870a82e322bc0b840ef915e03ba196c8af12e508464578210861b22bc231430b915e2502184c8af12650be64578a0885eb22bc49a42f3915e2f9a03cc8af00f10bb6457890685a722bc46442d1915e22c2167c8af11350aae45787be854b22bc46a429d915e0bd2061c1cd01850a660e6846a852f22bc4704291915e1962145c8af08890a26457866883b322bc0ec427d915e17520e0c1cd038109be0e684e884cb0734349406f915e01ba131c1cd0ac5097e0e68534803722bc00d4251915e2e9a0dbc1cd036d05064578140849f0734232424d839a1182125c8af0b21091e45789d0848b22bc3a74231915e4b5a10fc1cd089508660e68448842f22bc7d1420d915e48c2103c1cd07b107d6457824483e322bc4c441e9915e26fa0ebc8af1141072e45789a6839322bc4d441ab915e26520cec8af1359066e45789aa832322bc4c1418f839a0f520c6c8af138d06164578996830322bc4de4177915e27320bac8af138105b645789c882cb22bc4c9415f915e26c20a8c8af13e5053e45789b6827722bc4be412b915e2712094c8af12fd049645789ca824322bc4c74119915e262a088c8af1301043e45789ba820b22bc4bd40ff915e268a07cc8af130903ae457898c81cf18bc3b74045808a2b7c2788adc81bb16042db40c19aee18046b840bd8872173422140b1875a0722057cc15091e126c716406d80da0b42051d1f90061026e34e820c813303740f840978af60462048c2610b620992042c36f010901ee26f80e6808b132497884f109e6296a016c14f258a25542634027915e2d02011c0310d76008c2078411080e00b46b88f171e0e3c64022858300f619ac18f8f170ad63c1c6b885a710961e447258027257101ee2c48c6923ca3a9c789831d063e3b54725802725720a4433c402d804600b404884bd0cd600c42038411081e01b4329905500da0c5c18f863900f63e246c784b31ec10246345806c805b008c016831d00d900b60118031005a101c208840f0d7601b432986390b0631a48f2807b1f12363c7b08ebf1efe009c179407b8d963e0c6c5890b1eba3af47bd824b06a21bba022c06d059e3c6a016c31f00d9008e0188045081e1044203802300f610dc21880911ed637046c68f5f009e0c7c732857704be00b412381bd0986201a048c0310bf6008a03dc031004601ec363840f012d01ee011840f257d008e78c802308623db2011c40f1f12008c2b8856d1cce0c7c7c64023880e3d842088d8f081e3e2402284371b86008c0488e67015e01ec1898ebe80f7026c011804f079a02640de851323e21d5439c80a307f201ec7bf409981364b1404c8f7f0736028c12740af9f1205cc0ca904f1dd20c7c3be4099849a4b140a78f7f0222184439e4091809e1bbc123825f02e604447f2406d8cfe0a6202fcb0f0ead015681681aa80a70d1443e835f22722e6a01bc0990e820ab2019c32f095900c60188409171500c65c58f41006600c44579197001a3d0c01b86f11df21b1c49a93030722297c001920d058500de457803112c200ce07582611e823c9c6bd804f1ca215dc01980f91f9d00ce6d98f411ca215dc6bd80271f621e1c3c984171e4e013c77c82c300663b7c14a8e7d0b1e09bc2bb82e9195500ce2bb80271f621e2c427878d0f9e00c41dd800d1e861b1c1d0837f241a16e440040318062000c01891831e4e22bc76f8033006e36cc0298d7b009e03e402a83131df201941dd89ad20864c0c4834055806e36cc6bd80f9202a3b7c16588af02ca01b44be874916fe3f0402a8e93055a3d02029c031006600dc8c1815f04d201540298b8a80ab037415982b103ae3be40f8889880a70014029860900a900de45782bf00be00dc1348b8b00ab0014437805385b60c2433380c0806f22bc02f8edf1df20eec15f8957039a05942d5861b018609a416f83090df21c0445a8b8b02ea1bb4202403384c200c67938e51015e01540b980311e7e1bbc0488d7a806302bc72882cb1e4e02c40188edf052a0a7473e8d7b009a24ba018ce51015e02c402a837902e60b24793834b006231246bd40319ca202c416581cd006e0a5c73e800b0b1e014c1eb816d006600c40c68e1280ab02bc72882cb1e8215dc02a8edf017a0a745c540bd9e4e35ec20b8ff5052a1e1c6978e7c80ab39447a08577015e0b248c182cb1e4e3be416183bb04b61e1c3c6878b0f26215c3e787a717420bb473e8b8b052e35ec0279211136603dc07f80551c2605dc0878f42815f0b247288f27017a3b7c08280051af6013c20b8f41001a15dc7a18ff5015e48444d9878d01ee03fc709817710ae1f3c087c32f1c2639447a080b3199a3be41dd86c7074a0e8406881a1258a070c79d877307ea072a082c10501d710545c540bd9ca23c9c7a08577033635ec013804f1fea1e3c3a88ffb0242384c197819b1af63d047938e510aee3fd42fd8f3f001a3d0c16587870f262e8473e810f039a03ac348837d065a0cec13e8ead037e02f2075c1211c260cbc16480d105963c9c728819b1af63d042bb8ff50f0e1e4c5d085fb1e7e1e3c3a8810f227617fc3488f3f1cfa39446bd80271e4e0d9c83b8a6924264b14756888901d504860cd8d7b1e823c9c72885771fea17ec79f82cb0f0e)))) (q (q (q (ReplayFast.packedGroup 6 0x17141aa9025078a0d6426380db252603840b580bd038100568df81588017103c00a80070086110c21e80290b02000c204804f00c200bc06e92f320ee253400582e50b260264420802c809f098400a40298812460c1308060802b0b24207800d0052013c05186010062357c7348e5f1c9616f400a40a38c02028a027c40f001a15f4204804f02d2028a027c40f001a15f420481631ccd00a6207800d0afa102421a80290c0205a473a8e571ac6397473884950202013c9134029881e0034018806d0146399c6af8e691cc600a413890a08147103c0514169a3f236043258f2c82c7395c6b183f71cb9036e21a80da8077288c01d8a6082b3244411583c082a70a9c037414d8b6a00ba05ac601006102a6165806080031c5432781590002163497d88150be2219201bc4ff203a20c442f8775105e1f0441d84690e320eac67b8cf503422d5434e8a95016a1b3c3058153015200dc0e140d58c821ca436c403781aa00da0a5c47106e200ba0a0c02f143504f613492b481370e6c04d40a186b60282065c57f0195042e2c191e4815b154405640f18022058a074c02f0701021e0b98086813f0e7404f4019803203c2073c35b066d0396017833c80031c5400040ad8abe07ea01ac32f029206a4056811d036e06d40dd401b80360ce401a82cc81b70a6428f4033837e00ca060c00d054d02de2059182813b0fa40234093933a47e473885fb1cdd022e5189151031d018603082e906660be4249902505e600bc1d8809d0126022c0018359172a0cec1de868f04da40ec5c5409d8116124c006802f0de2000c16181bf057a297c17a8b7f06b240941d8809d00c20bcc17c833b05d207540d5409d8706022a049c40f0116000c16480d10126022c00182c908664bd4249902500820184179806f05d212c42f483e71186057c13783748127022c00192f50926409403086a105e60ba405c81ab204e13cc0a0408b80c20ba4017836701261aec045806103ae067481283c1208646fc1df82f30dee1bd40d582f903fe07dc04e882f06761f0481a8345065a0bb417791ae8127022c08793030339022e1dc849280f7130c511406180c22a7c0e5802f06ce124c2348b7f05f242ac41787c100b2133c1ac82a103060f0482183bf05ea0cb437b8a4903fe1a740d0839b22be0e2202cd0ab1066219c3db871f06a2055c8fe805902fe42a2030d0250925016e14882d280ab1c54073402f860e00bc001802f00aa1a445c74055881e26d401784c50d160e0c001918b00aa04bc16192f50dc20aa41aa405584a239041be8137002d00be01780610cfa1a1402d808b0bce098a017c05522d201ec38082e104120804260806f098a1bd41e3825105ba083c08582b10552001477392bd055605ec384802f01a20d5202ac70100c20154158806503620c54060891a80ab02dc03080930c86185438086ff0d72015415a82df01ca03a43fa816908e60c54060c0cf058902de0308093136a1c0434a84c50c4a1adc359826304fe02dc16f8201027a036c060413d86ae1d2a05bc2d505660aa404980610d66098c13f82810d6e26d434a84c50c4a02dc18f84c1018203de2898c208183005c01382511132239a05bc9b5016e0c840a68390816f26d438086f50416130416480d103e9024e03d80b6810322640138343112a02041be4061898a01ec0f3809300c209a4133813d01ee448403d806104d2079c0498267027a03dc39780c081ef079c0ed87b9056a0992060c9b5068601ec0f3809300c2099c09e87090182226407b413d8506006447440f7936a0df40d0809300f61c247d980cd06fa009c38b8251002e22543eb81370475030603d81e701820b7c06dc24d23910306049806103f23ecc06682bf00f61c244da80c0819b460c03740c1800a00bc14b82ab0549018604989b504a2001403d8709004e079c191832b05de04bc197811f065223a448d843b05520ad41588061068622948f0818b027a154c19a872f246605c46a1869d11320df406081c524c603dc05c409380f6079c00582e101d2024c19180330655024e4da807b0e12009c0f381db05c60d0c34e83ab05c2083c06d80d305ba0aa48b484a904a209a415f82650df61cbc185889906fa01bc0c38157038901ee04980cd05660afc03d82d703f23ecc207819680f7033415a825f22d2024c13480cd056a093c15f82b105660aa413389b50ab618f4101807b05c2083c07486fb047e052c1c8407b8e0213142078017087a110c3b88c350a26188c44c92b300f503360498269072a099c16383a3019a07cc6508286819b024c1348267072a0e8c16384710b5226d431e828f01e6103c2ef82ff225e12f400b834700f6033444c43a385b60fbc107823e872b001c1634093872a024c08f82c9098a256a049c2c301260caa1a3c347002d02be0578030874330c40a74395801a0c8a1c8c12f06a90df60d582eb149d0de67be85fb1efd0c1e4da849280eb38c403a82ae81530ebc06b80a8811b0cbc21d8019011908ae37b802c81ff0b5420e4035845603fa007c307006a003a192c8af06490dd645784ee814b22bc0524087915e021a05cc8af0171073645788f682cf07340b340a1839a02821a1c8af06850d56457835483f707340fd42cd915e0b32120c8af048103b60e680ec80bb073402e4071915e01c20a6c1cd02990d7e0e683de8693) (ReplayFast.packedGroup 6 0x2f5c29085571072022c15b83e7019e10f2015c063024207c403a81050146059427f80ef005604a41d780a7132248843179173106620bc28a86eb0095029e4da807680c700ac0318121048a026e92d813a80c700ac122806303e101fe66e883110be1dd441787c109fe1a741cd8cf51f9a05fc81b4063936a028c0b28075020a3374418885f1322026c09d819104c20da40a386b70aae373c1648361060201fc03140a38d561444813807780560912029c51122de014a015c1f1005605943558511204e03e401e80d51322048409d8075020a13f446988310eea32bc9658a8d032100ae015812100ea04142858871098203e403b918706960a44123885922b2151203bc7d510be00ac09084c1132201d40828caf0322026c0f8402b8a6600ac86c8078805701dc03a810519ba20c442f8775105e1f0427f82d1059644ec0c8817913ae2a547e68cf5055a1e7c051802b022a1d92051c075020a026c048c9b5132101de128807505a204141308caf0976064203ac3870d060594068805703e201dc03a851919c2028c07584b909ea3b64122809104a101d63418165070e07c403a819101f2048459683850281028e03a819100ee03e408c80d10a76264431780a319c203aa051c4f5014e221204cc34b012305bc123407781f20e640c8807580ea4474122407581a21bec122406d8ca2133201bc037026208ea035c06b23dd00de80e88310eea08b401b81351f9901ae32883ad203a20c442f883310ce1edc3b6882f0e460d448fe8bdd247e09248e2860b022a01ac2d28c970f321e5c81888570f5e04fc31d82f703d633da02fc2b1008100e6391914b0071014e2138cd90aaa144459981b308aa3022025c8670bf217cc0ee4045842a050a020c053058d00f687482010a2e08f40f6872b0ab2191436f8349048602f200fc1bf003d009617581aa8037104420a801b000e2e3a00fc06d24a9006e1648261003e10440128031082a00140b98193097e2e3c72080070d5e10f400d8379022e124445f4025803e0e34037401f816e018200dc4d7242a12042af8bd08033103c00c8437003e1a84068801b2226268444a887101c9006e003840f0032007c7f680d1086e1a8400d8411063a0f0c7208259170e1e340e387cf06fa0ee49158074803f006c2078007003210dc20882a3003e0094068868b0d42390401e848d06f2042c1b48091170e071c0d7403d86d209ec5c3809100bd0096003840f07ce1044151801b003210cc21b804106d2009413d86a101a21b8413b827504de23cc175829c804b007c2078019086e1a8404c9112803f1044022801b881e001c00c8433086e010420883e712861a84068801b047a21c4013837d0a02005a00dc06100ee4c0c1be801709fa0e8200cc007007a0b0c2078433008210441f384070032054c00d80750e5a4954037401b807a034402083e708660b0c203801904fa1044062840f086e0c3400f89a1029644e4037801b0546087c956809104d60c94021401f807a034402083e708660b0c203801903b209f421b83db003e0a2c1ce8601004900f606882c3086e21c411e840f170e00f4051827b05621d5a01ec23d086e21c4068803d081e012c18e8e40814700f411e84c10216103c21b84b10c0618042468f90812f090444c837d002e03ec128404b9286090444c8fa8807b10cc21b840708b2103c11e803d0096180c04b403d8822130c01e840f086e267c25840998932390201ec0d100824bb401e8028812f0cc45c386c90d963e7200ad0430029024e20a800a811f33d47e682ef25bd01d600380d1019e01d200fc01f10120764280828a80eb3fb48fc8b8b086e10cc1f3887100ea01dc25886a080ef225400f82a304ee09d4137407586d20182036c6f7043d01a652b84690355012e17881508033012c05691830bd20062029c0070585013e1038340800f034400380690b0a0afc1308061005e25345c3400780d20afc003804f062a0984030831b12ae07ba027c0c500d2161415f803f000e02cc0a5826100c20c6c18a90c307462534255804f2606246c16f837d0026034c1048201041e04b403a8077043201b47f480530a2208ca03bc5850822023c1198915085a03b203ac31b0e261bdc36b872b083601b410c80671c82071c03b92ef00de040c167406d97f60434128406984c200bc030806901a201b415f800704d2000c4a68957009e0944074837d026e01d2034c0d100da0afc01f8007098a0984030826900062dfc4a6804f00d24a3c0f9828f0b8d01a607985df12360b7c0b0820100d202ba036c26101a20afc03680930ab2039401f8097113216fa04bc061012e06c448d4097805e4bcc91b4093857e0184861806e80db01840018956809f01844ab8016808b034401ec195063a0d2c005812f06320a8c1b8836906b60b2421b826b00e21b8402183e70079010e12282170b96092a01ec407028e002c151826b025e2c3c07f86071fda025c01e8303080e01c4097803d00da062449b88d70b96170201ec00b012e180430192bd0c963d9a014c0c501a200f40ca92c5063a001c005812f00c200bc014918b0586105c15482b507ce26840918355204a131a016c045012500a60178061080e034401e8195258a0c3c18e8007001604bc92b918b0586047408d82a9056a00a42ce8401235608742634029805e01842c3818f135e)) (q (ReplayFast.packedGroup 6 0x114533822d0f4614f408980610c5e13ec03590810ca22974037c2612596033c00f406b89f618bc418885f0772236446d85a50b4617ec36685150d321a5c34e839f0f09019623484e300d50116022822d08d201760308261042e13fc35d8537096a20cc0528867059202841258059048a073432880610a9a013e2d09056808b11a40308369077e07f492a82610dea2dfc27f822d0e3214dc25a8833009e0114510404f80c20da41df81fd24aa1bdc13081bf2596033c10f86f5045a013c0aa804515cd013e0308369077e07f492a82610dea2be4022c971072628c418089cf00870d7c153403588d201fa016c22d045200aa014c00b055d00560898aff247a49bc582400b802a0cbc005902516fe0b2400c80d1258a024c01a802926060f041df86f503fa07fc100802d03a60172016c4e7005900a6005803516fe00a201ac09300160da400a80748017002c01a80150036024c153400b8036005416480d1006a051c0ca804300160b5413a8285007e07d2005c035002a002a021c195002a0b240688071006a0dc41ad812f008609ac005c00b054500d602582eb00c200540978095231600d40a4837d002e053c0cd84fd03a100d6049804b05d600bc1488ee70053001400a80290591005600a84c3002a000c00d826100c208540d4831300ca46fc02582eb005e09a40a4831f072a0aa401a82b3056a03c402282cf009e41dc1408089031e039437085c509b626ba027c061237e03a4025872105ca4a3c0728080802b025c00a83130006006c19780f5072a018415991690e22013c02580e904a20bac0a781c900de016200ac09700060cbc097826b04c20e5403081f91f6600540b8804b01d209442e582eb0391025e1308095807e0182044c2c11de900fe044803f2595022601f84c3012a101c8c19025098600f4044851903c2094a04ac03d0886146481280898096022400b4091807e130420784092306211c4a68581058900fe01f800700322e3a01fc091204a006426084b70986006c01e800d0016026c01f8097012900fe01f82bf017e16041d140978132025a04dc0f30906146424440998afa0cac14a82d90ba235544988dda812b0b640574091a04a006401e80d1000e0b0c15887571226180409c408986fa03a4013929d04a1020e041804b05d60a42041c01b011101e61ae8667008203c415982b5028a43ac20d807901060fac09e40898696030a03cc0cb20ed014e63188d2800318bc000404b80962b14029807903c22b0a03cc04b158a130c507803d159203a455f84b70c5e00045604053949e01e4561805300962b1401e8ac901d2130c5078abf096e18bc09b926f158101f622180071a4d01e60258ac500a60674637850b157a119c03c83db23f2110c0038e6280f3012c562850b0986283c0ce8c6f157a119c029803d1592008c0448e2e80a7012c562803d1592014c5278501157d014e0258ac5007a2b240688abf09ea3384561404b8096014c56484fb157d014e02580990d06293a025c053149e1a0c0298a4f033a4074419881901d201f420c80ab157a012c0a48a0f013e01e2025c19d00fa10640558abd1592014c527901d105e207c419881901d203dc03c8ac307f6012c55f407d80fa2b22025c04b158101f60298a4f01a203a403e819d045a1c7455f862f22d6128a03ec053149e04bc0488a0f01a247240ad807d0592000c838409180a6293c0ce901d106620640748095013e024204ac053149e0674234822d01d21c7455e80d90bb6113c1f6809181d204bc068809518422b242898abf158618bc00084e315822a9c02b874480a7067480e88331026026c0de80911132028c56186ab00a6144455f8abd0dc202ac312863f083247ec59984bf08da283c09b84a0814701840ce901d105e207c0488ab51fde11b48c084190d4a0eac234822d01d21c7422e8abf157a221406c85db089e233c9178ac107da08d204fc3ed07f62272048c0910081026e0ce80e90082024455a809b0d062b2434e850d157d026e0208091156a067452781a10132434400d80fc813313f455f40918562018201bc1a10e2e11a427f8036811304dc55f4079a306124a03bc469160a288c02c8a9b06b62ba203ac01b054d01b64148a1080c720a413e404b8c9e06b2015c06d00ee00f40b2806301f201d4038804b005603ac08281a303e20e7485f84d1104a207c1a587790f9221cc0e791850166091412886251a060984047819080db01dc0f8806d005603ac23784b9023101de0f88063009600ac075824504a201dc03c884522aa20a4088819102ba046203bc06304a20914090806d00ea01c4025810502962c3c1308165096a0642036c99100c603e4036816503e204ec01e812100ea0414469882f0f8200ac0758077032205f4173812880ef0e5c87882a9028d01b64c880f900ea01c401580eb020a0e74036809f09ca461c122825102220d2c13980e705fa0222036c075020a03e41ce802b01d61a6c4c88071009618bc46584030232091404c825080c7018c812812080c700ac07581f100c6059403a82d100ee064489d8183025204441d785dd136a01b44c8407780c6059401580eb0d3601d408282d1073645cc04840638e5a495409d404b805603ac03a810509e613e4090803d02c900ae03b809b00c6028c0b28075020a01e421388c30bd200ac1cd81910372) (ReplayFast.packedGroup 6 0x95c8c591e10026005a008c009003e002c12b832b0c32008c00280211f660042010c257065609fc1648041056a059c0104023800a006c10a825711d60b6c95a80210591007e12b801b00120a9c188858705460c3c02080ff060a011c493401d819a02bc175815e8027376c06f8c971aa90026030800906e20da41ad836f05de004c2d08245042e092c38e880c8027006c12b86dc8023006c20b400980c2006c0088257054e0a7c2cb86190afe063c00e828d05760024009897104a9007612b801b00220c5c00e829e8023095c195811f00360a9c14f8597003e0a3400880410b66049c04580c6803f095c195801b053e09e4019401d85f6006c12b8047003a0314481401d867e087a003c81b1e5900160308023000e00141ac804107821c4407882b305ae1bdc0fc841b011a0272003c023136a001c1b3801d004a008c1c3801e803b009400e81bd112a009400e802915c6043c0158abb034211a43918007004600b47e880b305d2043c2348001136a0104164805706ce1c4402c81f9156500b600e8029000e04dc569402b804644ec0304029800e0094014801d037a02e40a78717041a008c0af907d026e20c43ba8fcd0336060c0f281c88053001c012820d00460074017806105d20d9c89d802909fe11a403f8065154a0d6402083c101e21c4415981f90dee237c164402980c244ec0178367156e20b40d0839b00aa2b3a012d0250047018401f80230096007401782eb00b5008e025801d005e018417580d10106015c02f8ee70422103c27680e2803b1a0c011804b003a001c012804b000600a4175815f1bae09041a14029809600f4175814e804700741a58007007a08341c7836d06b21ba41b3801f0046053c56e8acf155e068c09b85cb040a02c4135862501ae4a3c371800080470db437483590696008c234828924ee0722011c36d06ce0d641a58059155600e40e4401f94ae01a402c8a4a803b00740d582eb003d007600e9303000e012c175815f1bae01840be8342803f4c0c025401d807a001c52b814b159e04dc014930308ad001e00e8a1904a2008c4fe802b000e44ec506802d08d201fc50e83ab003e0d9c1c782a1142e284c5058c570d4a194450a88cf00d9008e1c38250803f26d4128401da04a094200ac6e103c603ca003cb7f00560ba4000c061000e496c0898007096e0074003803d160e14cc57f801514c200ec29d81e1160a00045804015803a001c00f803d160e05d4280803514460054580850b18de2bec2338e2f00fa0f6c0114015803a001c01e8b070a02007c2608014806b130c003401f803a001c03d8113025e0074003813712462982003c01f00c200d402283770086034400e801f006a1aec01b804500c2010c05d8ae906e2001c0ba84690166298427f8cdd10621dd40278a2303ea055c089929b0472067c033404f806a007c03084cb0089010e9658060806b007c00e803500a62c1a01ac06106ee007c02e8034803f018400e8b03003e010415c8369148e09840fe801b1462010a00ec01d00d600d4037804f00e1007600e83b909860912037c01d0772091200ec3b900de007401e8308803b01ac0b9801d05d605b2038c3b9046101be0358173003a0ee411882eb044e01ac092835302264a74317818503c2063434d84f508060e6411b81e8806b2c5403b8034803b007401a406780ce084a035c2eb029601840bb84c102da00dc1bf84c5097a00ac089812b019220cc40c87b7017606041a6810880a701841b18093010100de00f8309006a01c400f833901121a74030805308d20bac486890f14c20e6c01b84ff19ba288c417883106f609843e0877510be023c312903680a7007c0448175030a014c0158dd70225014e2658060806b01bc042401f8112007c5bf8053145600d40358097144d00d6030802b0982467482d8a27043600d44ff4053807a330c513822500d5007e00f808700a6025c58b408782e60254035c05d003a021200fc06b012e0184043801f0132299200fc095008a025c0448b150736068438b869d00c24b2c1308147019e0aa400f838b15da05543e240958e62025204cc3770089025692a8060811302940448af9012a01bc57b8097a4b6018204ac08915f200f457b8093809e0072044c9b5014902160228b188103052c03bc217003a42c4030401d8102018400e9253160900760428081003a017451180770d062984089813700510216040801d00c20d2c341925314c2288c149853d2596069441880b315e61dd40d0808509fa044a042d29b02250206175801c809f013c030836f0109013e03781130c4a0184341805d003a020427e82eb097e2bfc327804f04b9021600592f881031a0c0d7406f80ba0114184405d808a014c02e8b7f14550176030836900c20074022805308d24a2c578806f00c1014e9298060803b0494022817700c2494c0ba8683030a088c38e806125960984059801d03d202840c08651069e044c4698053106616840aa9057005500761cb81a1003a044a022c045024a02240ba805d00560d4c907807103090176022806100ba0614068808480bb01140928081011205d402e839d022618bc3008892811302245bf802a81131c64038818500c202040fb883304c249549658155037e1bdc067821f03010206111822f005a06141b28174808b0114038cb2d00c101ae69b8060808b))) (q (q (ReplayFast.packedGroup 4 0x12dc00e8483000d00b6773802b80060062014c0f3020e001a000c0630001009601f80008047077c000402180f2000200fc2e50001001e00385d0803b0b2c13d4019800e3fb200ac0071c8d00460038e5a801f0da41b58004800f002c007800704ae0c82007c34b001e001c12b80050592010406882a906d6012c3928019063a09041be8011002a0d0a00cc2570592001c0798625001e00141b9836706d6012c1ae80d1069609041be82eb068608840e483970ca20e9a008c04b004e0df43e18342801f002c00782570036001c0608326801f47e4008801900620034008801b001e360414a8e81009a095c2be862c801f002c00d82570022003c95c878f0fce1bf400880b480332e2c008c01904ae103c00d8fa1054500265bf8004800f001c00c8b4c800f00240088007000a007c187831106d6012c0028091020e102400e401f8022095c0094007803e0c440048011052a102416582570afa096c3c3879323f202d4003401f8022002400d8257053e09dc00f86190afe2eac0c7401f84ae0cac12b800900360a7c13a80328027002c006832a8023007c00281730012006c12b800b001e069c3c7875100220d741b58311033201048c5801305aa4784028804900e6355400b4013803e0014008836b0622006c1ae800b034e1e1c3c980090596) (ReplayFast.packedGroup 2 0x1c012801d098e129400080150fe60042001c009081e003400180050052005a004c01b0056010401080090031008609992ca8033006400d92d3005d00660168019069602a41308074803300840028261003100860169057009603a417582cf0042008c01384c30336053c1c2815e806309840024025804a)) (q (ReplayFast.packedGroup 1 0x60008009029a000c13080bf25e602a400f40038002004c0044001801e002c0018009081201042d985ad0b6a0a5414d800d081e0dbc1ad80f3117a) (ReplayFast.packedGroup 0 0x6c00080310005))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27954 : (runProg 6 (evenMask 217) (s27954,get4 s27954 0) p27954).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H4_R1_H1_R1_H1_R1.H3 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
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
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z733 := (m.upC 14 0 [12, 30] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z745 := (m.upC 14 1 [15, 30] (by decide))
  have Z746 := (m.upC 14 1 [15, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z749 := (m.upC 14 1 [12, 30] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1261 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2528 := (m.upC 48 1 [49, 32] (by decide))
  have Z2529 := (m.upC 48 1 [49, 16] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2532 := (m.upC 48 1 [50, 32] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [52, 32] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2538 := (m.upC 48 1 [56, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2979 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2982 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3191 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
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
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3906 := (m.poolC true [19] [16, 32] 0 1 (by decide))
  have Z3914 := (m.poolC true [22] [16, 32] 0 1 (by decide))
  have Z3922 := (m.poolC true [26] [16, 32] 0 1 (by decide))
  have Z3926 := (m.poolC true [28] [16, 32] 0 1 (by decide))
  have Z3930 := (m.poolC true [31] [16, 32] 0 1 (by decide))
  have Z3946 := (m.poolC true [41] [16, 32] 0 1 (by decide))
  have Z3950 := (m.poolC true [42] [16, 32] 0 1 (by decide))
  have Z3958 := (m.poolC true [47] [16, 32] 0 1 (by decide))
  have Z3970 := (m.poolC true [61] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3983 := (m.poolC true [7, 19] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4129 := (m.poolC true [13, 22] [16] 0 0 (by decide))
  have Z4131 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4325 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4327 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5931 := (m.poolC false [40] [30, 46] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6324 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6443 := (m.poolC false [24, 53] [46] 0 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6502 := (m.poolC false [29, 36] [30] 1 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6508 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6511 := (m.poolC false [29, 40] [46] 0 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6525 := (m.poolC false [29, 53] [30] 0 0 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 39] [30] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6557 := (m.poolC false [33, 51] [30] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6646 := (m.poolC false [39, 53] [30] 1 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6669 := (m.poolC false [40, 57] [30] 0 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [24, 29, 40] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 39, 40] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h20 h24 h56 h86 h88 h90 h94 h100 h102 h104 h106 h108 h118
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u26 := (R u90 Z1288 90)
  have u36 := (R u100 Z1818 100)
  have u38 := (R u102 Z1924 102)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u120 := (R u56 Z2859 56)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s27954 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3683,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u79 Z744 79),Z4909,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u100 Z1799 100),Z6130,(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R u56 (R u24 Z2875 24) 56),Z7112,(R u56 (R u24 Z2875 24) 56),(R u56 (R u24 Z2875 24) 56)⟩⟩,⟨⟨Z179,Z3881,Z179,Z179⟩,⟨Z962,Z5168,Z962,Z962⟩,⟨(R Z2131 u106 106),(R Z6424 u104 104),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u108 Z3107 108),(R Z7360 u118 118),(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨(R u24 Z372 24),(R Z4236 u20 20),(R u24 Z372 24),(R u24 Z372 24)⟩,⟨(R u90 Z1267 90),Z5459,(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨Z2367,(R Z6604 u104 104),Z2367,Z2367⟩,⟨(R u127 Z3254 127),(R (R Z7695 u94 94) u118 118),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R Z590 u44 44),Z4738,(R Z590 u44 44),(R Z590 u44 44)⟩,⟨Z1452,Z5853,Z1452,Z1452⟩,⟨(R u113 Z2571 113),(R Z6846 u118 118),(R u113 Z2571 113),(R u113 Z2571 113)⟩,⟨Z3464,(R Z7822 u104 104),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3735,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u15 Z761 15),Z4954,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R Z1893 u38 38),Z6186,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u113 Z2958 113),Z7139,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u1 Z213 1),(R Z3983 u20 20),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R Z1018 u88 88),(R Z5220 u20 20),(R Z1018 u88 88),(R Z1018 u88 88)⟩,⟨(R Z2159 u44 44),Z6490,(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R u63 Z3138 63),(R Z7488 u118 118),(R u63 Z3138 63),(R u63 Z3138 63)⟩⟩,⟨⟨(R u65 Z441 65),Z4424,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R (R u90 Z1335 90) u94 94),(R Z5601 u106 106),(R (R u90 Z1335 90) u94 94),(R (R u90 Z1335 90) u94 94)⟩,⟨Z2401,(R Z6652 u104 104),Z2401,Z2401⟩,⟨(R u63 Z3271 63),(R (R Z7728 u94 94) u118 118),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u15 Z621 15),Z4763,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R (R Z1522 u22 22) u26 26),Z5982,(R (R Z1522 u22 22) u26 26),(R (R Z1522 u22 22) u26 26)⟩,⟨Z2647,(R Z6960 u94 94),Z2647,Z2647⟩,Z3525⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3769,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u79 Z793 79),(R Z5041 u106 106),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R (R u102 Z1975 102) u118 118),Z6222,(R (R u102 Z1975 102) u118 118),(R (R u102 Z1975 102) u118 118)⟩,⟨(R u90 Z3004 90),(R Z7170 u118 118),(R u90 Z3004 90),(R u90 Z3004 90)⟩⟩,⟨⟨(R (R Z273 u22 22) u38 38),Z4072,(R (R Z273 u22 22) u38 38),(R (R Z273 u22 22) u38 38)⟩,⟨(R (R (R u86 Z1123 86) u88 88) u94 94),(R Z5262 u20 20),(R (R (R u86 Z1123 86) u88 88) u94 94),(R (R (R u86 Z1123 86) u88 88) u94 94)⟩,⟨(R u108 (R u100 Z2285 100) 108),(R Z6530 u94 94),(R u108 (R u100 Z2285 100) 108),(R u108 (R u100 Z2285 100) 108)⟩,⟨Z3186,(R Z7617 u104 104),Z3186,Z3186⟩⟩,⟨⟨(R Z485 u26 26),Z4524,(R Z485 u26 26),(R Z485 u26 26)⟩,⟨Z1388,Z5701,Z1388,Z1388⟩,⟨(R u108 Z2493 108),(R Z6710 u118 118),(R u108 Z2493 108),(R u108 Z2493 108)⟩,⟨Z3325,(R (R Z7752 u104 104) u118 118),Z3325,Z3325⟩⟩,⟨⟨Z683,Z4802,Z683,Z683⟩,⟨(R (R Z1654 u88 88) u94 94),(R Z6024 u118 118),(R (R Z1654 u88 88) u94 94),(R (R Z1654 u88 88) u94 94)⟩,⟨(R u49 Z2712 49),(R Z7019 u104 104),(R u49 Z2712 49),(R u49 Z2712 49)⟩,Z3589⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3848,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u90 (R u86 Z901 86) 90),Z5091,(R u90 (R u86 Z901 86) 90),(R u90 (R u86 Z901 86) 90)⟩,⟨Z2029,(R Z6308 u94 94),Z2029,Z2029⟩,⟨(R u127 Z3057 127),(R Z7272 u104 104),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u79 Z334 79),Z4144,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R Z1180 u88 88),(R Z5308 u20 20),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2339,(R Z6562 u118 118),Z2339,Z2339⟩,⟨(R (R Z3228 u94 94) u118 118),Z7646,(R (R Z3228 u94 94) u118 118),(R (R Z3228 u94 94) u118 118)⟩⟩,⟨⟨(R u79 Z539 79),(R Z4672 u106 106),(R u79 Z539 79),(R u79 Z539 79)⟩,⟨Z1425,(R Z5819 u106 106),Z1425,Z1425⟩,⟨(R u113 Z2535 113),Z6758,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3395,(R (R Z7780 u104 104) u118 118),Z3395,Z3395⟩⟩,⟨⟨(R Z720 u94 94),Z4857,(R Z720 u94 94),(R Z720 u94 94)⟩,⟨(R (R Z1735 u36 36) u38 38),(R Z6075 u104 104),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R u63 Z2823 63),Z7074,(R u63 Z2823 63),(R u63 Z2823 63)⟩,Z3633⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3691,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u79 Z748 79),(R Z4922 u20 20),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u108 (R u100 Z1852 100) 108),(R Z6142 u104 104),(R u108 (R u100 Z1852 100) 108),(R u108 (R u100 Z1852 100) 108)⟩,⟨(R u49 Z2920 49),(R (R Z7121 u94 94) u104 104),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u100 Z183 100),Z3886,(R u100 Z183 100),(R u100 Z183 100)⟩,⟨Z966,(R Z5177 u106 106),Z966,Z966⟩,⟨Z2141,Z6448,Z2141,Z2141⟩,⟨Z3112,Z7413,Z3112,Z3112⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),Z4320,(R (R Z402 u88 88) u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨Z1280,(R Z5490 u106 106),Z1280,Z1280⟩,⟨(R Z2373 u38 38),Z6628,(R Z2373 u38 38),(R Z2373 u38 38)⟩,⟨(R u127 Z3258 127),(R Z7702 u94 94),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u108 Z595 108),(R Z4744 u106 106),(R u108 Z595 108),(R u108 Z595 108)⟩,⟨Z1470,Z5859,Z1470,Z1470⟩,⟨(R u49 Z2597 49),(R Z6863 u104 104),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3489,(R (R Z7830 u104 104) u118 118),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3745,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u15 Z765 15),Z4964,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u102 Z1900 102),Z6196,(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨Z2968,Z7146,Z2968,Z2968⟩⟩,⟨⟨(R u65 Z227 65),Z4004,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1023,(R Z5239 u20 20),Z1023,Z1023⟩,⟨(R Z2211 u44 44),(R Z6496 u94 94),(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨(R u127 Z3152 127),(R Z7582 u94 94),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u65 Z450 65),Z4448,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R (R u90 Z1339 90) u94 94),(R Z5636 u106 106),(R (R u90 Z1339 90) u94 94),(R (R u90 Z1339 90) u94 94)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6667 u118 118),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3291 127),Z7735,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u79 Z645 79),(R Z4771 u20 20),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5992,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u100 Z2681 100),(R Z6982 u94 94),(R u100 Z2681 100),(R u100 Z2681 100)⟩,Z3553⟩⟩,⟨⟨⟨Z88,Z3799,Z88,Z88⟩,⟨(R u49 (R u1 Z827 1) 49),(R Z5058 u20 20),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1989,Z6230,Z1989,Z1989⟩,⟨Z3018,(R Z7227 u94 94),Z3018,Z3018⟩⟩,⟨⟨(R u102 Z288 102),(R Z4096 u106 106),(R u102 Z288 102),(R u102 Z288 102)⟩,⟨(R (R (R (R u86 Z1128 86) u88 88) u94 94) u118 118),(R Z5267 u20 20),(R (R (R (R u86 Z1128 86) u88 88) u94 94) u118 118),(R (R (R (R u86 Z1128 86) u88 88) u94 94) u118 118)⟩,⟨Z2295,Z6538,Z2295,Z2295⟩,⟨Z3196,(R Z7628 u118 118),Z3196,Z3196⟩⟩,⟨⟨(R u90 Z497 90),Z4540,(R u90 Z497 90),(R u90 Z497 90)⟩,⟨Z1393,Z5728,Z1393,Z1393⟩,⟨(R u49 Z2514 49),Z6721,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3351,(R Z7757 u118 118),Z3351,Z3351⟩⟩,⟨⟨Z691,Z4809,Z691,Z691⟩,⟨Z1659,Z6032,Z1659,Z1659⟩,⟨(R u113 Z2739 113),Z7043,(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3596⟩⟩,⟨⟨⟨Z146,Z3861,Z146,Z146⟩,⟨(R u90 (R u86 Z908 86) 90),Z5115,(R u90 (R u86 Z908 86) 90),(R u90 (R u86 Z908 86) 90)⟩,⟨(R u56 Z2050 56),(R Z6324 u104 104),(R u56 Z2050 56),(R u56 Z2050 56)⟩,⟨Z3068,(R Z7277 u104 104),Z3068,Z3068⟩⟩,⟨⟨(R u79 Z343 79),Z4168,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R u56 (R u24 Z1192 24) 56),Z5432,(R u56 (R u24 Z1192 24) 56),(R u56 (R u24 Z1192 24) 56)⟩,⟨Z2345,Z6568,Z2345,Z2345⟩,⟨(R u63 Z3235 63),(R (R Z7671 u104 104) u118 118),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u79 Z551 79),Z4692,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u90 Z1431 90),Z5826,(R u90 Z1431 90),(R u90 Z1431 90)⟩,⟨Z2541,(R Z6816 u118 118),Z2541,Z2541⟩,⟨Z3432,(R Z7797 u104 104),Z3432,Z3432⟩⟩,⟨⟨(R u15 Z727 15),Z4879,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u102 (R u100 Z1751 100) 102),Z6080,(R u102 (R u100 Z1751 100) 102),(R u102 (R u100 Z1751 100) 102)⟩,⟨(R u127 Z2849 127),Z7081,(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3641⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3708,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u79 Z752 79),(R Z4929 u20 20),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u108 (R u100 Z1859 100) 108),Z6155,(R u108 (R u100 Z1859 100) 108),(R u108 (R u100 Z1859 100) 108)⟩,⟨(R u49 Z2932 49),Z7129,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u100 Z187 100),Z3926,(R u100 Z187 100),(R u100 Z187 100)⟩,⟨Z999,Z5186,Z999,Z999⟩,⟨Z2145,Z6460,Z2145,Z2145⟩,⟨(R u108 Z3117 108),(R (R Z7442 u94 94) u118 118),(R u108 Z3117 108),(R u108 Z3117 108)⟩⟩,⟨⟨Z406,Z4328,Z406,Z406⟩,⟨(R u90 Z1318 90),Z5499,(R u90 Z1318 90),(R u90 Z1318 90)⟩,⟨(R u102 Z2382 102),(R Z6640 u104 104),(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨(R u127 Z3263 127),(R (R Z7710 u94 94) u118 118),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u108 Z604 108),Z4749,(R u108 Z604 108),(R u108 Z604 108)⟩,⟨(R Z1495 u94 94),Z5931,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u113 Z2621 113),(R Z6868 u104 104),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3496,(R Z7840 u118 118),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3759,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u79 Z785 79),(R Z4995 u106 106),(R u79 Z785 79),(R u79 Z785 79)⟩,⟨(R u102 Z1955 102),Z6203,(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨Z2979,(R Z7155 u104 104),Z2979,Z2979⟩⟩,⟨⟨(R u65 Z239 65),Z4028,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u86 Z1051 86),(R Z5245 u20 20),(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨(R u108 Z2219 108),(R Z6510 u94 94),(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨(R u127 Z3163 127),(R Z7595 u118 118),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z460,Z4468,Z460,Z460⟩,⟨Z1344,Z5655,Z1344,Z1344⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6672,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3297 127),(R Z7741 u104 104),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨(R u79 Z656 79),(R (R Z4777 u20 20) u106 106),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z6003 u104 104),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨Z2688,(R Z6991 u94 94),Z2688,Z2688⟩,Z3560⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3814,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u113 (R u65 Z853 65) 113),(R (R Z5066 u20 20) u106 106),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z2015,Z6280,Z2015,Z2015⟩,⟨(R u63 Z3025 63),(R Z7250 u104 104),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u102 (R u86 Z293 86) 102),Z4108,(R u102 (R u86 Z293 86) 102),(R u102 (R u86 Z293 86) 102)⟩,⟨Z1142,(R (R Z5296 u20 20) u106 106),Z1142,Z1142⟩,⟨Z2317,(R Z6543 u104 104),Z2317,Z2317⟩,⟨Z3201,(R Z7634 u94 94),Z3201,Z3201⟩⟩,⟨⟨Z512,Z4628,Z512,Z512⟩,⟨Z1404,(R Z5734 u106 106),Z1404,Z1404⟩,⟨(R u113 Z2526 113),Z6738,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3357,Z7765,Z3357,Z3357⟩⟩,⟨⟨Z702,Z4836,Z702,Z702⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6040,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u56 Z2764 56),Z7055,(R u56 Z2764 56),(R u56 Z2764 56)⟩,Z3604⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z3868,(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨(R Z941 u20 20),Z5134,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z2089,(R Z6342 u118 118),Z2089,Z2089⟩,⟨(R Z3092 u44 44),(R Z7288 u118 118),(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨Z353,Z4188,Z353,Z353⟩,⟨Z1248,Z5442,Z1248,Z1248⟩,⟨Z2351,Z6580,Z2351,Z2351⟩,⟨(R u63 Z3242 63),Z7684,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨Z562,Z4714,Z562,Z562⟩,⟨(R u90 Z1435 90),Z5831,(R u90 Z1435 90),(R u90 Z1435 90)⟩,⟨(R u49 Z2545 49),(R (R Z6832 u94 94) u104 104),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3439,Z7804,Z3439,Z3439⟩⟩,⟨⟨(R u15 Z732 15),(R Z4885 u106 106),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1783,Z6098,Z1783,Z1783⟩,⟨(R u56 Z2860 56),Z7101,(R u56 Z2860 56),(R u56 Z2860 56)⟩,Z3647⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3719,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u79 Z757 79),(R Z4933 u20 20),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1871,Z6174,Z1871,Z1871⟩,⟨(R u113 Z2947 113),Z7134,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u1 Z200 1),Z3958,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1010,(R Z5210 u20 20),Z1010,Z1010⟩,⟨Z2155,Z6472,Z2155,Z2155⟩,⟨(R u63 Z3126 63),(R Z7470 u104 104),(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R u1 Z426 1),Z4352,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u90 Z1328 90),Z5508,(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨(R u102 Z2389 102),(R (R Z6646 u104 104) u118 118),(R u102 Z2389 102),(R u102 Z2389 102)⟩,⟨(R u63 Z3267 63),(R (R (R Z7716 u94 94) u104 104) u118 118),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u108 Z610 108),Z4756,(R u108 Z610 108),(R u108 Z610 108)⟩,⟨Z1504,Z5960,Z1504,Z1504⟩,⟨(R u113 Z2633 113),(R Z6883 u118 118),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3505,Z7850,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3763,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u79 Z789 79),Z5011,(R u79 Z789 79),(R u79 Z789 79)⟩,⟨(R (R (R u102 Z1971 102) u104 104) u118 118),(R Z6208 u104 104),(R (R (R u102 Z1971 102) u104 104) u118 118),(R (R (R u102 Z1971 102) u104 104) u118 118)⟩,⟨(R Z2989 u26 26),Z7160,(R Z2989 u26 26),(R Z2989 u26 26)⟩⟩,⟨⟨(R Z269 u38 38),Z4048,(R Z269 u38 38),(R Z269 u38 38)⟩,⟨(R u86 Z1058 86),(R Z5256 u20 20),(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨(R u108 Z2274 108),(R (R Z6525 u94 94) u118 118),(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨Z3175,Z7609,Z3175,Z3175⟩⟩,⟨⟨(R Z480 u26 26),Z4492,(R Z480 u26 26),(R Z480 u26 26)⟩,⟨Z1366,(R Z5692 u106 106),Z1366,Z1366⟩,⟨(R Z2477 u44 44),Z6700,(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨Z3318,Z7747,Z3318,Z3318⟩⟩,⟨⟨(R u79 Z660 79),(R Z4782 u20 20),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1606,Z6015,Z1606,Z1606⟩,⟨Z2700,(R Z7002 u104 104),Z2700,Z2700⟩,Z3578⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3830,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R (R (R Z885 u20 20) u22 22) u26 26),(R Z5071 u20 20),(R (R (R Z885 u20 20) u22 22) u26 26),(R (R (R Z885 u20 20) u22 22) u26 26)⟩,⟨(R Z2024 u104 104),Z6298,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u127 Z3045 127),Z7256,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u15 Z309 15),Z4129,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1171,(R Z5301 u20 20),Z1171,Z1171⟩,⟨Z2327,Z6556,Z2327,Z2327⟩,⟨(R Z3224 u118 118),(R Z7639 u94 94),(R Z3224 u118 118),(R Z3224 u118 118)⟩⟩,⟨⟨(R u15 Z519 15),(R Z4652 u106 106),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R u90 Z1421 90),Z5743,(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨(R u113 Z2530 113),Z6747,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3375,Z7770,Z3375,Z3375⟩⟩,⟨⟨Z710,(R Z4852 u106 106),Z710,Z710⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6063,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u63 (R u56 Z2811 56) 63),(R Z7066 u118 118),(R u63 (R u56 Z2811 56) 63),(R u63 (R u56 Z2811 56) 63)⟩,Z3618⟩⟩,⟨⟨⟨(R u100 Z174 100),Z3876,(R u100 Z174 100),(R u100 Z174 100)⟩,⟨Z951,(R Z5141 u106 106),Z951,Z951⟩,⟨Z2121,Z6348,Z2121,Z2121⟩,⟨(R Z3097 u44 44),(R Z7344 u94 94),(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨(R u24 Z365 24),(R Z4212 u20 20),(R u24 Z365 24),(R u24 Z365 24)⟩,⟨Z1261,Z5452,Z1261,Z1261⟩,⟨Z2358,(R Z6595 u118 118),Z2358,Z2358⟩,⟨(R u127 Z3250 127),(R (R Z7690 u94 94) u104 104),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z576,Z4732,Z576,Z576⟩,⟨Z1439,(R Z5839 u106 106),Z1439,Z1439⟩,⟨(R u49 Z2549 49),(R Z6838 u94 94),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3458,(R Z7815 u118 118),Z3458,Z3458⟩⟩,⟨⟨(R u15 Z737 15),Z4897,(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R Z1789 u36 36),Z6110,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u56 Z2871 56),(R Z7107 u94 94),(R u56 Z2871 56),(R u56 Z2871 56)⟩,Z3663⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3684,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u79 Z745 79),Z4910,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1808,Z6132,Z1808,Z1808⟩,⟨(R u56 (R u24 Z2878 24) 56),Z7115,(R u56 (R u24 Z2878 24) 56),(R u56 (R u24 Z2878 24) 56)⟩⟩,⟨⟨(R u100 Z180 100),Z3882,(R u100 Z180 100),(R u100 Z180 100)⟩,⟨Z963,(R Z5173 u106 106),Z963,Z963⟩,⟨(R Z2133 u106 106),Z6428,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨Z3108,Z7361,Z3108,Z3108⟩⟩,⟨⟨Z375,(R Z4240 u20 20),Z375,Z375⟩,⟨(R u90 Z1268 90),Z5460,(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨(R Z2369 u38 38),Z6619,(R Z2369 u38 38),(R Z2369 u38 38)⟩,⟨(R u127 Z3255 127),(R Z7696 u94 94),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R Z591 u44 44),Z4739,(R Z591 u44 44),(R Z591 u44 44)⟩,⟨Z1454,Z5855,Z1454,Z1454⟩,⟨(R u113 Z2575 113),Z6847,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3465,(R Z7827 u104 104),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3739,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u15 Z762 15),Z4955,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R Z1894 u38 38),Z6188,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨Z2961,(R Z7143 u118 118),Z2961,Z2961⟩⟩,⟨⟨(R u65 Z221 65),(R Z3984 u20 20),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z1019 u88 88),(R Z5221 u20 20),(R Z1019 u88 88),(R Z1019 u88 88)⟩,⟨(R Z2162 u44 44),Z6492,(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨(R u63 Z3139 63),(R Z7567 u94 94),(R u63 Z3139 63),(R u63 Z3139 63)⟩⟩,⟨⟨(R u65 Z446 65),Z4428,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R (R u90 Z1336 90) u94 94),Z5604,(R (R u90 Z1336 90) u94 94),(R (R u90 Z1336 90) u94 94)⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6659,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u63 (R u56 Z3272 56) 63),(R (R Z7730 u94 94) u118 118),(R u63 (R u56 Z3272 56) 63),(R u63 (R u56 Z3272 56) 63)⟩⟩,⟨⟨(R u15 Z622 15),Z4764,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R (R Z1525 u22 22) u26 26),Z5984,(R (R Z1525 u22 22) u26 26),(R (R Z1525 u22 22) u26 26)⟩,⟨(R u56 Z2652 56),(R Z6964 u104 104),(R u56 Z2652 56),(R u56 Z2652 56)⟩,Z3536⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3773,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u79 Z794 79),Z5042,(R u79 Z794 79),(R u79 Z794 79)⟩,⟨(R (R (R u102 Z1976 102) u104 104) u118 118),(R Z6226 u118 118),(R (R (R u102 Z1976 102) u104 104) u118 118),(R (R (R u102 Z1976 102) u104 104) u118 118)⟩,⟨(R u90 Z3006 90),Z7171,(R u90 Z3006 90),(R u90 Z3006 90)⟩⟩,⟨⟨(R u86 Z281 86),Z4076,(R u86 Z281 86),(R u86 Z281 86)⟩,⟨(R (R (R (R u86 Z1124 86) u88 88) u94 94) u118 118),(R Z5263 u20 20),(R (R (R (R u86 Z1124 86) u88 88) u94 94) u118 118),(R (R (R (R u86 Z1124 86) u88 88) u94 94) u118 118)⟩,⟨(R u108 (R u100 Z2286 100) 108),(R Z6532 u94 94),(R u108 (R u100 Z2286 100) 108),(R u108 (R u100 Z2286 100) 108)⟩,⟨Z3191,(R Z7621 u118 118),Z3191,Z3191⟩⟩,⟨⟨(R u90 Z488 90),(R Z4528 u106 106),(R u90 Z488 90),(R u90 Z488 90)⟩,⟨Z1389,Z5704,Z1389,Z1389⟩,⟨(R u108 Z2499 108),(R Z6711 u118 118),(R u108 Z2499 108),(R u108 Z2499 108)⟩,⟨Z3327,(R Z7753 u104 104),Z3327,Z3327⟩⟩,⟨⟨Z688,(R Z4806 u106 106),Z688,Z688⟩,⟨(R Z1655 u94 94),Z6028,(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R u49 Z2717 49),(R (R Z7020 u104 104) u118 118),(R u49 Z2717 49),(R u49 Z2717 49)⟩,Z3591⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3854,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u90 Z904 90),(R Z5095 u106 106),(R u90 Z904 90),(R u90 Z904 90)⟩,⟨(R u56 Z2038 56),Z6310,(R u56 Z2038 56),(R u56 Z2038 56)⟩,⟨(R u127 Z3061 127),(R Z7274 u104 104),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u79 Z335 79),Z4148,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1181,(R Z5309 u20 20),Z1181,Z1181⟩,⟨Z2342,(R Z6563 u118 118),Z2342,Z2342⟩,⟨(R (R Z3229 u94 94) u118 118),Z7651,(R (R Z3229 u94 94) u118 118),(R (R Z3229 u94 94) u118 118)⟩⟩,⟨⟨(R u79 Z543 79),Z4676,(R u79 Z543 79),(R u79 Z543 79)⟩,⟨Z1426,(R Z5822 u106 106),Z1426,Z1426⟩,⟨(R u113 Z2537 113),(R Z6762 u118 118),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3417,(R Z7781 u104 104),Z3417,Z3417⟩⟩,⟨⟨(R Z721 u94 94),Z4858,(R Z721 u94 94),(R Z721 u94 94)⟩,⟨(R Z1736 u36 36),(R Z6076 u104 104),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u63 Z2826 63),(R Z7075 u104 104),(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3635⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3697,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u79 Z749 79),(R Z4924 u20 20),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u108 (R u100 Z1853 100) 108),(R Z6143 u104 104),(R u108 (R u100 Z1853 100) 108),(R u108 (R u100 Z1853 100) 108)⟩,⟨(R u49 Z2921 49),(R (R Z7126 u94 94) u118 118),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨Z184,(R Z3906 u20 20),Z184,Z184⟩,⟨Z967,Z5178,Z967,Z967⟩,⟨Z2142,(R Z6450 u94 94),Z2142,Z2142⟩,⟨(R u108 Z3113 108),Z7417,(R u108 Z3113 108),(R u108 Z3113 108)⟩⟩,⟨⟨(R (R Z403 u88 88) u104 104),Z4324,(R (R Z403 u88 88) u104 104),(R (R Z403 u88 88) u104 104)⟩,⟨Z1287,(R Z5492 u106 106),Z1287,Z1287⟩,⟨(R u102 Z2376 102),(R Z6631 u104 104),(R u102 Z2376 102),(R u102 Z2376 102)⟩,⟨(R u127 Z3259 127),(R (R Z7703 u94 94) u118 118),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u108 Z601 108),Z4745,(R u108 Z601 108),(R u108 Z601 108)⟩,⟨Z1471,Z5864,Z1471,Z1471⟩,⟨(R u49 Z2598 49),(R Z6865 u104 104),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3491,(R Z7831 u104 104),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3746,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u15 Z766 15),Z4965,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u102 Z1901 102),Z6198,(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨Z2971,Z7151,Z2971,Z2971⟩⟩,⟨⟨(R u65 Z232 65),Z4008,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1045 u22 22),(R (R Z5240 u20 20) u106 106),(R Z1045 u22 22),(R Z1045 u22 22)⟩,⟨(R Z2212 u44 44),(R Z6502 u94 94),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u127 Z3153 127),(R (R Z7586 u94 94) u118 118),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u65 Z452 65),Z4452,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R (R u90 Z1340 90) u94 94),(R Z5637 u106 106),(R (R u90 Z1340 90) u94 94),(R (R u90 Z1340 90) u94 94)⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z6668 u118 118),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u127 Z3293 127),Z7737,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R u79 Z646 79),(R Z4772 u20 20),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5995,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2682,(R (R Z6985 u94 94) u104 104),Z2682,Z2682⟩,Z3555⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3800,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u49 (R u1 Z830 1) 49),(R Z5060 u20 20),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1990,Z6232,Z1990,Z1990⟩,⟨(R u63 Z3019 63),(R (R Z7241 u94 94) u104 104),(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R u102 (R u86 Z289 86) 102),Z4098,(R u102 (R u86 Z289 86) 102),(R u102 (R u86 Z289 86) 102)⟩,⟨Z1129,(R Z5288 u20 20),Z1129,Z1129⟩,⟨Z2300,Z6540,Z2300,Z2300⟩,⟨Z3197,(R Z7630 u118 118),Z3197,Z3197⟩⟩,⟨⟨(R u90 Z499 90),Z4548,(R u90 Z499 90),(R u90 Z499 90)⟩,⟨Z1394,Z5730,Z1394,Z1394⟩,⟨(R u49 Z2518 49),Z6731,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3352,Z7758,Z3352,Z3352⟩⟩,⟨⟨Z693,Z4811,Z693,Z693⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6034,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2743 113),(R Z7046 u104 104),(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3598⟩⟩,⟨⟨⟨Z152,Z3863,Z152,Z152⟩,⟨Z917,(R Z5120 u106 106),Z917,Z917⟩,⟨(R (R Z2052 u36 36) u38 38),Z6326,(R (R Z2052 u36 36) u38 38),(R (R Z2052 u36 36) u38 38)⟩,⟨Z3071,(R Z7281 u118 118),Z3071,Z3071⟩⟩,⟨⟨(R u79 Z344 79),Z4172,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R u56 (R u24 Z1202 24) 56),(R Z5436 u106 106),(R u56 (R u24 Z1202 24) 56),(R u56 (R u24 Z1202 24) 56)⟩,⟨Z2347,Z6572,Z2347,Z2347⟩,⟨(R u63 Z3237 63),Z7677,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u79 Z555 79),Z4694,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u90 Z1432 90),Z5827,(R u90 Z1432 90),(R u90 Z1432 90)⟩,⟨(R u49 Z2542 49),Z6817,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3433,(R Z7800 u104 104),Z3433,Z3433⟩⟩,⟨⟨(R u15 Z728 15),Z4881,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u100 Z1754 100),(R Z6094 u118 118),(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨(R u127 Z2850 127),Z7097,(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3642⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3710,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u79 Z753 79),(R (R Z4930 u20 20) u106 106),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u100 Z1860 100),Z6159,(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨(R u113 Z2940 113),(R Z7130 u104 104),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨Z188,Z3930,Z188,Z188⟩,⟨Z1000,Z5189,Z1000,Z1000⟩,⟨Z2146,(R Z6466 u104 104),Z2146,Z2146⟩,⟨Z3119,(R Z7446 u104 104),Z3119,Z3119⟩⟩,⟨⟨(R u1 Z411 1),Z4340,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u90 Z1322 90),Z5502,(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨(R u102 Z2383 102),(R Z6642 u104 104),(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨Z3264,(R (R Z7712 u94 94) u104 104),Z3264,Z3264⟩⟩,⟨⟨(R u108 Z606 108),Z4750,(R u108 Z606 108),(R u108 Z606 108)⟩,⟨(R Z1496 u94 94),Z5956,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u113 Z2622 113),Z6873,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3498,Z7841,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3760,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u79 Z786 79),Z5001,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u102 Z1957 102),Z6204,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨Z2982,(R (R Z7156 u104 104) u118 118),Z2982,Z2982⟩⟩,⟨⟨Z247,Z4032,Z247,Z247⟩,⟨(R u86 Z1052 86),(R Z5246 u20 20),(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨(R u108 Z2224 108),(R Z6511 u94 94),(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨(R u127 Z3164 127),Z7596,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z466,Z4472,Z466,Z466⟩,⟨Z1345,(R Z5656 u106 106),Z1345,Z1345⟩,⟨Z2454,Z6691,Z2454,Z2454⟩,⟨(R u127 Z3300 127),Z7742,(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨(R u79 Z657 79),(R Z4778 u20 20),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z6004 u104 104),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u100 Z2689 100),(R Z6994 u104 104),(R u100 Z2689 100),(R u100 Z2689 100)⟩,Z3561⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3816,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u113 (R u65 Z856 65) 113),(R Z5067 u20 20),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z2016,(R Z6286 u118 118),Z2016,Z2016⟩,⟨(R u63 Z3030 63),Z7251,(R u63 Z3030 63),(R u63 Z3030 63)⟩⟩,⟨⟨Z300,Z4116,Z300,Z300⟩,⟨Z1155,(R (R Z5297 u20 20) u106 106),Z1155,Z1155⟩,⟨Z2318,(R Z6544 u104 104),Z2318,Z2318⟩,⟨Z3203,(R Z7635 u94 94),Z3203,Z3203⟩⟩,⟨⟨(R u15 Z513 15),Z4632,(R u15 Z513 15),(R u15 Z513 15)⟩,⟨Z1413,(R Z5737 u106 106),Z1413,Z1413⟩,⟨(R u113 Z2527 113),(R Z6741 u104 104),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3359,(R Z7766 u118 118),Z3359,Z3359⟩⟩,⟨⟨Z704,Z4838,Z704,Z704⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6056,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R (R Z2778 u22 22) u38 38),Z7058,(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩,Z3613⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),Z3873,(R (R Z165 u20 20) u36 36),(R (R Z165 u20 20) u36 36)⟩,⟨Z948,Z5136,Z948,Z948⟩,⟨Z2104,(R Z6343 u118 118),Z2104,Z2104⟩,⟨(R Z3094 u44 44),(R Z7290 u118 118),(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨Z354,(R Z4196 u20 20),Z354,Z354⟩,⟨(R Z1256 u26 26),Z5443,(R Z1256 u26 26),(R Z1256 u26 26)⟩,⟨Z2352,Z6587,Z2352,Z2352⟩,⟨(R u63 Z3247 63),(R Z7685 u118 118),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z565,Z4716,Z565,Z565⟩,⟨(R u90 Z1436 90),Z5833,(R u90 Z1436 90),(R u90 Z1436 90)⟩,⟨(R u49 Z2546 49),(R Z6835 u94 94),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3451,Z7807,Z3451,Z3451⟩⟩,⟨⟨(R u15 Z733 15),(R Z4888 u106 106),(R u15 Z733 15),(R u15 Z733 15)⟩,⟨(R Z1786 u36 36),Z6100,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u56 Z2862 56),Z7103,(R u56 Z2862 56),(R u56 Z2862 56)⟩,Z3649⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3722,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z758,(R Z4935 u20 20),Z758,Z758⟩,⟨Z1885,Z6176,Z1885,Z1885⟩,⟨(R u113 Z2953 113),(R Z7135 u118 118),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u1 Z201 1),Z3970,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1011,(R Z5211 u20 20),Z1011,Z1011⟩,⟨Z2156,(R Z6486 u118 118),Z2156,Z2156⟩,⟨(R u63 Z3127 63),Z7478,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u65 Z434 65),Z4356,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u90 Z1329 90),Z5587,(R u90 Z1329 90),(R u90 Z1329 90)⟩,⟨Z2390,(R (R Z6647 u104 104) u118 118),Z2390,Z2390⟩,⟨(R u63 Z3268 63),(R (R Z7717 u94 94) u104 104),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u108 Z611 108),Z4757,(R u108 Z611 108),(R u108 Z611 108)⟩,⟨Z1510,Z5962,Z1510,Z1510⟩,⟨(R u113 Z2635 113),Z6888,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3517,(R Z7851 u118 118),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3764,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u79 Z790 79),Z5030,(R u79 Z790 79),(R u79 Z790 79)⟩,⟨(R (R u102 Z1972 102) u104 104),Z6210,(R (R u102 Z1972 102) u104 104),(R (R u102 Z1972 102) u104 104)⟩,⟨(R Z2990 u26 26),Z7162,(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨(R (R Z270 u22 22) u38 38),Z4052,(R (R Z270 u22 22) u38 38),(R (R Z270 u22 22) u38 38)⟩,⟨Z1063,(R Z5257 u20 20),Z1063,Z1063⟩,⟨(R u108 Z2275 108),(R (R Z6526 u94 94) u118 118),(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨Z3177,(R Z7612 u104 104),Z3177,Z3177⟩⟩,⟨⟨(R Z482 u26 26),Z4496,(R Z482 u26 26),(R Z482 u26 26)⟩,⟨Z1369,Z5693,Z1369,Z1369⟩,⟨Z2478,(R Z6702 u118 118),Z2478,Z2478⟩,⟨Z3320,(R Z7748 u104 104),Z3320,Z3320⟩⟩,⟨⟨Z669,(R Z4783 u20 20),Z669,Z669⟩,⟨(R u24 Z1617 24),Z6019,(R u24 Z1617 24),(R u24 Z1617 24)⟩,⟨(R u49 Z2701 49),(R Z7009 u104 104),(R u49 Z2701 49),(R u49 Z2701 49)⟩,Z3579⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3842,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R (R (R Z886 u20 20) u22 22) u26 26),(R Z5072 u20 20),(R (R (R Z886 u20 20) u22 22) u26 26),(R (R (R Z886 u20 20) u22 22) u26 26)⟩,⟨(R Z2025 u104 104),Z6302,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u127 Z3049 127),(R Z7258 u104 104),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u15 Z320 15),Z4131,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R Z1176 u88 88),(R Z5302 u20 20),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2328,Z6557,Z2328,Z2328⟩,⟨(R (R Z3225 u94 94) u118 118),(R (R Z7641 u94 94) u118 118),(R (R Z3225 u94 94) u118 118),(R (R Z3225 u94 94) u118 118)⟩⟩,⟨⟨(R u15 Z525 15),(R Z4656 u106 106),(R u15 Z525 15),(R u15 Z525 15)⟩,⟨(R u90 Z1422 90),Z5752,(R u90 Z1422 90),(R u90 Z1422 90)⟩,⟨(R u113 Z2531 113),(R Z6753 u94 94),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3376,(R Z7776 u104 104),Z3376,Z3376⟩⟩,⟨⟨Z712,Z4853,Z712,Z712⟩,⟨Z1712,Z6064,Z1712,Z1712⟩,⟨(R u63 (R u56 Z2814 56) 63),Z7067,(R u63 (R u56 Z2814 56) 63),(R u63 (R u56 Z2814 56) 63)⟩,Z3619⟩⟩,⟨⟨⟨Z175,Z3878,Z175,Z175⟩,⟨Z952,Z5144,Z952,Z952⟩,⟨Z2122,Z6410,Z2122,Z2122⟩,⟨Z3099,(R (R Z7351 u94 94) u118 118),Z3099,Z3099⟩⟩,⟨⟨Z366,(R Z4224 u20 20),Z366,Z366⟩,⟨(R u90 Z1262 90),Z5456,(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨Z2360,(R Z6596 u118 118),Z2360,Z2360⟩,⟨(R u127 Z3251 127),(R Z7691 u94 94),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨Z579,Z4733,Z579,Z579⟩,⟨Z1440,(R Z5843 u106 106),Z1440,Z1440⟩,⟨(R u49 Z2550 49),(R Z6841 u104 104),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3460,(R Z7819 u104 104),Z3460,Z3460⟩⟩,⟨⟨(R u15 Z741 15),Z4900,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u100 Z1796 100),Z6122,(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R u56 (R u24 Z2872 24) 56),Z7108,(R u56 (R u24 Z2872 24) 56),(R u56 (R u24 Z2872 24) 56)⟩,Z3665⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3686,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u79 Z746 79),(R Z4914 u106 106),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1817,Z6134,Z1817,Z1817⟩,⟨(R u56 (R u24 Z2879 24) 56),(R Z7116 u118 118),(R u56 (R u24 Z2879 24) 56),(R u56 (R u24 Z2879 24) 56)⟩⟩,⟨⟨Z181,Z3883,Z181,Z181⟩,⟨Z964,(R Z5174 u106 106),Z964,Z964⟩,⟨(R Z2134 u106 106),(R Z6443 u118 118),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u108 Z3109 108),(R Z7368 u118 118),(R u108 Z3109 108),(R u108 Z3109 108)⟩⟩,⟨⟨(R Z400 u88 88),(R Z4248 u20 20),(R Z400 u88 88),(R Z400 u88 88)⟩,⟨(R u90 Z1271 90),Z5462,(R u90 Z1271 90),(R u90 Z1271 90)⟩,⟨(R Z2370 u38 38),(R Z6623 u118 118),(R Z2370 u38 38),(R Z2370 u38 38)⟩,⟨(R u127 Z3256 127),(R Z7697 u94 94),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z593,Z4740,Z593,Z593⟩,⟨Z1456,Z5856,Z1456,Z1456⟩,⟨(R u113 Z2576 113),(R Z6854 u118 118),(R u113 Z2576 113),(R u113 Z2576 113)⟩,⟨Z3467,(R (R Z7828 u104 104) u118 118),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3741,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u15 Z763 15),(R Z4959 u106 106),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R Z1896 u38 38),(R Z6190 u94 94),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨Z2965,Z7144,Z2965,Z2965⟩⟩,⟨⟨(R u65 Z225 65),Z3992,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R Z1021 u88 88),(R Z5235 u20 20),(R Z1021 u88 88),(R Z1021 u88 88)⟩,⟨Z2189,(R Z6494 u94 94),Z2189,Z2189⟩,⟨(R u63 Z3140 63),(R Z7578 u94 94),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u65 Z447 65),Z4440,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R (R u90 Z1337 90) u94 94),Z5607,(R (R u90 Z1337 90) u94 94),(R (R u90 Z1337 90) u94 94)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6660,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u63 (R u56 Z3273 56) 63),(R (R Z7732 u94 94) u118 118),(R u63 (R u56 Z3273 56) 63),(R u63 (R u56 Z3273 56) 63)⟩⟩,⟨⟨(R u15 Z631 15),Z4767,(R u15 Z631 15),(R u15 Z631 15)⟩,⟨(R (R Z1526 u22 22) u26 26),Z5990,(R (R Z1526 u22 22) u26 26),(R (R Z1526 u22 22) u26 26)⟩,⟨(R u56 Z2658 56),(R Z6969 u118 118),(R u56 Z2658 56),(R u56 Z2658 56)⟩,Z3540⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3774,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z810,Z5043,Z810,Z810⟩,⟨Z1977,(R Z6227 u118 118),Z1977,Z1977⟩,⟨(R u90 Z3009 90),(R Z7172 u118 118),(R u90 Z3009 90),(R u90 Z3009 90)⟩⟩,⟨⟨(R u102 (R u86 Z283 86) 102),Z4080,(R u102 (R u86 Z283 86) 102),(R u102 (R u86 Z283 86) 102)⟩,⟨(R (R (R u86 Z1125 86) u88 88) u118 118),(R Z5264 u20 20),(R (R (R u86 Z1125 86) u88 88) u118 118),(R (R (R u86 Z1125 86) u88 88) u118 118)⟩,⟨(R u108 (R u100 Z2288 100) 108),Z6535,(R u108 (R u100 Z2288 100) 108),(R u108 (R u100 Z2288 100) 108)⟩,⟨Z3194,Z7622,Z3194,Z3194⟩⟩,⟨⟨(R u90 Z491 90),Z4532,(R u90 Z491 90),(R u90 Z491 90)⟩,⟨Z1390,Z5707,Z1390,Z1390⟩,⟨(R Z2504 u104 104),(R Z6712 u118 118),(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨Z3333,Z7755,Z3333,Z3333⟩⟩,⟨⟨Z689,Z4807,Z689,Z689⟩,⟨(R (R Z1656 u88 88) u94 94),Z6030,(R (R Z1656 u88 88) u94 94),(R (R Z1656 u88 88) u94 94)⟩,⟨(R u49 Z2719 49),(R Z7032 u118 118),(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3593⟩⟩,⟨⟨⟨Z139,Z3858,Z139,Z139⟩,⟨(R u90 Z905 90),Z5098,(R u90 Z905 90),(R u90 Z905 90)⟩,⟨Z2039,Z6312,Z2039,Z2039⟩,⟨(R u127 Z3062 127),(R Z7275 u104 104),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u79 Z340 79),Z4160,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R u24 Z1190 24),(R Z5312 u20 20),(R u24 Z1190 24),(R u24 Z1190 24)⟩,⟨Z2343,(R Z6564 u118 118),Z2343,Z2343⟩,⟨(R u63 Z3232 63),(R Z7669 u104 104),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u79 Z544 79),Z4678,(R u79 Z544 79),(R u79 Z544 79)⟩,⟨Z1427,Z5823,Z1427,Z1427⟩,⟨(R u113 Z2538 113),Z6783,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3418,Z7786,Z3418,Z3418⟩⟩,⟨⟨(R Z722 u94 94),(R Z4876 u106 106),(R Z722 u94 94),(R Z722 u94 94)⟩,⟨(R Z1737 u38 38),Z6078,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u127 Z2846 127),Z7079,(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3637⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3701,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u79 Z750 79),(R Z4925 u20 20),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u100 Z1854 100),(R Z6144 u104 104),(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨(R u49 Z2927 49),(R Z7127 u94 94),(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R u100 Z185 100),Z3914,(R u100 Z185 100),(R u100 Z185 100)⟩,⟨Z969,Z5179,Z969,Z969⟩,⟨Z2143,Z6454,Z2143,Z2143⟩,⟨(R u108 Z3114 108),Z7422,(R u108 Z3114 108),(R u108 Z3114 108)⟩⟩,⟨⟨(R (R Z404 u88 88) u104 104),Z4325,(R (R Z404 u88 88) u104 104),(R (R Z404 u88 88) u104 104)⟩,⟨(R u90 Z1316 90),(R Z5493 u106 106),(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨Z2377,(R Z6632 u104 104),Z2377,Z2377⟩,⟨(R u127 Z3260 127),(R (R Z7705 u94 94) u104 104),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨Z602,Z4746,Z602,Z602⟩,⟨Z1490,Z5865,Z1490,Z1490⟩,⟨(R u49 Z2608 49),(R Z6866 u104 104),(R u49 Z2608 49),(R u49 Z2608 49)⟩,⟨Z3493,(R (R Z7832 u104 104) u118 118),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3756,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u15 Z767 15),(R Z4984 u106 106),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u102 Z1905 102),Z6200,(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨Z2976,(R Z7152 u104 104),Z2976,Z2976⟩⟩,⟨⟨(R u65 Z237 65),Z4020,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R Z1046 u22 22),(R Z5241 u20 20),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨(R Z2214 u44 44),(R (R Z6507 u94 94) u104 104),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u127 Z3154 127),(R Z7590 u104 104),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z455,Z4456,Z455,Z455⟩,⟨Z1341,Z5638,Z1341,Z1341⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6669,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3294 127),(R Z7739 u118 118),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R u79 Z647 79),(R Z4773 u20 20),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5999,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u100 Z2683 100),(R Z6989 u94 94),(R u100 Z2683 100),(R u100 Z2683 100)⟩,Z3557⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3810,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u49 (R u1 Z831 1) 49),(R Z5061 u20 20),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z2001,Z6256,Z2001,Z2001⟩,⟨(R u63 Z3023 63),(R Z7244 u94 94),(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R u86 Z290 86),Z4100,(R u86 Z290 86),(R u86 Z290 86)⟩,⟨(R u24 Z1130 24),(R (R Z5292 u20 20) u106 106),(R u24 Z1130 24),(R u24 Z1130 24)⟩,⟨Z2312,(R Z6541 u104 104),Z2312,Z2312⟩,⟨Z3198,(R Z7632 u118 118),Z3198,Z3198⟩⟩,⟨⟨(R u90 Z502 90),Z4552,(R u90 Z502 90),(R u90 Z502 90)⟩,⟨Z1400,Z5731,Z1400,Z1400⟩,⟨(R u49 Z2524 49),Z6733,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3353,Z7763,Z3353,Z3353⟩⟩,⟨⟨Z694,Z4812,Z694,Z694⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6035,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2744 113),Z7047,(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3601⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3864,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z934,Z5126,Z934,Z934⟩,⟨Z2083,Z6328,Z2083,Z2083⟩,⟨Z3073,Z7282,Z3073,Z3073⟩⟩,⟨⟨(R u79 Z346 79),Z4176,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R u24 (R (R Z1203 u20 20) u22 22) 24),Z5439,(R u24 (R (R Z1203 u20 20) u22 22) 24),(R u24 (R (R Z1203 u20 20) u22 22) 24)⟩,⟨Z2348,(R Z6575 u104 104),Z2348,Z2348⟩,⟨(R u63 Z3238 63),Z7682,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u79 Z556 79),Z4696,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u90 Z1433 90),Z5828,(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨(R u49 Z2543 49),(R Z6818 u94 94),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3434,(R (R Z7801 u104 104) u118 118),Z3434,Z3434⟩⟩,⟨⟨(R u15 Z730 15),Z4882,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1765,(R Z6095 u118 118),Z1765,Z1765⟩,⟨(R u127 Z2852 127),Z7099,(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z3644⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3716,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u79 Z754 79),(R Z4931 u20 20),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u108 (R u100 Z1864 100) 108),(R Z6163 u118 118),(R u108 (R u100 Z1864 100) 108),(R u108 (R u100 Z1864 100) 108)⟩,⟨(R u113 Z2943 113),Z7131,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨Z194,(R Z3946 u106 106),Z194,Z194⟩,⟨Z1005,Z5192,Z1005,Z1005⟩,⟨Z2153,(R Z6468 u104 104),Z2153,Z2153⟩,⟨Z3124,Z7450,Z3124,Z3124⟩⟩,⟨⟨(R u1 Z414 1),(R Z4344 u106 106),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u90 Z1323 90),Z5504,(R u90 Z1323 90),(R u90 Z1323 90)⟩,⟨Z2384,(R Z6643 u104 104),Z2384,Z2384⟩,⟨(R u63 Z3265 63),(R (R Z7714 u94 94) u104 104),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u108 Z607 108),(R Z4751 u20 20),(R u108 Z607 108),(R u108 Z607 108)⟩,⟨(R Z1497 u94 94),Z5958,(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u113 Z2623 113),(R Z6879 u118 118),(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3500,(R Z7842 u118 118),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3761,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u79 Z787 79),Z5004,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R u102 Z1959 102),(R Z6206 u104 104),(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨Z2986,(R Z7157 u104 104),Z2986,Z2986⟩⟩,⟨⟨Z249,Z4036,Z249,Z249⟩,⟨(R u86 Z1053 86),(R Z5247 u20 20),(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨Z2241,(R Z6512 u94 94),Z2241,Z2241⟩,⟨(R u127 Z3165 127),Z7599,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z470,Z4484,Z470,Z470⟩,⟨Z1355,Z5659,Z1355,Z1355⟩,⟨(R Z2475 u44 44),(R Z6695 u118 118),(R Z2475 u44 44),(R Z2475 u44 44)⟩,⟨(R Z3316 u120 120),Z7744,(R Z3316 u120 120),(R Z3316 u120 120)⟩⟩,⟨⟨(R u79 Z658 79),(R Z4779 u20 20),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z6007,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u100 Z2693 100),Z6998,(R u100 Z2693 100),(R u100 Z2693 100)⟩,Z3572⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3817,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u113 (R u65 Z857 65) 113),(R Z5068 u20 20),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z2019,(R Z6288 u118 118),Z2019,Z2019⟩,⟨(R u63 Z3035 63),Z7254,(R u63 Z3035 63),(R u63 Z3035 63)⟩⟩,⟨⟨(R u15 Z305 15),Z4120,(R u15 Z305 15),(R u15 Z305 15)⟩,⟨Z1167,(R Z5298 u20 20),Z1167,Z1167⟩,⟨Z2319,Z6548,Z2319,Z2319⟩,⟨Z3209,(R (R Z7636 u94 94) u104 104),Z3209,Z3209⟩⟩,⟨⟨(R u15 Z517 15),Z4636,(R u15 Z517 15),(R u15 Z517 15)⟩,⟨(R (R Z1415 u20 20) u26 26),Z5738,(R (R Z1415 u20 20) u26 26),(R (R Z1415 u20 20) u26 26)⟩,⟨(R u113 Z2528 113),Z6742,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3372,Z7767,Z3372,Z3372⟩⟩,⟨⟨Z706,Z4848,Z706,Z706⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z6058 u94 94),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2806,(R Z7061 u104 104),Z2806,Z2806⟩,Z3615⟩⟩,⟨⟨⟨(R (R Z167 u20 20) u36 36),Z3874,(R (R Z167 u20 20) u36 36),(R (R Z167 u20 20) u36 36)⟩,⟨Z949,Z5137,Z949,Z949⟩,⟨Z2105,(R Z6344 u118 118),Z2105,Z2105⟩,⟨(R Z3095 u44 44),(R Z7292 u118 118),(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨(R u24 Z356 24),(R Z4204 u20 20),(R u24 Z356 24),(R u24 Z356 24)⟩,⟨(R Z1259 u26 26),(R Z5447 u106 106),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨Z2354,Z6588,Z2354,Z2354⟩,⟨(R u127 Z3248 127),Z7686,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z567,Z4718,Z567,Z567⟩,⟨Z1437,Z5834,Z1437,Z1437⟩,⟨(R u49 Z2547 49),(R Z6836 u94 94),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3452,Z7812,Z3452,Z3452⟩⟩,⟨⟨(R u15 Z734 15),Z4890,(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R Z1787 u36 36),Z6102,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u56 (R u24 Z2866 24) 56),Z7104,(R u56 (R u24 Z2866 24) 56),(R u56 (R u24 Z2866 24) 56)⟩,Z3651⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3724,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u15 Z759 15),(R Z4936 u20 20),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1886,Z6182,Z1886,Z1886⟩,⟨(R u113 Z2955 113),Z7136,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u1 Z206 1),Z3976,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1016,(R (R Z5215 u20 20) u106 106),Z1016,Z1016⟩,⟨(R Z2157 u44 44),(R Z6487 u118 118),(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨(R u63 Z3128 63),Z7483,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u65 Z437 65),Z4364,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u90 Z1330 90),(R Z5591 u106 106),(R u90 Z1330 90),(R u90 Z1330 90)⟩,⟨(R u102 Z2394 102),(R (R Z6648 u104 104) u118 118),(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨(R u63 (R u56 Z3269 56) 63),(R Z7722 u94 94),(R u63 (R u56 Z3269 56) 63),(R u63 (R u56 Z3269 56) 63)⟩⟩,⟨⟨Z612,Z4760,Z612,Z612⟩,⟨Z1516,Z5963,Z1516,Z1516⟩,⟨(R u113 Z2636 113),(R Z6894 u104 104),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3521,(R Z7852 u118 118),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3765,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u79 Z791 79),Z5032,(R u79 Z791 79),(R u79 Z791 79)⟩,⟨(R (R (R u102 Z1973 102) u104 104) u118 118),Z6212,(R (R (R u102 Z1973 102) u104 104) u118 118),(R (R (R u102 Z1973 102) u104 104) u118 118)⟩,⟨(R u90 Z2995 90),Z7167,(R u90 Z2995 90),(R u90 Z2995 90)⟩⟩,⟨⟨(R (R Z271 u22 22) u38 38),(R Z4056 u20 20),(R (R Z271 u22 22) u38 38),(R (R Z271 u22 22) u38 38)⟩,⟨Z1075,(R Z5260 u20 20),Z1075,Z1075⟩,⟨(R u108 (R u100 Z2276 100) 108),(R (R Z6527 u94 94) u118 118),(R u108 (R u100 Z2276 100) 108),(R u108 (R u100 Z2276 100) 108)⟩,⟨Z3182,(R Z7614 u104 104),Z3182,Z3182⟩⟩,⟨⟨(R Z483 u26 26),Z4500,(R Z483 u26 26),(R Z483 u26 26)⟩,⟨Z1375,Z5694,Z1375,Z1375⟩,⟨(R Z2479 u44 44),(R Z6703 u118 118),(R Z2479 u44 44),(R Z2479 u44 44)⟩,⟨Z3323,(R Z7750 u104 104),Z3323,Z3323⟩⟩,⟨⟨Z671,Z4800,Z671,Z671⟩,⟨Z1629,(R Z6022 u118 118),Z1629,Z1629⟩,⟨(R u49 Z2706 49),Z7010,(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3581⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3845,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R (R Z887 u20 20) u22 22),Z5089,(R (R Z887 u20 20) u22 22),(R (R Z887 u20 20) u22 22)⟩,⟨(R Z2027 u104 104),Z6304,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u127 Z3051 127),(R Z7263 u118 118),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u79 Z328 79),Z4132,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R Z1177 u88 88),(R Z5303 u20 20),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2329,Z6558,Z2329,Z2329⟩,⟨(R Z3226 u94 94),(R Z7642 u94 94),(R Z3226 u94 94),(R Z3226 u94 94)⟩⟩,⟨⟨(R u15 Z530 15),(R Z4658 u106 106),(R u15 Z530 15),(R u15 Z530 15)⟩,⟨(R u90 Z1423 90),(R Z5817 u106 106),(R u90 Z1423 90),(R u90 Z1423 90)⟩,⟨(R u113 Z2532 113),Z6754,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3378,(R Z7778 u104 104),Z3378,Z3378⟩⟩,⟨⟨Z715,Z4854,Z715,Z715⟩,⟨(R (R Z1733 u36 36) u38 38),Z6067,(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,⟨(R u63 (R u56 Z2815 56) 63),Z7069,(R u63 (R u56 Z2815 56) 63),(R u63 (R u56 Z2815 56) 63)⟩,Z3620⟩⟩,⟨⟨⟨(R u100 Z176 100),Z3879,(R u100 Z176 100),(R u100 Z176 100)⟩,⟨Z960,Z5146,Z960,Z960⟩,⟨Z2125,Z6412,Z2125,Z2125⟩,⟨(R u108 Z3100 108),(R Z7355 u104 104),(R u108 Z3100 108),(R u108 Z3100 108)⟩⟩,⟨⟨(R u24 Z369 24),(R (R Z4228 u20 20) u106 106),(R u24 Z369 24),(R u24 Z369 24)⟩,⟨(R u90 Z1264 90),(R Z5457 u106 106),(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨Z2361,Z6600,Z2361,Z2361⟩,⟨(R u127 Z3252 127),(R Z7693 u94 94),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R Z587 u44 44),(R Z4734 u20 20),(R Z587 u44 44),(R Z587 u44 44)⟩,⟨Z1445,(R Z5846 u106 106),Z1445,Z1445⟩,⟨(R u49 Z2551 49),Z6842,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3462,(R Z7820 u104 104),Z3462,Z3462⟩⟩,⟨⟨(R u79 Z742 79),(R Z4904 u20 20),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u100 Z1797 100),Z6124,(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R u56 Z2873 56),Z7109,(R u56 Z2873 56),(R u56 Z2873 56)⟩,Z3670⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3690,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u79 Z747 79),Z4920,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u108 (R u100 Z1846 100) 108),Z6136,(R u108 (R u100 Z1846 100) 108),(R u108 (R u100 Z1846 100) 108)⟩,⟨Z2912,Z7117,Z2912,Z2912⟩⟩,⟨⟨(R u100 Z182 100),Z3885,(R u100 Z182 100),(R u100 Z182 100)⟩,⟨Z965,(R Z5176 u106 106),Z965,Z965⟩,⟨Z2135,(R Z6444 u118 118),Z2135,Z2135⟩,⟨(R u108 Z3111 108),Z7387,(R u108 Z3111 108),(R u108 Z3111 108)⟩⟩,⟨⟨(R Z401 u104 104),(R Z4252 u20 20),(R Z401 u104 104),(R Z401 u104 104)⟩,⟨Z1277,Z5463,Z1277,Z1277⟩,⟨(R Z2372 u38 38),(R Z6624 u118 118),(R Z2372 u38 38),(R Z2372 u38 38)⟩,⟨(R u127 Z3257 127),(R (R Z7698 u94 94) u104 104),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z594,Z4743,Z594,Z594⟩,⟨Z1464,Z5858,Z1464,Z1464⟩,⟨(R Z2593 u118 118),(R Z6861 u118 118),(R Z2593 u118 118),(R Z2593 u118 118)⟩,⟨Z3488,(R Z7829 u104 104),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3742,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u15 Z764 15),Z4962,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R u102 Z1899 102),Z6194,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨Z2966,(R Z7145 u104 104),Z2966,Z2966⟩⟩,⟨⟨(R u65 Z226 65),Z4000,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R Z1022 u88 88),(R Z5236 u20 20),(R Z1022 u88 88),(R Z1022 u88 88)⟩,⟨(R Z2210 u44 44),(R Z6495 u94 94),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R u127 Z3151 127),(R (R Z7581 u94 94) u104 104),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u65 Z449 65),(R Z4444 u106 106),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u90 Z1338 90),Z5628,(R u90 Z1338 90),(R u90 Z1338 90)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6663,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u63 Z3274 63),(R Z7734 u104 104),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u15 Z634 15),(R Z4769 u20 20),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1553,Z5991,Z1553,Z1553⟩,⟨(R (R Z2671 u20 20) u36 36),(R Z6971 u94 94),(R (R Z2671 u20 20) u36 36),(R (R Z2671 u20 20) u36 36)⟩,Z3547⟩⟩,⟨⟨⟨Z87,Z3794,Z87,Z87⟩,⟨(R u49 (R u1 Z821 1) 49),Z5047,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1978,(R Z6228 u118 118),Z1978,Z1978⟩,⟨(R Z3012 u106 106),(R Z7181 u104 104),(R Z3012 u106 106),(R Z3012 u106 106)⟩⟩,⟨⟨(R u86 Z287 86),Z4092,(R u86 Z287 86),(R u86 Z287 86)⟩,⟨(R (R (R (R u86 Z1126 86) u88 88) u94 94) u118 118),(R Z5266 u20 20),(R (R (R (R u86 Z1126 86) u88 88) u94 94) u118 118),(R (R (R (R u86 Z1126 86) u88 88) u94 94) u118 118)⟩,⟨(R u108 (R Z2291 u106 106) 108),Z6536,(R u108 (R Z2291 u106 106) 108),(R u108 (R Z2291 u106 106) 108)⟩,⟨Z3195,Z7627,Z3195,Z3195⟩⟩,⟨⟨Z496,Z4536,Z496,Z496⟩,⟨Z1392,Z5726,Z1392,Z1392⟩,⟨(R u49 Z2509 49),Z6713,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3341,Z7756,Z3341,Z3341⟩⟩,⟨⟨Z690,Z4808,Z690,Z690⟩,⟨(R Z1657 u88 88),Z6031,(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R u113 Z2738 113),(R Z7034 u118 118),(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3595⟩⟩,⟨⟨⟨Z141,Z3860,Z141,Z141⟩,⟨(R u90 (R u86 Z907 86) 90),Z5100,(R u90 (R u86 Z907 86) 90),(R u90 (R u86 Z907 86) 90)⟩,⟨(R u56 Z2040 56),(R Z6323 u104 104),(R u56 Z2040 56),(R u56 Z2040 56)⟩,⟨(R u127 Z3063 127),(R (R Z7276 u104 104) u118 118),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u79 Z341 79),(R Z4164 u106 106),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R u56 (R u24 Z1191 24) 56),Z5431,(R u56 (R u24 Z1191 24) 56),(R u56 (R u24 Z1191 24) 56)⟩,⟨Z2344,Z6566,Z2344,Z2344⟩,⟨(R u63 Z3233 63),(R Z7670 u104 104),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u79 Z550 79),Z4680,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1430,Z5824,Z1430,Z1430⟩,⟨(R u113 Z2540 113),(R Z6807 u94 94),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3420,(R Z7794 u118 118),Z3420,Z3420⟩⟩,⟨⟨(R Z723 u94 94),Z4877,(R Z723 u94 94),(R Z723 u94 94)⟩,⟨(R u102 (R u100 Z1750 100) 102),Z6079,(R u102 (R u100 Z1750 100) 102),(R u102 (R u100 Z1750 100) 102)⟩,⟨(R u127 Z2847 127),(R Z7080 u118 118),(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3639⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3703,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u79 Z751 79),(R Z4926 u20 20),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u108 (R u100 Z1858 100) 108),Z6147,(R u108 (R u100 Z1858 100) 108),(R u108 (R u100 Z1858 100) 108)⟩,⟨(R u49 Z2930 49),Z7128,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u100 Z186 100),Z3922,(R u100 Z186 100),(R u100 Z186 100)⟩,⟨Z998,Z5183,Z998,Z998⟩,⟨Z2144,Z6456,Z2144,Z2144⟩,⟨(R u108 Z3116 108),(R Z7423 u94 94),(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨(R (R Z405 u88 88) u104 104),Z4327,(R (R Z405 u88 88) u104 104),(R (R Z405 u88 88) u104 104)⟩,⟨(R u90 Z1317 90),Z5495,(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨Z2378,(R Z6639 u104 104),Z2378,Z2378⟩,⟨(R u127 Z3261 127),(R Z7709 u94 94),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨Z603,Z4747,Z603,Z603⟩,⟨(R Z1494 u94 94),Z5915,(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨(R u49 Z2610 49),(R (R Z6867 u104 104) u118 118),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3495,Z7839,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3758,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u15 Z768 15),Z4991,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z1923,Z6202,Z1923,Z1923⟩,⟨Z2977,(R Z7154 u104 104),Z2977,Z2977⟩⟩,⟨⟨(R u65 Z238 65),(R Z4024 u106 106),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R Z1048 u22 22),(R Z5243 u20 20),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨(R u108 Z2217 108),(R (R Z6508 u94 94) u104 104),(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R u127 Z3162 127),Z7594,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z459,Z4464,Z459,Z459⟩,⟨Z1343,Z5643,Z1343,Z1343⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6670,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3296 127),Z7740,(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨(R u79 Z648 79),(R Z4776 u20 20),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z6000,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u100 Z2687 100),(R (R Z6990 u94 94) u118 118),(R u100 Z2687 100),(R u100 Z2687 100)⟩,Z3559⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3813,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u113 (R u65 Z847 65) 113),(R Z5062 u20 20),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨Z2002,(R Z6266 u104 104),Z2002,Z2002⟩,⟨(R u63 Z3024 63),(R (R Z7246 u94 94) u118 118),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u102 (R u86 Z292 86) 102),Z4104,(R u102 (R u86 Z292 86) 102),(R u102 (R u86 Z292 86) 102)⟩,⟨Z1141,(R (R Z5294 u20 20) u106 106),Z1141,Z1141⟩,⟨Z2313,(R Z6542 u104 104),Z2313,Z2313⟩,⟨Z3200,(R Z7633 u94 94),Z3200,Z3200⟩⟩,⟨⟨(R Z507 u106 106),(R Z4624 u106 106),(R Z507 u106 106),(R Z507 u106 106)⟩,⟨Z1401,(R Z5733 u106 106),Z1401,Z1401⟩,⟨(R u113 Z2525 113),Z6735,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3355,(R Z7764 u118 118),Z3355,Z3355⟩⟩,⟨⟨Z695,Z4827,Z695,Z695⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6036,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2745 113),Z7052,(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3602⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3866,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨(R Z940 u20 20),(R Z5131 u106 106),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z2084,Z6336,Z2084,Z2084⟩,⟨Z3086,Z7287,Z3086,Z3086⟩⟩,⟨⟨Z349,Z4184,Z349,Z349⟩,⟨Z1235,Z5441,Z1235,Z1235⟩,⟨Z2349,(R Z6576 u104 104),Z2349,Z2349⟩,⟨(R u63 Z3239 63),(R Z7683 u118 118),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u79 Z557 79),Z4708,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u90 Z1434 90),Z5830,(R u90 Z1434 90),(R u90 Z1434 90)⟩,⟨(R u49 Z2544 49),(R Z6829 u94 94),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3437,(R Z7802 u104 104),Z3437,Z3437⟩⟩,⟨⟨(R u15 Z731 15),(R Z4884 u106 106),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1782,(R Z6096 u118 118),Z1782,Z1782⟩,⟨(R Z2855 u120 120),(R Z7100 u104 104),(R Z2855 u120 120),(R Z2855 u120 120)⟩,Z3645⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3718,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u79 Z755 79),(R Z4932 u20 20),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R (R u100 Z1867 100) u104 104),(R Z6164 u118 118),(R (R u100 Z1867 100) u104 104),(R (R u100 Z1867 100) u104 104)⟩,⟨(R u113 Z2946 113),Z7133,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u1 Z199 1),Z3950,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨Z1006,(R Z5209 u20 20),Z1006,Z1006⟩,⟨Z2154,Z6470,Z2154,Z2154⟩,⟨(R u63 Z3125 63),Z7452,(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u1 Z415 1),Z4348,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u90 Z1324 90),Z5505,(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨(R u102 Z2388 102),(R Z6644 u104 104),(R u102 Z2388 102),(R u102 Z2388 102)⟩,⟨(R u63 (R u56 Z3266 56) 63),(R (R Z7715 u94 94) u104 104),(R u63 (R u56 Z3266 56) 63),(R u63 (R u56 Z3266 56) 63)⟩⟩,⟨⟨(R u108 Z609 108),Z4753,(R u108 Z609 108),(R u108 Z609 108)⟩,⟨Z1503,Z5959,Z1503,Z1503⟩,⟨(R u113 Z2624 113),(R Z6881 u118 118),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3503,(R Z7849 u118 118),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3762,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u79 Z788 79),Z5008,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R u102 Z1968 102),(R Z6207 u104 104),(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨(R Z2987 u26 26),Z7159,(R Z2987 u26 26),(R Z2987 u26 26)⟩⟩,⟨⟨Z258,Z4044,Z258,Z258⟩,⟨(R u86 Z1057 86),(R Z5254 u20 20),(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨(R u108 (R u100 Z2273 100) 108),(R Z6518 u94 94),(R u108 (R u100 Z2273 100) 108),(R u108 (R u100 Z2273 100) 108)⟩,⟨(R u127 Z3166 127),(R Z7603 u118 118),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z472,(R Z4488 u106 106),Z472,Z472⟩,⟨Z1364,Z5661,Z1364,Z1364⟩,⟨(R Z2476 u44 44),(R Z6696 u118 118),(R Z2476 u44 44),(R Z2476 u44 44)⟩,⟨Z3317,Z7745,Z3317,Z3317⟩⟩,⟨⟨(R u79 Z659 79),(R Z4780 u20 20),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z6008,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R Z2695 u120 120),(R Z6999 u118 118),(R Z2695 u120 120),(R Z2695 u120 120)⟩,Z3575⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3823,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z864,(R Z5069 u20 20),Z864,Z864⟩,⟨Z2022,Z6292,Z2022,Z2022⟩,⟨(R u63 Z3037 63),(R Z7255 u118 118),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u15 Z308 15),(R Z4124 u20 20),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1168,(R Z5299 u20 20),Z1168,Z1168⟩,⟨Z2326,Z6555,Z2326,Z2326⟩,⟨Z3215,(R Z7637 u94 94),Z3215,Z3215⟩⟩,⟨⟨(R u15 Z518 15),Z4648,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R (R Z1416 u20 20) u26 26),Z5739,(R (R Z1416 u20 20) u26 26),(R (R Z1416 u20 20) u26 26)⟩,⟨(R u113 Z2529 113),(R Z6746 u118 118),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3373,(R Z7768 u118 118),Z3373,Z3373⟩⟩,⟨⟨Z708,Z4851,Z708,Z708⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6062,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u63 (R u56 Z2808 56) 63),Z7062,(R u63 (R u56 Z2808 56) 63),(R u63 (R u56 Z2808 56) 63)⟩,Z3616⟩⟩,⟨⟨⟨Z173,Z3875,Z173,Z173⟩,⟨Z950,Z5140,Z950,Z950⟩,⟨Z2107,Z6346,Z2107,Z2107⟩,⟨(R Z3096 u44 44),(R Z7330 u118 118),(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨(R u24 Z359 24),(R Z4208 u20 20),(R u24 Z359 24),(R u24 Z359 24)⟩,⟨(R Z1260 u26 26),Z5450,(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨Z2355,Z6591,Z2355,Z2355⟩,⟨(R u127 Z3249 127),(R Z7687 u118 118),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z573,Z4720,Z573,Z573⟩,⟨Z1438,(R Z5838 u106 106),Z1438,Z1438⟩,⟨(R u49 Z2548 49),(R (R Z6837 u94 94) u118 118),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3456,Z7814,Z3456,Z3456⟩⟩,⟨⟨(R u15 Z735 15),Z4894,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R Z1788 u36 36),Z6104,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u56 Z2870 56),Z7106,(R u56 Z2870 56),(R u56 Z2870 56)⟩,Z3661⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3733,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u15 Z760 15),Z4953,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R Z1892 u38 38),Z6184,(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u113 Z2956 113),(R Z7138 u104 104),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u1 Z211 1),Z3980,(R u1 Z211 1),(R u1 Z211 1)⟩,⟨(R Z1017 u88 88),(R Z5218 u20 20),(R Z1017 u88 88),(R Z1017 u88 88)⟩,⟨(R Z2158 u44 44),(R Z6488 u118 118),(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨(R u63 Z3136 63),Z7485,(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨(R u65 Z440 65),Z4368,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u90 Z1334 90),Z5597,(R u90 Z1334 90),(R u90 Z1334 90)⟩,⟨(R Z2397 u106 106),(R Z6651 u104 104),(R Z2397 u106 106),(R Z2397 u106 106)⟩,⟨(R u63 Z3270 63),(R Z7727 u94 94),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨Z618,(R Z4761 u106 106),Z618,Z618⟩,⟨(R (R Z1521 u22 22) u26 26),Z5964,(R (R Z1521 u22 22) u26 26),(R (R Z1521 u22 22) u26 26)⟩,⟨Z2645,(R Z6899 u118 118),Z2645,Z2645⟩,Z3524⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3767,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u79 Z792 79),(R Z5038 u106 106),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R (R (R u102 Z1974 102) u104 104) u118 118),Z6218,(R (R (R u102 Z1974 102) u104 104) u118 118),(R (R (R u102 Z1974 102) u104 104) u118 118)⟩,⟨(R u90 Z2998 90),Z7169,(R u90 Z2998 90),(R u90 Z2998 90)⟩⟩,⟨⟨(R (R Z272 u22 22) u38 38),Z4064,(R (R Z272 u22 22) u38 38),(R (R Z272 u22 22) u38 38)⟩,⟨(R u86 Z1108 86),(R (R Z5261 u20 20) u106 106),(R u86 Z1108 86),(R u86 Z1108 86)⟩,⟨(R u108 (R u100 Z2277 100) 108),(R (R Z6528 u94 94) u118 118),(R u108 (R u100 Z2277 100) 108),(R u108 (R u100 Z2277 100) 108)⟩,⟨Z3185,(R (R Z7616 u104 104) u118 118),Z3185,Z3185⟩⟩,⟨⟨(R Z484 u26 26),Z4512,(R Z484 u26 26),(R Z484 u26 26)⟩,⟨Z1382,Z5698,Z1382,Z1382⟩,⟨(R u108 Z2492 108),(R Z6704 u118 118),(R u108 Z2492 108),(R u108 Z2492 108)⟩,⟨Z3324,(R Z7751 u104 104),Z3324,Z3324⟩⟩,⟨⟨Z677,Z4801,Z677,Z677⟩,⟨(R (R Z1653 u88 88) u94 94),(R Z6023 u118 118),(R (R Z1653 u88 88) u94 94),(R (R Z1653 u88 88) u94 94)⟩,⟨(R u49 Z2707 49),(R Z7018 u104 104),(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3582⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3847,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R (R Z889 u22 22) u26 26),Z5090,(R (R Z889 u22 22) u26 26),(R (R Z889 u22 22) u26 26)⟩,⟨(R Z2028 u104 104),(R Z6306 u94 94),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u127 Z3056 127),(R Z7265 u104 104),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u79 Z331 79),Z4140,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R Z1179 u88 88),(R Z5306 u20 20),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2330,Z6559,Z2330,Z2330⟩,⟨(R (R Z3227 u94 94) u118 118),(R Z7645 u104 104),(R (R Z3227 u94 94) u118 118),(R (R Z3227 u94 94) u118 118)⟩⟩,⟨⟨(R u15 Z531 15),(R Z4660 u106 106),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u90 Z1424 90),(R Z5818 u106 106),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨(R u113 Z2534 113),(R Z6757 u104 104),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3380,(R Z7779 u104 104),Z3380,Z3380⟩⟩,⟨⟨(R Z718 u94 94),Z4855,(R Z718 u94 94),(R Z718 u94 94)⟩,⟨(R (R Z1734 u36 36) u38 38),Z6068,(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨(R u63 Z2820 63),Z7072,(R u63 Z2820 63),(R u63 Z2820 63)⟩,Z3632⟩⟩,⟨⟨⟨(R u100 Z177 100),Z3880,(R u100 Z177 100),(R u100 Z177 100)⟩,⟨Z961,Z5166,Z961,Z961⟩,⟨(R Z2130 u106 106),(R Z6423 u104 104),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u108 Z3105 108),Z7356,(R u108 Z3105 108),(R u108 Z3105 108)⟩⟩,⟨⟨(R u24 Z370 24),(R Z4232 u20 20),(R u24 Z370 24),(R u24 Z370 24)⟩,⟨(R u90 Z1265 90),Z5458,(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨Z2364,(R Z6603 u104 104),Z2364,Z2364⟩,⟨(R u127 Z3253 127),(R Z7694 u94 94),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R Z588 u44 44),Z4736,(R Z588 u44 44),(R Z588 u44 44)⟩,⟨Z1447,(R Z5849 u106 106),Z1447,Z1447⟩,⟨(R u113 Z2569 113),Z6845,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3463,(R (R Z7821 u104 104) u118 118),Z3463,Z3463⟩⟩,⟨⟨(R u79 Z743 79),Z4906,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u100 Z1798 100),(R Z6126 u94 94),(R u100 Z1798 100),(R u100 Z1798 100)⟩,⟨(R u56 (R u24 Z2874 24) 56),(R Z7111 u104 104),(R u56 (R u24 Z2874 24) 56),(R u56 (R u24 Z2874 24) 56)⟩,Z3680⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27954 ok27954)
