import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def s35189 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3359035) (lf 91265371242534) (lf 57349)) (node (lf 221199) (lf 109963646361658) (lf 221199) (lf 221199)) (node (lf 1663051) (lf 927851484870721564) (lf 1663051) (lf 1663051)) (node (lf 16040943823) (lf 1099000913752653832) (lf 16040943823) (lf 16040943823))) (node (node (lf 13490004103) (lf 3408225) (lf 945857082723811384) (lf 13490004103)) (node (lf 32438747488267) (lf 1117015865977405536) (lf 32438747488267) (lf 32438747488267)) (node (lf 14430134419) (lf 1008923970718318638) (lf 14430134419) (lf 14430134419)) (node (lf 16712130743) (lf 101161445654584) (lf 16712130743) (lf 16712130743))) (node (node (lf 3422773267) (lf 138549404860483) (lf 3422773267) (lf 3422773267)) (node (lf 65424767508519) (lf 136347495432208) (lf 65424767508519) (lf 65424767508519)) (node (lf 1843423) (lf 837769590544482358) (lf 1843423) (lf 1843423)) (node (lf 114852675792889672658419772) (lf 945870277333106768) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 31338296188937) (lf 1134996726765027356) (lf 31338296188937) (lf 31338296188937)) (node (lf 103916399665309) (lf 1008889885857677336) (lf 103916399665309) (lf 103916399665309)) (node (lf 16577798375) (lf 1135020369217814606) (lf 16577798375) (lf 16577798375)) (node (lf 3178761) (lf 801717704049704972) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1204359) (lf 3195205) (lf 909820588183814186) (lf 1204359)) (node (lf 1564823) (lf 117660831105088) (lf 1564823) (lf 1564823)) (node (lf 129207314768011) (lf 9150593952646429409308) (lf 129207314768011) (lf 129207314768011)) (node (lf 8255332435) (lf 936830091722743828) (lf 8255332435) (lf 8255332435))) (node (node (lf 13624254603) (lf 3342697) (lf 936852082760745020) (lf 13624254603)) (node (lf 129754989936780) (lf 927825091356721168) (lf 129754989936780) (lf 129754989936780)) (node (lf 48934106488855) (lf 109963378065462) (lf 48934106488855) (lf 48934106488855)) (node (lf 70926621024313) (lf 103360468910140) (lf 70926621024313) (lf 70926621024313))) (node (node (lf 1243008891927830546) (lf 123158389325840) (lf 1243008891927830546) (lf 1243008891927830546)) (node (lf 1515577) (lf 702645107840745496) (lf 1515577) (lf 1515577)) (node (lf 1153045214564843680) (lf 9150512902146787754038) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 1007735) (lf 134155384815708) (lf 1007735) (lf 1007735))) (node (node (lf 1946378259) (lf 10939662382) (lf 1946378259) (lf 1946378259)) (node (lf 70922862567481) (lf 8043744270026546003992) (lf 70922862567481) (lf 70922862567481)) (node (lf 1621361844068098148) (lf 8043744299713359953998) (lf 1621361844068098148) (lf 1621361844068098148)) (node (lf 3178773) (lf 1044912086343778316) (lf 3178773) (lf 3178773)))) (node (node (node (lf 4630683653) (lf 3342667) (lf 936846584397201458) (lf 4630683653)) (node (lf 10805813401) (lf 13422690371) (lf 10805813401) (lf 10805813401)) (node (lf 100949364644900102929465358) (lf 109963377033262) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 13724936103172250681444) (lf 936839988334166054) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 10537246859) (lf 3178869) (lf 945870276460675140) (lf 10537246859)) (node (lf 100617462112403) (lf 12079972368) (lf 100617462112403) (lf 100617462112403)) (node (lf 66526963769369) (lf 123157382692928) (lf 66526963769369) (lf 66526963769369)) (node (lf 1121531563521933496) (lf 115461539381316) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 12147990677) (lf 927848735823216664) (lf 12147990677) (lf 12147990677)) (node (lf 136901614280857) (lf 1008889885857529880) (lf 136901614280857) (lf 136901614280857)) (node (lf 1892547) (lf 8265105217603160948794) (lf 1892547) (lf 1892547)) (node (lf 2023663) (lf 828737102790721544) (lf 2023663) (lf 2023663))) (node (node (lf 14698111115) (lf 117659825102934) (lf 14698111115) (lf 14698111115)) (node (lf 1459221259480481796) (lf 927827290380156956) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 16040960235) (lf 1008923971792142422) (lf 16040960235) (lf 16040960235)) (node (lf 3490079) (lf 828743699860488212) (lf 3490079) (lf 3490079)))) (node (node (node (lf 11208302727) (lf 3539287) (lf 891813885987291192) (lf 11208302727)) (node (lf 1324114368627269638) (lf 1008923977362178134) (lf 1324114368627269638) (lf 1324114368627269638)) (node (lf 62128917192721) (lf 136347495432238) (lf 62128917192721) (lf 62128917192721)) (node (lf 139104664461493) (lf 1062972119015325738) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 13892706439) (lf 3506557) (lf 1099005860212703300) (lf 13892706439)) (node (lf 134702859460787) (lf 117659824472080) (lf 134702859460787) (lf 134702859460787)) (node (lf 1126021967331803290) (lf 1135020367875637326) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 16846315739) (lf 129757338239044) (lf 16846315739) (lf 16846315739))) (node (node (lf 12282159251) (lf 837759151358033948) (lf 12282159251) (lf 12282159251)) (node (lf 138001260109995) (lf 819738699360550936) (lf 138001260109995) (lf 138001260109995)) (node (lf 7852564549) (lf 1135020364117164096) (lf 7852564549) (lf 7852564549)) (node (lf 8657838145) (lf 74772965261320) (lf 8657838145) (lf 8657838145))) (node (node (lf 85837127663781805736280076) (lf 837769597188259894) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 127008023044231) (lf 1116991674104348700) (lf 127008023044231) (lf 127008023044231)) (node (lf 1639378441600868452) (lf 74773166587912) (lf 1639378441600868452) (lf 1639378441600868452)) (node (lf 3309867) (lf 1062930883168370708) (lf 3309867) (lf 3309867))))) (node (node (node (node (lf 90119) (lf 3522875) (lf 1098969576328691750) (lf 90119)) (node (lf 778255) (lf 1008908582051905594) (lf 778255) (lf 778255)) (node (lf 12175256455500754599946) (lf 109961632677916) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 62129856946257) (lf 122604942295052) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 13490135177) (lf 3514795) (lf 1062950674377703480) (lf 13490135177)) (node (lf 1342130966965346314) (lf 136352529055856) (lf 1342130966965346314) (lf 1342130966965346314)) (node (lf 8929206034056095482002) (lf 1008926169741606958) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16577781943) (lf 1004413779926663224) (lf 16577781943) (lf 16577781943))) (node (node (lf 10403094675) (lf 89620666875920) (lf 10403094675) (lf 10403094675)) (node (lf 65424633258007) (lf 123158724870160) (lf 65424633258007) (lf 65424633258007)) (node (lf 1843297) (lf 927841584031465526) (lf 1843297) (lf 1843297)) (node (lf 139105067245757) (lf 1098992671106433104) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 84628054252200188107210772) (lf 102265520603182) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 12685058205) (lf 927851484602286104) (lf 12685058205) (lf 12685058205)) (node (lf 16040911015) (lf 1117010368754810966) (lf 16040911015) (lf 16040911015)) (node (lf 3326217) (lf 828739303424589836) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1335443) (lf 3342661) (lf 1044928579018194986) (lf 1335443)) (node (lf 8191210140627507527822) (lf 123158389325888) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 15906463885) (lf 9298275991627431346204) (lf 15906463885) (lf 15906463885)) (node (lf 16577896691) (lf 122605479362580) (lf 16577896691) (lf 16577896691))) (node (node (lf 13624369291) (lf 3260781) (lf 1098981670956761148) (lf 13624369291)) (node (lf 11142328850567594852390) (lf 83570400100368) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 103367511432038939215151126) (lf 1135007173736103990) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 113643749955258445950812216) (lf 122608163684412) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 99516071190675) (lf 138549404860432) (lf 99516071190675) (lf 99516071190675)) (node (lf 66524816023577) (lf 702645109048705048) (lf 66524816023577) (lf 66524816023577)) (node (lf 876647) (lf 1116992771199991862) (lf 876647) (lf 876647)) (node (lf 974943) (lf 630578719186059272) (lf 974943) (lf 974943))) (node (node (lf 3959644179) (lf 100067639058486) (lf 3959644179) (lf 3959644179)) (node (lf 11806492703664705601568) (lf 9150566928849641881624) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 136904835899593) (lf 9298122896727891165262) (lf 136904835899593) (lf 136904835899593)) (node (lf 3326229) (lf 936825694481678348) (lf 3326229) (lf 3326229)))) (node (node (node (lf 10000375941) (lf 3490127) (lf 1062947375842623538) (lf 10000375941)) (node (lf 1368227) (lf 138551887888451) (lf 1368227) (lf 1368227)) (node (lf 114912858267791) (lf 927843783054671918) (lf 114912858267791) (lf 114912858267791)) (node (lf 1675407239156768868) (lf 1044957720237375526) (lf 1675407239156768868) (lf 1675407239156768868))) (node (node (lf 1155205) (lf 3252619) (lf 1062963868517138500) (lf 1155205)) (node (lf 102816619585683) (lf 113254932529168) (lf 102816619585683) (lf 102816619585683)) (node (lf 1794139) (lf 113263120908366) (lf 1794139) (lf 1794139)) (node (lf 8389615731) (lf 12818513988) (lf 8389615731) (lf 8389615731))) (node (node (lf 1677910035) (lf 1008895936929988632) (lf 1677910035) (lf 1677910035)) (node (lf 33539064487979) (lf 819754098428919832) (lf 33539064487979) (lf 33539064487979)) (node (lf 1925283) (lf 113263120072768) (lf 1925283) (lf 1925283)) (node (lf 1958079) (lf 8707691939896383438856) (lf 1958079) (lf 1958079))) (node (node (lf 15944730714125) (lf 123157383241824) (lf 15944730714125) (lf 15944730714125)) (node (lf 12027664488512300269574) (lf 85769423536156) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 16040943787) (lf 1135026961187209306) (lf 16040943787) (lf 16040943787)) (node (lf 3227941) (lf 7674692292762348781588) (lf 3227941) (lf 3227941)))) (node (node (node (lf 13356032135) (lf 3293529) (lf 101160975892536) (lf 13356032135)) (node (lf 1035927981061849222) (lf 1135024764781297750) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 15101206735) (lf 119860189937710) (lf 15101206735) (lf 15101206735)) (node (lf 2023543) (lf 97862910771250) (lf 2023543) (lf 2023543))) (node (node (lf 44531361898505) (lf 3408255) (lf 1062958370959065158) (lf 44531361898505)) (node (lf 134702591025301) (lf 136351522422800) (lf 134702591025301) (lf 134702591025301)) (node (lf 68725718605853) (lf 1117010367412633686) (lf 68725718605853) (lf 68725718605853)) (node (lf 16846119099) (lf 909835989198389318) (lf 16846119099) (lf 16846119099))) (node (node (lf 14429905047) (lf 109964250284060) (lf 14429905047) (lf 14429905047)) (node (lf 9224227824150619963546) (lf 8264961083723387158552) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 16443580645) (lf 1135024762163740736) (lf 16443580645) (lf 16443580645)) (node (lf 141304157634784) (lf 936823495189987336) (lf 141304157634784) (lf 141304157634784))) (node (node (lf 103914654638229) (lf 109964250497078) (lf 103914654638229) (lf 103914654638229)) (node (lf 8486466154191170060422) (lf 900819991501651996) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16980484325) (lf 1004411577682149384) (lf 16980484325) (lf 16980484325)) (node (lf 3440943) (lf 6936804525309719674918) (lf 3440943) (lf 3440943))))) (node (node (node (node (lf 548883) (lf 3375425) (lf 6936777505910978658346) (lf 548883)) (node (lf 1319055) (lf 1116994973108994106) (lf 1319055) (lf 1319055)) (node (lf 14698537163) (lf 8043708243428550230044) (lf 14698537163) (lf 14698537163)) (node (lf 13577380161132323242088) (lf 1099000914021089292) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 1812045835) (lf 3228003) (lf 103359999148092) (lf 1812045835)) (node (lf 129205167022219) (lf 1135043458626453624) (lf 129205167022219) (lf 129205167022219)) (node (lf 16376283284) (lf 123152819290158) (lf 16376283284) (lf 16376283284)) (node (lf 66528440393785) (lf 101160975851576) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 14161207443) (lf 102265520603152) (lf 14161207443) (lf 14161207443)) (node (lf 101717107957927) (lf 1008919572671741968) (lf 101717107957927) (lf 101717107957927)) (node (lf 106390194929471084095537232) (lf 1116992771199598646) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (node (lf 1153060609606975724) (lf 1098993770618060882) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 101715094446217) (lf 13422321710) (lf 101715094446217) (lf 101715094446217)) (node (lf 1135011022429913244) (lf 109961364242456) (lf 1135011022429913244) (lf 1135011022429913244)) (node (lf 9076870068535266164902) (lf 1117012567778066522) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3260685) (lf 7674692288364302270476) (lf 3260685) (lf 3260685)))) (node (node (node (lf 872488965) (lf 3260743) (lf 6936804531906789441586) (lf 872488965)) (node (lf 4362346525) (lf 136352529055808) (lf 4362346525) (lf 4362346525)) (node (lf 129756332376204) (lf 13423247406) (lf 129756332376204) (lf 129756332376204)) (node (lf 16577880275) (lf 1004400584578973734) (lf 16577880275) (lf 16577880275))) (node (node (lf 15944059559947) (lf 3375473) (lf 108857557303364) (lf 15944059559947)) (node (lf 32439284424723) (lf 98966515712016) (lf 32439284424723) (lf 32439284424723)) (node (lf 1108007568553951430) (lf 1008908583192756282) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 136905775554793) (lf 122608834625604) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 12147925139) (lf 107214464548888) (lf 12147925139) (lf 12147925139)) (node (lf 12416639157) (lf 9150287705672744402968) (lf 12416639157) (lf 12416639157)) (node (lf 13060808272824844976194) (lf 1008908577555349562) (lf 13060808272824844976194) (lf 13060808272824844976194)) (node (lf 2105591) (lf 747672309497905160) (lf 2105591) (lf 2105591))) (node (node (lf 85232590957988797898440714) (lf 12080930880) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 614467) (lf 9298167903037351002136) (lf 614467) (lf 614467)) (node (lf 1117020816129425608) (lf 9298140911126400680014) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3375389) (lf 1062926485121892364) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1543577607) (lf 3162451) (lf 7305757431078695960632) (lf 1543577607)) (node (lf 2392164) (lf 1008919579315667022) (lf 2392164) (lf 2392164)) (node (lf 8191291231262545068174) (lf 1116994970222805038) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 16980549875) (lf 122606955561002) (lf 16980549875) (lf 16980549875))) (node (node (lf 3154255887) (lf 3506553) (lf 6174736452) (lf 3154255887)) (node (lf 8929061901273753084066) (lf 7516569616) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 51133398212635) (lf 13423247472) (lf 51133398212635) (lf 51133398212635)) (node (lf 8255332443) (lf 6376095812) (lf 8255332443) (lf 8255332443))) (node (node (lf 3691175955) (lf 1116982327987077144) (lf 3691175955) (lf 3691175955)) (node (lf 32439015923739) (lf 927840489486008344) (lf 32439015923739) (lf 32439015923739)) (node (lf 1876069) (lf 13422690368) (lf 1876069) (lf 1876069)) (node (lf 8658067569) (lf 7748479262460251439112) (lf 8658067569) (lf 8658067569))) (node (node (lf 18143888187405) (lf 12080513091) (lf 18143888187405) (lf 18143888187405)) (node (lf 118211393167559) (lf 837768497206870044) (lf 118211393167559) (lf 118211393167559)) (node (lf 9224444023324234301610) (lf 14965833791) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3162407) (lf 936830091722784788) (lf 3162407) (lf 3162407)))) (node (node (node (lf 13745036271621) (lf 3490139) (lf 1098979471933341752) (lf 13745036271621)) (node (lf 12416508041) (lf 119857707090010) (lf 12416508041) (lf 12416508041)) (node (lf 1728595) (lf 138551887888430) (lf 1728595) (lf 1728595)) (node (lf 7986896983) (lf 936853737799548978) (lf 7986896983) (lf 7986896983))) (node (node (lf 10035389081661512728588) (lf 3539327) (lf 1098992666073038928) (lf 10035389081661512728588)) (node (lf 1098979476296319124) (lf 1116992771199516688) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 12839492374438441861148) (lf 1117012566435889242) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 68727732019293) (lf 122608834805830) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 31337759301653) (lf 981874339434151964) (lf 31337759301653) (lf 31337759301653)) (node (lf 68723839311931) (lf 837753097870065688) (lf 68723839311931) (lf 68723839311931)) (node (lf 7449944167) (lf 136347495825472) (lf 7449944167) (lf 7449944167)) (node (lf 3219847) (lf 6789068428839538032652) (lf 3219847) (lf 3219847))) (node (node (lf 846764701413228684) (lf 1008906383028650038) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 128106595147913) (lf 8264979100320919928860) (lf 128106595147913) (lf 128106595147913)) (node (lf 1957999) (lf 945830694914506760) (lf 1957999) (lf 1957999)) (node (lf 3162419) (lf 7305757421183091310630) (lf 3162419) (lf 3162419))))) (node (node (node (node (lf 1204357) (lf 3506497) (lf 828755795830571050) (lf 1204357)) (node (lf 1269903) (lf 13423370304) (lf 1269903) (lf 1269903)) (node (lf 14698504331) (lf 8043744272225569259548) (lf 14698504331) (lf 14698504331)) (node (lf 7986913395) (lf 81370236354580) (lf 7986913395) (lf 7986913395))) (node (node (lf 5033385995) (lf 3211625) (lf 1098981670956597308) (lf 5033385995)) (node (lf 1941675) (lf 819738698689216528) (lf 1941675) (lf 1941675)) (node (lf 1761367) (lf 138546787516462) (lf 1761367) (lf 1761367)) (node (lf 70926621122617) (lf 101161445851192) (lf 70926621122617) (lf 70926621122617))) (node (node (lf 1220629) (lf 113260637044752) (lf 1220629) (lf 1220629)) (node (lf 9076653869361651925158) (lf 1135024762163740688) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 140752589668560) (lf 1117002670965456950) (lf 140752589668560) (lf 140752589668560)) (node (lf 1139548161054703804) (lf 129749620613208) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 828746454143238280) (lf 117658683621422) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 516151) (lf 8043708241229526974488) (lf 516151) (lf 516151)) (node (lf 13282196226605860044900) (lf 1135030264822464608) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3440913) (lf 909804095509397516) (lf 3440913) (lf 3440913)))) (node (node (node (lf 1409392645) (lf 3195211) (lf 7453331380370105925682) (lf 1409392645)) (node (lf 6509830169) (lf 119860190535770) (lf 6509830169) (lf 6509830169)) (node (lf 1695823) (lf 123157382692910) (lf 1695823) (lf 1695823)) (node (lf 16309182643) (lf 105014501081126) (lf 16309182643) (lf 16309182643))) (node (node (lf 1206980094371930122) (lf 3482023) (lf 1098987168514752580) (lf 1206980094371930122)) (node (lf 1378164162030911539) (lf 927827290380009488) (lf 1378164162030911539) (lf 1378164162030911539)) (node (lf 9076798001593970114710) (lf 13423247424) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 136905641238713) (lf 114354578554943) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 10268876933) (lf 89620398735384) (lf 10268876933) (lf 10268876933)) (node (lf 16711622839) (lf 109961363701784) (lf 16711622839) (lf 16711622839)) (node (lf 1876163) (lf 109963645943866) (lf 1876163) (lf 1876163)) (node (lf 2056439) (lf 6789203534629336137736) (lf 2056439) (lf 2056439))) (node (node (lf 14698127515) (lf 13423247427) (lf 14698127515) (lf 14698127515)) (node (lf 1728707) (lf 98966515859484) (lf 1728707) (lf 1728707)) (node (lf 7315742763) (lf 8265123247394833252438) (lf 7315742763) (lf 7315742763)) (node (lf 3522845) (lf 765693305077186580) (lf 3522845) (lf 3522845)))) (node (node (node (lf 2617434119) (lf 3359063) (lf 846777891189915704) (lf 2617434119)) (node (lf 1368103) (lf 1135020366734786638) (lf 1368103) (lf 1368103)) (node (lf 1712209) (lf 117653516058670) (lf 1712209) (lf 1712209)) (node (lf 16712114405) (lf 936842187357421610) (lf 16712114405) (lf 16712114405))) (node (node (lf 3154239495) (lf 3375485) (lf 127550328897604) (lf 3154239495)) (node (lf 103916265447603) (lf 102266661453840) (lf 103916265447603) (lf 103916265447603)) (node (lf 120410684874907) (lf 981897980544761934) (lf 120410684874907) (lf 120410684874907)) (node (lf 16980599027) (lf 127558314950724) (lf 16980599027) (lf 16980599027))) (node (node (lf 10268893331) (lf 89620667023388) (lf 10268893331) (lf 10268893331)) (node (lf 94905178124558541550600218) (lf 98966247964696) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 860261) (lf 981897974504865856) (lf 860261) (lf 860261)) (node (lf 8658034785) (lf 891787497708224520) (lf 8658034785) (lf 8658034785))) (node (node (lf 51131384569877) (lf 136352529547384) (lf 51131384569877) (lf 51131384569877)) (node (lf 118210990497927) (lf 963869286773473308) (lf 118210990497927) (lf 118210990497927)) (node (lf 13429788193594314408036) (lf 1004393985495842824) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3309863) (lf 1062930883168206868) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1188963496839159814) (lf 3293533) (lf 909828285704781880) (lf 1188963496839159814)) (node (lf 1908873) (lf 1135026965952036954) (lf 1908873) (lf 1908873)) (node (lf 12470512451469747699730) (lf 113257214492718) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 7986667575) (lf 122607492628530) (lf 7986667575) (lf 7986667575))) (node (node (lf 1812111379) (lf 10939293760) (lf 1062977062656868440) (lf 1812111379)) (node (lf 31339772796967) (lf 13422297104) (lf 31339772796967) (lf 31339772796967)) (node (lf 794719) (lf 1135030263480287328) (lf 794719) (lf 794719)) (node (lf 68727329366109) (lf 936859779543466058) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 31338296188949) (lf 89620667564060) (lf 31338296188949) (lf 31338296188949)) (node (lf 1423205656265465914) (lf 109961363849240) (lf 1423205656265465914) (lf 1423205656265465914)) (node (lf 7986798663) (lf 981897981886939214) (lf 7986798663) (lf 7986798663)) (node (lf 3293443) (lf 8559955859918876213260) (lf 3293443) (lf 3293443))) (node (node (lf 270351) (lf 1116999922186387510) (lf 270351) (lf 270351)) (node (lf 1044949476249747592) (lf 927827290380304412) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 7584210991) (lf 1044940126038065160) (lf 7584210991) (lf 7584210991)) (node (lf 3424567) (lf 8707709970787567370278) (lf 3424567) (lf 3424567)))))) (node (node (node (node (node (lf 90117) (lf 3391803) (lf 91265639677990) (lf 90117)) (node (lf 778267) (lf 927843788759089210) (lf 778267) (lf 778267)) (node (lf 58829979639883) (lf 963880281889751068) (lf 58829979639883) (lf 58829979639883)) (node (lf 16040911055) (lf 1004403881369075724) (lf 16040911055) (lf 16040911055))) (node (node (lf 10268778629) (lf 3440993) (lf 101161244491832) (lf 10268778629)) (node (lf 58827831894059) (lf 1135030262339436640) (lf 58827831894059) (lf 58827831894059)) (node (lf 16309248211) (lf 117655261069358) (lf 16309248211) (lf 16309248211)) (node (lf 16577880279) (lf 122607895085112) (lf 16577880279) (lf 16577880279))) (node (node (lf 5570256915) (lf 89620398407696) (lf 5570256915) (lf 5570256915)) (node (lf 65424767508503) (lf 138546787123216) (lf 65424767508503) (lf 65424767508503)) (node (lf 1827035) (lf 9150422830154240180278) (lf 1827035) (lf 1827035)) (node (lf 114852675792889672658288700) (lf 114355585384528) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 48930482233353) (lf 1135014318951071772) (lf 48930482233353) (lf 48930482233353)) (node (lf 12685107357) (lf 83570400428056) (lf 12685107357) (lf 12685107357)) (node (lf 15638257863) (lf 981902379933450326) (lf 15638257863) (lf 15638257863)) (node (lf 3211529) (lf 6936804511016068513804) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1335431) (lf 3227973) (lf 936842186350690346) (lf 1335431)) (node (lf 1826967) (lf 119857706909760) (lf 1826967) (lf 1826967)) (node (lf 8634058124478159274122) (lf 9298167905236374257692) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 8255332403) (lf 936853735786283028) (lf 8255332403) (lf 8255332403))) (node (node (lf 11476787339) (lf 3178861) (lf 8560226102284798001212) (lf 11476787339)) (node (lf 25841409253391) (lf 963853888912556048) (lf 25841409253391) (lf 25841409253391)) (node (lf 65426781003847) (lf 1008906384169500726) (lf 65426781003847) (lf 65426781003847)) (node (lf 66527500640313) (lf 122608163520572) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 1243006692703223812) (lf 10939662352) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 35737953558553) (lf 810733705034432536) (lf 35737953558553) (lf 35737953558553)) (node (lf 843877) (lf 9150566945342316298294) (lf 843877) (lf 843877)) (node (lf 1007727) (lf 1062977062656868447) (lf 1007727) (lf 1007727))) (node (node (lf 1946378251) (lf 7516741678) (lf 1946378251) (lf 1946378251)) (node (lf 11806208975238779568160) (lf 963853890657894424) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 136904835915977) (lf 8265105228598277226574) (lf 136904835915977) (lf 136904835915977)) (node (lf 3195157) (lf 1062926485121695756) (lf 3195157) (lf 3195157)))) (node (node (node (lf 565253) (lf 3359055) (lf 97862441009202) (lf 565253)) (node (lf 15100813469) (lf 13423370352) (lf 15100813469) (lf 15100813469)) (node (lf 100949364644900102929432590) (lf 100063074762798) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 1675407239156768882) (lf 1004418176765280294) (lf 1675407239156768882) (lf 1675407239156768882))) (node (node (lf 1155211) (lf 3277173) (lf 114355115524164) (lf 1155211)) (node (lf 133602945179827) (lf 102258474074128) (lf 133602945179827) (lf 133602945179827)) (node (lf 1549304248956297302) (lf 12080513088) (lf 1549304248956297302) (lf 1549304248956297302)) (node (lf 1153058410315186360) (lf 115455096930372) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 12147925125) (lf 963859940656201752) (lf 12147925125) (lf 12147925125)) (node (lf 16711622809) (lf 83570400280600) (lf 16711622809) (lf 16711622809)) (node (lf 1892515) (lf 9298167921729048674362) (lf 1892515) (lf 1892515)) (node (lf 2023647) (lf 7453313342881852227592) (lf 2023647) (lf 2023647))) (node (node (lf 14698373275) (lf 117660831875158) (lf 14698373275) (lf 14698373275)) (node (lf 1459221259480481796) (lf 963856087935991836) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 16846266603) (lf 9298167937122211463254) (lf 16846266603) (lf 16846266603)) (node (lf 3522847) (lf 7674674278363839266836) (lf 3522847) (lf 3522847)))) (node (node (node (lf 13355786375) (lf 3211609) (lf 909828284765208632) (lf 13355786375)) (node (lf 1324114369164140550) (lf 117658683834454) (lf 1324114369164140550) (lf 1324114369164140550)) (node (lf 1513271053890756686) (lf 138546787123246) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 16980549813) (lf 1004403883919212594) (lf 16980549813) (lf 16980549813))) (node (node (lf 113259295359110) (lf 3539325) (lf 1099008059235991620) (lf 113259295359110)) (node (lf 134702322573461) (lf 119858847760400) (lf 134702322573461) (lf 134702322573461)) (node (lf 9224371956382669815962) (lf 981902378591273046) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 16846315707) (lf 134153237332036) (lf 16846315707) (lf 16846315707))) (node (node (lf 14429642899) (lf 89620667170844) (lf 14429642899) (lf 14429642899)) (node (lf 7010609527555859234970) (lf 900819991233216536) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 958565) (lf 981902372551442496) (lf 958565) (lf 958565)) (node (lf 17249050873) (lf 1044909887320522760) (lf 17249050873) (lf 17249050873))) (node (node (lf 85837127663780156267462668) (lf 100066497396790) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 8486466157489772093634) (lf 1135006072613863452) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 16980484331) (lf 122604673859592) (lf 16980484331) (lf 16980484331)) (node (lf 3326251) (lf 6936741474914936373286) (lf 3326251) (lf 3326251))))) (node (node (node (node (lf 155655) (lf 3178813) (lf 7674737338654227218470) (lf 155655)) (node (lf 86441664369572614215221262) (lf 1008913531397734458) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 12175328513094792527882) (lf 1117002669220626460) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 70926084186217) (lf 936825694683004940) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 900803497552822404) (lf 3539297) (lf 891816085010546748) (lf 900803497552822404)) (node (lf 12550758539) (lf 138549404860528) (lf 12550758539) (lf 12550758539)) (node (lf 16443400341) (lf 119854284357678) (lf 16443400341) (lf 16443400341)) (node (lf 16577650871) (lf 936853738202202168) (lf 16577650871) (lf 16577650871))) (node (node (lf 12013707411) (lf 10939121680) (lf 12013707411) (lf 12013707411)) (node (lf 65424633159703) (lf 13422690320) (lf 65424633159703) (lf 65424633159703)) (node (lf 53332555800657) (lf 963870381587300406) (lf 53332555800657) (lf 53332555800657)) (node (lf 141304224719085) (lf 122609640112210) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 84628054252200188107210760) (lf 10939269166) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 16980091061) (lf 963880281621315608) (lf 16980091061) (lf 16980091061)) (node (lf 16577781959) (lf 1135024767264325718) (lf 16577781959) (lf 16577781959)) (node (lf 3178765) (lf 8560117989505461846028) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1597587) (lf 3162439) (lf 1062942977796112426) (lf 1597587)) (node (lf 1318945) (lf 10939662400) (lf 1318945) (lf 1318945)) (node (lf 15906513037) (lf 100067638165550) (lf 15906513037) (lf 15906513037)) (node (lf 16846332147) (lf 1044916484390510612) (lf 16846332147) (lf 16846332147))) (node (node (lf 13624500363) (lf 3309933) (lf 1062952873400959036) (lf 13624500363)) (node (lf 11142328850567594852366) (lf 1116976278524854288) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 103367511432038939215052822) (lf 102266661503034) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 113643491687329514818043960) (lf 1099000917242314812) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 10268876947) (lf 138551552344080) (lf 10268876947) (lf 10268876947)) (node (lf 1405189058732695606) (lf 900805697581842456) (lf 1405189058732695606) (lf 1405189058732695606)) (node (lf 942183) (lf 9298276005921082507318) (lf 942183) (lf 942183)) (node (lf 909407) (lf 6936642379230459625480) (lf 909407) (lf 909407))) (node (node (lf 6107127827) (lf 100067638272054) (lf 6107127827) (lf 6107127827)) (node (lf 11806492703664705568800) (lf 9298140881439586730008) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 16712016101) (lf 8265123242996786741326) (lf 16712016101) (lf 16712016101)) (node (lf 3424537) (lf 1044912086343942156) (lf 3424537) (lf 3424537)))) (node (node (node (lf 81373256810629) (lf 3539279) (lf 1098976173398458418) (lf 81373256810629)) (node (lf 1400995) (lf 138551888470140) (lf 1400995) (lf 1400995)) (node (lf 131405532717255) (lf 981886979388424238) (lf 131405532717255) (lf 131405532717255)) (node (lf 139104933028083) (lf 1004400584847409194) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 1286285) (lf 3375481) (lf 1098992666072973380) (lf 1286285)) (node (lf 133603213631667) (lf 117653515911184) (lf 133603213631667) (lf 133603213631667)) (node (lf 51133398278219) (lf 117661167419478) (lf 51133398278219) (lf 51133398278219)) (node (lf 8389615723) (lf 6376063044) (lf 8389615723) (lf 8389615723))) (node (node (lf 1677910023) (lf 1008913529116033048) (lf 1677910023) (lf 1677910023)) (node (lf 67624059232307) (lf 837768496938434584) (lf 67624059232307) (lf 67624059232307)) (node (lf 1990851) (lf 117661166649408) (lf 1990851) (lf 1990851)) (node (lf 9445859000902036996286) (lf 846751501300236296) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 33537051025429) (lf 123157382692931) (lf 33537051025429) (lf 33537051025429)) (node (lf 12027736546106338197510) (lf 1116978477548290076) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 16846250187) (lf 1117015860944175200) (lf 16846250187) (lf 16846250187)) (node (lf 3260709) (lf 846758099712180244) (lf 3260709) (lf 3260709)))) (node (node (node (lf 7305658333200028598407) (lf 3342681) (lf 101161244327992) (lf 7305658333200028598407)) (node (lf 1515687) (lf 1135024766928781398) (lf 1515687) (lf 1515687)) (node (lf 123709085573321) (lf 123158724870190) (lf 123709085573321) (lf 123709085573321)) (node (lf 8121147507) (lf 122607492431922) (lf 8121147507) (lf 8121147507))) (node (node (lf 18143082815497) (lf 3441023) (lf 945870276863344720) (lf 18143082815497)) (node (lf 134702859460757) (lf 138550545711120) (lf 134702859460757) (lf 134702859460757)) (node (lf 68725987057693) (lf 1135024765922148438) (lf 68725987057693) (lf 68725987057693)) (node (lf 9298289549712696230074) (lf 936857586962661446) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 7896026202252887867526) (lf 927831143905607708) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 9224227823600260169882) (lf 819738702581776408) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 16443613413) (lf 123152819290176) (lf 16443613413) (lf 16443613413)) (node (lf 3162371) (lf 936823495458422792) (lf 3162371) (lf 3162371))) (node (node (lf 6936696433977169445004) (lf 927841589735833654) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 8486466157489704943750) (lf 8264961085922410414108) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16980484325) (lf 909801897895477256) (lf 16980484325) (lf 16980484325)) (node (lf 3457327) (lf 828753595465138214) (lf 3457327) (lf 3457327))))) (node (node (node (node (lf 9518817189505810874372) (lf 3408193) (lf 801734196724121642) (lf 9518817189505810874372)) (node (lf 1564833) (lf 1135009371618508858) (lf 1564833) (lf 1564833)) (node (lf 15772278987) (lf 8265069172313467502620) (lf 15772278987) (lf 15772278987)) (node (lf 13577380161132323242064) (lf 1004406080929234964) (lf 13577380161132323242064) (lf 13577380161132323242064))) (node (node (lf 2885787659) (lf 3309923) (lf 103360267583548) (lf 2885787659)) (node (lf 1053944578863022218) (lf 702645106632753168) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 16376283284) (lf 1117015860944044078) (lf 16376283284) (lf 16376283284)) (node (lf 66528440295513) (lf 105015709204536) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 12013756563) (lf 10939269136) (lf 12013756563) (lf 12013756563)) (node (lf 100617327796375) (lf 1117005965339246608) (lf 100617327796375) (lf 100617327796375)) (node (lf 106390194929471084095537184) (lf 1135007169977516086) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 9445872513900345131196) (lf 6376095832) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 6789122479188201341064) (lf 13423370286) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 1564735) (lf 1117002668952191000) (lf 1564735) (lf 1564735)) (node (lf 1908841) (lf 1135026966287581274) (lf 1908841) (lf 1908841)) (node (lf 3293453) (lf 846753701665669132) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1409359877) (lf 3293511) (lf 828760192534904882) (lf 1409359877)) (node (lf 6509830173) (lf 138549404860480) (lf 6509830173) (lf 6509830173)) (node (lf 129756332376204) (lf 113261777895470) (lf 129756332376204) (lf 129756332376204)) (node (lf 16577880243) (lf 1004403883113906214) (lf 16577880243) (lf 16577880243))) (node (node (lf 15944059559941) (lf 3408241) (lf 108857825738820) (lf 15944059559941)) (node (lf 63225878470707) (lf 837755296490422288) (lf 63225878470707) (lf 63225878470707)) (node (lf 999917328870719638) (lf 102266661896250) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 136905775554745) (lf 111063492804676) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 99516339658901) (lf 819744752580083736) (lf 99516339658901) (lf 99516339658901)) (node (lf 101717107974297) (lf 9297861658262689251352) (lf 101717107974297) (lf 101717107974297)) (node (lf 1892581) (lf 102262098100282) (lf 1892581) (lf 1892581)) (node (lf 2105583) (lf 6789167505832317108232) (lf 2105583) (lf 2105583))) (node (node (lf 10537361555) (lf 12080144448) (lf 10537361555) (lf 10537361555)) (node (lf 680003) (lf 1116976278525575192) (lf 680003) (lf 680003)) (node (lf 1925227) (lf 1008919573745631310) (lf 1925227) (lf 1925227)) (node (lf 3391773) (lf 1098955282677727244) (lf 3391773) (lf 3391773)))) (node (node (node (lf 2617319431) (lf 3195219) (lf 7453331383668640809016) (lf 2617319431)) (node (lf 19596607492) (lf 113260637323342) (lf 19596607492) (lf 19596607492)) (node (lf 8781650092566125297806) (lf 1135009369000722478) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 16443662517) (lf 891817740988891178) (lf 16443662517) (lf 16443662517))) (node (node (lf 5301739535) (lf 3539321) (lf 127550328864836) (lf 5301739535)) (node (lf 8929043885775664726162) (lf 136347495284752) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 67626072694811) (lf 136352865091704) (lf 67626072694811) (lf 67626072694811)) (node (lf 8255332411) (lf 14966030404) (lf 8255332411) (lf 8255332411))) (node (node (lf 5838659603) (lf 1116999920173121560) (lf 5838659603) (lf 5838659603)) (node (lf 67623924949035) (lf 963869286505037848) (lf 67623924949035) (lf 67623924949035)) (node (lf 7315726437) (lf 136352864600128) (lf 7315726437) (lf 7315726437)) (node (lf 8658067553) (lf 846751502642413576) (lf 8658067553) (lf 8658067553))) (node (node (lf 33537319477261) (lf 13087703152) (lf 33537319477261) (lf 33537319477261)) (node (lf 127007486189767) (lf 98966516006940) (lf 127007486189767) (lf 127007486189767)) (node (lf 1941613) (lf 12818571332) (lf 1941613) (lf 1941613)) (node (lf 3211559) (lf 81369766592532) (lf 3211559) (lf 3211559)))) (node (node (node (lf 9739988966106397196292) (lf 3178845) (lf 891813887195267128) (lf 9739988966106397196292)) (node (lf 15637733513) (lf 1117012565295038554) (lf 15637733513) (lf 15637733513)) (node (lf 63227757748243) (lf 963883575726948398) (lf 63227757748243) (lf 63227757748243)) (node (lf 7986896951) (lf 936846585403932722) (lf 7986896951) (lf 7986896951))) (node (node (lf 10035389081661512728584) (lf 10939293712) (lf 1044949469739319376) (lf 10035389081661512728584)) (node (lf 1098981675319574676) (lf 102258876825616) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 1567320846287716380) (lf 1135026964945403994) (lf 1567320846287716380) (lf 1567320846287716380)) (node (lf 68727732019261) (lf 1044943972181205062) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 48929945346069) (lf 981891931620196380) (lf 48929945346069) (lf 48929945346069)) (node (lf 68723570860061) (lf 900822190256504856) (lf 68723570860061) (lf 68723570860061)) (node (lf 7986815079) (lf 138546787516480) (lf 7986815079) (lf 7986815079)) (node (lf 3227907) (lf 666609715228344332) (lf 3227907) (lf 3227907))) (node (node (lf 846763051944411276) (lf 100066497790006) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 128107132035209) (lf 837755300114546716) (lf 128107132035209) (lf 128107132035209)) (node (lf 7584211051) (lf 1004418174752014344) (lf 7584211051) (lf 7584211051)) (node (lf 3195187) (lf 7674692302657953431590) (lf 3195187) (lf 3195187))))) (node (node (node (node (lf 1335429) (lf 3522881) (lf 846770192997908522) (lf 1335429)) (node (lf 1564827) (lf 113260637044800) (lf 1564827) (lf 1564827)) (node (lf 15772246155) (lf 8265105201110486532124) (lf 15772246155) (lf 15772246155)) (node (lf 7852679251) (lf 122605479165972) (lf 7852679251) (lf 7852679251))) (node (node (lf 5033517067) (lf 3228009) (lf 7674737350748855124028) (lf 5033517067)) (node (lf 1548429) (lf 837753097467133968) (lf 1548429) (lf 1548429)) (node (lf 48934106587207) (lf 1135043453861691438) (lf 48934106587207) (lf 48934106587207)) (node (lf 66528306077785) (lf 1062950674377728056) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 15944596496403) (lf 117658683621392) (lf 15944596496403) (lf 15944596496403)) (node (lf 9076653869361651925142) (lf 123152819290128) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 123709957996704) (lf 1135017069474971702) (lf 123709957996704) (lf 123709957996704)) (node (lf 1153060609204256956) (lf 129757338239064) (lf 1153060609204256956) (lf 1153060609204256956))) (node (node (lf 828750302635278472) (lf 119857706909742) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 516143) (lf 8265069170114444247064) (lf 516143) (lf 516143)) (node (lf 1621357445551800420) (lf 136352864600176) (lf 1621357445551800420) (lf 1621357445551800420)) (node (lf 3457297) (lf 936825693676273676) (lf 3457297) (lf 3457297)))) (node (node (node (lf 106501) (lf 3244363) (lf 7674692309255023198258) (lf 106501)) (node (lf 4362346513) (lf 123158725419104) (lf 4362346513) (lf 4362346513)) (node (lf 44535523139655) (lf 12080513070) (lf 44535523139655) (lf 44535523139655)) (node (lf 2007157) (lf 91265841004582) (lf 2007157) (lf 2007157))) (node (node (lf 1206980094170578948) (lf 3506545) (lf 936859778536783940) (lf 1206980094170578948)) (node (lf 1378164161762451474) (lf 1008892084880637968) (lf 1378164161762451474) (lf 1378164161762451474)) (node (lf 66526963769431) (lf 113261777895488) (lf 66526963769431) (lf 66526963769431)) (node (lf 1153058410315284712) (lf 114362027737156) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 12147957909) (lf 83567380529176) (lf 12147957909) (lf 12147957909)) (node (lf 136901614297241) (lf 927825091356901400) (lf 136901614297241) (lf 136901614297241)) (node (lf 1876131) (lf 1117002671233892410) (lf 1876131) (lf 1876131)) (node (lf 2056431) (lf 6936777487219280986120) (lf 2056431) (lf 2056431))) (node (node (lf 12550627475) (lf 13423370420) (lf 12550627475) (lf 12550627475)) (node (lf 178127595151426) (lf 837755296490569756) (lf 178127595151426) (lf 178127595151426)) (node (lf 7449960491) (lf 981902374027870294) (lf 7449960491) (lf 7449960491)) (node (lf 3359007) (lf 801722102096216084) (lf 3359007) (lf 3359007)))) (node (node (node (lf 4765048839) (lf 3424599) (lf 8560136028093227171896) (lf 4765048839)) (node (lf 30239724199943) (lf 981902377450422358) (lf 30239724199943) (lf 30239724199943)) (node (lf 62128917192783) (lf 119852807749678) (lf 62128917192783) (lf 62128917192783)) (node (lf 136905641205941) (lf 1004418177033715754) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 5301723143) (lf 3391869) (lf 129749620588612) (lf 5301723143)) (node (lf 101716973740181) (lf 12080119824) (lf 101716973740181) (lf 101716973740181)) (node (lf 1126021967331868874) (lf 1008919578309034062) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 16980599019) (lf 129749620391999) (lf 16980599019) (lf 16980599019))) (node (node (lf 10268893319) (lf 98966986522652) (lf 10268893319) (lf 10268893319)) (node (lf 103916399648939) (lf 1116991673835913240) (lf 103916399648939) (lf 103916399648939)) (node (lf 7852630117) (lf 1008919572671742016) (lf 7852630117) (lf 7852630117)) (node (lf 8658034753) (lf 909801896486141960) (lf 8658034753) (lf 8658034753))) (node (node (lf 51131384569869) (lf 138550546030716) (lf 51131384569869) (lf 51131384569869)) (node (lf 127008023109831) (lf 981883685282988060) (lf 127008023109831) (lf 127008023109831)) (node (lf 1639371844329750628) (lf 1004400582565707784) (lf 1639371844329750628) (lf 1639371844329750628)) (node (lf 3326247) (lf 1098959680724041748) (lf 3326247) (lf 3326247)))) (node (node (node (lf 1188963496839159812) (lf 3342685) (lf 936849883469054008) (lf 1188963496839159812)) (node (lf 15637880969) (lf 123156241973344) (lf 15637880969) (lf 15637880969)) (node (lf 12470512453668770955282) (lf 1117005965339246638) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 16712130803) (lf 1062954527366152242) (lf 16712130803) (lf 16712130803))) (node (node (lf 3422724115) (lf 113260637044803) (lf 9003074085033454960744) (lf 3422724115)) (node (lf 31339772796951) (lf 113254932676624) (lf 31339772796951) (lf 31339772796951)) (node (lf 778331) (lf 136351522422896) (lf 778331) (lf 778331)) (node (lf 68727329366077) (lf 122609103241290) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 31337759285257) (lf 107212853608476) (lf 31337759285257) (lf 31337759285257)) (node (lf 1423205656064114716) (lf 927825091357048856) (lf 1423205656064114716) (lf 1423205656064114716)) (node (lf 7986798631) (lf 1008919579651211342) (lf 7986798631) (lf 7986798631)) (node (lf 3318163) (lf 747674508521160716) (lf 3318163) (lf 3318163))) (node (node (lf 516129) (lf 1135007172595253302) (lf 516129) (lf 516129)) (node (lf 127556839325832) (lf 1008892084880932892) (lf 127556839325832) (lf 127556839325832)) (node (lf 7449960527) (lf 1044909887320743944) (lf 7449960527) (lf 7449960527)) (node (lf 3178809) (lf 9002857875967457067046) (lf 3178809) (lf 3178809)))))) (node (node (node (node (node (lf 155653) (lf 3473723) (lf 1044926379994939430) (lf 155653)) (node (lf 188431) (lf 963872585778118714) (lf 188431) (lf 188431)) (node (lf 50033081278475) (lf 981894680399265820) (lf 50033081278475) (lf 50033081278475)) (node (lf 131407344877774) (lf 105012756250636) (lf 131407344877774) (lf 131407344877774))) (node (node (lf 110511187370117) (lf 3473761) (lf 1044936275599753272) (lf 110511187370117)) (node (lf 1342104577880973322) (lf 1135030264486920288) (lf 1342104577880973322) (lf 1342104577880973322)) (node (lf 14698569875) (lf 1117010363385823278) (lf 14698569875) (lf 14698569875)) (node (lf 16577880247) (lf 891813887665029176) (lf 16577880247) (lf 16577880247))) (node (node (lf 5570453523) (lf 83567380201488) (lf 5570453523) (lf 5570453523)) (node (lf 30239992635415) (lf 113263120072720) (lf 30239992635415) (lf 30239992635415)) (node (lf 1827031) (lf 9297996782744185028662) (lf 1827031) (lf 1827031)) (node (lf 114852675792889672121417788) (lf 1062963874087403600) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 48932092846089) (lf 12080930862) (lf 48932092846089) (lf 48932092846089)) (node (lf 16980091067) (lf 1116976278525181976) (lf 16980091067) (lf 16980091067)) (node (lf 15638257831) (lf 1008923977697722454) (lf 15638257831) (lf 15638257831)) (node (lf 3227913) (lf 828739301813977100) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1204363) (lf 3260741) (lf 93464394498090) (lf 1204363)) (node (lf 1564815) (lf 119859854393408) (lf 1564815) (lf 1564815)) (node (lf 15906513099) (lf 1116978477548830748) (lf 15906513099) (lf 15906513099)) (node (lf 7718199347) (lf 936830092729516052) (lf 7718199347) (lf 7718199347))) (node (node (lf 13624270987) (lf 3195245) (lf 1044938474623008828) (lf 13624270987)) (node (lf 61026049810471) (lf 981868287690473488) (lf 61026049810471) (lf 61026049810471)) (node (lf 47834326425623) (lf 100067638640694) (lf 47834326425623) (lf 47834326425623)) (node (lf 113643749955258445950943320) (lf 936852082962071612) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 1243008891726479364) (lf 136350381572112) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 66524816023607) (lf 6715317487938654404632) (lf 66524816023607) (lf 66524816023607)) (node (lf 876645) (lf 1008906379606097974) (lf 876645) (lf 876645)) (node (lf 1007711) (lf 1099008066416705644) (lf 1007711) (lf 1007711))) (node (node (lf 3959660571) (lf 136350381572142) (lf 3959660571) (lf 3959660571)) (node (lf 11806492703664705601592) (lf 9150548914451132366872) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 16712016103) (lf 963883577471844430) (lf 16712016103) (lf 16712016103)) (node (lf 3277077) (lf 1098955282677530636) (lf 3277077) (lf 3277077)))) (node (node (node (lf 9463472261) (lf 3440975) (lf 97862709444658) (lf 9463472261)) (node (lf 15100813465) (lf 136352865214584) (lf 15100813465) (lf 15100813465)) (node (lf 114912858300615) (lf 102258876825646) (lf 114912858300615) (lf 114912858300615)) (node (lf 1675405039932162148) (lf 122606687322150) (lf 1675405039932162148) (lf 1675405039932162148))) (node (node (lf 10537246853) (lf 3309941) (lf 114355383959620) (lf 10537246853)) (node (lf 102816485367955) (lf 4295344144) (lf 102816485367955) (lf 102816485367955)) (node (lf 1549291054346977304) (lf 136351522422848) (lf 1549291054346977304) (lf 1549291054346977304)) (node (lf 1153058410180968632) (lf 122609640030276) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 6641530511650192507012) (lf 963877532842246168) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 1116994424628740248) (lf 1116976278525034520) (lf 1116994424628740248) (lf 1116994424628740248)) (node (lf 1990891) (lf 1135009369001164858) (lf 1990891) (lf 1990891)) (node (lf 2023615) (lf 7674674271766769500168) (lf 2023615) (lf 2023615))) (node (node (lf 8043618171440365453450) (lf 119858848358490) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1630279) (lf 981870486713909276) (lf 1630279) (lf 1630279)) (node (lf 15906726091) (lf 1117010363386036310) (lf 15906726091) (lf 15906726091)) (node (lf 3178789) (lf 828743701471100948) (lf 3178789) (lf 3178789)))) (node (node (node (lf 13355835527) (lf 3227993) (lf 936849882932084792) (lf 13355835527)) (node (lf 12282290311) (lf 1117010366271782998) (lf 12282290311) (lf 12282290311)) (node (lf 1513262256791076880) (lf 113263120072750) (lf 1513262256791076880) (lf 1513262256791076880)) (node (lf 16443547829) (lf 846774592856358962) (lf 16443547829) (lf 16443547829))) (node (node (lf 9346855575561) (lf 3359103) (lf 936857580050448454) (lf 9346855575561)) (node (lf 103916265447573) (lf 123157382692880) (lf 103916265447573) (lf 103916265447573)) (node (lf 68725987057755) (lf 1008923976355545174) (lf 68725987057755) (lf 68725987057755)) (node (lf 16846250203) (lf 134148203995204) (lf 16846250203) (lf 16846250203))) (node (node (lf 12282159239) (lf 107212853215260) (lf 12282159239) (lf 12282159239)) (node (lf 9224227824150620029098) (lf 7600878297068635340824) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 827461) (lf 1008923970718318656) (lf 827461) (lf 827461)) (node (lf 17249050849) (lf 1062924286098440200) (lf 17249050849) (lf 17249050849))) (node (node (lf 85837127663781805736230924) (lf 107214598045750) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 7896134315035445444742) (lf 6863008536317934354460) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 16980484331) (lf 891817738707189768) (lf 16980484331) (lf 16980484331)) (node (lf 3359023) (lf 765703200681836582) (lf 3359023) (lf 3359023))))) (node (node (node (node (lf 548871) (lf 3277117) (lf 936839987864404006) (lf 548871)) (node (lf 1319067) (lf 102265521045562) (lf 1319067) (lf 1319067)) (node (lf 12175328519691862294538) (lf 1135017067730141212) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 62129722695761) (lf 122604942458892) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 1138699) (lf 3162467) (lf 936852081955340348) (lf 1138699)) (node (lf 15772115115) (lf 138551552344176) (lf 15772115115) (lf 15772115115)) (node (lf 1999058) (lf 1117012562409111598) (lf 1999058) (lf 1999058)) (node (lf 9150697582724241866934) (lf 936849883938816056) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 14161191059) (lf 12080930832) (lf 14161191059) (lf 14161191059)) (node (lf 93696104730989123407855638) (lf 136352864600080) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 70925010313305) (lf 1008906378532094006) (lf 70925010313305) (lf 70925010313305)) (node (lf 141304224719037) (lf 1044950569250971730) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 84122774184073) (lf 4496818222) (lf 84122774184073) (lf 84122774184073)) (node (lf 139100905971869) (lf 981894680130830360) (lf 139100905971869) (lf 139100905971869)) (node (lf 16577781927) (lf 1008926176720978010) (lf 16577781927) (lf 16577781927)) (node (lf 3195149) (lf 9002839847275296391180) (lf 3195149) (lf 3195149)))) (node (node (node (lf 7158066364012550996100) (lf 3211591) (lf 1098971775351947306) (lf 7158066364012550996100)) (node (lf 2214830105) (lf 13087146048) (lf 2214830105) (lf 2214830105)) (node (lf 15839396042) (lf 102266661453870) (lf 15839396042) (lf 15839396042)) (node (lf 16443662547) (lf 1062954525352886292) (lf 16443662547) (lf 16443662547))) (node (node (lf 7453250302387237781643) (lf 3342701) (lf 8707908141265799938108) (lf 7453250302387237781643)) (node (lf 11142328850567594819598) (lf 1134990677302771728) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 135804116164807) (lf 109963646500922) (lf 135804116164807) (lf 135804116164807)) (node (lf 113643749955258445145505848) (lf 108864469516356) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 99516339626131) (lf 878287699444989976) (lf 99516339626131) (lf 99516339626131)) (node (lf 1405189058262908952) (lf 8043483061248158040088) (lf 1405189058262908952) (lf 1405189058262908952)) (node (lf 942187) (lf 109963645550650) (lf 942187) (lf 942187)) (node (lf 115457138689183988937637950) (lf 666607516205088776) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 3959644171) (lf 102266662314042) (lf 3959644171) (lf 3959644171)) (node (lf 565315) (lf 1008889886931681304) (lf 565315) (lf 565315)) (node (lf 15638241481) (lf 981897975981359182) (lf 15638241481) (lf 15638241481)) (node (lf 3490073) (lf 1062926485121859596) (lf 3490073) (lf 3490073)))) (node (node (node (lf 1105927) (lf 3178833) (lf 936846584934170674) (lf 1105927)) (node (lf 1466531) (lf 963883580894396494) (lf 1466531) (lf 1466531)) (node (lf 113813078204559) (lf 1008908577555300398) (lf 113813078204559) (lf 113813078204559)) (node (lf 16712114419) (lf 105014769516586) (lf 16712114419) (lf 16712114419))) (node (node (lf 1171471) (lf 3424633) (lf 115454627168324) (lf 1171471)) (node (lf 133602945163411) (lf 119852807602192) (lf 133602945163411) (lf 133602945163411)) (node (lf 67626206978131) (lf 119860190675034) (lf 67626206978131) (lf 67626206978131)) (node (lf 8389615707) (lf 14965997636) (lf 8389615707) (lf 8389615707))) (node (node (lf 3691192343) (lf 89620399128600) (lf 3691192343) (lf 3691192343)) (node (lf 33539064422427) (lf 98966247571480) (lf 33539064422427) (lf 33539064422427)) (node (lf 1990819) (lf 119860189937728) (lf 1990819) (lf 1990819)) (node (lf 2105473) (lf 7305757404690416893960) (lf 2105473) (lf 2105473))) (node (node (lf 51129237069837) (lf 123158390014048) (lf 51129237069837) (lf 51129237069837)) (node (lf 12027736550504384708614) (lf 1134992876326207516) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 16846250155) (lf 1135030259722092640) (lf 16846250155) (lf 16846250155)) (node (lf 3309861) (lf 891794094777991188) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1122313) (lf 3359067) (lf 1044936275599589432) (lf 1122313)) (node (lf 1368201) (lf 1008926174237950042) (lf 1368201) (lf 1368201)) (node (lf 15101206729) (lf 13422690350) (lf 15101206729) (lf 15101206729)) (node (lf 8121147479) (lf 891817741525762098) (lf 8121147479) (lf 8121147479))) (node (node (lf 44531361882121) (lf 3473791) (lf 1044949469739286608) (lf 44531361882121)) (node (lf 846777897163571348) (lf 100059853537296) (lf 846777897163571348) (lf 846777897163571348)) (node (lf 1567320846489067610) (lf 1008926175378800730) (lf 1567320846489067610) (lf 1567320846489067610)) (node (lf 2072701) (lf 122608834773062) (lf 2072701) (lf 2072701))) (node (node (lf 1253401) (lf 963859940924637212) (lf 1253401) (lf 1253401)) (node (lf 1548349) (lf 9150404799263056248856) (lf 1548349) (lf 1548349)) (node (lf 134156258181349) (lf 1117015860944044096) (lf 134156258181349) (lf 134156258181349)) (node (lf 3187075) (lf 74772965425160) (lf 3187075) (lf 3187075))) (node (node (lf 720662262378037388) (lf 963870386754863158) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 128107132035271) (lf 9150404801462079504412) (lf 128107132035271) (lf 128107132035271)) (node (lf 1941733) (lf 936853734980976648) (lf 1941733) (lf 1941733)) (node (lf 3506479) (lf 828753597075750950) (lf 3506479) (lf 3506479))))) (node (node (node (node (lf 1106053) (lf 3440961) (lf 6936804527508742930474) (lf 1106053)) (node (lf 1826977) (lf 13423108160) (lf 1826977) (lf 1826977)) (node (lf 13893197963) (lf 927827292662120476) (lf 13893197963) (lf 13893197963)) (node (lf 13577380161132323209296) (lf 81368424374292) (lf 13577380161132323209296) (lf 13577380161132323209296))) (node (node (lf 5033271307) (lf 3342691) (lf 1044938474622844988) (lf 5033271307)) (node (lf 1548459) (lf 83565970915344) (lf 1548459) (lf 1548459)) (node (lf 16376283284) (lf 1135030259721961518) (lf 16376283284) (lf 16376283284)) (node (lf 66528440295481) (lf 101161445818424) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 14161240211) (lf 13086752784) (lf 14161240211) (lf 14161240211)) (node (lf 135801968418983) (lf 1008923970718318608) (lf 135801968418983) (lf 135801968418983)) (node (lf 106390194929471084095471648) (lf 1008916279908368438) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 1153060609606975676) (lf 14966030424) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 720660063086346376) (lf 113260637044782) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 532543) (lf 1135017067461705752) (lf 532543) (lf 532543)) (node (lf 66528037642343) (lf 123158725001312) (lf 66528037642343) (lf 66528037642343)) (node (lf 3326221) (lf 8560136003903971360780) (lf 3326221) (lf 3326221)))) (node (node (node (lf 73733) (lf 3342663) (lf 846774591044419634) (lf 73733)) (node (lf 2214797329) (lf 138551552344128) (lf 2214797329) (lf 2214797329)) (node (lf 15839346828) (lf 117659824472110) (lf 15839346828) (lf 15839346828)) (node (lf 16846315731) (lf 846767995786592294) (lf 16846315731) (lf 16846315731))) (node (node (lf 9887580933094851559428) (lf 3441009) (lf 1044943972181000260) (lf 9887580933094851559428)) (node (lf 63225878437907) (lf 85766202163216) (lf 63225878437907) (lf 63225878437907)) (node (lf 1108007568553951382) (lf 1116994974249844794) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 141303956283625) (lf 111057050353732) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 10537345173) (lf 878301993096364056) (lf 10537345173) (lf 10537345173)) (node (lf 136901614297269) (lf 98966247424024) (lf 136901614297269) (lf 136901614297269)) (node (lf 1925349) (lf 1116994970222854202) (lf 1925349) (lf 1925349)) (node (lf 2105567) (lf 6936741458422261956616) (lf 2105567) (lf 2105567))) (node (node (lf 10537361547) (lf 13087703104) (lf 10537361547) (lf 10537361547)) (node (lf 1630403) (lf 1134990677303492632) (lf 1630403) (lf 1630403)) (node (lf 8255283307) (lf 9150593980134220103758) (lf 8255283307) (lf 8255283307)) (node (lf 3473693) (lf 9003056020057410568204) (lf 3473693) (lf 3473693)))) (node (node (node (lf 4764803079) (lf 3227987) (lf 7748479288848530505784) (lf 4764803079)) (node (lf 19596607492) (lf 1117005968225271886) (lf 19596607492) (lf 19596607492)) (node (lf 8781650092566125265038) (lf 13422297134) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 16980582645) (lf 1004413778987139114) (lf 16980582645) (lf 16980582645))) (node (node (lf 3154239499) (lf 3187075) (lf 129749620555844) (lf 3154239499)) (node (lf 8929061900174174208146) (lf 138546786975760) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 104576584825608357357961242) (lf 138551888347260) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 8255266875) (lf 127556167467076) (lf 8255266875) (lf 8255266875))) (node (node (lf 3691175943) (lf 1134996726496591896) (lf 3691175943) (lf 3691175943)) (node (lf 67623924883483) (lf 981883685014552600) (lf 67623924883483) (lf 67623924883483)) (node (lf 7852597349) (lf 138551887888448) (lf 7852597349) (lf 7852597349)) (node (lf 8658067521) (lf 846751502910849032) (lf 8658067521) (lf 8658067521))) (node (node (lf 33537050976269) (lf 136351522775160) (lf 33537050976269) (lf 33537050976269)) (node (lf 113812943986823) (lf 109963243651100) (lf 113812943986823) (lf 113812943986823)) (node (lf 68727060930667) (lf 666607518017028104) (lf 68727060930667) (lf 68727060930667)) (node (lf 3227943) (lf 81370035027988) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1188959098322862084) (lf 3244381) (lf 8560181064089500958776) (lf 1188959098322862084)) (node (lf 1515657) (lf 1117012567442522202) (lf 1515657) (lf 1515657)) (node (lf 12470512453668972421186) (lf 981897974504865838) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 7986798679) (lf 1004418177570586674) (lf 7986798679) (lf 7986798679))) (node (node (lf 1204243) (lf 89620667195420) (lf 9003056057440805912656) (lf 1204243)) (node (lf 1098981675520925844) (lf 109963645501456) (lf 1098981675520925844) (lf 1098981675520925844)) (node (lf 1567320846489067548) (lf 123157382824032) (lf 1567320846489067548) (lf 1567320846489067548)) (node (lf 70926889558125) (lf 1062958370959122502) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 31337759301641) (lf 1008895937198424092) (lf 31337759301641) (lf 31337759301641)) (node (lf 68723839311901) (lf 9150422813661565763608) (lf 68723839311901) (lf 68723839311901)) (node (lf 7047274567) (lf 1135043453861691456) (lf 7047274567) (lf 7047274567)) (node (lf 3260675) (lf 7674512144379207122956) (lf 3260675) (lf 3260675))) (node (node (lf 846764701413179532) (lf 107214598438966) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 127557309112518) (lf 9150422815860589019164) (lf 127557309112518) (lf 127557309112518)) (node (lf 7584211047) (lf 122604674023432) (lf 7584211047) (lf 7584211047)) (node (lf 3227955) (lf 846767995316830246) (lf 3227955) (lf 3227955))))) (node (node (node (node (lf 1597573) (lf 3547567) (lf 7674692304856976687146) (lf 1597573)) (node (lf 1826971) (lf 113262784528448) (lf 1826971) (lf 1826971)) (node (lf 129207314800843) (lf 981870488190664732) (lf 129207314800843) (lf 129207314800843)) (node (lf 7852679219) (lf 1004411578487455764) (lf 7852679219) (lf 7852679219))) (node (node (lf 9597722763) (lf 3260777) (lf 909830484996472892) (lf 9597722763)) (node (lf 1941693) (lf 83567178874896) (lf 1941693) (lf 1941693)) (node (lf 48934106587159) (lf 837769598329110582) (lf 48934106587159) (lf 48934106587159)) (node (lf 66528306077753) (lf 1099000916973879352) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 15944596496389) (lf 119857706909712) (lf 15944596496389) (lf 15944596496389)) (node (lf 9076653869361651826838) (lf 1117015860944044048) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 140752589668512) (lf 8043708257722201391158) (lf 140752589668512) (lf 140752589668512)) (node (lf 1056887) (lf 134155384815704) (lf 1056887) (lf 1056887))) (node (node (lf 828750302635262088) (lf 123156241842222) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 1564859) (lf 927825093638864920) (lf 1564859) (lf 1564859)) (node (lf 1621361843598311524) (lf 138551887888496) (lf 1621361843598311524) (lf 1621361843598311524)) (node (lf 3490065) (lf 76971720081420) (lf 3490065) (lf 3490065)))) (node (node (node (lf 4630618117) (lf 3260747) (lf 8560136024794692288562) (lf 4630618117)) (node (lf 6509830161) (lf 123158725681248) (lf 6509830161) (lf 6509830161)) (node (lf 61028197556295) (lf 136351522422830) (lf 61028197556295) (lf 61028197556295)) (node (lf 68727597867123) (lf 122606687125542) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 1206980094371930116) (lf 3539313) (lf 1044946171204288580) (lf 1206980094371930116)) (node (lf 1378164162030886930) (lf 85769423388688) (lf 1378164162030886930) (lf 1378164162030886930)) (node (lf 53332287348761) (lf 117659824472128) (lf 53332287348761) (lf 53332287348761)) (node (lf 9445854497302812360888) (lf 114355585286212) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 99516339626117) (lf 107212584779800) (lf 99516339626117) (lf 99516339626117)) (node (lf 12416622745) (lf 963853888912736280) (lf 12416622745) (lf 12416622745)) (node (lf 1925351) (lf 1135017069743407162) (lf 1925351) (lf 1925351)) (node (lf 2056415) (lf 801715505026449416) (lf 2056415) (lf 2056415))) (node (node (lf 14698111123) (lf 113261778591822) (lf 14698111123) (lf 14698111123)) (node (lf 178125514752004) (lf 85766202310684) (lf 178125514752004) (lf 178125514752004)) (node (lf 8255266859) (lf 9150566962934502342742) (lf 8255266859) (lf 8255266859)) (node (lf 3440927) (lf 7674647256766074994708) (lf 3440927) (lf 3440927)))) (node (node (node (lf 9597689991) (lf 3473751) (lf 8707709980683172020280) (lf 9597689991)) (node (lf 56628540203047) (lf 981902379597906006) (lf 56628540203047) (lf 56628540203047)) (node (lf 53331750412305) (lf 123151745286190) (lf 53331750412305) (lf 53331750412305)) (node (lf 16712114357) (lf 122606955724842) (lf 16712114357) (lf 16712114357))) (node (node (lf 5301985295) (lf 3416479) (lf 134148203970628) (lf 5301985295)) (node (lf 134702591025331) (lf 13423247376) (lf 134702591025331) (lf 134702591025331)) (node (lf 999919527894007962) (lf 113261778174030) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 16980599003) (lf 129755190755396) (lf 16980599003) (lf 16980599003))) (node (node (lf 12282175639) (lf 98966516031516) (lf 12282175639) (lf 12282175639)) (node (lf 103916399648923) (lf 1135006072345427992) (lf 103916399648923) (lf 103916399648923)) (node (lf 7315693637) (lf 113257214492736) (lf 7315693637) (lf 7315693637)) (node (lf 8657969249) (lf 936823494653018120) (lf 8657969249) (lf 8657969249))) (node (node (lf 85835946946058649289785356) (lf 138550545711171) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 118211393151111) (lf 1008905283047260188) (lf 118211393151111) (lf 118211393151111)) (node (lf 1639378441600868458) (lf 828737104602660872) (lf 1639378441600868458) (lf 1639378441600868458)) (node (lf 3162411) (lf 936830092259754004) (lf 3162411) (lf 3162411)))) (node (node (node (lf 10268778631) (lf 3318163) (lf 8560226100085774745656) (lf 10268778631)) (node (lf 127555698213000) (lf 123158389456992) (lf 127555698213000) (lf 127555698213000)) (node (lf 14698602707) (lf 1135020364117164078) (lf 14698602707) (lf 14698602707)) (node (lf 16712130791) (lf 846777891391242296) (lf 16712130791) (lf 16712130791))) (node (node (lf 5570207763) (lf 123156241842243) (lf 5570207763) (lf 5570207763)) (node (lf 65424767508531) (lf 123151745286160) (lf 65424767508531) (lf 65424767508531)) (node (lf 778327) (lf 138550545711216) (lf 778327) (lf 778327)) (node (lf 68727329235005) (lf 1062960569982378058) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 48929945329673) (lf 1116982328255512604) (lf 48929945329673) (lf 48929945329673)) (node (lf 1423205656265465884) (lf 963853888912883736) (lf 1423205656265465884) (lf 1423205656265465884)) (node (lf 6912794663) (lf 113263120351310) (lf 6912794663) (lf 6912794663)) (node (lf 3326211) (lf 765688907030675468) (lf 3326211) (lf 3326211))) (node (node (lf 778273) (lf 102265520652346) (lf 778273) (lf 778273)) (node (lf 1044949476249747592) (lf 85769423683612) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 7449927727) (lf 1062954524547579912) (lf 7449927727) (lf 7449927727)) (node (lf 3211577) (lf 891803990382641190) (lf 3211577) (lf 3211577)))))) (node (node (node (node (node (lf 548869) (lf 3506491) (lf 1062940778772856870) (lf 548869)) (node (lf 778263) (lf 981886984287633466) (lf 778263) (lf 778263)) (node (lf 12175328519692063694914) (lf 1008916278163537948) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 62129856946281) (lf 76972189843468) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 13490004101) (lf 3490145) (lf 1062950674377670712) (lf 13490004101)) (node (lf 1342130966160039946) (lf 136350381572208) (lf 1342130966160039946) (lf 1342130966160039946)) (node (lf 120410953375891) (lf 1135024762163740718) (lf 120410953375891) (lf 120410953375891)) (node (lf 16577781975) (lf 1004411580903374904) (lf 16577781975) (lf 16577781975))) (node (node (lf 10134659219) (lf 107212584452112) (lf 10134659219) (lf 10134659219)) (node (lf 65424633258023) (lf 119860189937680) (lf 65424633258023) (lf 65424633258023)) (node (lf 1827023) (lf 109963377115190) (lf 1827023) (lf 1827023)) (node (lf 139105067245805) (lf 1062963868517261392) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 84626873552489231146975240) (lf 100066497314862) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 139100906021021) (lf 1134990677303099416) (lf 139100906021021) (lf 139100906021021)) (node (lf 16040911047) (lf 117661166862422) (lf 16040911047) (lf 16040911047)) (node (lf 3293449) (lf 828739303156154380) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1335435) (lf 3293509) (lf 93464662933546) (lf 1335435)) (node (lf 1826959) (lf 123156241842240) (lf 1826959) (lf 1826959)) (node (lf 14027415693) (lf 1134992876326748188) (lf 14027415693) (lf 14027415693)) (node (lf 111830139851395719213236274) (lf 122605479329812) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 11476885643) (lf 3244397) (lf 1062952873400926268) (lf 11476885643)) (node (lf 11142112669538808283150) (lf 1008889885857349648) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 103366625961301253300994070) (lf 1116992775226589238) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 113643749955258445950943288) (lf 1004418178241675324) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 1243008891927830532) (lf 136352529055760) (lf 1243008891927830532) (lf 1243008891927830532)) (node (lf 66524279136281) (lf 6862891440528599253016) (lf 66524279136281) (lf 66524279136281)) (node (lf 942181) (lf 9150593966940080570422) (lf 942181) (lf 942181)) (node (lf 974959) (lf 6789032397843495747592) (lf 974959) (lf 974959))) (node (node (lf 6107144219) (lf 138549404860462) (lf 6107144219) (lf 6107144219)) (node (lf 96718788228421268288241696) (lf 8265123213309972791320) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 15638257865) (lf 9150548944137946316878) (lf 15638257865) (lf 15638257865)) (node (lf 3293461) (lf 8560181039900245147660) (lf 3293461) (lf 3293461)))) (node (node (node (lf 10000343173) (lf 3457359) (lf 1044932977064706098) (lf 10000343173)) (node (lf 123156108116120) (lf 138551888207996) (lf 123156108116120) (lf 123156108116120)) (node (lf 131405666967751) (lf 109963645501486) (lf 131405666967751) (lf 131405666967751)) (node (lf 1675407238955417700) (lf 1044926379995160614) (lf 1675407238955417700) (lf 1675407238955417700))) (node (node (lf 10537246853) (lf 3342709) (lf 1044949469739221060) (lf 10537246853)) (node (lf 133603213615283) (lf 13422149648) (lf 133603213615283) (lf 133603213615283)) (node (lf 12691900407449987498008) (lf 138550545711168) (lf 12691900407449987498008) (lf 12691900407449987498008)) (node (lf 2056315) (lf 5906137151) (lf 2056315) (lf 2056315))) (node (node (lf 1237015) (lf 981874339165716504) (lf 1237015) (lf 1237015)) (node (lf 1531963) (lf 1134990677302951960) (lf 1531963) (lf 1531963)) (node (lf 1925315) (lf 9298276008120105762874) (lf 1925315) (lf 1925315)) (node (lf 1958111) (lf 828737104401334280) (lf 1958111) (lf 1958111))) (node (node (lf 1286173) (lf 119859855130714) (lf 1286173) (lf 1286173)) (node (lf 12027736550504854511682) (lf 1008892084880785436) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 16040943819) (lf 9150593986731289870426) (lf 16040943819) (lf 16040943819)) (node (lf 3195173) (lf 846758098370002964) (lf 3195173) (lf 3195173)))) (node (node (node (lf 13355901063) (lf 3277145) (lf 945857082321043512) (lf 13355901063)) (node (lf 15503646887) (lf 1117010368419266646) (lf 15503646887) (lf 15503646887)) (node (lf 14027448521) (lf 117661166649390) (lf 14027448521) (lf 14027448521)) (node (lf 9298276040563618513076) (lf 105015306387506) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 44531361898509) (lf 3383707) (lf 108857825886278) (lf 44531361898509)) (node (lf 134702859493557) (lf 12080513040) (lf 134702859493557) (lf 134702859493557)) (node (lf 53332555816989) (lf 117659824685142) (lf 53332555816989) (lf 53332555816989)) (node (lf 16846250171) (lf 134155384815684) (lf 16846250171) (lf 16846250171))) (node (node (lf 14429642887) (lf 109962102800412) (lf 14429642887) (lf 14429642887)) (node (lf 9224227824150620029082) (lf 7896026202248525037592) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 15906709733) (lf 1117010363385823296) (lf 15906709733) (lf 15906709733)) (node (lf 17249018081) (lf 1098953083654275080) (lf 17249018081) (lf 17249018081))) (node (node (lf 103914386186389) (lf 109963377926198) (lf 103914386186389) (lf 103914386186389)) (node (lf 8486430125394151096454) (lf 819740898383806492) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1941739) (lf 891787499385962504) (lf 1941739) (lf 1941739)) (node (lf 3408175) (lf 6936777503711955402790) (lf 3408175) (lf 3408175))))) (node (node (node (node (lf 155659) (lf 3350935) (lf 91265639841830) (lf 155659)) (node (lf 1319063) (lf 107214866874426) (lf 1319063) (lf 1319063)) (node (lf 99740291233317385788735498) (lf 7896134290838605381660) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 70926084153425) (lf 1044957718492545036) (lf 70926084153425) (lf 70926084153425))) (node (node (lf 1006739467) (lf 3195235) (lf 945859281344299068) (lf 1006739467)) (node (lf 15771984011) (lf 1135043456478969976) (lf 15771984011) (lf 15771984011)) (node (lf 1720468) (lf 1135026961187029038) (lf 1720468) (lf 1720468)) (node (lf 2039929) (lf 1004418177973239864) (lf 2039929) (lf 2039929))) (node (node (lf 12013723795) (lf 100066497314832) (lf 12013723795) (lf 12013723795)) (node (lf 93696104730989123407757334) (lf 138551887888400) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 53332555800609) (lf 100063074844726) (lf 53332555800609) (lf 53332555800609)) (node (lf 139104664527037) (lf 1062964968028889170) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 88520954912905) (lf 13086752814) (lf 88520954912905) (lf 88520954912905)) (node (lf 16980091037) (lf 1008916277895102488) (lf 16980091037) (lf 16980091037)) (node (lf 15503777959) (lf 119860190117978) (lf 15503777959) (lf 15503777959)) (node (lf 3244301) (lf 846753700323491852) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1089541) (lf 3227975) (lf 936842186887659562) (lf 1089541)) (node (lf 2214830097) (lf 136350381572160) (lf 2214830097) (lf 2214830097)) (node (lf 13960298636) (lf 12080119854) (lf 13960298636) (lf 13960298636)) (node (lf 16443662515) (lf 1062972117538930708) (lf 16443662515) (lf 16443662515))) (node (node (lf 1155085) (lf 3285391) (lf 9003056046445689634876) (lf 1155085)) (node (lf 1466419) (lf 85764994203664) (lf 1466419) (lf 1466419)) (node (lf 118211661586583) (lf 963872586918969402) (lf 118211661586583) (lf 118211661586583)) (node (lf 113643749955257345633878072) (lf 108858027065412) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 10537312403) (lf 89620398587928) (lf 10537312403) (lf 10537312403)) (node (lf 1405189058732695576) (lf 8264843990133075312664) (lf 1405189058732695576) (lf 1405189058732695576)) (node (lf 942147) (lf 927843783054721082) (lf 942147) (lf 942147)) (node (lf 2105595) (lf 7674512142180183867400) (lf 2105595) (lf 2105595))) (node (node (lf 6107389979) (lf 102266661527610) (lf 6107389979) (lf 6107389979)) (node (lf 581699) (lf 9150593950447406153752) (lf 581699) (lf 581699)) (node (lf 16712016073) (lf 9150566958536455831630) (lf 16712016073) (lf 16712016073)) (node (lf 3244315) (lf 1098955282677694476) (lf 3244315) (lf 3244315)))) (node (node (node (lf 1006706695) (lf 3260753) (lf 846777889579302968) (lf 1006706695)) (node (lf 2392068) (lf 1008919577168183374) (lf 2392068) (lf 2392068)) (node (lf 8781650092566125297862) (lf 102262098051118) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 136905641320629) (lf 93464864260138) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 1140973575) (lf 3449251) (lf 1044950569250865220) (lf 1140973575)) (node (lf 6863008549520194945170) (lf 123151745138704) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 67626206978123) (lf 123158725558368) (lf 67626206978123) (lf 67626206978123)) (node (lf 8389615675) (lf 12818546756) (lf 8389615675) (lf 8389615675))) (node (node (lf 5838675991) (lf 107212585173016) (lf 5838675991) (lf 5838675991)) (node (lf 67624059232299) (lf 109963243618328) (lf 67624059232299) (lf 67624059232299)) (node (lf 8929278100447367282850) (lf 123158724870208) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 8658067577) (lf 7674692286165279014920) (lf 8658067577) (lf 8658067577))) (node (node (lf 51131384569883) (lf 12080930928) (lf 51131384569883) (lf 51131384569883)) (node (lf 98531217821735768159698950) (lf 819754098697355292) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 15772246187) (lf 1135043453861691504) (lf 15772246187) (lf 15772246187)) (node (lf 3326245) (lf 909808493555908628) (lf 3326245) (lf 3326245)))) (node (node (node (lf 13745036271623) (lf 3391835) (lf 1062950674377506872) (lf 13745036271623)) (node (lf 1908903) (lf 1008926176385433690) (lf 1908903) (lf 1908903)) (node (lf 123159329751240) (lf 136352864600110) (lf 123159329751240) (lf 123159329751240)) (node (lf 8121147447) (lf 1004411580500721714) (lf 8121147447) (lf 8121147447))) (node (node (lf 10035172900632860393480) (lf 3506559) (lf 1062963868517204048) (lf 10035172900632860393480)) (node (lf 1098981675520925874) (lf 109963377033232) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 1567305453124927516) (lf 119858847940698) (lf 1567305453124927516) (lf 1567305453124927516)) (node (lf 68727732084845) (lf 108858027245638) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 13745439023113) (lf 963877533110681628) (lf 13745439023113) (lf 13745439023113)) (node (lf 35738222026781) (lf 9297978751853001097240) (lf 35738222026781) (lf 35738222026781)) (node (lf 1892455) (lf 1135030259721961536) (lf 1892455) (lf 1892455)) (node (lf 3195139) (lf 1062924286098604040) (lf 3195139) (lf 3195139))) (node (node (lf 846764701413228692) (lf 981884785264377910) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 114912455614601) (lf 900822190524940316) (lf 114912455614601) (lf 114912455614601)) (node (lf 2072813) (lf 936823495659749384) (lf 2072813) (lf 2072813)) (node (lf 3522863) (lf 846767993974652966) (lf 3522863) (lf 3522863))))) (node (node (node (node (lf 1138821) (lf 3473729) (lf 828755794488393770) (lf 1138821)) (node (lf 1269911) (lf 13422321728) (lf 1269911) (lf 1269911)) (node (lf 15772377291) (lf 9150512887853136592924) (lf 15772377291) (lf 15772377291)) (node (lf 1990771) (lf 105013293121556) (lf 1990771) (lf 1990771))) (node (node (lf 2885902347) (lf 3178857) (lf 1062952873400762428) (lf 2885902347)) (node (lf 1400973) (lf 98966247243792) (lf 1400973) (lf 1400973)) (node (lf 1998996) (lf 136347495825454) (lf 1998996) (lf 1998996)) (node (lf 70926621122665) (lf 122607895248952) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 14161436819) (lf 13423108112) (lf 14161436819) (lf 14161436819)) (node (lf 7010591510958326464662) (lf 1117010363385823248) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 106390194929471083827036192) (lf 109963377508406) (lf 106390194929471083827036192) (lf 106390194929471083827036192)) (node (lf 1153060609606910140) (lf 127550328922200) (lf 1153060609606910140) (lf 1153060609606910140))) (node (node (lf 828750302635278484) (lf 113262784528430) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 516155) (lf 7896134288639582126104) (lf 516155) (lf 516155)) (node (lf 66528037642341) (lf 1117015866312949856) (lf 66528037642341) (lf 66528037642341)) (node (lf 3375377) (lf 891789696731480076) (lf 3375377) (lf 3375377)))) (node (node (node (lf 4630585349) (lf 3162443) (lf 7305757427780161077298) (lf 4630585349)) (node (lf 4362346521) (lf 113263120769102) (lf 4362346521) (lf 4362346521)) (node (lf 15839395980) (lf 119858847760430) (lf 15839395980) (lf 15839395980)) (node (lf 16846315699) (lf 91264029024294) (lf 16846315699) (lf 16846315699))) (node (node (lf 1206973497100812292) (lf 3457393) (lf 1062958370958917700) (lf 1206973497100812292)) (node (lf 1378133375436873746) (lf 109961631989776) (lf 1378133375436873746) (lf 1378133375436873746)) (node (lf 1108007568553853078) (lf 1135009372759359546) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 141303956283577) (lf 122609103093828) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 99516071190661) (lf 837759151089598488) (lf 99516071190661) (lf 99516071190661)) (node (lf 12416639129) (lf 83567179055128) (lf 12416639129) (lf 12416639129)) (node (lf 1990885) (lf 1008916280176803898) (lf 1990885) (lf 1990885)) (node (lf 2105535) (lf 765686708007419912) (lf 2105535) (lf 2105535))) (node (node (lf 12550643867) (lf 13423247523) (lf 12550643867) (lf 12550643867)) (node (lf 1663171) (lf 9298275989428408090648) (lf 1663171) (lf 1663171)) (node (lf 7315742795) (lf 1117005965339525198) (lf 7315742795) (lf 7315742795)) (node (lf 3490077) (lf 747678906567671828) (lf 3490077) (lf 3490077)))) (node (node (node (lf 2617368583) (lf 3277139) (lf 846777890921480248) (lf 2617368583)) (node (lf 19596607492) (lf 1117005970372755534) (lf 19596607492) (lf 19596607492)) (node (lf 8781650092016033906830) (lf 113254932676654) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 139104933028021) (lf 936853737262678058) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 5301723147) (lf 3219847) (lf 134148203937860) (lf 5301723147)) (node (lf 8929061901273685835922) (lf 100067638165520) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 104576584825608357357895706) (lf 963883582035247182) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 8255135803) (lf 127550328922180) (lf 8255135803) (lf 8255135803))) (node (node (lf 5838921751) (lf 1135014318682636312) (lf 5838921751) (lf 5838921751)) (node (lf 94905178124558541550665754) (lf 1008905282778824728) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 7047258181) (lf 963883575726948416) (lf 7047258181) (lf 7047258181)) (node (lf 8658034801) (lf 8707709954294892953608) (lf 8658034801) (lf 8658034801))) (node (node (lf 51129237020685) (lf 136351522422851) (lf 51129237020685) (lf 51129237020685)) (node (lf 127008023060679) (lf 927840489754443804) (lf 127008023060679) (lf 127008023060679)) (node (lf 68727060930661) (lf 1004384089891045384) (lf 68727060930661) (lf 68727060930661)) (node (lf 3260711) (lf 1044916484390289428) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1188963496369373188) (lf 3277149) (lf 9002902921859335503928) (lf 1188963496369373188)) (node (lf 1908921) (lf 1135026963804553306) (lf 1908921) (lf 1908921)) (node (lf 12470404365078690807826) (lf 1008919572671741998) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 7986798647) (lf 122607492595762) (lf 7986798647) (lf 7986798647))) (node (node (lf 1543675923) (lf 10939293742) (lf 129749620588632) (lf 1543675923)) (node (lf 1499191) (lf 1135009369000722448) (lf 1499191) (lf 1499191)) (node (lf 1826911) (lf 1117015864970772576) (lf 1826911) (lf 1826911)) (node (lf 70926889558077) (lf 936859785985917002) (lf 70926889558077) (lf 70926889558077))) (node (node (lf 48929945346057) (lf 1008913529384468508) (lf 48929945346057) (lf 48929945346057)) (node (lf 1423172670715281436) (lf 9297996766251510611992) (lf 1423172670715281436) (lf 1423172670715281436)) (node (lf 7047274535) (lf 963883583377424462) (lf 7047274535) (lf 7047274535)) (node (lf 3285391) (lf 666609716570521612) (lf 3285391) (lf 3285391))) (node (node (lf 270363) (lf 1116992774085738550) (lf 270363) (lf 270363)) (node (lf 114362699792520) (lf 109961632284700) (lf 114362699792520) (lf 114362699792520)) (node (lf 7584211023) (lf 74773166784520) (lf 7584211023) (lf 7584211023)) (node (lf 3277107) (lf 846767995585265702) (lf 3277107) (lf 3277107))))) (node (node (node (node (lf 1138823) (lf 3178821) (lf 8560136020396645777450) (lf 1138823)) (node (lf 1237135) (lf 117658683621440) (lf 1237135) (lf 1237135)) (node (lf 120410416439435) (lf 1008892085954936860) (lf 120410416439435) (lf 120410416439435)) (node (lf 7986896947) (lf 1004413777510744084) (lf 7986896947) (lf 7986896947))) (node (node (lf 10403029131) (lf 3309929) (lf 936852082492309564) (lf 10403029131)) (node (lf 1941645) (lf 109961363521552) (lf 1941645) (lf 1941645)) (node (lf 65426915254343) (lf 100067638247478) (lf 65426915254343) (lf 65426915254343)) (node (lf 66528305946681) (lf 105015977476156) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 10182728842672787832836) (lf 123156241842192) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 9076653868811560468630) (lf 136347495825424) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1153045214564843680) (lf 8265069186607118663734) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 1056863) (lf 127550328922204) (lf 1056863) (lf 1056863))) (node (node (lf 1269787) (lf 123158389325870) (lf 1269787) (lf 1269787)) (node (lf 1564855) (lf 9150512885654113337368) (lf 1564855) (lf 1564855)) (node (lf 1621361844068098150) (lf 1135043458961997944) (lf 1621361844068098150) (lf 1621361844068098150)) (node (lf 3522833) (lf 76971988516876) (lf 3522833) (lf 3522833)))) (node (node (node (lf 172037) (lf 3293515) (lf 8707709977384637136946) (lf 172037)) (node (lf 6510092321) (lf 13423108208) (lf 6510092321) (lf 6510092321)) (node (lf 43435743043599) (lf 138550545711150) (lf 43435743043599) (lf 43435743043599)) (node (lf 13724936103172250681444) (lf 909818390569893926) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 10537246859) (lf 3506547) (lf 1062960569982206020) (lf 10537246859)) (node (lf 102816619602099) (lf 1134992876326060048) (lf 102816619602099) (lf 102816619602099)) (node (lf 66526426882073) (lf 119858847760448) (lf 66526426882073) (lf 66526426882073)) (node (lf 1153058410315284664) (lf 122609505796164) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 10537312389) (lf 109964250251288) (lf 10537312389) (lf 10537312389)) (node (lf 16711622837) (lf 981868287690653720) (lf 16711622837) (lf 16711622837)) (node (lf 1990887) (lf 9298086856935755857978) (lf 1990887) (lf 1990887)) (node (lf 2056383) (lf 6936804508817045258248) (lf 2056383) (lf 2056383))) (node (node (lf 12550627467) (lf 113261777895491) (lf 12550627467) (lf 12550627467)) (node (lf 1459221259480481796) (lf 109961632137244) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 7181262891) (lf 9298140915524447191126) (lf 7181262891) (lf 7181262891)) (node (lf 3473695) (lf 6936804515414115024916) (lf 3473695) (lf 3473695)))) (node (node (node (lf 10134560903) (lf 3490135) (lf 9002857885863061717048) (lf 10134560903)) (node (lf 56628540137479) (lf 1008923975214694486) (lf 56628540137479) (lf 56628540137479)) (node (lf 62127843434513) (lf 7516717102) (lf 62127843434513) (lf 62127843434513)) (node (lf 16980549861) (lf 122606955757610) (lf 16980549861) (lf 16980549861))) (node (node (lf 13892706443) (lf 3473789) (lf 1062977062656868420) (lf 13892706443)) (node (lf 103915996995733) (lf 113261777895440) (lf 103915996995733) (lf 103915996995733)) (node (lf 1126021967331868826) (lf 1117005969366122574) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 16980598971) (lf 129749620613188) (lf 16980598971) (lf 16980598971))) (node (node (lf 14429659287) (lf 819744752848519196) (lf 14429659287) (lf 14429659287)) (node (lf 102816351084699) (lf 6863008534118911098904) (lf 102816351084699) (lf 102816351084699)) (node (lf 893029) (lf 1117005965339246656) (lf 893029) (lf 893029)) (node (lf 8657969217) (lf 74772696825864) (lf 8657969217) (lf 8657969217))) (node (node (lf 85837127663781805736280084) (lf 138551552802940) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 127007486173319) (lf 98966516400156) (lf 127007486173319) (lf 127007486173319)) (node (lf 1639378441399517284) (lf 105012487815176) (lf 1639378441399517284) (lf 1639378441399517284)) (node (lf 3244331) (lf 936830092528189460) (lf 3244331) (lf 3244331)))) (node (node (node (lf 110511187370119) (lf 3375457) (lf 9002947957855609290808) (lf 110511187370119)) (node (lf 1400875) (lf 1117015863829921888) (lf 1400875) (lf 1400875)) (node (lf 16309215443) (lf 981902372551442478) (lf 16309215443) (lf 16309215443)) (node (lf 16712130775) (lf 105015709040696) (lf 16712130775) (lf 16712130775))) (node (node (lf 3422740499) (lf 10939662403) (lf 3422740499) (lf 3422740499)) (node (lf 31339772698647) (lf 7516717072) (lf 31339772698647) (lf 31339772698647)) (node (lf 778319) (lf 1135043457619820664) (lf 778319) (lf 778319)) (node (lf 68726792364093) (lf 945870283775557712) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 48932092846101) (lf 1116999920441557020) (lf 48932092846101) (lf 48932092846101)) (node (lf 12685107381) (lf 981868287690801176) (lf 12685107381) (lf 12685107381)) (node (lf 16040927463) (lf 1117005970708299854) (lf 16040927463) (lf 16040927463)) (node (lf 3350935) (lf 6936777489418304241676) (lf 3350935) (lf 3350935))) (node (node (lf 221207) (lf 107214866481210) (lf 221207) (lf 221207)) (node (lf 127557309112456) (lf 1116978477548437532) (lf 127557309112456) (lf 127557309112456)) (node (lf 7449731119) (lf 1062924286098661384) (lf 7449731119) (lf 7449731119)) (node (lf 3277113) (lf 936839987327434790) (lf 3277113) (lf 3277113)))))))
set_option maxRecDepth 524288 in
private def p35189 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4886121918aa2b309348ac518d872e46328c4c3af231146562819194a26f0e7489b44578a0e115a26dc50309b5108e1db842288a3141c228444f8a0e113a22ac50708a90c661cf8318863b0e7c18e431f873e0c7a1b5c39d06d50d961ce836486c70e741b14269849209a2167c24d059d0b4e12682d289130ee424443e9876a0fa225cc505097112de28284b6896b141425a4317873e0c5a18dc39f06350b5e12682d685a3093416842d5849a0b52149c24b05250fae1da83ea87cf0ed41f343e3876a0f8a1f2c3b507c912c628284b08967141425944e38a06138a26fc50309bd137628184dc89c3140c270451b8a02146a28cc5010a31482e1da920aa2a714148a941f5849a07d28b0c39f22c1487e2b48666a43b062490dc8830f57233c3d55219826a065290bc0410785224644883c2a42b14fc333485f9112217a3fcc8cf0ff1484e3748cf0a42306dc0f548c58c8a0f0c41388c4a41f1e9c462520d80c201a41fd520b80d2163c1f5520989f21d842895103837e440a903c15f23e54816118836f240706940ef52018466222c0ef87b9903a1ee28f8c23f23e147fe36f83648a2f13e428b51fd873e057418b51fb9106233646788cca3f31cc439c8710a3ef0ee424951f5836a02fc0f551f38a0a1a1c1eb84b6a3e313e43b0851323220ea228ec501048a1d9428e4367873a0d9a8f7c2450a3947b62dc80930a620a1c44a87e3901e1f8a2c6c1930482085c0f745898b1a16243a541938482064a8f5c6df06cd47a62ba80550b3a01dc89ec89f0f0f21f43c347e5a27a1f928f3c0d1055947962bd861f060e14c4131877f11290da61ce8368a3c70e7436f8368a3c306dc0f851df8aae16728eec0930511476e1ff910f07f5476625f84bd1b2d0f062ab83c0994f47648ed8c9f0652329a8edc323064e33128eccb5b16920c945a651d78e721cbc36151d58ea21c0a8e9c15f096944ae1d885bf225647321dfc03d077d474610682170329473e1ce862b0c5e0d928e6c09b0511472e316848e8edb15742dc83ad012600f43b6482790fa209a8e4c20d042e066a8e3c0fd007e45548a681228f4f21f43d3470f8ad61c3c333489190521ea640787a88a3f090c39e872f08d2147a3efc53d0a7e1baa3cdc461047a1d7427c85f9073603441a3887f110a239c45c87bb0fca23943cd88b7238a0ab407880f30c26185413f857700a6024c01885b90aa60a243f087df10fa23243bc88910faa004c298826302a219cc105872d033e1b1c1b451c58bf20e6c06882aaa387184c459c8db11ba22ca8e0c755074d46fe27c875d08c214528dec3ad077f15741df517d8ab645f28ddc55f0b72024c8bb8287237344d43e251b7a33a1d8c3a551b5876a141c28283eaa36706140be8fc08fe323543f8419d8ac6157c87141998332083c0ce51b1822e1222186c399061946be3628820a31f0e548c751ad806e0efa166c02d222e0b3418d51ab902246a647387e4a34f22043d9c8dd0f6546960af819aa3471d7427c85f70886468630a919fa27a210a8cec6db0db2153a8cdc5c70c09466636e8716a32f069c26b51958dc2120c26f519389f208fc8c7851523232064443c889110d463e11f83aaa31b1b5c0d78356a317140428e41f58c72045c16941f383e608340fa517b8a6245ec2ef42558ab209528c4c57d00b60f328c3c253230b01d43c1c7c70d8b235c3c146c18d8a1cc43605183914e1f228c0c03101da02da8bfc82b103d0eee1d683baa2fb1bec2ef517b9146235444651798df2191a8bbc03b04ad45d62db85da8ef7209c3bd87cd22a945ce1e188270ef61f348b8c04304ad0f0e1d683c2a2df16e42ed516da246228a8b5c3bf0bbe45a641188a79192229a8b3c6fb0c8d4596413877b0fbb1f3412947778eee230c323476d85121f743b69163903e0f0a8b0c68b02d20c6a41bc83711aa207a8afc1d70175457641b88d50f89456e01e856504a5063e0c7818d0451456631b86e905a9455e07e8124a2ab158c12b51538d1605a425a51518466082c28987bb11ce21fa8a7c125229b1f2c3d2c8af0f49452e05d883711aa1e2a8a4c6b10d6a1d2a8a3c7ad111223422f0c6dd09bd148628085208bbb178429285dca28b16dc2ef51378dce0d92084c54f0c0a18ac3a541078212041c11447d1864a167238dc59d226e1f4238cc7190e5e1c6a8a1c0670059443612682e322191f6e30e82ba88a7141c229477f8efe1f6a8a0c7d9106721f44195127a24e1f7289fc72d0c2a239489ec8e7116144ee46a883690571db44155139905644de46a8896a26b23543ee51338df2177a898c82d107144b62dc912ca04316e42db902090af1ddc42b512f8aea0f2a44cc59d0ee31dc444c47f78eee1fda416c771105944b645185dea257102c41f87e0a25320dc893c8d5114544963a886148fa7235c3e9483f8ef620fa891c8d50fa11fee3e888d50ff51fd63fa912191921f7a88fc5770b39001e003800508f14476442911b91721e6a88cc16302ce00b288bc16502c200b288ac15b02b200b2889c6dd0372137a888c0d101e5236640088e711b10ea61ca83a8a21f0fa423383eaa21b042c31782d2a217083c10b81f0a21309040ae819aa20f084410c81f0a20b092429f82cb04d1440e39b872f05160da2880c7370e5e06dc1b350ff866e05740cc43bd875a0ef287ec23f074d) (ReplayFast.packedGroup 6 0x33c43cb81c32352478c13f91c499a72ba467d8cf70ec208bc9348819102e212445b92c519a602bc233922ea5b31b3c1ac52d78eaa4b561d4870525a7230c409522fa45e4a8a964c85b09554ac62708cf08f1b02ec2ce87710f194a0e958928304864a9c28d528399f64ac467b9283071e4b22968c13503314b3e36e92cd83724a02965c23f24b5493e9278612a59333fc67d8cf70eba4ac41b68ae9047a331495584e524d233c440c8817037246544438849116e145c06592c524f22d6c25e8ce908fa10dc387848ca58b2ba467d8cf70eba334c2338cdf0bee034c22086130802174c21a52b388fa474a90dc5172436062a063c0c7027e07b291bc75d246e46fa958ccfb15d24ac49598cf70eca4b14963c4590a314b169588be1198a1d7c1b6926b102e22dc40891a90dda0e1465a8c3d0bf24a848e288db0c2a0a0c2bb85530bbe16743b888a4a56733ec94192b315d14b0e2008440a5672f843ae823309f20db4662926b1032221c28b92b10dda2f841b68385196a4acc61e529f8ebe4a7a960c7cf10514afe88e8516a57b46a43cb52bb874e4ae6926818aa56f445c18e52b581ba110a959d26b102e22dc40891a910321e743af81a504620e5406885f905560ab495092a511121df430a82830166014c0bb85530bbe01dc3c488aca56333fc5f08cc507222ba461e8cfb068e4ac422c9256a5630db42fc80d124d620448d482ab04621d5494f92a50baa175c8ee91350f8a0942957c23109d64aaa956c6e909c519de33c8157095517f636781a5072e13ac3a9823309f221fc44088010f66230c1ac835703be078438287032222024c2dc861d01f6176c45191350fe21f0c14382bb0cee17f444652ab88c2496a954c15d063549662fb9258a54f11b466952a581a24a8e1d4926701e14a862fc929fa4d64944309529d8f72238a467c4010822233c678529b82ba0c7294cc3d30a9d4a5e20884dca52b48dc28a5293a4ce0ea2948c14f03154a3e3aa83a8a51b090c290528b83721382944c5f708814a1e2c783e8a50b069c27484d78d9a135a941c46115d14a0620884e0a4ff157c93ed22324f7460c2ef525d8466497293cc241026a07b293bc415015949d645d8614a4e71044938c1c30dd21382937c3d108aa49b63a084b6a4d708c4934c75f0751499e3ce8818a4cb1d841d45263815e49862008434a4bf17a432f8710a4bb46fc8d381e0a4b71d841d491910a2949660698440a4af0a7414d8436a4ab446c0795253916e1852928c81b1179493e9248516a49b1eb440c524b8a2a492644388baa48f210c3cb52458bfe0ab2921c0f32483465c30a523f90ae209291ec6cd09a948ee092800f017548e610f819aa46f1c1491ac8c3110148ce8df9231a23a03ca917c0d319bd1f063f187c0a45b00b40958196a457223443f5229837233c2913c77d10fd479e02e805f045147063bc87bea35b082c44951a381e2184c8cbc79f1179464e2b088c4a30f0304016517987a212da467c6cd119d45ae06980f2a2cf05a4345915308fe0c7c08b82d4a2c71d4c8a8c4eb0a2544ce404888aa25f045c31c82d4a2571eac0c551118e06156c382479b873a1e6a887c56122c50b361cf82cca1fb13e48a848f1875a45aa477c035230d23b62ad917891d7158c8b348e98ab644ca473c3952325239622d91a2878300dc1e048dd813644aa46dc39b23cd235e1ca91c091ab0eb48d648cf89f6465a464c3af225d22e601f915487570e541d542ab87360aaa207c3b1081d222611d91108a2b13e428a43c7875e0f1a1e6c3af07990c3e1cc830e855b0e6c15642a787360a9a205c3b108150aa61cd82a890fb0e5487e43a7872a0e9a1d2c39507490e8e1ca83a290e30ed4887481d80820ef223cc3b308f10f261d783c887970ebc1e543cf875e0f3a23ac3b308e911de1d9847689af13ec26b444189fe11023ddc81d0f75206e40e881a9013207440447ef903a1fba3cfc81d0f3d082e444820a8f6f22243db484991122122407c88910e11e76444879c8f5b22243d64013901e004a3e7c80f0f9d1e5640787948f13203c3c4477990fa1de243cc87d10f121a643e88688f2721f43c948b7917222da423c8b9108d1fae45c87ea90b7233c42d48c391ba236a437c8dd10dd200e46e8802911b239c446477d91ce1df2436c8e710d9216647388589087239c421480191ce2002457c8af118521de457887690cf22bc433480d915e20323ffc8af0ffd06c646481b090eb232443a483b919220ea3c7c8c90f1d218e46b88628ffb235c3fe47c391aa1f0a3b5c8d50ed5214646a88508e5b23b439648bf91e21cb244ac8e90e59224e477872c911f23ac396488d91ca1cb2313c8bf0c4d14c644785308f87223429847c1912a14c23dfc8930a61082e3e0820a8f7b1efc10547bb8f86082a3d7c7bd04151df63dd820a83631ebc0d840138efa004a3bcc77900251dd63ba80128ee71dcc009476f8ede004a3b5c76b002548962118445086d0d5e1cb835686b30e5c1ac44d589f61352254c4fd0951129e27e84a6895713f4255444389fe110a204c3b1081110361d8840c880f0ec4203447b876611ea289c4f90a25144627c8510a41308fc90451ff873a47fa2f0c5030bc147be28091eea3a714148e951eb873a47aa8dfc23d237d463e3b0918ea39b16fc8e651b18c7246c2911c55f22ed)) (q (ReplayFast.packedGroup 6 0xe5c367888ca657084410c932aa74f32e41b88caca74b1d7c951c23b25454e8e40d88be960b4e8c5828d7b08be2c22582c46108b62c129d1cb0b1afa11746ca53a1808645ca319c6370c654e7e3678704a73b00fc127539ba3161cc425b53998422114a979c0dd25e54e5e0af8194a66708f406993330a2d4e5601a8563272701dc3c1c78304ad4e4601b8077235e0ef28a1c2290222450a9c7c1c30dd2137a9c6c7630caa1afa91ac75324694e2e3b386bea7131d9c9105387848a4c329c2d26707554e0e0d293818d9e0d5a8f1c38523c54dfe3b285ef070a1c5a9bec689063d4dee3a984e50a294de63b3918a93b308f422e89d8a6ef13ac0f05375829e19b42545373855e18ec1795371a22e00b4160831aa6df0b141b3536d8cde0c9c353536b864e4da60a6866f061d47665c791d91b093dde0ec81db1eed4d9e0b484b8a6cb139459952958d9a4a529b1c23903154d869af8d8909822e2a9afc4bb097a2e4a08ac66d0d51044608a811104514d7623e84b0a4371d6411c84c124354d6e274840ca6b30e740db8228a6af06dc1b45355961a366c22f8d7ea6a706e49a8c41709c14866120815924314cb6063932d00594d3e9a78dcb163e11746db534fa69e118422f8db4a69f2c7422d8b12a4ef037c93b534d88c2365a9a5c359268e0ea29a4c359268f200c40952f9870e4be2932c23f24c94a6611d91c50ebe46a440883aaa4bf1b742088be124be136c21682190906178c94c8450a54f22349535345884610d29a1d11d01e14d06095813900594bfe97f80f0a67f11f425a522789f212f40a792270a2d4cf62b58666a677014c1315339890a123a99bc6cd0e094cd6023808aa6671104423c84711094786065838323c14cc618b868505a94cbe236851aa65b06cc09781eca657032c0f553299176184a993c10b059d4c960b484b6a647057c25b52358a2648d438152958ea64a52990d32108fa1ce426f518787720edc26e415b836e07ba0acc21702b6056493c80c7230d4c8623e84dd096a106488c531f88320704270522da45a066c0cc8139222948b603e8083222a48b298ac02102894b262089314908b19e49648844a63b055c33c91aca6371edc0ef531980da03ca98bd24701e54c56397873326271384988c21908a54bc694e81e0a5730e5c400877d06ae051c157831aa563086427052838ee214c241fc443088215d441f840ca50311f48a9521383520d5a67dc795105133de144805315d31de43f049d581964782467ccfb15d2233c4ea845908c233dc8f3c2430a3533fe95c83aa99e31b9c146836899bf0e749784cc5808e479c0164c3d8f5620541d548cf919e2ba467d89d508b211849838cf697c31b7494048cf99fe2ba467d931119ee2f846628231251e20643db880f13aa116422f8cdf187a02bc46784e919e232d6208851b0a32083439784e0919f0dd411888cf03c24b7c0d392b1242632d261ec9d508be337c5f08459187a13a4678909d882210ba61ec9d508be337c5f08cc504624a3c40891a91032203c3aa837508b24a0c467909d086630f42e991c525aa1b3c46e531193aa118467d449d901e069c366820b093a1352987c1b903e14c363b28520a617122c26f530385164c0a253c4bd029e145c25389d790b6220a4eac9d50196275a5adc24103e1275e5ad89d7261317bc21b530590de22024ebccff13aa275c67b824316b6146a4ebc9d713ab275467d52dd875207848b6c7b71031275696e9305052e27524ecc0d301e12756662875f015e33fc1ca8ae917c208bc94189d913aa30f406892db25c217e4952879722361e741b791a9102e22ec65a91c511b60eac30a91e30b72096419085930aa615dc0cf81c3037606fc13e8cf1008a13ec016877d009a0bfc2ef916d04c54c1696e8cff0bde4c12983c7650a314c165ad8436a5bb33145f092dd015e4c1467d52dd95d208bc94788190f3a4b72982c75506ea2d6c98292a118794c162e98436a5834b041e1485990b221fc28b5303859200b23bac14b02920aec3fb8774a5b3069496c5301836606d401652d986e64b62958c19f034e4ac297fd11b0f794a9e458861296b74a9c5ad52f9836e478a674c241026a065a669c1b3025e07ba5adcce919ee33ec5748cd3187a33140688cff0eba08f40e39283019617bc88592f90a2e2d6c8e292fd84fe0a8297dc7310e721c5a97cc5f910fe22148d4911b116e471496d88890c26185404985b90062154c05d85df24b71e54456522985260a82674ccf719a6032c4ebccfb0eba2ba411e928313ae30f4662922919d2145c445879b103632d41b89264a45308f494189d7237e496c3cd9228a5ef1d541b892a2a5eb1a0c3a552f38bfe1102978c6e306ce18ce319874aa5df17fc15552ed8b3a4bae3b887c6907f20fc3df52e9807a02ea973c6e706d148a61b88cb496b71fb48d4879d102203cc8c7806d064206145ad8241033533a6941910b24521394106824119e22d6c25e8ce925cb11f426f8739096948a694184e5245207c2971c76523154b8606885f923454b7e0d2836f03c14a3e1ba928ea5bb03c40688c3c8bfb0dcc2fe52db81a203c2669ccd317c14b1627587530a29334e9538cd2a45f1b7c3b2871699a72ba467b8cc5045e4a0c4eb8cfb255e33fc669836f245e32d2957c375255d48be61e80d10f3646fc0ed84e701e2) (ReplayFast.packedGroup 6 0x8c496e535b820a189423d5329a816224a97bc2f90659460e0be8076a2cb003c15e48d39036234a8adc8af11513c463ad8f098d52234c782c81b07553bfe3ad83aa9a0b0e741cf8d011a0a0dd45f24eeb84764bda774c76b0f413aee453917c9cf70fb42d848eb855e23ac2b2856327ba3b8c17082e31d3e385c01f8e7b273a37e63e687a71bf20492475d3a111d53ab629f85370b613a2e91f84789cf703d47884e6d89fa11e2729c5670b6138e61ce839f0c5e0b7416848eb91d6381470b8e3905363a7a71cc03f27d23b0412b87cd0f4e455c6fcc1d91d9d23ae1ce839f221a50ec993861705be4e8470282510f9622bc74f8ee3053e23ac76e4de58d3a191221dc0190042022a0a9c61b11d502666fc855928b200d40a982550f9a209c46a80991c09054ea2c8de51bf215640a98e6722ca456a0a9c43b02a639b4212941d28b200d40368df90ab238e4a0393e904aa1f143e6882b104e23547569451288e3b747608e4d075e15d41e687790b72394a736d459006a37e42ac8eb311aa395e41483c18f9e09520a9d459006a37946fc85591c72501c04a81531cae39b41e08e669caf0ec4a2c803500da37e42ac8e39280e4fa412a87c50f9a20ac41388d51d5a514476e8ec10aea0f343b585b71ca711cc3e14153812a0ec4a2c803500da10ec22c8de51bf2156471c94070726174c12a87c50f9a1f1c4158787104e1dc446a8e671d5a374ca2893e90aea0f341e594330ed601d42cd859d1d82054c2fb843f046a040c3ab820b265138b6453935a9bfb16e44744ded812a132c206443b9bda37e42ac8dfd1e0a09443e287cd1056209c21d83c31d7537f66fc85591ca637f401a82530f8a1f343e3882b0f0e1dc47114dfd9bda37e42ac9423007e37f421d8e71106937f66f28e39073e39ec6fe8e2d00c250ec29f82689ca737e42ac8e39280e09443e68827283e37e42ac8e39280e23547564e238aea01542cd807508be0f2a6f6cdf90ab238e4a038e23283a37b472b85b91d16394a72bcdf90c1a156477b4ded9c46507471c94071dd6395c2dc8dec9c4737e42ac8e39280e388c7758ee90c1a16dc77bc2510bb7460c2ed4e239bf215647118e8ba8be22864508e718f9e0942711cef70b6e37b671c8de51ce250a49f48eff1bf215d41d7855904a21f143e687c30f0e185c30d943b1e12388c16e826d007e3a2ca158deca8c3176c9d6d3ad1159517e2ba945d8c1a166aa2dd18101da002403a535b881a02ec2749144a58345142db935a9bcb4b046f28df90ab238e4a03839328b201b412987c50f9a1f1c4158787104e1dc446a8dd31d5a3814a2883af0aea50cca2383cd00ea167411a814f0ed6039408081050f7621849ba54599bca508e6fc855904a637946fc85590f9a209c1e194231c71505e351859ca583379471c92c1284602666fc8e39280e3ab42ba8dd3015e15641c9805504a61f143e687c7105644ec3c38771079a0f2ca1980750b36117c11a814f01a63aec21584271dba3acc76792ff0b6e134404c840ca58337946fc855904a637e42ac92c09bcb38e40218035284510ee71c8df9006a379401d80430002501c7568e05085210ac7598ebb08760f2a6fcce3904da37e4a0b943e9bf3505c6fc803504a6505c3e6882711aa3b52a2bc34927bd51562ba859aa8a702ec92d9144a8a3377c02a8eac8fc31f843c993daa89f06149ca54018dfe5002a26c3491c99512e68383271aa551262a282929e2303f41ce839f27d20b5c3178f10a88f024c04a8e4d283a3acaa22c8330f7d510e415881f078551063bb88308f8316fc3e091cca87f15642b28ed4a87b1fe43d7543b873a0e7ca1cc10b05ad50de0a78115228e0622a1ad3ab0fca236aa19c05500ed50c601f817b272550be3478ca7068a39faa16c5450ccd4f460b693d0a85701540bd8076a8530e741cf942785a20b3c29f802104d14f761ce839f1dc64f747335425812602daa11c26d1bbd50863b8859a9bcb501c1cf856f0aea09a40308de4a83f09b46f251658f9a209c46a43c1875e45941e0541d873a506e2e780ab05254a0e941859ca8334bac2cd541784de38e2a0ac5bf0815504e36287c7049d5046019817d2299503e42b8830a5db15649768254a81b00d412a4b1d897e130458a4b17962e2aac25e8b1ca81713fc06e820a95332a641928a9ca29b03ec8a654098ef21f32a03c39f280b163c0348268a80700fc0bd914c9c734f2c71c54018abe095c8c19144a6b702549ad80baa2db45b40ef53ff830a01da9fec0350aca45ca9fdc09527f31f349fbc79301754fd62ac93a0a7e715d41e353f180c60fa29f7c09b0b7e10329f6c7cb27d722bc32053e9873a0e7c9f3c1170c720b5a9f2c29b05e94f8e45385d8a7c3093c9ea80b6a7bf000c00282890fea0af2687cd71064e343a9eec62f05a132de1b78cb6a7b7024c05d53d986924f5e2dc91dca7ab1e3c3e44bd197a62f441b88be2a7a7075c092514d8246453412a53d18d1e0d122ccc5db0a5216629e7c57500aa0f329e6c03f27694f2e2b293a0a793010c1de53c78c4a041423c53c582fe048a9e1cb5727832d542728b5ca77f1cdc3a286c2a77b32845a7832319714eee32288af0f954ee605d86ed276f071c1c853b582464ece3d287cb04ad4ec62b1861d275f191446393ad8f9e095a9d5c5f90c254dd625f9374a753))) (q (q (ReplayFast.packedGroup 6 0x3b328efd4891d9a46c48ef827182fe09c28efc03f0ab2477aa44cecd249246c41e28593002639e4704848b1d8a126c769948904da0feaa44c5010a0a140c6c28d830a16132c75f84271d6d51ce3178666a86300fca39542b8f8616cc778541980020f0aa01c119091d09c61388e82a78b20cc3e652c1806650aa924c559274210fe2828507087d477e07e93b4a36b1564a01800b286146c69fa8e3c9e4300fc12b4f1581fa4f12785c6c50f4537a601f81228a1f148c9d0850e918b010c4624dd98a0a141c6f4920b1bb13bee01a805327252d4e5a9948916ad2d4e25d84c116a5383e009829f1c1d0c4618882d09de3140c2838eab8142108a73cced927ea386a730cf251e421bfc7554dc99b92309a707ce0f1c112ae655d8ab908b62af231fc6f90c7d397e1d68dfd22d20efa1e0c61b0c89004e76c83c10026156401d82530f9a209c1e18ee09c9700940a24e4580a623ba009c0131db2386c01d85591c5f52bc1e140139c5e00ec76c855900261f749ed401380260f0471785b9296200ec76c8559015e140428182a11c8a177c71687cd104e0f0c7698dfd09d213ac77382eb19d9391601d8559275937266e484e71b9938be0098ed90076156471687cd104e52c41e18e50878300ec76c8559078220a41e18e2e878300ec1e08ed89c5f140c00985070b8a108c046803b1db2156476987dd007602ec0ed829d1d45384ea0c82529ba3042c0a24d89a9820f0a130c57700a60982691c5570785305e14c8e5081b708fc3b083ab23224822009c01301b6125a53aca750d3a1a6c74b4a759e3a1a8c74e482188ba034c11e92bf01e5143e28285070aee15d421fce3d24163ac221ec38303e1036e41080131db21cd43a186bb182e3adc7738ecd0d3610fc21e8e3d01b638f476682230a0214143a185031b7a371c53a848d097a46c45d48e6b063e064469182f91d05036e2bb869b0aaa0ec406d443d9dce3b3434d855507623744282850724163ac42ba843d0a1e036e2658ec51c52036c30b92828a1f140428285031b7a371c25e8089175110f6280850509ee140c283843c887f3b647738ecd0d3637443a187350d76140428284f70a06141c7098e3d24163ac41fd843d9afe365c6c88d89087e10f4287850d09a2133c250849f2359384e7668ee70d3615542bb859d113a22bc709848c982f397c76c40db8a02141428384031b6a369c27384bd182e04d406d4e298a0a140ca454e1f82160b52709c5050a06043424486170c8920860098ed91e4215547098e1f1da60f0c41087711e2a1a6c8ef4e1f807a3b4a709c5050a0e15dc2ba8e4524163bc239ed2490c25004e76c80131c52387c04a873d1c5e386c2ab803d078620a43ca80bb03b60a747094e2d8ab245da3f1c4cb26b51cf604a8ed90aa616dc70d803d0786207c414882322761e5471640139db2122ca63873d01261f8c78a8f0b1df63b4c1d985bf0aae00f41e1881f105244d44288e4b1caa39e4082862508f2004c3e1849b009a15bc8da8ef08fc73b6424594c70e7a1f8c72f8eb68fc716fc72f8ec5099637b4420883d0fc6215c9ad8e6b1c96395272fc557007a530c1e14e5b8692473272ac62f02160b8c16a4e4b868e477239ec73d043a394472a8e5b1cbe155c01e84cb0786207c4148821104644ec42887950ee2229c6f6935b258214a47258e610c5e042c17182d506d21c3c34791dea98f02bc14c8434a98b076c05d54c38076395a76cd3cb1db153064148795017533ee9ed8cfb237952fe022808aa97b1a94466888ea977016c2be83caa97313046d354b78ee620ec20554b5906e46f242ac5b710aa215c41d8825081a000c8de514ba2961032a59c54509115196a328828a963140c28385cf8156173c21154af905252b63e79222a957042ca54c62f05a9529e25284a3087e10f48d640db8a02141ca5340d781ae036c3b554a7973612ec5cf52d3a5a61c02596c14116594ece9d9811ea787140428193c2a41f141428194869763157c9d04baba41e191a5d3c31b063a0b0c133854e965b2cb45d88ba709d62eaa5d8c4e709d22ec2977c0dd25dd529611994a3a92e1452431c4c510c62082a50c0fd0c364702a4fc78f0f0952763af85f70476117ca4dd491075552663ae8461237e525e9248614a92b1e3c3b954938ebe0e92a48d253102d523e9698702a91b1e0c03d548b821a1222a44c4bf19c9383e9fa8e0ea90f0ee48d854858aae45ca910c7652441520e37481c306d14d961ba837316e14b563aa86cd25a94a1e0349286965b2cb49b28b2ea9030cdc18e4b1d88e2124258bcb1d162d51fe2af82528fbb1e4c3ee547d8b060f9aa3dc7a50f21453e8a79222a8f31a6c261547783aa455aa3ac6dd09b551ce8a78256a8e3025405b546f8766040c048876a86b70d6c16a546d8df213b2205c095081551ae2ba80550795102e2db840aa8d315dc99d54678aea1672a32c7a9024546e62dc8253237247729b3c68b26cd518e01d80351e5150a614581bf06c5501e08282bd280e095a3fbc7f70a4e09449efc7c5226a1fc4a1447f785724f7c3fb87cb049d517e91f83c2a8b3095c13194518fa61f1aa14c2b9056e14b40078288a847065413d8196a83f1d8428a541d8aca45c26fcd3cb11d637e414d8e049bf3385c9ce8e9f1cce385c07d803f1bf1501e3f887c4a7d34a3c3be8810a5bb) (ReplayFast.packedGroup 6 0x27e6518832313f157761bf82bf2851576e14580acabaf1d6c1d34d3197f634c41b98d6e9a7f0dbc69f4bef86e22fba6e2cdc52bb2575c5d655d9898212fc6e055d789762e8aaeac62f05a5574e3a48cc2aba31d643ad8d6aaa932dac1928b829a1f55246875185806a461412755cf9aa2366c1948b90ab9b08fc11982391651572e85c9370ab93335466784e51999562e27e958aab8f05ec7ee55c5a64a4762ae1c5692af557062c383e2a6c3008c00f801504ca445c0354d339ae62ff41b98d32a3b34d848ec42cda1720b3238ed56b0e3956fe5c0822d17f556f61948b4eab771d6c3af8d9aab6f2ee41ba8c3e8e932f7c1b78cb28e8f1d2439d87470e6656da04ec09f013a08a2adcc015002e038aadbc58904d156d66cd84bb1b0d56ce0449594ab630904099833d0b1a07bc041807d036606d4016824d05d956be10b831aab5b4dd4238938eab57123c24b862d0ccd56a61dc848cab4f55a424655a582d255a418f552584960934511952513f9568eabe89e291b323649cf55a1834e082a87ec4e7034e43f242fc85f1031567e1908318ab3b12ec5b3559b927a0c9c4f2559990922062acbc02307cd565609d833d033155961999564ab2708f422e8516ab2314fc2a28604aa5b11c442d93748f5f54b43d7558f900e0d5aac6c47f0969562e33693a8ab13085c2f05587867e19749c5558588e24dd2ac1c4830822136aac0c049028955fe0db8381057e0d9aabec249049a0c62355d1fb0d5555ee2bf85b0aaf30f44ab146018c061802abbc7330e8216bc35d5575858e0d9aab9d56b0a9d55c624194ecaadf1ccc3a0833f0c9e1af2ab6c47f02cf12d4258816707cd55ae1dc83b5096155a612683b90c72153aab3c5af0d8501d60278074817b0c9405e556585864aa238ed119096d1abe23f91d28d571abc38e86aaaac711fc258556188fe454aaafc1b903d955760718228aab708cc55a55598d9a069c381929da53a077a95dc14f2575546e19f951aaaaf0cc4aa85495a92a02eaaaac66f2751554e3ac8516aaa30afc8b0554f82d20c7aaa6c7330e821aea900d2010a29552e10684deaa930ca41918d2890fb13ac1ba887caa8f0cc417a554588da1462a79c217063d1dbe0a694f28d8b1b143b755438cda12aaaa0c75d0a2d14463ae8510aa7f15d4976553d8982354aa9dc66f064e1ab2a46c035291954e61e88604aa6f19942b646ef8dde22321e7c57d079d54d601a940d00aa4612a99c16906390e1e1c38716a7c74f8c3e45531841e12daa97c23111af0dd446b486f90de204a3eec03b0fba02e20f2d15d0819078e0f181f703c954b63fc94f29b8b372c5d984bd1b89337666e8ae708ba33d2a95cd511a2e0c8c5c85529919e2a5c1938ad6aa4f233c652832716b10d6e170835aa57708dc95d552583860daaa91c4c1155135766ae845d1ad506c60d88772aa4311f4246551f8cde05348d6551d8eb208e4260851690671f644199188a52312fc948550b802e542aa8dc7330e82196c2d586bcaa3311ac290521da43a145aa8bc10b05a55456083814490fb48248c8887caa270444244551182760bd205ec66f0d5902e605e8003017151f61f8806328f9543e8fd8516aa1b233445a550b803e022aa84c06307cd541e30e80fb0579541607d87daa21f0eb48874783806a1e0a77bc55f1ded501e3129406a29f00ec8a747c187621f02a1bc4bf286d489e11c9226859b152c16648f18aba23c2a7cc68329f137962aa8de4aa07024ca62463f8ab618faa2ec55328b94a562729294a29b00fc8a6533388ba4ccaa1ac5f928694dde119937682b3083c0ac52a18ebe4a82952c23b2549539e2bf94e6928b08cc4a254d5847a5352a65c4e72995216625d8858a42f155c90b5477807251daa80c03d078552062ae9144a8170e6ca0552db84764b6a955c23d255542e60b290b8a8c70574a4053838086518a9bfc37327054c3e36f937ea51f08c494752c584864c3a8d8c2332589469612291a4877f0eb41df487d8ec221f265ac4691969444e28191129c9346c472454ffa9fe5404509836f130154061b8837512c153fe4fe8a3306e6258aa7ec55711a90a1e04985b9050d53ee2b083c2a9f315342a59119005a0f6425b54f7882a037c22853258d164c92a7ac57f0b021d2a91bc4eb246d53ce337830ca9e314544238442a9df11f4a76c1b909bd53ae03383e4a9d3085c10781eca9cf17042b3854ea9cb161c1f354e380ca08a285cc265063942ce85b90b90df242ca3c1c78300e5538611b8188928b139c2894943928625142a754df846208ec11b8a92a98312eca6054dd94ca12f453f54db86de2f72a6cc36f17b11806300854ea9af1cec22954d581a211849a191be91cf1d8447354d381a6117c2fb8442a9a31d8c35d54cf8cba1b02a66c5f72931532e0d394c6a99308cc0ef54c78466078296fc23125bd035e06980d70f1602daa61c32506462ebaa60c759022952be445881b231d522e28085031b1a30142758d9290b31d6411c885926e93a2e24d8625020a3a2aa44c49b278d09c69fa8270a76b03f407d8e74a6bf141428192498c5a12228efcea9053a3c6a138d249078a088c2808505042a140c2c98ecd291204641388de307f606540be8b8b171a2e3c9af8655172a13947694271a912141428191df1d8a18b424480f50ab200fc9da91b104e2)) (q (ReplayFast.packedGroup 6 0x13fc27d85b7080d4fce27f84fd27e55ade2ac8f20ad6b219c26256b3812a1022b58c4fb09fa03f423b56afa27621cab56c10d00595aae41593cead5301541e44ee5a7963b92b53c82b103e2352b52c05300ed5a8e89a8097051206a43b54073acbe0ea411b8072ad43189415d569f8d461682206c5b70819275e41a87cf281912aeaa089d709555a763b391eead371d7428a56998df6156c2ec565b81ba596a9efc2f927be093a3d7c46108be336a07bc0f901ee03ec3d7569180d25a429ccd3990a355a5e122851aad2b0e3438c56938e661152b48c58f07cd5a3e34384b6a75f158c9d746358c6a18c43a5568d8d061d2c31a84b8ac3318ac314874aabeb08ec3ad95f50755560e3709582a48b03749224e9786ea5862749ce971d2608a289cc8151032216c44395432b26515489c88c8ad1719f433d854ead1317e446d55ed8bca57b2b43c5f708be184ab3dc23b2cf5490e11d80d30ebe17dc22f9242ad0b19b425f86acad070cec94d56818cfe1aeab3fc67f2cfb0f448bc821f08a959ee9c280f2aa87053c25f954287fb0f441fe524da49a585ab3cc5a32cf159ce3ae9672acf316a48ce56778ec61c42b3ac75708c259cc4418885119a22dc35287270c2959ce11e84610a2d402e194918e895317fc1cd84fb102a2064408885b2816223426984a880f7402c2ec407980f6000403c567187024d5ab37c76708d61462b36c5c5084559ae2c5874aacd353d42d85667a3a207b2b32c5f70bf23192b31c45f1991598611d962ea493125c924848eacaf032c121813503da53a4b2b91d0acbf08ec1d453d5a4464f549ed565d8bf2184c3f282acacb717fc9799409055959669c280f0a76700fc9d9529384764a4c07755978a86565ab2bc275032d595609a81eeaca7117c9d25651871e57f62f78718a8b30c8ca2c430d902a20443fc88012bfa0c32b27c6550e3159363318718ac9709ac18f5649866e4aa2b23c6572c8b0e2c38c534b8caa53423f3c75f0bf21f9c15581f904024d2a3f3c7e72352200c408835903ee49a2a52d2ef25e6502642487ec84e309c476c4127848a1d9c2904121824e0014090536f80a650241274d318eba5292697c0ab28364dbc0164bf997f234bc1b98d60984f0dc46134bf197e234c2b21c75d0ea635cab20cd991a9e0dd4603473d85161cf2805c5d3201541fe11a907eab1b1a0cac655d18eae57423b7c3270edd558e3419562a56b17fc95a55658d0a5592ab8c6e12ae11abe34186aeaa671a2ca9953538dca4d4aa53c4ff294d450e1da9142893b13ec24e40d7811e035a990d1872641497e233925e8eeb05343ba51db9a86476ab0ed61d2a81539609d8496a9bb111ca725169a2d20eea4a4c94929ba25424a4d641129212fc52f5641898212ec4a1563f8cc60bcaad2d5a522a558f69e59090ac7715fc302563987a24c92507c21709bd1cf60df95f08a231d7439e851092f7283c1b7897aac2b58546b6524b8eba492c30956378cc658d61c59510ac5b58b4b0b4f05ac261d7c11b8f05117958ce09d8198ac63161c2238604ac5f49a4b16d2512c25505604d9414ac57253453184bd14f543ee2ac90faac5315642af856521bd589e2bb92eca32700dc8c956258c3a191a684c36f1a11528e3ae94a2ac4700a412691ff03892d961928b64a337112c8cd56219fa605ec83453e181264f82b0fc03f1e5942b685b94bb200d402e2ae819c9eaf3d5c85690971caf00dc72b94fc9e130154029900a965f2cbc784561d8eba525aa48c75f292249aaae6cd9b064a345a684c1a525b92fb61938d08964b2c945f655bf846e0ca4b0b4f09ab9a56fa5f5cf0917d52c961948b24ab831d042c381672b81586e11f8237171d530e11f8237129130a6a618c2906522da24fcc23704622caa49ac93513f158660d384e72991585e3af83aaac2b359425f8b80ab3712dc8ec4935926a0ca4acd56138ebe184ab08c14105e9583e3ae924eac1b13046a7560b847e1d8428b919124c958260be8fbeac0f195c35e46118ebe1844b02d25124d13c263ad868f0cde530c7844ba7866255f45d35603980e13045954d43876a0fea611c3b507ed2cbeae6823704622cba5f8cc2306e20dd45f84c239a860dbc61152d9822e124a899c6cf034a44ca94ec6cd034e13a426a5133a53a1c125f6cbed06462cc26a3d1b122664b62614d4c31a4d2dd65ba83231a0527e64fc895297eb30a41b8837517e930a6614836f1a8d34ae5db83231a5554661229518ac0315aca3955398b0e54e2ab9c6af2ae52c0e5598b02abff085c10f80ad222957f60ff8356abf706e493c515180b6098a579c14103e52ad63a784c122a12ace5598ab506e62bca46cc8d925b157e6107918aabef12fc08a4ab386e20dd455955f591a6045283fc237045a2ad283ed07d0d3641faaf9d07b21e21a7487655f186fe0da2af7c23f0a2d57b62f5854eabd7233c56d8329152d57a61928c2aab5f2b6c467832515ad064e0998192aa6304641784af1857e56bc1b34aedaa6214821e7c05b079d2a665788a9906520c9c5764af196022aac1918af0abcf2bac1ba8ab0aaf31d04abc8600990b12f46424c81898212fc6404b1782da2c5aaf2c10d0919578e1ea806a91e316e447855e1841e0c72ae3cf692b8e41eaaefc461161d2c96594832516492d7e5b8832516bd24d6acd83251269) (q (ReplayFast.packedGroup 6 0x81c52e83d907ae1eb2528c21723291eb627c84ff149e294427e8da309f636ac23e87ad1a3e336c0a1848e8f5b294452787ac941f11f4507933e9a3f0704b7847adadaa137a210c0452d79081e27f84f9090635ec27c848309fe15445288a4f09fa368c27d8dab08b20fdc10380850841081e24184ff09f613e46d5845907ea0fdc03684fd1b464c9468f8593044a18ec0fe82070e3e2e6c6c18da70cfe36d49b688d10f5a061c23e94029b4f13fc27c84fd1b4613ec9ae8daa9b070c9cb764d6389ee1c021d3d6d5074e13822a8c2250aa215ac6b18edf279220a43e791711dbd358e11285690aa2358c30693a11dad358e24184ff09f236ca5d0d2f10e05297624184ff09f235ea241c4831b4e1164964472986520dd426cc4d925a6575a241cda709f611646de84830e52297422c969717412976b4b841f171a0ca46a6472989f213ec22c8da71b1a13ec27c84fd083e36e2241cda709f613f427c8459090636e420f8d8c890713ec27e84831b0636f427e84fb090636ec6b184d9044a1164394856b0ad23a6c13a83fe8e5313f427d8a5b14ba369c6df873308b24cbcb7096dd2731120e6d3822509f6116420f8dc709051366112863b0e5207f438f860d09b1371e3328ccc890711646d3841f09f628e4398956b1b7e1ccc9cc851b08260844241854e9b7b369c6e384fb09fa13e46dc87671b79371e74c8da70e6613ec27c84591b8e59fc6c64e999b4e13ec22c8767083e36426dfd3111b7e13f427d82250ca6338a6dfcda71b7e0894316873108b23a626dfd311044a18b46d387330e6213ec27e84f908b236e49588dbea62308943168da70e661cbc22c8411089e5b7c2294dbfadb211526d3cda7258e13ec27c8dbf2562369c1128459262218b4b575311a58e369c6df84fb09f24c4c9888a6d14de11643008455043e104cb47854ea627089427d84f908b215a41fa8d8ca6234b1c27c84fb1b7e29b45378da7044a116498993112db6113c3168600a627089422c856b08594c4627c8dbf258e13ec6d392b187a236326dfcda708b2104423e96d69b4f4b1c27c84fd14be298427d8db9044a11646d39583082210b42b58601262210726d3c4fb09f213f46dc841109f613e427e8db908b24ac41e98d84883b5b542a7841d09c12e8627d84fd1ac60ca45d04cc5882210b260cc62b0c5a53b22e2c1c30dd20d9a27bc8e310360ea2276c67f22f113661d588d30d4d120e30183db08a90e9e1db856b0b89089622c82250a320e9c1128c1908b21cc46df933e883f1ccc398967c874f089460c84ff09fa0e9c20f8767196a369a20fc4590a3208921d3c459044a13b4772872b09fe080c0fe871f09fa107c6ab93072d2e479c6d48b97181e0ca46d28375074e206430887b70df2077c232c119092d107e1128cb51831089624696eb2dce306423284f709fa13e422c83b926260fdc23e8a5f090a120c300844f08aa107c26c8211044a331424b531387725bacb738c1908ca13f427c845907a20f4c52f96d5090618042a7841d26255bc60de802cadd75bac60c56ef86820662b76c5af1b695bae27c84ff09fa54846d144e3882e178c216442188fa558c9ae84b30e721a1c10b91190a9e108427156e789fe13e4b738d7aadd3105c26d56e798325b9c23e84fd09f23612b73cc1908221164b6b8c18a9af085c10f94d709c55b962088452adbf086422684e2ad5f12cc258821f26371d0422a4f138ece4b1a60ccc1909193a6625a8dbf841e146a60cc4fb09fa1164b57931b18324c1c6df4c1988b25abc27e84fb2636358c2768ee50e5607f46dd91e718320dd474c86f90c213a6627e931b09f63b94b5784590a321d9c6de84ed1e263c7c34f8e98a6375b7c22c96af2dca0f4427f84fb26364c1c6d8531b89fe5b7c22c8ee509da5abcb7283d109f6146c1228b9923ce30446ac872b040607f41ba95450ece125c6d78dad02320ca4aeb861110321be498d56e5a65e5b8e10784b70e621462b70c4ff09f613f4107821123e636841e9860308a95b7eb57846508b25b7c28c851b0e621ccc10783b909fe13ec27e8d831af228e423f84b708a60f6cb6e56df88b2084428d56af89f613e46c684f909f629b427f8dab09fa36e41dc846508b25abcabc8455043e5a3c8bc87410d06113cb6ec4130a9d5b6e22784510e825b6610f84b8a563113c228873b25615b5e26d84dd0e764c42956c1c325595b5637086e50a9d3a6613b8e98ada71584a8056c38ac25b0ab68d57b0b62160c22a56cf8b021a0c2a756c789fe13ecb6356cb89fe13f427c8da71b465b263b3851890d71f3c43545c58b8a153a41bc03d2d6620dc1e156c180764552207c4ff09f6026c2df840ead5f13fc27d84fd09f236e41e88daa90eb5ae4b57946c90cb5b24789484f8d3e4eba232d3cb1dca3b442768ed710ca381c2b38edf09fe13e443a884f08c921d607696c090cb4f2c7728ed109da3b5c2b38edf0df2154414b8e4f0b72177c455887928d913b69e58ee51da213ec27e84f92d963b7c765869b0986219443a84ed0dfa5b3614e8ea0ad9713fc27c860d08c6213e42796c990ee51b2887d3f31056443ab63c82f105620ec40f840900060f0ab59c4ff09f65acab62c04323795b0e1e1923f0c3613ec27e8474ad8309e46f0546d89f613e4a3656bf8f9e22e2b5ec0a100595aee4338830ad73) (ReplayFast.packedGroup 6 0x1d540d384e925b9176606996528b7b08ec2ddc0d3262e534a2cdc36f24d606949a443a18dc655d21c9c6570d810dde34086c2869717e4195c75d2ce61184a4b42bb846e30f215cc1052d410ade2ac8250850b16942d5854e8437092c15041d3885e59b421b41d18a8614ec2d841798aca156483641018a7a14d42d840ff8d020c6a05ac2c1062d01ee98081ea80af02240cc401180ae3a7c14a829b053a39347028edd24461f2445380111dc637f4767401180ae3a7c14a8e4d053a3b742dc829b1c0a511c00892230f8a44d414487c9114e1f2c3ff87f1013246ec15182a50abe00ec1c58dd307260e7c17082eb05ce399c70b8e7f06a20d4c07d82f9057614bc30f876b00b201ec0e88179276501ee1058819112601ec68992690bb101ee3aa874f0655015e0088099073a015c726941b05320a5c7598edd1c0a16dc2af9223288e00ec93e87cd0dda1bec3c98ee31b6202ec70b81c706e60ba41718d051b4a39fa02bc39d073e015c1a48e6727ce23ac760803b00f63b8c71c8e551cfe385c12787cd0f4e3c54764407b80ae0d2473388eb00760e7c1ce93e71d8200448aa87cd0f4e51dc70b82db021639fc4278ec880af00441ce839f00ae399c9f388eb1d8200ec03d82db049e385c3e687a728ed01ee1cf839d00ae399c9f38ec1076623ac01d94470132374c1c98e7f049e1f143e687cb226a1e4c406828505120a9415185290b7a01ec12d830105fe1de4a3780f505ae18bc77180b503a6082c44983a10dee0de205ac37b016a0ddc37b823b235901ee475803b0022026473f824f0f8a448c1ce8737073e1d1499d8ddf04f23b5403d82e31a0501ee057836d073a084c10d839f1c2e07ac0ea8be480af026403d80571cfe0be412885250fed015e03d824f006a015a03dc0990f8a1fc407f807b1cfd03fe17c93df000a0ada03dc7c501fe149403d40ff8fe244d400891dd051237e400782e91b4e0af203dc7c50fe244d400880990a5214b42dd85bd0b720af415c800f02a203ec0808307050a385c15182e91dc63b7414f8e050f8e1dc43e5880d0022374c04c839d072609dc19e833f04ea3b546ef859b00f60ddc1bc8d3516e2074c37b951e80f71d7c449820b046e3bea008c0991ba60e741c9839f1b7600446168c9d195626bc17c8307060a096c73f827704ea50fc6ef8ad91966094401a823b01a2585c2fc92990ebe1f1440c8811041622342de96a280e744d43e29222802336ec0398e0500760042039c297053636ca008cdbb073a00441a48e4d28360a6414b8eb31dba38142db855f2446511c93e87cd06e64fda008c011073e0e4c04c8dd31b7601ec73f8e9f052a0a6c14e8e4d1c0a3b741a99447244646ec3e287cd054a1e1c07f830704b61dac4d9827704ea3b546ef89d10c164e8c03940ff85363814a238099073e26ac9b7805784ea377a008c39f072602646e98dbb00f639fc02b801105620ad461580ff1d3e0a5414d829d1c9a381476e82830abe488c3e287c30aee09dc76a40ff9b760414760839f0562327c39f873706da0d241b88e4d19520a64245871280f70be41278c2b193e1f1489187f115ae329411d80d10bf21d7c03d82bb001606a407f826304161eec2bd8819117e0d2cb2f407b81a208ec29586d30c3e098c396888d117e016435c40579b7602646e98393073e385c6fc80fb288e01ec77186411cfe0be49ce8c2b193e26ac3e2876b0fe2016402b8ad7194a0aec11d85f90ebe1b4c30f888d0e5a22fc35cc8110fd61eecb2f834d055519066dd8e171b7a190435c914d1da919066dd8e1701f60884109839f068a508ca1f93cc80f736ec70b80fb1bf2374c04c839d072618ec2b1861d11721f143e687cb0f9244d43f887a7115e229c15d82f9060e0c1473f8dbd023e071c0ea81d103923a7c14a829d0722393476e86ed06a616e4143807b0c820a941518757235936f604c839f02da0d1413b868f2c4e3b526ddc39d073e399c9ee93e711d64c9c1688ec10076385c30b91c702da50bc9d74d039dc61af434e8d029b67513474f4db18072075405d45db8abe176c9114daf8aee166a427c39d073e0b3c171943b1dc6185c4274da78c3a3b8a6d2c2f91ccd360e11b823b154d355e2608815119a216c3d58329047e121c3ac9543029e5a14a6093630aaa015489c4c11abda1c4a52ec5b90bbd2936a3d81228f5b4f2c76947299c52123223dc61b08f519662ac940d25d6519a2a8c245032d136627582332469121eb3991912c2d120e0dc824303dd108632c864d0a9d08962c183e2840f108427f848309f611641038d59044a18ec39281fd0e3e5a5c8f38519173230443b387651b5e36b43948db0884311641038421090e083412284d90aa1121e22c851b040d108622c82070a361164103820d0aa213f422c820723ce120c27f8c0f090e08943d6856908b2120c27f820723ce30041fa83ff00c615ac29d85390a321cbc2708421086d1eb622c820723ce120c27f84fd149a146c3d6820f048a136460791f31801136623e8459040e4c1c24182250c761c9427f81fd0e3e13f46ab8da9172e0dd4b65832909b23692526c459040e0894526862b0c5a552c28d4a4d88b2081c24184ff09fa1eb452e847d1499297622c82070f5a0ee428d820d2daa4d442a747ad8a3608342a8c4df0e5e1462103c48309fe13f427c8da30aa2))))) (q (q (q (ReplayFast.packedGroup 6 0x9040f58a3d842e065a51aca4b146302246a14a2d8686015a249c3b9092528a63af8614944b1d841154a21828219748fb44938cba124a50ed16d2cbd12761ca849d1433206494749ff8462069c0ef49f58d9a1d5438149e9a68e4dfa3f1c0430aca517c3f149e58d020c623f9c2f90fe60ae24e9d12312791fce3f987d312791fd60828349057a1fd48e644938276124a4ddc1b706c526d63c5913b1bd9267e9e58fd2932f4b0c65b49938a9600ac29c801d028a263e28e969d0ccd260e1ba822a92434f2c86847d1887211ba07bd3cb076a42c407b822b04f209d413690d320d240042ba855904a21f143e391230ee21f4449e46b982f63f4a254c03508f7157ca3040f7a79603da12ac2bf06320c5c39c86b881ef3d7c1da90b100aa0ee48668ec71d96260c490898f20d20cc419f833d04ee09ac4f48a45045624fc8699001006a0534337875b046e54d412a83ab0f8a2054415912310a21eac46688c9279e0984a7086a901a612a407b847a931f08ac1908f5f076a42c402a8921006a46141278a4313261f343c392c128663f4c191832913d2291432c868121a60d2c1378a3d06320b8c9c54983924226ea4bdc7390e5e1afa490cc2308da24824b2d3cb20d1248611583b507f6308c4908a7d0b2611643b095ef1106222c466881b24ca463c19085af04de2a2405e900b13ea253c4e991fd22120afc4bd492192421d7c1154921876a0fec611859312ca24844c18459045616bc540899f0bf2185445e881b2c2e0ca44a595951399260e11d822a92cb308c22c875d12ca57bc1154965984611643ae83b507f6164c44288b70c2a17dc2fc8467132d24f62be9150922b1ce4389422b845628d448a8a290eca551450c4915845628d45378a25127a02bc516898f122a535427380cb12c924f6a11822b0bde28d2401c0d1094b08f4078422b927a200c2528a29045625942729348927b1294514891508c228b2401c8030ba612945148753131e508c057893d1229200e4018a2c927b034444ac23d26861452401c4a5145208ac4b292eb144a13944c785f9122a08f4230924a894b08ac4b283b7019610bc2368a18845708ac1178914845708ac4c18a310e9e4bd453c898f07364e64a168a2913fe2254401937f055e22fc0d289b5076e0ee43dd94031442053c0ab893d13ca129451284db0e725922252c98f0736260c51893990e9e4bd453c942d145227fc45f822b034a26d43dd94031442224c40783b509d2135424e84a521cd27fe27d84ff144a32d450e422b93fe08aca168a29265e28624ffd42f25ea0ee41db89ff255a289427481a7130628c43a79399131e0e6c53c84fb1126203c26a84d7109222fca168a29136a1eeca018a21029e3acc49e943b88b25a5aa01c147280550be1dc83b713fe4ab451284e9034e4bd44c18a310e9e4e644c7839b14f213ec449880f09ae1cb43f58a2d122a23748e252f5876e0ee436792f4a85b29e44c18a310e9e4e644c7839b076e0ee427c823309d650b4289887f110e224c9d492f494f329e44c7542d897613045109317127929e62fc8a2c936b263c068891493070ee44da865d091925ce4b98a791305508e1db84349a8716bc6a15403876a0ee425953f788da10c29a8c54b0a720ee42479351091929e653c8a84a7bf1d5c08a53dd805600741dc848f091a19740a253d98e5e136a53cc4e714f129be1db83b928e917f62fe91b0941729bc50583732ab125ce4b984e909d629ba4b9c97709ca25ca9cfc67f2ad54e661da83b90cde19b44f2936714414d8e15f82eea6a305043335349a5d6289298bc3b507724c4e0af84b2a6230dcc9cf53058caa56a297ac9ff0d9a4ab451252f1842e083c0f752eb8372461a96fc9d9257a4bba96ed34723194b4e1209358a5870dd45e84cb7996e2f42958c2412abd49f632d86c0a4230e0c9085235889256e28e5c58b0d164fc28ddc1bf2bb517062e085c30e954646260814d064e4d8a8b8c09d2ab945a61eb91658d16569289cc5ed0bce153a6a2c38903e534ce3b186c2984f196c2b64bf39a66309c5f983751a89309e1b78c26a24f14d4a164f158ece4a32771cca516b20c8c6614d2fa8360dfc6974edd8e821ccc3614ed5a2d21772769c3b507ae55842a746af876a0f5c357854e9637548c58d4ecf869245941444b9d88ba2e72764d12f22c13b060af867f096936ee0d38dba9d670e6ca5392b49d3f08cc27385149d331084b404e7f847a554a448c891024139c6345954e8fc31f849eb4e678aee505a726c185286538e602993fe88e701541d9882b0ed611cc9e74e178b1e09ac8b082689c0b5ad4418444181a608c41ca84ff2c2e527440c95a1088137e634096828883205c45b881910921e743af823b2d0e17dc0698553088203c42db80b10bbe44a42064ddf829a50f43b74dd386de49aa6e3c3232c5936fe2ef9127239936f60d2837303c136ee11984e72d364c1426a4db381122a5a6d3d1cb0ccd36962f787169a0b39c44634011a79600423edc095298901ce03993d884bf1fc430e80fb0f861dac12f87da9a072064424845f0bee034c96180d308be206440b879d116e03c4b438c3d815e2f962e9843296e3141497a49d18c660b5a4d7c45f2c5d06f60de848509b926ae05792de91d7343c5d9484f8aca54023fbc0472d591bde1cc814d0f751ae610b83668c83) (ReplayFast.packedGroup 6 0x27341b2836314ee1b1c0cf84fb2a3d3f262e982a09f231b3c125837309d6069491b925d1d8f174c05782a09d670a0c8f24a85828e0c5a4a4c54d049a14ec2a482490a8639c45428333066a2522542c24d049239c42a6853b0a92150c8fe89e5129129f633493a894f31d742fb924113b1260e45b911b049217dc8b5861500da260a537c6632d2929ae27392ca934f0e641268249049640ec80e8ff306a226961a98305060e46b24d0c669063d26765138939097a287a4cdc0d32cf525664ac891e9333118422f8a4e932b0f144c5c59307e926264ba836f1411261e489891106de24224c2d2ab2596256622d8918925f13ac965490b8476585a47bc9b113b60dc44d645478476151a46bc3712cbd124e2369306830f050424b40d781ae26141c5818684370934125838523fd061e06b84932bf9035e4c289a7131629f44ac83750462124c4d0824d1332235c40c88170f6e22dc06b82f305de0464535899d030e26244e6899b09d227fa0c3c98b06ea08c43af81a5240a077427480af1336086c65a85d3132a5a1c48540d7934e29f44ac8999092626841bf898901ae0b9424b40d7931608c446b881110024dfc0d288190f6e20543d5881b06ea1d7c1ca88f7049a09241788a6f0232267490281dd09d2266c65a8a79132a24bc27f85f7275219a418c8987056205340c3820b006a035a4ccc49313160934124832105e204ec4978329064626644d24a7d94fa2612540c459086529f6249824d071229f2249c98b150a269c249837506e225645488988892726845428985134e18ec4c5875f09262564548838913122a04367870111c6206ca49824d064237b60a082ec933327944c34493950a269c31d898b0926266c6a18cb68927262c4d08a85130a269c31d875f139a262436789990925350e471881b251d26664e689890d9e262c118875f072a13ac4ce8cb50cba26544d284ff0bee26644c3866f064a223440888d69333262c1ca824d049239c44cc866d111a2044a9783b7064247f44974cb789d227d2611c33913c92a46126824b070626ea546c55f14b92a262f780cb04352a1633189849503092c2e980cb054129f60a082f294f3093409d82f094df13ac3a988e3049a0dd494788190f6e29bc08c82f10c7627d4381899b0d9e26244e6c1c3139929be1ba84eb04660ed474b94c91312266c0cf89cc94d713ac119811904960b944c588d710321edc1da8e971312520c4cd4a678eb659ea354c66f029a1eac3fc88cd03121dbc354811926e5298600e86550e7259e4a684a57847e116c2fb89c29497366460384e91b1929162bb85590b3928d633e8590874b1d54a4783a4946313ac4734a25852a0daa510c373198d282e7c890a103ae3f224efc233046208bc57e49cd849a092c374836a938f08c411789128e0b13ac38247f7803a087c06f80e103361fdc0cb49c38ebe526a4d7c237249a53824c9c46125c1241e3b08906931f185412c89838b2609f24bfc45708dd25de13c94ce929f17e44a749738ec6581a4b7c0d308ba48c4ac9496991124af446d47fd8ffa1f1a4abc5af299d254e3b39566929f0964156494b872a069c9f449438d020c723d8c77d0f6207724a0c7530a251b2e36586c90a6124fe33783250d5124d639c871492630dbc1d440f789fe03da362c6c500ed24b611b961689731d0425c492b864a463a493c4610c25241ea5795ee91c308e490e454b8aaa51044644541847a48c2249d48f251d0ee61bf82bf05d9056e1c0815a876f0ca4a9743b586e6480a115c1ab247903de2ff93288057032c6a2401d81ee00ac00e83b5076e0ee411593672ad612cc9cf93170e621ce4107918b09b612342478493028a198c1748973126a14e69e5906a89270ee4247814104564e7c467849304564c5c260893089270ed41dc822b0966083cab58731231612342498a850cc62732249c3b904564c5c1da84b3041e55ac398918b12964e7c540848d26ce123c88681190c760edc39c84db042e152c29c86ed0e9e4d444b9866712ee0bac1168367141508ae1158493077204ec2474493892608ac48389cc8927249c11583b90976124c247813b119d124e2a0822b092628c44b444938926260c9828a350455124e24983b9091a18ec247811911c2139c0d394c90f6622049828a8d237e24aa470c4e704661d4caac4493ab522894249865511c1124e249822a91c308ac1dc848f138e23842758a3491c3046431d83b70772461c26d819f0d8e53243db88e10e06277a493c22b0772123c09d89c2920f0ee4247813b091a152c29c898e8a83150411545478bee26ba2a0c3b9026a123a115ca4b120e2984115922127124d42115ca4b120e08ac2a385410a72152c4a1802b003a0edc1dc896f091a123c9ee814514ce198c17482eb05c60ca45358375209e414c81890590fc64152483ca2127ba28841dc8a6f120e123424786631325241e11583b5076e241c25f8237148a2a444bf875506ea2a2449383a908da55146818733089e295a483c22b076a0edc4a98957125a1d6c1188375127e253c48383a908da55146818733089e2502510ca2114de48849a84a21a71228844e64a4b8772123453c84bd149619744984a79877212342a585390a8e15044a184c114ce19744e14a6f929612fc5404a4b897612f44a9464186ea1902521c27907ed1fd631287f483d7)) (q (ReplayFast.packedGroup 6 0x35c1cd87b5040e22347c8866f0cf2237c53241a981ee1d540fb83210756204413b827501ae06a40d6830f11ee17e447fc0d701a20c841d5881907361ed447f820708be0ce4105893313ce27ac0a3814f09da27b247bc8f713e523fe06b80d1102220641cd824d04921ed4103845f08c222341058669028e0c7c4fb89e713d627c433683fd13d90c3e06b824d0492248c48785f91ce240ec611891b1222562c49241ad81ee1d540fb8321075606a440a881904ee09d406b81ad0406240c0a6940b1232243419f89250d52245c25f84c112360ff448f42038756204406b839b03fe1ed41038f91111907fe06b80d1075620641cd894d029a082ca0584f909fa294c53d8a6307fa28fa0d6c0d707361cac2fc8923129a03440a6820a835320543fc80f703ee09d419080d7049a092c0ff819f06c6080c39385f9141a23fc1b881a9035a23dc4f9830f054a45b479a48f78662273a101c24d0496067c1b18203040220448d480f70eaa07dc13b827501ae0e6c15682ab111a15ec4ce896d0cf219b447b8a7d06a23cec99d9451138129f64f08c23142123de1b888f7066227824e0c035049d25b640891a90402035c155824d0496067c1b1891b140a298c4b687b4933b20448d4820101ae0aac04b82ad049a092c0cf8363133a23cc488837103520d448b68f3a933b09341248e71102246a410080d7055a0e6c3aa8203111a15ec125819f06c6237c4f98a0d0cde0c1c1b88f3b207a00d497648df902246a410080d705560934125819f06c61ed422f846111be25b450083fd140525b61b883511e7640f4076860d1efe0a7c81f48df849a0924738824b033e0d8c51d8a4f141227c41e8837106a219bc81b8f3b0cb240f23dac817116e20643ce80d70496584c76392da81ef07dc06b839b049a092c4898a2b11c617e43a887b501ee080c0cf836313fa06940d789631446032c15092c50ba6289c23081f1254e493c92582410cd2237c4ce40f783ee1ed4515875101ae17e448980d111c60e6c126824901ee278c7388c23066e287c517893909fa19b40a791ac81ef07dc3da8a2b0ea2035c2fc891301a2238c13b8275073626c419e833f127228bc0a6866f2a3e03dc27c84fd1436289c50f83fd14291ed6489823512720cf44d841f78f6a07dc4d848e38d8e1b34367952483ef238c0fb87b501ae0934124824b0eaa23dc48689c1139e08ecb2f84fd0bf2206440891a912da067c7328363063229f44d6496d81ae2434068839b049a09245488a850415238e3da89da83ef1ed44ed824d0f6a092473888e31c6a25b40fb875511ee0ea44088e65a3520934125819f06c6035c1cd890d1352273c4d691c50bf21b3c1a8888d11b60c048184e35849a09244ed88f71cca38d473e82f9135125b63da89db11c609341248e710f6a23dc4b68231251e206440891a91523035c1cd824d121a26a44e780d10bf2082c156830505fe40c24b6c7b511c623dc3aa824d049239c406b890d1352273c4ad965f0bf22a444088f91275226b2471c7b51361237e2728a2322164cfa3dac0d70736093412582ed05de1ed446f8a33122628ac4fe80d10bf21d444e6836506c640ec5488a2309161ce4363819f042e278c4b184fb138e4c7425a8a1e91bf1ed412682ef05da035c12588e3028253fc4e6836506c640ec24587390d8e067c10b91330bf21d7c32e813b29be12d446f8a5b06ea414c06b839b121225b4068823b263944ce4bc83751515407640880d7073617e43af888d1f2219e448d4f91902246a440c839b01a208ec46d8ded8616082a52dc4fd09f6296a471c24d05da050412682ed0276238a4a8c7552cbe4a3c48448e38f6a0934177863b05da0464a6f865d11be1d541d4881311863bac4a888e3207637b449b495186460c944a84eeba796413a6f6c24d049239c481d8a0514220ca4a1b48e392be278465b89cd13dd237e06b8a8b1252284c4aa8a8f01a240ec80e89fa8f6b0934176811901ae0e6c124824b0f6a28cc54589290bf21d7c068823b11be597c40c87b71bda26040d281dd015e0a842e9962f0c22081c2c9820b148e09f40a38089062e25540a689fa91bf0d1c46f47b5868e093417687b511bf0504a7f47b591c628ac3a880d70bf2244c06886cf049a0bbc31d82ed02320e6c1258ded12c6271c0d28f91144e197409d8a2f1272237c2e982a1015e2e840ee84e90f6a288c88d915101e2081ca8f48df8ea21b3c380913311be13a445b8a232d0e32d450d48e3849a0bbc31d82ed02321d541b891851dd6238c40d965f0752242411b813312053bae12682ed02320bbc31d918506e21d54367824b0e02174c1508141121225e42eb823b015e035c1b8875512124a9410389790bf2034447a86cf068e0ea440c88110f3a46a44008eeb01de25c41568053275206bc759c3571d660d62775c0af01ae24244bc8eeb196a0344b29896aa30b0dc43aa86cf049608c494781a51032204c3db88c303ba3b1c38043fd88d60ff26f6c24d1bd945b601a936e91ef23dc548837512b5308e126824918454546126824913c60cc4ad1831705da0bbc39c821726153a961038ea4a213530c51382391271439e12096549dd702bc06b896112ea24240688eeb08c225e2866c62528ae501a829c9e306ea257a81dc24d0492092c1b283630e7253ca80ec75701ae17e41cd824d0496) (q (ReplayFast.packedGroup 6 0x13ec0d387d3141a27cc54386d70eb60c94337965f10320c34105814d060a12a23e9c22f0fa5215628e89368fa7035c2fc926901ee1ed63b292c70f6907fe12e83590c4e08bc0a881ff24d21b5406b822f0c4e49a4408875f0bf203dc0a8876507361f4c53989ef0cde22343638da48fa7189c06b85f901ee054438ac7730ba61f4a0ffc0d7045e03dc3b2824d049647fc50689f3150e29c40d2875b064a19bc36e965f0e2a205440c863b119a1e743538593260e462c22c8245111201b40ff47d3a53e1164983425d84ba03dc38c865501ed1dce3b291988dab035c2fc82070f690d6611780d701a203dc0a88765049a092c8ff87bf14561b5414f87190e2e4bec31d86c70dba288c27d835913c61dcc32a8a2e8ee7288c27d80d70bf20e6c3ab951f0a3a24e21acc24d049239c41ac8c230632518c50f88d1145e0c8449c84bf27bd1b5607b824b0fa5189e36a836f0c4d07de07b824d03ed1b56126824b01ee47fc36a877313c207de19881f68f07083c18f4773849a092c07b91ff13fa05443b98937029a0c8c50680d7045e0344126824b01ee47fc1cd85f92c2e20443da820708be1df450181a7196a281a3b9c0f70a3a054236ac9ad06de26c20a8c1510c4f03dc4d881558bde59320a8c24b01ee1f4c126824b01ee47fc0a8898902aa035c313836f141a26b42fc8987053e11843da892b2c8e2842313c151049a092c07b91ff12b6035c4bc85f91312189c0aa8987053e1ed4495964712f9055636a8155144d1b560aa8a2b02aa0544126824b01ee47fc4f189b1130e09341248e71143e092c07b91ff0f7e1d7406b839b01a211849138331035b47f449c415582a206b4126824b01ee47fc06b839b0492262427c88df0ec205544b0895f12f20d3c2fc895b1292189caa0887f1116223440d86692b3e463a313c461130d055607b85ef049a092c07b91ff02a20dbcb2689ac82a31b540aa815113c61d8407b80d7049627cc2f782a1015e243c23092a482a3055446f81ad049a092c07b91ff02a225843c189fd049a092c07b91ff01ae1dcc1518a0d0ec2093412580f723fe17bc15080af0c4e24423b9c0d724ca096c40c820101a2036406a87b70ee51e0e126824b01ee47fc06b85f9141912a67f489cf067a25320a8c151035a035c14180f70bde092407b86ed1ff2157c2ef88ad0f9e50747f7425d8bde03da12dd26523560ab20a8c1ad01ae0a0c0aa88df09f203dc376839b049a0a94151825d119605443b092651022096c0d283550bde23d4446903f0ce6157c8bd425ba4ca206412680d704b6237c27c80f70736082c0a682ff206217bc126903f0abe092c15080af0ec209d479d87830952189e23092a282a3093406b825d11be13e412580f723fe1bb41cd88f912c61efc4898a2b0eba11844d385ef054240fc05784270abe497497f80f1207240d438c917b09ce055c0a8830b0f3a215431d86d308ee189a465c0d705460a9427c839b06a2232c4d248df847e08cc4b148cb8ec21d7451541558daa27c40d680d7049a092c07b91ff14120a044ba88cb034a23f406b839b144e247c4ef8a7b1ba603449d28819040e1edc3ce820b03ba03bc0a6815502a200cc36248cb81ee092c3f2c0af0fa717bc15046d58daa289c4ba824d049239c452f84fd0462092c07b91ff1412069406b85ef123e03441ac88192cbe0e8c3ad832113ca29fa1acc0f701ae0e6c12682490416051c1ac46d5849a092c07b91ff0daa067c3df85ef054202bc93288190f3a1f4c4b08909035e27644b88be112d51f4e0cf824d049603dc8ff81a5034e244450389d917c2280a3dfc9fd034a258a36ac0d70daa034448980d70daa034448480d7035a1b5493288190f6e0a8c06a80d901a207e43b9c249049a3f9c07b86ed049617bc1508ff9015e16e42af81dd11e6177c07d803f114e1dca36ac0f70bde308c27c824d049239c407b80d707364bec38c831f0632518c31d8147064244243be88111196499450f94c1145d0d6697d831e861f03dc12681f6835b0c3c0d68a2712ea035c48f8a7b238a46ac6e941ad861e035c12581ad1226258c51580d1045e1d748e284610fda46a43ce88b101e23b1c9d541ad81ae092c11f81ad121225e406885f9238a11843f691a90f3a22c40788ec72c2506b607b80d7049a0924125836f034a3f8c8089265102246a440083590e461b5436982ab01a2036406a88f3035a405417c85ef121e4bec18c430f849a092c07b91ff01ae258450489fd046624440688a0d0bf2471423087ed0f6a221c3ce9265237e076c07841f78cc60bba0d6c24b049a40441248fe304ee09d480f8f350aee156401a87bf0a621de43e982b1267506a62fc875d238a1f9449340f781ae093412581f7064209d413b80f714662a2c49485f90ebe08ec1d587b5040e117c2308a4714b22a0c1fe81a914260d941b1903b0d8e067c80e89fa835303dc0fb827504ee2a2c4948a3301ae17e43af832104760eac3da845f14b211845418a4707fa29a465a8a77040e03441cd81af0dae4c7447f833713f503de0fb80f7035208ec11b8903067a24320d4c0f70eaa07dc190824d04960eac0d486c70e461b343678365140e283448887b508be11845018cb5141106a607b875503ee0c841d5827704ea06a419b833d068626a418781ad12190c3e06b85f9139d06b64e788110eaa) (ReplayFast.packedGroup 6 0x27f45198a1b0f7e13fc3a886cf045e035c06885f907360acc49c833d130606b440287bd0e5a0c249bf42b389fe035c06885f907360acc4f1830f029a28bc3de833f13050ace27f80d701a20e6c12682491ce20cc450f8983029e1ef2158c023038e0e442a4836d01ae03442fc824929221d7cb3093a52cbe164c2a980b101662064408879d2352200444491c5055a01b402985b90aee09f419f8331067a15e448088fb140627ac9bf82b105664702480c0d701a217e43af802306da597c40891a9055a20643ce888900a6471442493a5016602c4b30822f09fe4964a6983b1120206940d08ae927ad240606b80d100460db4b2f881123520ab440c839b0416186449b8c23126515e611780d701a2284c52c890122f62a3c4fd8955034a13fc369830e84371524011836d0af226f4117821b150628cc52c875f2cbe291c7bfc46d1a0526f60118385125115e6011857906fe24322bcc6ed038e008c1bf857913793cd60118a1b13fa086c1bf857898473e449d44a3fa5e64ad4977924527de210441c8789105a50cc25e91888f83035c1cd824d049239c46118a1f145e12ec336922b1cfd15262a489230f8225e45158a7b14a62664545875300460db406b960b24ca4b2c952881909ca02bc4248a7125e606e420084dd24f211f4b154999871e008a3e0c0d71246152453d8a5300460db43e08a8b14561d8493292a5103202bc42485ef24c24bca3e0c02306da17fe27592cb145515264cc8a530f822a2c4bc80d70bfe13fc4e7854914e2273450686cf034a28ac4f9c92312f208bc06b85ff09fe008c1b6839b049a09243aa895110322044a05888d028e19a47c8831f13e515264918979045e035c068802306da0e6c29d8549034e1b34515875512a2252c4088147111a19a47c88a8713e51f06011838b139d18660a7814d0b4115e606b85ff09fe256c11789db00460db41cd839113620d1c4e68755251e271440c881110261b3427492d5101e21248d4888d11861c0c2ad9285256a4bbc2bc86190f8126667808a3e92b326644ac4f078bf2270a781c06729c53c06121932e8b4716a42d1854e9df32e9c0f64ec79116206c8054ebd81c200b274cc205031528069648a009d1b0e2cb264e7d8372439a739c47d2b124cfa732c1a7247a21bca974e5988c208f4919468389624c9434182d29a0b158c6828de49c83000400581229c6b51141e54e258a8616142c1806b80d600b270bc7410e661af2705d18b041e4cfa6f7c0f301e20154018809500ee527c05d4833871e07ca2d0c8331279167e2d085230b3d34be01991828b0f161cb35401d803a34ba6d2c01d2271360e00e8e98850b00741424421803a10821d3c01d074d304600e8c10883b007420e4d1f803a5b5265bc01d2d9d2f8600e8d1e80f7007403d4ba7803a4c0255ac01d2d152a4600e92b695130074aff4a87803a2e9a542c01d260529fe00e957894fb00749b04a69803a572a532c01d2b61180600e860094c70074a734a5f803a4dc2514c01d2431284600e9340940b00749964159803a0562500c01d24bd27de00e922c93e300748db49e7803a4672084c01d0211278600e911693bf007488a49c1803a4462016c01d0059153e00e854e934f0914997499d96a6233a4c4c01d22921734210463f9bfa456c31f41ad849a09240d689e2930f0a74011497d849a092419a89e492db0e3c4ba494d89be074a4a4c23b0755235e3aa88d6924f0dd465b48ff8bf228a22dec45f0b7919ee0348e168a9b1b743884487847e121a101c54d040507fe33d81fe91ef1a0c0ff48f58ec257ba46fc23f1b0502d60b080b491971d84b214855840e38923f2c2071d791f4e1038dee8f6b081c7814715840e390236ac2071ce51aa61038e8c8c4f081c72c44a9840e382a1d1c2071e0d0d661038ef886a7081c780430f8732547a186c23324010b36274955884bb00ec9f042038d0a0b320ffc53f2ad907de1168ab481ef0384af140bd8eb602f2011c023151203da0a8d1a911b5009e260951d064e1aa4441402380460544013895a82a3008c48481f701ee054406b89790bf2258c11d87b524d107de011895b049a092c07b91ff00462584484896312f207dc4af81ff04ea0c3a0ffc75f01ae17e411d824904fa0c8419e9299069e0d3410140238046248c126824b01ee47fc48881a5130e244c4e38dd310321edc0ff825d02321f940ee425d849a58fc07b41ff80462432013c277061d008e06b83590c4e08bc06880f702a2093412591ff073609240ff8e710046009c5068a63034a13f412e877d10220c3212ec24d049239c4531814f0a3a2532013c24d01ae08bc06880f7049647fc1cd85f90ebe49a440886d52352471446d80270efa069438a8a06804f035c2fc824d049239c417b839b028e0c5c18f8669111a009c126835304ee09d481e8f3b28d25144a064027849a092c07b91ff140a053c42a4023849a09240ff8e71073e035c1ac8627045e034407b81510eca140412591ff0736008c01384c909f6069cb11825d0bf21d7c93488191022082c0a3831f0cd2223436b8a05029e24dc50082452a32557212ec0d701a20934124825d061b597c1d1875b06422794543425d849a09247388a6309f6035c1cd88190416051c0a78317066e25320ffc0d706b2189c11780d102a2093412580f723fe0e6c124825d03fe)))) (q (q (ReplayFast.packedGroup 6 0xe242ff89788a2b1d443df8887147646c428a89b701ae17e4376802306da0e244b18951093e59823dfc02306da20649348a2700460db440c926901ae03442fc87ed055a47144038751136213e406b80d10736008c1c4837f12c6238c4fe87bf0f824dfc4d289e2900b237494247bd9bda22fa3cfc23d046a289cb2b89388f1b11a4b6446f18f164f6a159d40d006a1f143e682b30f8d1b4623596968c330ebc71a45a1897e4aea2a4c0af25491486065927889a311ac98344cf88ce3312250c23d045e25d224fc0d7102e22dc47f8a4709d6086a202c24124f204d451e44038eba1852187c0d11cb10c262748e64835b084429041a98352273c0d4802314a628ac1c4838b06fe25e45458a0d0d9e06944f941a9835211644ac81ad1232245c184849312510c2606b85f90ea2093412591e72a8a4cbc484872f041a0c3c1b58910835b035c2fc820708b2117c51b849314b21d4450d802306da597c408849314b206b4b648a54835b0934124824b2a8a4cbc398872f041a083c18f836b13d6555450141a980460db406b839b0a9217e40d684f90eba0c2430c80d1047a0c2c0d49661274a499412d88191022205c3ce91a9116e22248e288ff0062014c2dc85530aee177c45188ab114a44d489187870f261dc49eb946900ee4f6c2ce81a5134a377a185c23d01a21d7427c85f91096210c3f7879f1162471415680f301e24eac30a8053006216e42a985df114622ac89a91230f0e1e4c9eb946900ee4f6c0d286f6835315241848619143606b411e80d70eba13e42fc925929a606a4185924b2c1e133c26885a08617035c3788403080a0ec4068830b237e3964a6a94cd10fe00c402a85530aea21b42ef917b11461b44b51847309a90c2e06b86f1047a139c26784d106162764250911b110a5502185c3b1047a035c068875d09f217e4011836d07360c2c1a5954112de154c43f803100aa46a4400888d0fc23acc156430b878a1d7427c80d70bf20e6c12682490f1a185489f88bb116219a424f940b2352051c18582ac8f1b154c2ba9145114622ac452882b0f261dc49ed859d000212ec1e646f1880a08f4068875d0bf2471496f87ed2352221c3ce88b11d3e03cc9d586150062154ca2945a1878a035c2fc839b049a0924a1a8613254e22ec334849f2816051c185c30b063e12dc4f644a1847a035c068875d09f217e41cd89d925fe1e5c25091a9111a0ab418585a0835318642a48309143649640d680d70eba17e40d487ed117647149d586938c2a154c2bc41a981ae286c11e80d10f3a03c4079875d110e1454b3984f907364964a6980950d26128410581cd09e621cc89d840d27de06a2349c0d10bf21a4c45891a9238a0ab49f7913123111a4e2fc93ab0c2a103489893ce8c331864489467388fa12ca30cc309125224640d680d70a9217e4011836d130a499411f962f1032204440b8849235222dc97992ef11fe154c4cc890909ce15e69f7913b22590c262a481ad0eba13e406b85f900460db41cd83091232244c4c2960b24ca08fcb1784e50de22064408891d111a212433492b5078a127c9ae891a861315240d6875d01ae17e4011836d01a208f418485790c26583c4c99295117622c43ce8849235203cc01880d7147e286a2bcca1b01ae03442bc84eb1cb217e48d8887f23520ab40298801047a1d7444381c70bae13e4011836d073653c41d788e311263cd40d28eb28af3035c2fc80d10eba286c2bc927501ae03442fc823d0af21fb415691c50baa175c3ae84f90ce6212c3cf80f301e2014c47c86188ce7035c06885f90af21fb415691c50baa175c3ae84f907364964a6983b10136016c349861913b253543cb84e50de2223441f86730ce21682349c0d70fda471492c809b076203442fc82ad0aee17542eb875d09f20e6c72c84e50de24fbc41f8893107219ac44c4619900e008c1b680d7073600c43f093db0d9e1e2c44996a31d6515e62ea823d110e1e74424937b01e603c40189259012a452a10dc5d70bf208f4068875d09f20e6c40c8811110e1e748d496730a2a03cc07891c5055a1bc401880930aee086c446430981ae15242fc81ad01a21d7427c802306da0e6c9579661274a2614b05926504b6175c37888191022205c446879d235222dc2bd8889238a23fc018809304371a4c3c641ad81ae15242fc802306da0e6c0d6821b01a20c243de8a4f11fa289c54184ff0ebe59849d2823b2cbe175440c88110f3a21248d4888924b2534c8e282ad1bde00c402980950c3202ec2bc820a8f7b086c2a481ad00460db43de896b12c61d7c11d965f1efe259a3dec243265e008c1c489b68af35a8c3c54309835a008c2bc8309071e25aa2bcc96d00450c2606b821b01a215240d685f900460db44cc89630ebe59849d2965f0ba602bc40c89671092496420093f6843706b44848023071224320d6c0d70a9217e410d81ad1232244418489290ea20c3e0d280d701ba13fc011836d049a09244e3891307522064408940b23524ea40a382ad0cd20c2c18f890e8613008c158c38b121906b606b80d10a9217e4011836d049206b4376838b056252443af9661274a597c2c9855301662064408879d235222248e282ad00da014c52e857704fa228c45588a50567448c3c3877104c60bdc2ce93d100ed0ac60d68a27092628520d6c5490436071c01183910562) (ReplayFast.packedGroup 6 0x1e54a81829d1d51001e486848f091a089c003826f0eee088c3a1831d1c8638f488693c91d1638c2003c48d091e0f143bb82230e86096418e910d000e46243bf890110da3b1417c893d0fb2209c9e4477f891e12343bb87430446096418e910d1d9a39dc17c877f0776274c40f477f8aca3b32003c48d091e20ac40f800727923b32003c82b103e20c442b87770e86088c12c831d221a0f143bf886d1cd639d41dd83bd0a4e001a3bfc8350efe245e17c893c91fb521c886848c844f1ddc9e58e82844b160c1f5421d8e861ddc39a85050a0208741138223042a23f47498225032e2462112c777044a23f4743821d044e088c10a8e9304de38cc3a1831d0e6a245c35f848b221a3a3c731849b89362404a0793c6922f1ddc47e821d044e088c10a891d1d2523f6486891712361ddc3a188fd271a247247ec5010a0623f409a8b8d171e13945ca491d84461404282821523b209e40cd491b8eee1d0c39a85010a0a05b448cd1d90d7e4e3432e85010a06572248bc90d122e05fc0c282791bad245e48682150a021d0c3bb85050446065c8ec938d0e6a1afc32e93c292274e8476649118eee1cd43a1890f8cba1afa486d3cb1d9922961138223042a08744524909808e0512481ca25072123166cc88c1172922661a490cc912352cc211477784d61dda112c5050a0e08923d2ced90a1e1564522889f1136209c45393c91d461e9477088991c1d1e9637f914514ba23123bbc7770f491e8602088908eef1ddc17487a08f4b09dc7248ed904ea4f2c2878de30567156402982b28f431414281924901ea123c907877705ce4f2c70d8ea31cd600fc0ec81250f421e9489a87f10f96095c29285270abe3b3c60b8ee09203126c8c448fd8a02140c525948b09ce139460648fba796378a47cc29f085d23ce9e58ee691c7158cb1248c59d6e52c472847c18976362a3bbc2771db215644628119007e1f0424a920f2742095c7738ee11cd61f2c37c861d0eed1f0614f87c0918b3b642ac87c1118a0a6c9d08ea2918b383c1b688c511c64e8477348e3a7423b8446ec2510f961f2445788a711b3191c296917c8f833b642ac88d91c12004c0eb8119092a50c490787c091b34fd476c47058e0a3032462c6fd1cc1230625e8d8a914b3a4c6fa817b1c4d226601f92ec90e71584462486d9cea126c737484b829e2382403c1d91d4d1ca63948496900b1e1c69747c181f639aa3dfd20f1cd51ef632a91f88f3f032c0f9470597de2fda36bd365164e0dc459446838bc617a455a461182765bba2ffc65b0c9e153a2dfc5bf173e12ec5cb45bf897a52e228acd77097a2e22250c5bf136a1f6a24fc61d0ab61bec2dc8647118244d43f88ece8563037c0708a1085071a0c0b184b285032f742748cec84bf17e430840d78046097c06b82b1125106a63e2947e81af097c0d4802305060e241bf838b0502284c4c08a8b034a08ec06b80d100460db41cd824d049217e43af926b103220448d4880111b6471424f8a7709f6463436b820b134a22340a389a113f5127e3af80d70bf2008c1b68411196a2a0c23092ab254a598424f80af0ba60ff623384328507097c06b80d10352008c1b689db071e0e144d8895b135a08ec4e785f90ebe49ac40c8811103646a42f788db05360a0c4e284110866119c4db42838dae17fa140c023071628ca12fc02306da035c12683fd11e62434491875112260e241bf890912a2244411888151032204440986cf034a1fe43db88011186166c1ab8281050614542eb84a123aa34240ef863b023200e41789425067e0cf4198878b124a240c487825f26d512860d484eb0941145636781a900460db438293110943247c2748cb512390ff625081a90872008c1b6851507120dfc1fe8a2b12f2283411d875507520694367881910261edc461879f14e2104465a8a7b09d6531c61e87048f3f1d541d488131186206440786cf09d2190494292d7222245d489487c087fb008c0d484a10a2a0dfc1c4843906da035c1fe896113fa49ac95788191022282440791a9196a47144028a0687fb1d4406b85f9004606a425085150712034421c836d0736093412486cf0f3e1efc11d92691032204440d91a911b60ff44b884fb035e082c44687bd028e19a418f895e87fb035c2fc802306da08ec93488112352236c10d881b10321b3c3a880d1034a201c53696c92d2e29cc4a3832910961aa452d827504ee0ff451c484b81ae0e6c1268249041622343de81470cd20c7c4f74807834a008c1b692691026230c40888011032203c367875101ae17e41cd84fb09d2252c942888d222201641d88eb28f7f1d44011836d12c6288c11784fb09d21efc3db880f1b7a4a1405987c110821f3c12747c1a82a102c46c47bf8d9e1d4406b85f907361fb4403889311b64dfc334830713c60cc4ad1479f8942008c0d48411053a0a6c219421b902e22dc3a885f908c24abc9d5821b0c29145606b80d10872008c1b689cf136217e43a8823b24d22064408881b101e46a48e288db0a2a0e0c06589ad0d9e17fc4e28411196a10cc4e485d308c259822ffc0d70736093412484fb035e223410587bd0cd2051c18f89a88a2b1bb4011839112b60d1c4e688dd250a2712250c1a908ce11640d4802306da11a4250891f121a244c96584eb07122422250c51504761e7c25045158a2a273c53d802306da)) (q (ReplayFast.packedGroup 6 0x45849434a1f882a114a50dcec922a528567d5869d1f5d001e00383e8942700940714335866a17fc35e4a0da7963e6a141c1f5050528262e186e30a9d281e5b886870a9d280e5ab8327194527f656d8a9706462b5a4e6c9cd1ae927ee1eb8590938f34344e38d6c93e7341c6a9936916f108e611c8a9c93e31b9c2a749ef9f0e1a6c7c549ed8b0e0f9a4f5c6890d0a153a091cb170245278e3378b668b97172c31f49db8eae1d646ca416b804a05aa15cc2b91a9d18de31b86ea938f0c9c5c049c5938e06144e249d193a2276c857869f2149276e34e86a3215104965d5812493a72704a7549d1a0be416c34d90569393272484349cf8d021af24e6cd13064e2e1a4e4c18502f63f824e3cf2b02fe3d4a4e2c17b1f9526f679f960920ad26de32b87138ec61c4a4dac7390e5e1af24d8c2c5005926b6ac88a629353315459c832918dd26865d382289333042c0164993834e1b345d04989a9520b440b0896a930b2bbc586832515f10a4616482910059260e19288ce9303075c4bcc9710f9925d668f84da92e300e43d38793247525be9fc824e91d7343caa488ea92db357c1918d2092d7250c18e85810b611e46406879092cf353c1928d1492c7186c9dd4961ad76130a4afc8670985141628088ce83cb1084282418f8b6e0792052c0a9014a063a4adcd4908be35424acd19508450d761ae835f0541255631982d292a3172c21149478dfe177249cc5b91b7d24de5e88bf1132e13ac66349339a3e1382494cd1f0a0d24968979271290d248e01c8a4d28e1247e5f084190159247620c84dc923713ac2728c04837f06fc48cc1bb0059244eb71851a922341940bf8fd0921b0e7c0ae822892033b1ca8e48fd996e1c72199c333032523ee23e96e891e709140af8196914b116c553489f8aaa447a44ec0470f7d21ce4e0813f29d121b626087592a76451c8c84831814e08a240ec33114d1201e2af8250800f001c7814587800e161a3f1c00713111efe00395148f5b001c8b845c1800e17023d4c00725a51e9600389d08f13001cb46477f800e59a204ec007013918d600386348ef7001cb0c418f800e063a3bbc00729e918ce00386328e97001c8a14743800e4d62088c00702211cd60038cde8b13001c2c44729800e27c2323c007229104260038108820f001c083463f800e1d2a114c0070451143e1c781b916b5141e00386352a25141655a86be839303e40e48124800f001c3d6435b8c5e0d6a281c4c11acd140666784bb199510fe3e3877128a90ef607d93cc8573352c25e8b7884e312ec4674227801e36c2111c0352d49048e5538aa309762aaa009c0152629001e0038ed90eee048c003822304e2004c15c8ed9121a1a8c46782eb0f49088e3bb80071db229d41118e9d1d061ca430b887284471ddc0038ed914ea156428787290c2e16740038ed90ab2227c44e8827115e0eec6f28ee6842b32fc66084e5198d004e00980071cf2089c0bf8ed90ab2244a091d3f51d05004e3bb8123000e3b640098559007e45cc741401382461ddc3a18223000e0ef41388259063a3b642ac850f1cf2004c245910d1c063a0c7478e63075a0eec3f18625103e50ac7444123800e3b640918e790572243435188cf077a1404281866302762cb2091c7770e86088c00383bd04e2096418e8ed90ab23c849e687cd01ea1e9c9af93b5024618bc10a43bd800e3b642ac83bd0232453424a93a10f7d0ef60038e79000e3b641de87430eee1cd435e85590a02140c9d08ee70d3a233c09d814116622ea42738bae877b001c76c85590eee3a0c74e80430ef60eea15cc0070eee1cd43a186c28503096413e421d850213ac2728bda842b37a407a93b505c20b4a091cde9024203f440340078eee088c28287430a0e089c0038215043a482ca3e8123063a01341de863f091610fc32380432792207c3f8877f1be6376c15c8dd88eff4ffc48646479d9a378c0c2803500ed10fe3c087890fe220a49e4843f1cd63b1415cc2f9057118fe10e81230a0e0134a3e822711e64f2c766944f1bc50ef6282850311f9087600393cb1d61085600382270a0a140c92480f50042048c7588e1d077a3bb2091c5050a0e0892003c2270eee088c28282150e86140c003920f063608740cb924901ea048c9e58e1b1cd605fc31f82f91c7a09cc6f18de91e164b0231fc5010a0a2d245b489112b3a2db21dec17f0082519440e41238a0a140c10e924901ea1ddc7668e2700820ef441487a9024609e4452421d800e122c7148617043a3b3478e85610776209445786470dfa1be48ef421d84f218fc3bf80071c52185c24583c5044e08741fb842b11f638047928185006e46f48d794328c7f1dfc31f80071c52185c2458227043a10bc48083f3109e00f4414878910d91dfe00387430eee1cd424586bf0446483c18d82271cd63b9c34f877f1bc6061402a93948eff089c10e850107e6246231fc0071c52151430b87430eee1cd424586bf0446483c18d83c5044e087428094b10efe20c47358e511dce1a7c31f8ee1084a0fdc48ccebf04e6142c71e82f91a4d20c6003848b1c52185c2a2877f1de2089c480884f106220a2480ce1111f71a7c43948318f12001c2458e290a8a1dfc7788227043a00f4418843707e621b672688fa90630f1410e842514851dfe77894b11d9a3c7472e8e0d1cbe5b4c01e8f1b1052) (q (ReplayFast.packedGroup 6 0x3ea62fc962c9f2306e426e4f8dac5a37324bfc42512fd3dde0768f8e9edf1ce43a08a069e8b179c1eb95390c66369279ad3cb209539868a0893c8feb408c82090bb0fea4302250d3cb09424bb47d044a1a7964bb473090bd20521284867449ba1223fbc84590350936423a795d3cb1c793c969e590d69e3b2af455d845f18251d1639c87410e8a281a78dd63d1eee24826d8c6e71b613c2e4678b51065232ea782c3712c15259e4b38d9697d32fa41928c0a9e071a7c3518fb49de3233c660832519453bb63ac950f1ad31d6435247358e6a3ac46b44ee793d64a6a418d42906c6086471240a3814620c2743c8cf19420c9465c4d698e6a3a1a6b1c3271a0107161f48007003e07126b0c0a10859344e6aa8b950646346a422cb871a26318c6b48d61029a211495a45cd8eaa358a1b0c3610b9922a69f588a888f716e423d4ee1997256f44674bffabce2b6a5f3cb0d06522a7a592cb2517ce2ca41938bfe9db32cac5fb8c071202302a766c94924ce4b6a5b8c21f16e13b264678cc106522d5a4d8c0cb086d1cf639e89b106c93b1e328865f0a9d3b1606280bf15213afe14695f09d6f2a148f14eb1851a153a754c2ef28720bd25bbc069152101ae0568a8900d52c9e5f886d7098235d236bc6d7164e2e1c1b78b769aeb2fd46ba47fd9e8a05f47e146eb865e1ff412b45cd8b9a1baa744d6911d110fae1f583fa9d4f160c22b47e384961f8a751c2130442066a74ec21124713a4e2c180069d1f18fc3bb86049bc7151420b8de29d1727ac18e4e89aa660f8ca75858b06393a1e973854e8d734f2c35c8f5e9d0718fc2c3868c9cf327ac18c4e778b9217343234e7598460b5a4afc663092d1926412869b12bd190e32485270c8539c6233967e9cdf5a1c8cf94d2947f050c51f49ef93de3e32735c925091939962fc960e9753044c1b44a8b97522a2a731d617075638d6ae88dca996332c41b88cf89aeb38d469a83731ae939869e590d89cbf4e9c66a497183ae25c2709c5590aee384a72ec38b02a939665f88bf308c22aca728c6050c69392641594ba9a7f2fe45fa8d3f164e12fc6074d3f86ea34fa2f5c5f90bee2f022f2c5e50bd5390e9e5901b04ba3e3a71ece331f3e07647b94e3597ea2ffa719c1db03aa3f525becb7d09762e12718c3d30826153a5cec8a508c22e7239bc7450e6e1aea714d67105ad061e32e8186945f1d045174e278a664852611c10f1845387684b90990df2424a1bbc76706ed386e5728a97097a2b8266eccf516b212f467345cbab221dea2e3c5c70b952b7e9e58ffe8f5f33743d78adf08b62b92708c329119d383e08592d8914b2aa44528aa09baf1adc6eb4789a4da1e22700c0431c0138366cd8b931e0a354a704d0a11f5207547ef4a33a78a46222f5c5eb14650d7e1af8e03a8920b5a700c03b007e3dca6fad047276243826f9c7390e5e1aea6f6cded283537be0ea89709bdb17142e74de986ea34b2519c76314653056a7c91f31b492af660a8abd08ba307a6f2d3cb2185378e244848c9bbf180422a45a18eb616826edc9eb152137669e590d29baf1acc2e084209b630afc1b24a558a122952148c24b0521212e25e884a8b430ca42d04a7988b629e23fbc2110fed252e118894a99f708dc6d8407b804601ea4e9d59713a5072601c81c886171184185493f8eb624fa60ec03d19f51b8e3718c1c923b08cc8b148fb8dca23ea0e0c1c112390cce0ae83329b93117c92c4dc7810e02046dfc0d70059162612c8588943b08bc50e449d89d21272220c45f0881252e27d894a9b6317e46e34d67a2d24c92693c2412ccd2a161268a8494bf55f452f4d21a7ce3466a4194869a2b33e4660837517b9278618d957d13c1343e69683731aa929ee53d8249062d34269e5906499ff0c5c18e824d13d52a46abe8a9099bf0e14665d12f091d32de6cf8b9506523552614ccbb25e630ba5b7c329064a2dba4e3cc29138d30f66608b570646328a4dbc38b136d308e0898228983b0b1c1b24c17a8e2496c8ba4bef9982536c65842c5858a0d8a515ca2b05e528865108caa97c34f2c8624bdb938212d25d5c36f1a792ea6a9e8b788223123c0889248974f2f5465c837519a9281e503863e94672ad451987070c7d25664ac854e827b1cec38b412d825a04f40164ba1829e33fa5cbd3cb1e9504a609b81290059292e9f182568b1302642c4491b9496246c60684e71b2507c601181f103e6011c5d34b71842e02b44f04b6986d206ec4aa83648f131e24b47854e94e31a1c2c8416382c629c24fdc68713f52d9e32a967687d7019c0af83ea88470b84a3940a981522f842114b5b87b200b2083c9df005a041c0cb4b4980aa014c7f84b339ede43e4a9a90e8965b16043464b278dae2cca547ca8f17262d8c1928b78951f512c19183291a312a2e5c0960d1ad92a0e5ca8b79165619045c64a7b93d60c6a53bc9eb255129d62e186ea94e7104c2e84a71890212ca2d1c6e70dc6168a536cb411902324a356c7570d5929a62b487090efd0dae1b586e313e1296e2b4877b0ccd29661928c40925324a431f4a559b9213ac2728c1c94a71d0439986be949b1b8c3738284948f160cb474a438e8a088425b4a3f826200b2517c739145d28e6832869d219528ce55a86ba945f17444f54a2ba7ce1252513c5e90bc627aa512c77b267905ae00f816a9447) (ReplayFast.packedGroup 6 0xb6c7ef45118e0a2eac2f58de88a0f042401385ef0a0e4e24288865d08da2e9a288c0270a0e04242f7829d05320cfc3b386bb0d0255346f9873727122da41cf45078212009c2f78299053a0a7c283851115e60b74174846d1e563f7c3824511a67a473c2368e5e8a0f042401385ef04ea0a6414e829f0ba6141c57985108bd70d1c1b987048adf35446ce83751811144622c832129ca125c16d8fdf1aea2fcc36b87570a22184c2fc856f08d61c146388373188d15be2fb85f917f217ac1ba8c7c8a2322ec45e8849103624b42888d0f0e09144623583fb17f22c0c1e294d28a0f042401385ef08da12865d383b38486141a084c27709420a7413a80270bde0424b6483b3267a58043149697068a146c1358782894309dc01384a108b2174c084865d06720d0c2368ca0894309dc01385ef04ea0a742e985ed09420ecc2368469267a389ca3988f70c5a0f8c135849ba796126a250c46d08b20c8425094e5005e58f47f1869b176d1286236846919922b7465c854719a10ece16e82e9005e58f49e58f4b206a50447e3410984ea0a7414f802f04d64f2c848938327963fbc1d99098805f4f2c84a402784ea009c13b802f07fe174c1a1833f067240e2017c459004e0cfc2e983211ff2004401385110d661adc13b827507f611641a18339067e09ac34785ef053a008c14c829f0ba60c846eb90a50ade0f4c2128109126e00bc3cf8f2b17be2f4c2f5904a805f15bc2458a2113760d8c12382190f7e00bc2504a21873e3e443ef4937a79642547f782b31e95144613b8275004e0ce419f826b0d1e17bc14e802305320a7cabb8df3126e1094288848d092e0e7c993810d2516288430b8da513f61222510d38327964ebc80496271be924de3478fe30a22125c9938b97126e187481e93f52069281607b8e0c926f464c81f90349197116c2308afa8a27428c7a78659213514466f9848d03ea0d92283ce5f23c22e9a1cfc99714422f42084d10d03ea123a06dced32415009e2f78275053a0a6414f83210a0e009c13b810915e609ac19e80da863f540c86240db965e17b401185d31c865904465831f160a0e7c37194831b4a180448d8a7123b2036c2898c551aa2285c3cd8af8873f59045f98e592bbd0c7e5978ed9141a076c2884109853a141c0848345144a009c2f7829f174e3e34582842f082224da084c29d0046179c2f689eb073e009c28385ef04ea0a6414f826b066e1da45148e2728e6042418f8217041e059493b8a05145528a62f7833704d6009c2838275053a0a6414f83210046179c2f689eb0ba628ac88581f3025e123418f8639225e520c514905a94572e9c56e90151f1a03b458290571ea528a66d28a55091114465148c551aa2353c54585109453239c6ca8fa918d5009e5f5850708de28a414f829d15e610942f684590bde008c14c826b04ee0cf40138da50c0229c48ec963d14560ba47958ed89457125c246813102863af422b83df07b600b448f8488804f0c84371865314560464246847f23b2009cb1e4beb866228a252ac3db264928a628384590ba60c847fc4a25826a1e7a49bcba7124b246c7e548a588be356a288c5f90a21212e4528b9b08be2eb2418c363042e20c2013cb2f1aea1b5c5f895d1004e241c4258d0a912717e4449484588c22952283c275203e119c2f3827708b217bc13a829d053e174c19083fb2c62141c198833d15e62cbc422863b05d2123c4928f1b126e2fec5f58c20926f241c5fe85eb2c1d21165798b2f078a1da401185d3091a24940088f252c7a248431a86fd1b4a35cc1eb8907108924961e287690046174c4928da507ae371409189372c2a29b4825875f25320a94a1a4937919639bc2df4925802218d2283c5e704ee09d41fd96310bde1da428386af80222892283c4250bce17b41358275053a008c14f848d0a0e28a4885834513d6359c492831e8a0f17bc2f695ab091a04342f3827704ea0fecb18876904d6116414c829d0ba60c843578345048e05141cf8d67246a141ca41899d1fe258f2357c5ef0bda56ac246810d0bce09dc13a83fb2c621da422c829d00460a642e983370d5e004431a84891d06520c36390af2c7a24dc49050af919e42bc68a8c3917ba33049508cf4a15f12ec8574d739ae632542fc8dcca15f33ac5ec8ae1195e339c1b99236a03b407431f4ebd81be3af2852c5c12c6218fa850cb051bc9423e09a8832a0bf09d480f4ff1965e3fc282dcb051ff1415e8ec95c507b64592829c90719ea3ea461c4ff1aba62fbc4838ff0926b1cc449a504ba9be58b2538c3db14e140fe9c193b09ff330c46688add1ff232e281dc745096940e66688ca1206f2b742308cce9fe33fc4b07501f84ee0ffa80ec5890c0940569e58f8e9c873e347218b968feb3e349e587f4a02302b44e04e0da4ee00b21d2c37107492ede6378d9b0bf23832598cb85176e0dd459843b38d36589a1d6c3ad076643027a2c7691e893fe611d8fa899432d3c6188cd1197233ec6504ca39982328c61c8b5719f633d27f8c5f9185d3f9e2b285630ab243827bbcb0f1b3a117c6c04e43a7963ddc7214f8da79642326b9cf8d1ade583c6b94f8d920e3e327f1d3cb21313f7e1b283630e5e08348c5485f90be550a5d5cbab1aa92c665598b189f974f2c8494fc382be12d47dac7311edd2d2e5a58b5d06e22d32658ccb11981)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1e1c005807681530b245b44099853e0a6406b80990ad602a405685ef0bce036c136808104f20224043865315e6153c0f889650a723bac7a781db04261cf439c872f0e7655142c883ef07a62ae46844213964e551423687331a120fd44fd83d3163107c606b8099015a0a6414f80a90bde179c06d826d0102021c13c808903e215ac329854f15e6084c39e87390e5e1cecaa285911f7e0fbc7f8421384260b8c9f3848e84272bcc0448b2504260bb42458a710ace10bc1f7846d164e126a2b3caf301ae10947ef8ff116323fe4351802e84272484b1e81db27963e720f8c5e70ad60a7c14c8e79145202d47068ddb05c6492410f891e81b715ac06b86530ace036a056c0a9013215ac14f829901ae17bc2f3933d28e618b431580ad01b609bc73c81f103323a748e48135027204ac26f8a870c6a5a5c7758fcb1f1a56bc4228ef083e3035c04c856b015217bca3985e7015a036c1378e79267a18a43168299053e329c4b28eeb150e442c78084b5133902b62f7856b28e64cf42f3829f053209b40408e79015a02246538a871dd502b6883879f03e23c0470482130ed202b420a85ca81b709f41ff83fb08ce036a054c0990cba02a20a2c55911421672054c145010e0224040826d0b5e4efc06b8edd0bca02642b5829f0532179c55a8953084228d41f783d3085e035c8eb80a906d21efc24581f3073e25363d78f8c8f7f475c247894d0f7e02340e387af12f905162d7827d07f6163c04c80d70bce108204cc3eb028a02242f79595013118d621283ed00d5026614f83eb028a02248e485e71d46066414c80d7013209f42d3856714da0fdc09c969702561da44d6919b0c6926b63b480d7151228144d687af14a929b6236876914d90fae2d786c08133035c12c826f04da026490686c107fe0fec0a2858f280a0fac2f385ed1902476c7a292a8950f141c1cf497d92de283219ac97d066925b65f6896c91bb1bec46e435f8e8a55ca053c0a706bd29c63438af694d3180c5384a138dce3afa4ccc24d13311c863908eb2934b0e5c4d249898c5e26224f9ca8f13e50076125801c93270e2c66f49298e1a29a219ac68106692426274899291bb156c46e449d846212721d3c56b074d22760118c108c0b17cc2fa87c2895f119c30242219b8e0fda0a2c14520be088417782f50216123447c80d7095d159e2b386b78b4e153a302cf1d142512be31c8da50b4e0ffc1fa8dc7095e1064a43422185320a7c2f7814520be174c06b8497167a123411086050a32479c99787310e5e2424106820f07fe0da4137839f063a3e0a302c99d1605088635b84af041e087c110910b113a0fda0a2c027028a0bd40a18027028a0bbc14c85ed0bce10ac21280d7091a55a430293e72906521c55e91f28c0b27ac543414588da17bc3b48299004e119c2e980d7160605140438f6f2b7204fc1238011091a18146538eeb073e34544678539290613049e046058bda179c4f58a291ae618144944145885611b42128497167a0514883910b015a30544ce4b7196e23a2a581cb0312c92fb61948bec9ff32a64475845f12da2e7a78ec3d507392af610b821f20212ae655e8f1d08c22ae27b8cf7503b607647b84ff1941a3e346848be103b62c927efc1310286105475e8a3f1b8e0f5453e83f892df00ec4b74fbf938e2a6423088ea9f53032c5794f83994e3baa725c0171c95382609f812f00592ea61698ba905a1282e5058e089eeb3efc82c81d71f052c0e4678ec92bd634fc581823d0bf21184b07407b848601ea7b7c0c900953cbe0bf81851e5d0a0603682809e9f4f2c7c247a99c3e545c0ae87a8950f2dc45434f2b88b2479a792d3cb20e134fe69f88ce8e87414c617874319813b660428ed380fe00b23a2c7310e893a0e04492d09cb308f456d4e51abe641f434f86a321e903de040826502ca03da721c23d2ab528265048368947328e48634e0d93d62a1a6fac319062e37ce39895f887d709141ff846b07d537a64e888ce87d70fac0cd4dd784ce0c726b9c5a71acf099c13e4d3f985e0ca459a4b0399860ca45ac43f987f2501413e4af787ae12c255fcb0315662bdc1b78abe9a1f592c1a241b587a6180c22740ad836a02b2228c45308a2180c1f44d0ba06e3342611c245184532be75e8ca18c02114a642cab71812117c600430988e20c225b4d1030059282e5b48a0a95ff32bca6c8cbc913f1a6c44f439d9d7a1152167c39d059d287e03183ef29b9284e0168ebd143d1efe00887be9197232c57f47bf848e242450987be99031cc47b7858b10e130869f6825097fb03445334beb87b636925e8ce6517792c6636b8bf31aea34fc25f845f16312ede1b78c4894db119c728848c8c6b18d4246493794da2edc49b8b44976f29b46408c849197232c57e40e380ca038a5d5c4bb19cd2da60ec81db1ee91dfe383870b0efd2cf6af2849694ab18cc31a87f494572f74558846117bd28a60b486b722a528862fb8b10895f12bc35b49378976130459e47838486478206dc0db28091d0e7328cc28e6f02fc062802c8e0b32b465c836f17a91ade8f9847f1b491ace1ff844907f517ae8978e550919141e8e7933c804f09dc01341098486441c88587431cbd009e08480270bde09d414c829d0a0e0ffc8f38ba70a2217ac16e8fde8bd7009c28391e704ea0ffc08485ef0a222e9c14c829d092e) (ReplayFast.packedGroup 6 0x4cc3d4478987de3ed218dc32106350b163438b68837706ec1624239914a142411c40a78226029a3a5c23f1c850d461a889a48e7f463c73147358ad2262235dc0230e69129e521878882b33984a5d40c18372035c96792cd082232d46ce87390e5e1cec39f8f91037a36547f8875308e211f47e28b0b1b0e115c11e83c5018209042538b908183361c23880d7018e3a4c114874b02b203045c881ed10b2122c35d8d9a9fe306e422c8b05259a104439d81bd2dca3f1610880c71d793e260e186e92be13dd634f87029ee30cc41dc4ee987321d3c337872c89a7134c90d4d9786861b0235bc5ad0d6d2d6e3ab87511b3d276e116822f04622a72201cf711eea3e240ea8fc484bf08ec12f41c981e6465c20140f981f23ba40e448f9971e2a7c2308b908c07276c6cb87611aa5113e11e92bf16b50f7e6a784611aa1065e47c8196836b15642b290c6832f180c22980df043e084422783df036a09d421994bf032e150c5084fdf85ea04a499a4fdba3ae3b742e84fb5888a54227c3d6d116093e0e26585789d4718342ac92230bb61f1c2949420831f0254911818f0b6e3a8c274927e9757399c89e8e388cb31a8c0c291e8887f015401a8bab04a623bc32c843f046a1f143ab94372d553dae0c28baa8d431a848d14f45a7963f6a77cc0ed11dd3b5682390e12a0e3f5a769c219042207b2699c91b1a653a9eabd8ea70b6105960b283168e374bec09e87288a5714ac293941686f31d443af83788da71c6ca3442b58da60ad49094e95919e32a41928cc69d23099c773477f8ad61dfa0f7c24101ae021403f8ef88367090406b81ef03e6474404f81b3008a3b4a72bc241026a0d0c0cb824101ae0e0c90891f5018a277a699d0f31ed6395c862416b82d6028a60ec75f072a0c9433793a3121529be05792fc940f3ed425849d78422087c0cb48f1868e506a3d0c00b00de4eca3c7c55f1df517ce33d9286856715dc1594223a826088a21fc559087e503227ac347276d13ce3c99180899b05f43d044af812644843c788a727ae02ec1b98a5c8947281c536447993ae51aa007d651063617bc608838f0dda071c2578e95210e3a4483490850aba23c47c3803d14de41e484181f30916444c84083bf183a34cc40f8829104a208c80c907b10a21e5443b88a70b9e02ec05c84f309ea177c2ee8445001e59cc266875d0a5a17cc839887f08f2128c44648f1863612bc83485ef210e1bb414b9019008623c2699c55d0c1a3b52257c0cb2ca217bc608838f0046488497d813d221607cc699813f025e122c88984b523b210d425785cf054129be04a948124b64ba218dca6f0636329c762c38f0bd717bcb27431b8bde0e3c01187190cbe4bec85c8ec504ce279c38b80cb071e17bc97d8a6f004620cc885813f063602a42f54ec59d8a442c18e49438d023b14885894294df17bc5374f11852e4be2608c38f0bde1c642f7838f1822032c15088330916444c78885cf1e3b119c21b4f118bde3afe06584348d57547426086aa96b703c425288a48e3b1c742408b5a982319542b485b10b0616142c081010bde0e3c91080cb2216198c847959b004609dc7458ca71821192e3258284922b1cc448a46a78eb61a9a077c23b01dd292e2af8a4a870f1b7c1c34a7d94fa0d1236cc6db0db20a12759c4690b9d3a8e01d93fb22ed3a3e9ed925b14b9396610080e703c12c7e75e8a9116371d048e5845695db2c6c58f41ad95da06b24adc95b15f1394623496969c1f10042184335949a0cd2269c885040a4952092c61d01f604920d8c237097e19b41948f1082070ca43ab866d097e17e406882350736053c27e95bf2532205440c88110f56216c105888d03164dd404b84d302060d5403780710361382e7449324835b11ac1e8841f035a1152576c46b07a21ccc3a08aec9aaf355c80541f183e20ffa6c4d57d063218bc2a74d838b8e3a3a6aec5b90511337e01e8d8893d327a49474c81ac0a23fa610c8ff24a2499260ac563184106a689181a89823421c5d89068827b1ccc09e45a98b52360a601c4011b912fb623e8e0b23161ce4aa54bab806a4e4a5b4c3db096d2d961cc83951a0d2c661ed835e9607580c6054af7a56a50249774abd96560dd45bc4ab98bf258ba543cc0b1aa636443208d9e8e2335446048d8f0c823672319cc0b180612fc59543618c660d8431f46318c6210d2346c57704c518c62a689510e2112b6256858b0c621a32538c28f054129b62c383e88d5b47ec35647138dbe1c4a52ac095081928a66cf8d55064a346a0cec56503392826ab7951b0c012816306909693f7008c50449e3868e39524d6c3dd2649237e89b88de93072eac467497d930632924aac41908691ef63de938c923f1ef49a549199986239c67a48998b72226246fc6e30a9d232e07d914e8ddf181c377423991be08e2452c8df114a08d457e48a591be08e45c048a18cda278a3d1c82d0f45127e84a90e1208e40a424f90de890300942408bda85074c9414142cf9c1e0b3a422c8cb1aba11844524239847a08e2167c2cf12a91efe67584bd19f11cf6a6f8b288c6b0dac1c8462996ca2dea112c225119d179627c84fd09fe368a04cc29d0131172e72c8cc08acf4f9c1339568893708ec9c280ee86c70d8ca148918844b2b9425d8ae08427394446741f1844a0fda06dc7672a8902660138098815b)) (q (ReplayFast.packedGroup 6 0x4ac41b68b9b1ab6597c40c879d01e605f4765441d8fca11b416243db9c3211b427f84f908ce304c0eb8ed0858b1f9427f84fd09f20b146c283a788d235da162c40f1c321f9481c82c51da2075c35442c58fca00f427f84fb09f20b1420e8d8d1af628ec60c81b9088a0f6c1d38434883b1f9420784ff09f61072162c7e5081e13fc27d82c5083b090c0f681b908d235e2162ceaf081e53a481c803d09fe13ec27c8d8d1af628ec60c81b9058a15ac2b48836858b0b1420e4795acc23592354c4ff09f21aa4236846718251aa627f84fb09f230046038cb5180913d613a86a8881f1f9481c840f007a20d427a8edf1da213fc911818f0f9a3ad443c844509e23a841758cc889eb00ec76888672d6621043ca87db2d99103e81c883507de415c7658de110ca103c1f78de1281a415a207c7c52276103c75a87c9114e1f3443c8793226a0fbc6f0803120ae15642128edf1da213c475082951c9e024c52e93db09ea3572432c03d09fa13e41748e810d460614a0684c790d6131a41aceaf106a1f92278c4fb09f2076c37f84f0906b21d443d88350f9e488c4328ede90f70f3c80e8e3b04e6378243ac875106f20dc76f48759dae4fcc432c86510cf109475a4865905e20ec20748379dae4fcc41a87cf0aa645da207c4ff081e102c72782991dbd19269f9901d1bf51896245803c820b18940828e6c8b87407c90b44c38b86191a254c4fd09f205f4702901c807b130c01e84a91dca4f2c7038edf1da221d42138eb4806f00dc0208dd48ab752d4b5c44c39dca12a41d187b50fca51b41f9c877104a4f2201ec03d1dca12a41d183f30f6909ee0eb8979117100f62618ee504f600f42ad8e2e8ac312cc6f984b0898709ec7728ed107e751b4a56887a879f13fc27e83ce84f712a476f83f309523b942b0803d1e32192441b8f231dfa09ec77a88652d863c3a13dc4a91dca192479184fd09f253ec40f88251056219c80e84c31bfe1a7c13d8e9a90cb13fc27d8583088a0f8c23e8d7887e712a44748edf007a219477a8f1909523b9432494fb1e46207c1f9882b209523a6772855b09fe13f44b083f307da23a46f08eaf00aa0f2441a87cf22ed23a64b083ed1dca00f48de882510ee3bbc01e91bd1046229c40f882b1dca25841f984ff09fa0f1c80e852911d237da4b0cee509fe13f44b08ed7007a21948de8ef3103e208c41588a7078e14a44748f1e92c3414c77284fd09f241646f083ef1d5e258476550599dca503427e84f90f9a21a4a3c8ecaa0af0fb476b505390ca3b9401e84a920a6443c77a5053807a46f440f8825105621dc9f98eefa8da3bba825d01d1bfd2196772803d09520fb4a7d8865104a3c8c43b946d1e3d2196772803d095253ec324882510ca3c624b0c69b12c24fca81fc4ff09fa20e489d882d103e50641e4464989fa13e4324503d8e8a4d7280fd17f27e5192632494fa89530a7c7728299053a407c25486271d4a00ecb6087cd0f26540c3da501f8532109480f9039a796381a80fc03b2796393c75a901f22a940de9f9882b103e4f2280fd15d081d407627f84fd2d5125ce14e81f2926b195c49a897291c71be44715019a7963d0280ac90b2b32534a0d9c1350365404611d96589343035c041807d1341349e09a8d26a01711a49464ff9850a475a7f8c55f24f6094a7e3c3e507c60084a54937c8e2f4bec2c8871691532b7465c8cd10bb233221abc1a506ad1ec60ba817b0f61004600888a88e2f004438b4e75802239d20b5c01102d51c6e008871a8eff00443bf40a580220292251c0110945281e0088a069b0700446c14a6d802229b21b0c01106c13f0e008901c9f6b00447e141c580220712749c0111d251f8e00887e29cef004473b45c78022171a088c011022124a60088928800f00440034a5b8022296a4f6c01113d9161e00885868f5b00443d645c1802217023d2c0110f490276008809c8ef700443bd477780221dda394c0110e51191e00886468c7f004431f4229802208a27d9c09905413ec6230960a9e5f3cbcae349b78dbe26da7d7c0df1c113eb619495d6820f1b0c2d581e48147004405181069343004412089a09f2709144fb4f718cfe4cfa4f0c38915e50b267b895dd0251006600c82c913c1150e1f48543005909262b582490c5e58042a787070e16162227ac6ed09e9398eadb8c2e976f034c0688bc1176e2fe2650ce311941202e1a4855f0dfe16e41bd880b101a44d43e582890006095a730d3cb1f8d2bc63a8925293e34f3ca1984bf28cd248e32e96108cb7008c340825526c62bc4133865b0c9e27c226bcb5d06ea2c8a07ec4e90d9a069c11888190f6e203c4ff81e109ae135407e89229847012421b48938736224a5cfc011184610ea369c5770da525b617c815885770aeca7043b187620254a5b462992da18a45cf473d93b641fc39e4e4380fa020c01646438d3e190a57fc565008638ba459c61511664752454c7770d8509c61388afe8d2f15543058697115217725b4cb691f2538e67d886fb1f65173e21b843508ce173a5b4cfaf0df63eb2521c2311dfd236637d855b11b120c60dd88308f231bf40ed95030f220dea4d2c34912710ab62fc82ac8e2f153c4f385c10e2d22662af889893130b84a5440ad807e22e49e680ad0f99229617b8268831f157c0c745c98b9258ea42cc0371c71120600c84808f53) (q (ReplayFast.packedGroup 6 0x3a422b0d3cb1f81156e35885c7006d13ce076855f22ee23bc3e6800909e5155e5af83291ac514d65ba8d348a4f17bc97d452584ca0592291c5330a6a16a2281ca4d23ad13fe1068a3c815b155405644fd8e661d04487401f803e2dda27dc75b202113e61c08af287c3162c1f08481005913d602e8456896f115410f84b6820b04d408244f18df21bfc84c438d806a587a062c0c500950e1e122890c8523233c5ee84bb17b109367a58f6103b23cb20c9c3851caa264a030c38f0cbe01820adc9a10325018632a862f00c2441c0f982e3221a39543d4848b2226003c0f9813f25f20e1c054801f220e1ea409e92fb04d609d413b815b051a489421a40a9849a02a20adc24d14fa1644148854e82674474b3940619e223954665862f05ba003c0998241071a4bec978932b02b6163404e8e75008a297c030831c89df1634978932b1341131eb0a8b7d097a140a002c0050f61131600288928987001477444a9800a307223bc0050ddd0d46002835088eb00148d6441d800a4a9a204c005227d101e00286f687e70014a5e43cf800a4ea21e4c00525fd0f1e00292b887870014447420b800a082a1dfc0050ef90e8e00287ba86b700143964359800a22fa103c005111907f61c68a64820b53a4120819503da08644d0405f80be4cd2020ce5f13762e9a01ec6bd136a1a0471482d2806f15a43bd854e800b00dc00281fd17620a7c78c40379d9600160208037000a0414103803d09fa13e42b2835b0fa637ec1ac8ddd02fe09cc34784c71e410d661ad8041006e09dc6fd4041820a081c0208d2310521f3c2ab8f20806f07f41ac8427020a081c01b817f09e90d66002806303fa0114082820700820efc1ac855b006e0e8c0b6809901150efe0fe8005040e0d4c0b68036800b00141ad8de7020a081c01b817f04ea3a121adc105040e05f401b42078fca0d6c6f0810504f23b5cb5b87c52276081a1adc10503fa00cc14f8edf28fe04140be84fd09f21f3443484c4820b4f2c70c93cb007a122c3f28ec3040e20f442b810506b639a21a9c3ef00c652fa139c5690b0639ea104c0d7142100de27e84f910c64f22002c00504e608241a986491056207c01b8df129fa3c3201bc62506a6082401b82730c9220ac40f83c30aae3c5c71584a91bf50eee8e484e086a709cc002803d06a60eec786848b1c550eee81b820886a708242e182732792207c41583cf04da391a104c2090fc909ce1a982730413081c41c882d041109ce0fe8353084e0efc139882b103e0eec417883b09fe13ecb638525080d0eeeb628efc84e707f41a9842709fe13ec27e901d079e0f241e380090002148c1e1881f227610246f582731c7d0d4e1df87e5074615741a983bb103e20ac1e782730e290efe0fe84ff09f613f421584290fca0d641df85250a46101c89883c6877f13fc27d84fd2d8e40fc1e4800908110e9e53185691ca6130c2a743538fca1f4c2ae96a72039081e0fe842b084e3b7cb5c8eb4800b081c429882d000a08269f9887b1dad081e00296b1020a386401e87e506a639a2002c4ff09f613f4104847708ea0014103420989fe13f44298857105a20941e383c90a465062103c00b0a4e510c1e441fd83fa0e9c10481fd08d2081c27f84fb1af1081e0fe846d041107f627d84f903fa363427d84f907e607f60fe8411077d07f60fe803d0c761c9438f84f9086a49c42e985ef17e210741038dcd1ad6350c3804207840e1cac94f803d0c76081c39587250e3e13e46b791c30e011076103872b09f22aec60f966117f507f60fe89730412107423384fb09f210d42088d8c883b13ec27c84ff1b560efe2f281fd08fa123a0fec41d03fa0efc01e82070e5613f427c848b24e251d426d84dd1f221ce410b933f1836370c6a0843506e62c546e085d30f2910760fe841d09f613e46c6441d89f613e40fe83f389fe36ac233820883fb00f427f84fb09fa07f41f9841d091636848e9873123dd10760fe83bf007a122c9ec91ee87e711a410441fd841211a40fe83a787b60e9a0fec03d091613fc27d84fd173236846ac915303fa0c8c68e41fd89fe13ec6ac83bf040e1cac0fe84350ba658b46d643bf841200f427d84f90916107427783bf088a12c42598739042e137c2338d8c877f08241df803d0916107427784ff09f613e46d58a4f11f60fcc2788a0687e700f42b483f289e313e427f8209007a122c20e84ef09f636ac20c8a4f09e20f6451f8cda89e3082401e848b083a11bc277c4ff09f6158422283db08da35e21edcbed0e620f6a20ec41d074f082427f84fd08da0e9a20ec4fb09fa13e42f284111b710fce27f84f92a6e336a1dfc42504110d6e01e83539caa443427f84fb09fa13e4245938f22a636e42348da08413107442a8209007a13ec27e84f906b60e8c1df8ea505d6122c1a993c9103e214423a847726b6185c07a86d50e1e44344c496c922a64e3c6dc43bf8f6a082481c84fb09f2076c1f9435b84121ed420e8855207200f41df882510ee13c4752835b09160d4a1adc20920720efc40f8851007a13ec27e847726b603d436a898906b60d1c3b68626883b40e410484fb09f21ed40eb83f387e613ba207c5c705090f6e3978a0e858b15ac38585e30e0e128a104c2c50412119c3f24209883a40e420787e5058a0f6c70c820709fe13ec0fe82090e3e13e46d58b1103e6) (ReplayFast.packedGroup 6 0x3f42387c5f908571d5c30a442988523c9c7a0804b15fe3d22214cf41085210ac2138f491e8e3d0c2ae829b052e3cfc79986bd0dfe269449c856113c63ce2214c429053e10b2214c4291e923d042ae8f472792208c45392571e7e1bfc52e82971e65103e316840e8acb159438745a38b46475a4c3c0e503b91afe52986bf12f606348fc45ab8b5649f2464c7ab10b623342fdc85f252201542fd48339032597a276c15f09d918f6065883283bf1b343aa8237034e0dd4274886f0c82132c52681de8bf71d541ca96852a8606c4336855528aa15d431e88970ee220ac3e186cb119217ec1ac44cb90de4a7426592d4922703847d78ed28f6b2de44f48b728e3f197417a41eb826a07aa2e0c45f22d500de01b86b50f69001e9f891c9000d0e9e300897f1bbd079638f8b0c8097026402541d3964a18cc4b2404b853e07944c383a70b4a17bc537842f13c22aec2c285830a7a09dc2b485930096009420c8415053a074c92482e31cf250a454785111dd5074e39e932512262c142e0404b853e07944c383a714de160c2c0857f0a7a15a40258a0708fa12dc0e9404b83ca261c1d38a6f15762bf42478279053e07944c383a70b0a14f413b8569053a012c14c82ed1bb6348257ec5a50b0615fc0a18131073a2bf428d8279041e08447124afda3b2428255dc1e504ee04ec53ec279033129be0f28987074e161429e82770ad210ac2128279053229f4b198a6e94fb39e45b882e3009529be2f781e5130e0e9c21585a513c20a7439e845904ee164c2e0ca8f1dd614e47a7856f03b62efc7838bf6874f394c32783a683cb0a740f244ef826a13ba0f2c0990bde20bc35a86b10b82008c2d282770ad20792532d3bd00823baa531c1f5225e54cc68c45738d2a15cc97645918abe05f42c8947e94bf25940bd93cb1ebd293e06985f70391115622a842708ad286650c88bf8f6e203c45f94ca947b469c51e488f8132223a526c11d2222305a42fc23710be3bfa51ec23109ce507a045c43b2a16035c045881d1d7a018c98d487590ea200a51dc0d1045e4a3c1ba8a23903221e43ce9318940746a453782aa93eb354c1ba8c0a890f2c3c6cc84c11aaa0ca424349cf8bee1d749994545856e50749ce8fd68527151416582928dcb2a64475845f0c511b8637086e51ff127160d286cf08e913d604584f508dd26f62af90fa937727144de49b59d520b424d0c5831ca50e066cd83291aa10cd61c08255057e55fc13391010dce0cd21d2c6cf0749264e6508dde8443058c110498f9406233a4c4c1410712120a1c3d1c91d3a0e1a437d28f10de4a124bec8db19ee0aaa4bcc135145925de2fc87eb116e4714432961292d32d5c59184eb16b9258ea6a8c2e890f121c6ce4961a6624a6a342c6850639253e6618371196524be222843490af2594ad78ef110ae0d2c43349258a8a2cb42e343fd882a0ff207ac0f5087605b49e6485386860faa41dc929105d14ee04488528a4714ec291415b867a056a401c461100515362af916e802319f400844238dce20ea1c6c6550a99064e0c9842280c317bc030401f802a007a021c043071900660128018890308dc7d6402980521202299c3370a6503e604880f884271b04109490f88ce427223bc60b08ed24361178e5891bf008c46f48efab6a36521b1c02306c50c5e15f8316837b035c22c8b05082206f42f6842c837b10440de9583195e032421748eda48e276235dc6bb010b02148e448e987123ea2463c401015e10ca45fc0af1c1e4a12450c5f912d1224e05985d723d119ae3358206911f29845b3488d82fa158234dd0750d3641da43dc0d110ef0d2cb39859310ee21fa43cc0d104761d7cb2f8c811022164c43bd1a9129e09f243ac5f90f2e1e748d488bb131e0ab2435ccc31c222d62434c32917e91a168fe86851c3d219e4be8cc290cb09fc7e4486385423ecc7294857985e57a446746ef875249a43774855875249a471a48538b5e0ffa00dc01b002e0054704484b9a1632e46688c811861210651189e4907b1d9c4e747bd8bde1ef241dc28d06c920e6021803b1f3520de19f94ce8d0709d44bb40a5814a04a20c6c7630d0618fa02fc18d00bd11361cf8924832f0384226819707d120d611d84b88c9b1934300864689ef47644b244b98eaa13dc4fa43dd938200b475e83dd0972115a417cead243d20961089692900b0bd4685445380fa1c92228c2b11512114c228958d0c011ff617a87e593a21b0446747df9dba28d23e9c96311711eee7ca93f51f1d1ed62b485b089eb018c27a47b188de105422b47a99fa637bc7ce479589d60c3a158c2b113ad1df6351953e815b05f4056476dab8e3cbc3fe472d92fe1152395d489247e4f22392c0a51421021603f8085037d1c7e9a68d9a8e2b2a3445687cf28fd1c3e2af906e8e172e7442541e992ca15840be901883cf079c0f482288483090409a93968a1f032c287470795b6330c617834b19811c063ef87768def034c1df454d8ec61532377c75b0eaa373a36ac8ed2d7e231a35ec03f2801155e04491c88a6b155c29a46a987424b9c35b4679945e0c62324c29b05e5189e57e8a9d09822c02312c399072a0e5c68045e591422db433c8ba4839308f40e445c381a203cc92392f28b530dd44974591a79a1f3400588048b1711c42c5458d8dfe3fc22c5c63b092114ce06b85330a7a)))) (q (q (ReplayFast.packedGroup 6 0xf545178bf9176e100422f89e28c970fdc2078f8d2c7a008c0038277172e0614064802d15220f5439895450e15191e1b384130859171e14b85e08ab751cc8938a6e87e3178414b810707e2178413c83f7105e15a42d8800704ee18ec775851129060b34035804916e220c21f8c5e1052e041c2c185690b620fc404c85e10046103c00382771dd634242ad91cf243e237c3548b71041a08640f488d3265e1c2a2adcd0912ca0e7c36b8b271aea2fcc32980c92a8a07a421684bf1c62122c55f873108be2f6c5fc8c0f06ea36a2226c099086d01fe7a989bb00fe3fd2166cb2b17222e345bc8b95046211345ad8abd059911365418b8d16f22e540ea81d70971108e06183fc881f012c1b5cd61086d0d9e31486e5153223ac2fb80d329a6239442189c7116218543a6851884e3146428d87312bc1041e32e810684970e2415041c997623cb2083c24b01ae0724083848e80d709dc03541078d6a09dc35885a5020e195413785af0096001c5af829b0186032c024836b0026266453241c98d6a1ac406b82770b4a041c2e386550496072413782790096122c21a829b019626ec5318423073d092e2d286b10d6a09dc1258e77020d072606b85a50d621ad413b81c90b8e041a0e4c1c901ae09c41b3865d081e001c13b8593089a52642fc8b34889b1bb4284896927821b84945440f8b5e001c54f43678cba001c3588277271a2d72138c0070b5e2e420e4c0070b5e07245c796c905364e242d285af0d621ad400382770ad2164c23480d726f2083422682710dc224cc20784de84e311641b6863b04e22e0c5c38b2916fe2dec3a886cd09d217dc45942718e7a11641b6827106ce2e42226c0d700961ac435a8b2d0c950d9e3aa83a9102e22dc64091250bee2cea138cbb519022d1a0e4c1c90cba09c41b382771e26169402580070ad211349c48b2316ba2d3451d8b34889b008c38d427184e209dc2d2826f0d62001c2b4865d089a36244fe444d8cba09c413785af000e27f41b5ce7704ee15a44b589e5042e4b9c39a436784e2169413785af000e197435882770ad23b8c4b589e51b12085c39a8e7725cd09c613b82790b5e001c2c9842904e2116478a8b9116f22a7ca4e80ed17124c1c65a8a8284e309dc2d2804b0d62001c1388b8315522d0c068938d176a1d548088367015e17c43f182a086cf03444a4901114062042138c5af000e164c5bc8a9f167208ec78341c98b5e001c5c740a38bf2034423081c880d710a44468964800f09dc53e827900d615a413783671bf24434358813504e20a5c06b8277239216941b580a30ab6191c39486e109163b0414d8007048a1974226455b814601ac1b3855b0916570231ac5111f19156e39d80d70ad21932051c0a30e760d9c2b4806b04e209bc6fc910d01ae0a5c14d855b0c9a18d22adc73b01ae15a4093864d09161ac435a8d83160a1fd2051c367091615a4035827104de16940258df9221a09dc8e480d7026a0a5c1b58e9d0d621ad40b6855b0e52115c14d8635024e2c14288872b01463fca31ad69d08dd0d9e035856904de09c414b80d704ee04042d88ead04f20d9c3bf89291dce16042c18e9d221a4c8c28e848b0c6a11bc2138ea68c6b035c6ef8b051132198c28242718ad209c403585830b621ac435a80d700962d7a138c27714fa01ac13b877704e21d049c695c284e31c34035877704de09c456f80d704ee15a436d8ee7221a18d236dc1010db6191a31ac77704f2012c13b8e9d239201ac06b864b125218d23bbc27904ee472409a806b04de1dda386c06b04ee096413c8199239204d4386877786ce37e43bb873b221a035c3f985a500960a8473b84208fe70bac481477784ee09e40cc83670b4a012c35a80d70ab610d2386c2770e1a1ac49c6470d80d609dc2f0827903323a748e4825901ae15a4080957b0efe24a4773910d0c6b14748f587b124511786025843686cf04ec417427184f2116413b85691d3a5a5c58296d10b4a012c06b8a8108261082111c035044501ae035866306cd028e03f8f4d1e761fcc7a8407f96921e3c9c8909680d7035c2b483670b4e279c13b826f009601fc2d78993091601ac09a859325f61474763813d0bc2474c94d910d23d6027c2e888570542109c209894d04e22fba04fc2970b9d01fe035899301ae09dc10682170432472403f80471422028c04f8fb280d709dc2ab82950b5e15a40c98993053609dc13791fd04f23a741b3848b0e1a1c243bb80d7025604e4763925707da4c4c492806a889719bc35343678b5e264c09a80d704ee15a42d3855716e20d9c17582950c690d9e13b8569132616bc5b8826f23fa155c2d38279009604d406b8b6d0276122c333912706ce46544d3876914b62dd41fb8437085a112c050895896eb09dc1f6872b043a3a525b8c2e328e52db64c985af16da09bc13c804b02da3d547fb878f21552db613b8557026a15a409d83678cce0e7c31583668e57259482a9031209e1cac8284b5f88422cb62e38434932709dc02b48d388ce264a353c6a711a63bfa58acb9b08562eba588d1d9207a10b475584369133413481790eb21de226484f4b01801202da57ec37306de27324b6cf311eb225b479e4abba8fe1f343c3878f28663ff2537ce79194d29766a8845f15f110ae2fb842a949b034c4f1c5f723424a22227c0d308ba113a411cf5d02f6) (ReplayFast.packedGroup 6 0x429c848855d11aa20a43e7880680cf09dc4b280330132038c0038065020e1164033809f245e198c18d8b2f0b2621ac764961d0bf234fa04fc0e30066026403392fb04ee2594083826f000e027c6538319063a0584a54409f8cc6019e13b896500ca00cc04c80e30046001c22c8569020e09bc31d85930ab6019c5b885a7013e044418c8df50cd205046ba8b2f1dda2fc2088c56904ee001c083826f01c600cc04c806712ca169c04f80230ab614d457e81411649027e5b889650046156c2e2809f11bd019e003827904ee15a4083826f12ca038c011855b0066019c32982550d6e01fc592899f03b2297c7b68223201d01fe373828d26ad019e2b48277000e041c4b280e3004609bc2ad827905da123c9f39533290e019c97893531d15019e36b8a5f133d00ce13b803312ca041c0038a8f00ce09dc0198965020e012c2b480e3000e019413c827304de25ac9788ee10cc60954288807e80cf09dc0198965020e001c03386631dc1019e13b803312ca041c2b4810101c6008c003826f16e239e45474033820e001c0198a8f00ce060c08385690b621604071800704f209bc13b9533063225ac31982af041e4b8c4178b7104aa14444dd806b8f6a2e52019c0670306041c02585690b621604071800704f209bc13b842902220c644b5820f25c620bc5b8825500d6158436b80330b2241720c1c0e3020e01941399221048620bc0a092f10906334c9cd92488223064c13b800700ca09e4214810708b218ec2c98111030607446cd8d53138617e463741d184ee019413c84290306041c139810101c6008c22c85690c76164c25f81d11a96122c50341d18d4e112c39389c31a2d064e0038279020e18ec2c9806b02232de45c98b6313f2112a033c1070ad216c42c0810101c6008c003806504f209cc31d8593151657148ec959b140e122c9788b2f022201ac0338b928223571454740e3820e019413984590ad209bc00382770c76064c07181d303a204042d8957b1252044473c85810ed218fc36381f123b240f41bf870083e30db44b289c72c16273426c83891649074e0718065020e09bc00382770b2602640e9953303e20b344b241f184ee041c13781d32a66019404c80e308b2001c31d859304720b340f8846706ce35ac692844b1b950d9e11c8367074a28844e143a586ce270ca4e87270d4e36d21b3cd5b170235b468695d1085654349b641f18b26001c083806501c6026413b826f03a654cc166836d08b218ec1d292cb0c4e07c423394cd06cd0e962c98007020e0194071809904ee09bc0e99533059a08e406b84590c760e940f88395231e206457683f11202112c5b543f18f3a041c03282732ac6119c13b800704f210a41379533013236dc6948bb301a627640a6817d041602bc2b081cd086a122c35b8c250966106c43943a58b26001c083806501c6026413b826f03a654cc166823908b218ec1d2862714ae270c39386a708ce2c4a1d2c29b0a1a09dc00380650b26041c071809904de074ca9982cd04720db422c863b08ce10d42008a4d06ce30844e187270d4e041c63d436796f61aac6af42cd88b2271c4758a990eba119c31480d314f2498c4f141f1970623ac6b886ab1ad5074e03284670b26001c083806506da038c0e981f104f211641b6863b04720b341f8886b05d61ae2166c239059a22d445d88bd119a221c40d954110aa35946b6866d2ba21a92166c239059a17dc215961d0c2a1d7c6b642cd859a356c6af967515f50b36b058db506522c520f8c459098e37143af8467047249a440b88b70c2a17dc2df8b9b065236d20e9c0e306da019422c8107000e09dc2c98965098e3714a498817116e23fc49b40e380ca038c175846d0223041c41d40e3820e038c910838904864cbc41740e380ca11b406b82770ad2041c13780e32a66001c032827904e618ec0808929207a0b34547806a81c7038c0838111092624a2088c1070ad256aa071c06501ae0e2c1bf838908da0a6c08385690326001c13c826f04ee18ec0808e7903a62a3c03585611e9e2e545b98b7903ae0e92032c065081e001c13c804b260e10b422683f7078a171c20984e30cc6178418d8367048e07c4071801302211786025842d0b8e104c13c844d07ee0f140329307081e041c00382770c76164c4b284291a121c2c9a788450bc22c5caec84c110be52746d145e192ca08e406b870b269e21140be86a70ac219a4611871c8b8f11342d38065096f035c763444d81ae09e408385690b62160c0808065260e012c00382770cc63b844b291d9096e2c421b3c0d704f2041c137800704ee164ca9984b706cd019613c806483cf082c3f682ac81933fb43c7908880cb032414d844d0192041c41782eb0ad209dc0e8826f0326040473c8065000e1cf45478107000e18ec2c9806b17262de4033c44b16c50196064810700ca0e24417406584f2032414d80d707ee032420780650b8e079c0338e088b8f041c2b48d451b4d01960328e091da512de08385690b8e0fdc080957b0e8a12da2e3c58307a216c21f8cbad176637145d1866d1dd90326064804b136103261f885e10046103c083800704ee15a4137855b0ca6171c35b8a8f0192376a2e3c0070bc2171c2b48277020e008c1f8826f0ab609e4025840f0b2604041fb83c50c8e36c405a864b0dae2afc6ba8bf306521d5c064802d1522)) (q (ReplayFast.packedGroup 6 0xc6428e8be686330c6428e84591dc2035c0e1930d041e0c6c2f185e91c190c6e77080d7038610b42098e0d0cc2591218cc45926aa4e1c1948b9108be2e22188c0af12ed070e0aa8e5d1d0d05565148155151e0c641884155930a055418d80d103862fa494788190f3a0dd411d832101e601b443c95cc86372964637431982aa070c5f48985255e5732188d43b12cd055662a8d5102aa070e547813500563a1a0aac5f91aa61d5c683866f142e26147438b6505aa2fdc1888d2d06fe055451483191a9a070c4b383df0f3646c218cc6cd034e0bfa0e1cf8903861ba465a827f09c235242008a5d29490c465b28a8f130a341c6a9866f0eae17e416a8bf7034a0bfc3678d551d0e0c84b1b42ff81a20d6423a87ef05fe236a0aac1551d0d0b6620c84532672390a16bc0d723b2542c4e084a685ab08bc11d8bf685a315d42bb8ffc859b507412782b700763e82162c027299d0a4e33d920a850f2bac57284e515c509ce55b8af9161e21bc58342538ac61f4a0a5c563137905260a4814b0ef1093606581048457069410542238fa2102a0f8d3cb000507a619c8dd683a73b8427b41d1870a1c4a0c9c3770d02001c9c5418f8b6e15d41d785530f8601541d7913b0ed611cc115840c83071efc5ae412185263ac416a40038006408c14b8295031e42eca0d834702423e6c0c981832119064e03290c90006408c14b8f9b24461f2c406829506f64232090c00320460a5403281212191063e03290c90006408c14b8f9b031e4312032c0030532408a001c0032192019414e908c80cb000c8648065053e3e6a032c06521965b043e6879300760c7a032c0651f36001c86382b710721f343c9831e8307076c862406580060a7c86440038b7201940c9908d0306432c00390c7056e1f1489a82890006163486241838b72157c0e891350512000c0c1825683a31f14403419380ca157c14d8f9b107246e20c1cebb0f91048684686ff218901962af834703063e6c0f8812100ca07440c990c127ca44ba0c9d0cb1fa222e43e588af032641920e8c1212196019483281f1068e16e42af8eb90216074499393e705ae0b7c1d68617211a0d3c37d8807182a1f143e488a703a65a620e8c1f10216060c7cd80490242432c0329065068e074470f8617040602fc6e8815d12c2341413790c683a3432c40387cb115e0b7c84686fb20ca432c32190c282a71a7c0c2832c80cb07c40c18f9b068e054c08582db00ca0cdc99341539fa2048486581f103060d1c0a990c1225e4f9c16c954682a722e43e588af1f36054c0f4412183e20d1c2af80071caa18bc8638fd1007e048483282dd06220b447ff82f704a61f14891946903a104860f883471caa3f440c18f9b03d204840ec90c4824307c41a38e551fa2001c86396b70f9a1e9c19081211222430a0f8c1831f3641041a481e9853642320e9c60503a5060e1a381832196488c3e687c90f26229c0f881e905d6024c01d93b9151907c6057886483d33f4404992230f9a1e4c01d915f2189074e34886990d3a10220c1c03b0abe060c12b41d184ea3d720c9d1c70782208c13c8a3883071f244538dfd218905863ec933a8223024c5748286800b060400241079b92211c8df40e38a32209428d409f87de018c99a8497013e041c1f780d701c6194c5f5846e813f041c50f83ef00c6035c16285d301c6027c4b2843b266a0d4c22c8299053a49244f08f892c7a3c6c11c8bf30dae21a45e88bf0820f038c1a9892f07de11ba071c09f12ca0fbca858063266a0d4c1e2806d08d20f941f38e890a7a041c2e98a9911d618a424b85bd1cde198c3a889cc813f0fbca858063266a0d4c1e2806d08b2038c2348e8902220a74579873d013e18a454c85bb11d5044623483e70a7a0f94083c3db2689038e1f780e30ca6476406b826d04f2041c2378a691b49041e1f791d92a16018c99a8353091e10d423e87890a7a4892071c3ef00c64cd424b40c98196101204fc1f308062adc5fb8c0b17fa2efa03fc29f1f0a0a6480b829d209e01fcb608e2d20e2001c836407f8f9a1e4c01d950320d5019e3b186be80cb032cac0403397a62c8c1918bce800f044413b810704de027ca99806700ca00cc04c80e3000e09e4139956302c2122c17693e700fe10a42b2856102fa032477d8feb1fd20764266407f84f2010c01186b7279601fc592824d030a074a0b0c277020e09bc04f953300ca00cc04c8273000e164c259820f265e4f2c166809f09320194019809904f2041c139826f04ee10a42b28feb20c200d451982568223041c04f80650066026407182732ac6487c08892fb0961044604f810704ee001c1379533194e122c088409f80ce0194019809901c6001c13c810704e6116413782770c76164c04f873d02c2131c6e281230306198c0c981d1085215944e18efb0e4e3fa43538b3083a3074401a93fd03a72aec111900683a3490c9e58f4b1eb23cc4598832502b1064e033806504f2041c139826f0b26064c0bf818524864f2c4b682e31e59064e0328033013209e4083827304de09dc2c984290aca5274038825727961f147f58e4920c1060e0338107000e26740b0c03308da0192088d3cb04f209bc13b84291fd607a4111409f80ca027c2368032813f00cc04c80e300ca041c2338c1101960a844f087690b92296a033c0330132038c13c80671ea6) (q (ReplayFast.packedGroup 6 0x35440488c090462008c6c784e901ce0dd49478b910972206431d880f19a24a7409d8b1c81232c2c0808d9b1aa2595c5c882372b9e3bfc40c879d23ce1164048916b08d235f2048ca410202366c6a896571722573c8f38459046e3bfc40c80231b1e071cadd839500e201bc072817708d235f40699011041602440d5949481cb479c2349657172229040808d9b1aa248846ce95cf02b6361c8f38459046e3bfc40c8849048656ec1ca8d7d01a6404407282bb028e4e6c1e292b518d9056e11b81bd1dfd04069c480231b1e5a745c88d5100ce3674073c1df020235f2033c0d70caa019c0138b670db2247a011c023161632d46be80d302b63024117818d1b3a35442b78755251e039c40c91ef2d2e50ec3ce88490e5e4a8c8b580af00da06549308172832b009c21283ba831b063401185ef0ee5063601183db1b0e035c1b681951b3a1b7428e81e316ce19540138a530319078e5c8814f1aa2366cae795bb097e06c424082bb0c76205408c952d092906561b68b0b02b630241178023196a35f406986ed1aa20e543aa965f103220443ce884901ce0914a1d916b00da078c69c8391034a04ec1df81470329078e938840102e74bcc63640e79616056c6a887552cbe20643ce8395181208bc0118cb51afa034c1ed8d871482035c5c881e3029e039c0b9868f26f2082c8b580b1016608340d281a1039a01bc3b591951a72207c44b9271109e167c20b828521b1056e585802307b6361c9109657271236740ad836d03c7366c3a78b91046a29046a895cf2cbe06f640a881b1191056e06592c4804735445858d95037a1d84011836d018236742b783711cfa34e466886e909f255fc63680af2a563b32060ce5d19a1008e6ca81bd2c16008c0608d9d082251d423e8d8711de12f40ad8b908183008c5858d95047a1d841d48819110e06f48d880c11811008e5858d95047a1d841d488190f3a221c0de960b1afa11bc4ec80af03c636748d880231811078e6ca8b0b047a1d841d488190f3a35f44ec80af08de4c220efcc09045a13a40d3875501ce0dd4947881916161e740698a1d22d605bc4a5410181ce2c2c11b87550dda15bc1d488190f3a302440788872362365408080f300de05cc05987b7087232d46c79285099613a44ff811b076105ce07387550dda15bc58592a302e6034c6be40e7846e1d54376856f075220643db88871812039c0ef8d95123a13ac9bb81e3040205fc0be849b1615077e07386ed0e22116411b87550ade0ea440a88cd10b61eac40d8a4107b6361cb648d9b070217ea073c459046e1d54376856f075220644078c09015e039c6c79285099610045f240e781ce116458580ed03be5b246cd41df8dda15bc2d083db1b0d039e58280e702e708dc3aa86ed0ade0ea440c87b718121c4465a8d9509d636f49398d3881cf10e411b87550dda15bc1d48819101e30240738d9508c632d44268d8f22764a1420584ca81cf116411b87550dda15bc1d48813118620644438c0903ee24746cd84bd1b0e19fc0738d8f08224cfc23e94d681cf221c48e880f0f6e08dc1ca81a71d2e077c0b980e70415039608c816f01c907e61648099004e174c2fc94352cba2be454f81f9157233ecb168aef17ce196c1c98af506e22c3a164c099004e1d7c3a887571aaa24d46a942b9804e09f2140d41b086507f62a98031175501ae0358b2a83db18342cc40a185ee5012016c42d086e028424b8b3d091a308c01683d51121079645788e283830bbc3f241af815e2252063c5c30502596a011d09d0372008c97294ef08fa083c39c81c1018e274c9ae4023835e10dcafd91e723b255c49a980270d820a740118284835f06bc2458973086d06beafd91e70572476432a88c50eaa1974b0d909d035e06e49c784dd1cbe10041d48819109206f49798c6d1b922b1a0d7ca37171235ec26085151afe05c60dc8f712642083c063415b99a2035c1a081871812056c1b7856f1a7217bc4db415b9b2a4b2c2758d9d0cae019a080c0d118d9039605780e503da067c10540cd846224c2064c23b01a2288c1d44037838606bc0b883211a1600dc15f8525059100de0b881af03ca342c0e18603064200dc11f80cd15ea397458783710d9e0ea440c8813110e230c18c80c9156d033668584611a72033446b965f1b3a0dbc0fe8c08819b1184685815d1032204c44388c31cba36741b886cf02760c64604833302b601b40668ed3015e4a4a01bd565160a14cc06b860308b22c2469b8d9518d617e41a988112352236c12c9463063e19a439887390e82040401b83cf1b320e2c44e43539612374c46b8c0703fa366218fc0d728c602d413e91cb29ee390a18cc4eb1eea24720d7c171035e0ca40f241af91f205c61ca8319287605c4194875b172a2a7c0d78b730d9e235c4088b392352070c19080d1172217e4156820704b219b4a998b8a835f50ec0b88329172250ec19081c3063205c41948a9f1dc255444d48b8b0cda2e543ad839508be17e45c48cb5171a1b341038811251e1e0c5954171961a0c646cf817106da27d41b8824313aa34ea0b8d43b17260c646cf8755046e3b8422c81c306420ea44089355196a36443668171251a147c398957f1a7606bc1e380d1135105c66c88d9f0eaa08dc1d48811072a302c54381a709d2039c50e8171077d0c6e288825504ca0b2606b82c88633) (ReplayFast.packedGroup 6 0x1232052c29d053227ea010c02700ca02940108269284e1d1c29f82990bde0a745d4872f09321abc16740a58216009c0878099014a01940fa83a10921029601380010aa210ea032c09900ca009c052837702e61d9497185e3075e064c1078249063905ce0328027014a0ddcb00817304e2123431c81b584ce0d4a0b9c02702e5064e013851902e710942348e0b1cd5029601381931ca6009c2c2827113420a0c02584251cd5019614f80650002009c14c829d0bce17b42f783a5014a164c137896b2a664a6c10b820f043e3a4c0b98a5312f61cb44bf836904722c14506803b036a060c9d3884a836b009c4b290f11ed24034872909f0e0e158c784857d28b22d2a0b9c5ed004e174c27b91d909b221ac7648d3f04723992052c5ef053a019401386c1014a099c1a982cb1cbe37a2052c027000209f2032c001004e001c3178d6706a500061098027053a0194052800723ae13bc2f7829900da174c00084ff06d20b141cf81732c79000601380a5000e0194a678213004e0a74041829900fa02940da910d06c613bc2f7839f000e174c000963c836b0194109826d1bf1019601382130bda179c032826d07750196013806503862592032c2130bde1da42f685e700ca2c140da815f08420ec20dacb0508b2084c041807d004e0a7427780a5000e17bc2f6829f053201b42e98451092a0b6492481731b4e06ec28840658426020c0328505004e084c09d84ff13ae0294329808300ca01f414e85ef0ed217b414f8299036a0e9c93b8a6d0a864ce40dd8a74836b009c23781c31a11019614e82130bde1da405280070bda179c14f815f07e20ec424582f908420f84237808d141a01940da8a0b19bd084e05280070bde0a7c14e806d0ba60ac410982d315e6095416b817315162c0c1ba810085af009c547896484ab0ac414e829f0bde009c1698af304da54cc12a91d90a2258f2169c0a5004e0ac400394ce84270ac413680a5000e179c013933500c6084c3ef838084270ac42f685e700be103405285ef004e1da424583e704250ac613680a5000e17bc2f685e7004e0ac499a806305a61da416b42d38fbe0d02158c29f053a07cc052843b05320a7414f85ed0bde09b41588007004e475c16994a90c76179c03685d3073e05cc22442d38bda179c18f91cf06ca0da41a982d3042e07a2158c0270a0e132c0f9839f1dd502962f785ed0bce0a7401380a504f209b4360876905620b5c3cf8ba70ff90b5e02f8047266a33fc0318ca705ae2592158c0a50bde009c13c86c10ed2542c2f685e7053a0bd4226805f00c610341d88213951e13da052c027053e101414e85ef0bda0a6413c826d1b2e01f4052821308de109428695ab091a0ac41048a6323760e7c0e0450d804e0a74a884213aa22084a052c027053e0a7422c8805085e029468544498472009c2e9840f1a16328c3a18ee32c1e39943918e63185e173461f41978892065a281c4610a8259ca27cc9ef1e062852271ce5f1f1913769a783290e150f7e1ef8af889b311647c343a1800e09f20f1c3a11426078a1d1c39b01a20e8a241d05f12c90656236842c827b04f424140d781ae0652269c0d71db100b606b802c85b3035c16c417181ae05c2266c0d71225048606b81208997035c2ad44c781ae390a042c0d7010912e606b85a2874f035c1d344b381ae223a19ac0d7066912c606b86e0814b035c05243dd81ae0f72228c0d708a1129e06b8a088563035c15844a381ae280224dc0d70d75126606b8502892b035c392448f81ae19e21f0c0d707c1121e06b87368907035c38b412d81ae04b2239c0d71f25118e06b8fc488a7035c35b41bf81ae06fa226c0d71fbd04a606b81288897035c58f442b81ae128a214c0d7140d108606b8b188837035c704440f81ae39e2206c0d71c19100e06b8ebc87e3035c7da43e781ae40ea1f2c0d70e890f1e06b8a3e8783035c71843bb81ae3b9a1d8c0d7094d0ebe06b8a26875b035c53b43a581ae27aa1cec0d712e90e4e06b88fc8703035c2ff436781ae29821afc0d70fed0d4e06b8da4850b035c142434181ae1082199c0d71a3d0c7e06b8ab48633035c54442f981ae0d7a16ac0d714fd0b2606b881c845b035c300422b81ae27da100c0d713bd07de06b89c083c7035c2a741dfa75a2a320dec309096906ae1cb822a832b28241ce418d81ae045c31c8ebd074d05be48a831c800309b4017816f004e3bac2ac86a327ea3fbc7339627112e0004891868d05ee0be4886903482e72e5c7308173005e15640c6904f2d6e1f1c3b8826d1cce3fba0c6ce61007e52140174173805e009c0b7c5592742425a02dc2f900b61a320a3c03501da2c0477c41358d46519a080cd9f090e2e52073c4d32a39039611e823505aa353cb2b8b7881830e346344091826a18f2011c0c10046039438880af012103964748cd0812302446ca80231b1e36742728d51047e30242b7886f25aa4b2c20085d3150102460808d9b012230246a880e51b3a1474ae78a4310322e443b282310046363c0d395bb072a2c2c28c845908d2039c6be80d32022082c057814f029a39742f784351b0e345c7258013264a25444f640e78202366c0488c091aa203946ce851d2b9e290c40c879d172208c40118d8f034e56ec1ca8a4108b211a46be80d322d640441058071016205bc0bb81490bde22ac2ee8fe081cb))))) (q (q (q (ReplayFast.packedGroup 6 0x32ec65a8cbf19722f4ca1d84d1169a331c0fa84e91241039e6618adb012e11847898cc0812f32ec04b8cb92cde32e423385af0d1e06345e9811107e9025e65c80e71986233c3ab8cbb15b606a45a68235064e07a466081ad197a19b4617839b01a217e40fb93ab0e1e165c2ca81ef01e601bc04b80f90fd21fac42d835b26ea550c2da86210c31025e068839b029e19b411a815928d2550c3ea885d10c2216c89087eb07460f0c15580970b6a0d5414441ef8f3207bc3cb41f7916a22c40f7c85b235207ba0f4c8cf01ce32ec0d48b4d064e329c190951d110621fc42d91a903d232f40f7d54302b203e666180f915b507a66618adb2a66096407c41a9864206a465e83d102be4c4c1af846724dd06a64678cc315b630bc3688cc1097607a41a540f9ad1230ba073ccbb1972233c0f78b4d03523304617951d110a446c43f91a91106216c56d823501ce01bc4458cc3197607d43ab89b301a217e440188db03ee101c0a680f911c107de65d8c9f02b2550cb1c8cbc835332ec4678cb903de2d340fa8adb08d600444b290ef04ea0d1413b826b1ed20bdc876900d00e206a4a3441f5898212fc66081ad197907be65c8cc3119e2b6c0998bd3045e07bc3688cc1097632f41e8815f262619cc2388cbf09ce36ec39194a308ce262a0f7cadb02662f4c1178cb9119e330c0f481ef198211ac4b2827721d907be19595410e4e1ab20f4c0890b26119c1ff41e79986032c5e98459015e33043ae85cb15b630bc97094d50bf2200c27584e70f2e1e74663830b197e46a445d8cb901c230a434991c4826732e4099829b036504ce65c84050266349a0f1c4b72a41044656d8cc302220f14660875d08c2172c00088cf03ce32ec06985f729e213ac27381e283cf32e446784b3015e330456d8cc308c232e41e88cbd119e1d744d98cc72362220c442885b223622dc0f781e7097a07a45a641e799720f4465e83d5078a330456d8cc308c2172c2558677040a053c64f80f3169a0cec03681e7033107be39386750ce2184c30a85530baa4a0a0f4c3d5145a079e00083fd0411044665c83c51982330c56d85cb03d232ec1e88cbd03ce233c0888cc709d6258a088ccc100022b6c2f5836d070a32ac0d2925d09ce04420f4c8ed29a5079e23084bb0cda12ac102810e83c7331c088c38d197d033e27591bf1102230c3d9887f1002222c2308753072e4c449bf81a51b7a1b3c6a380b10e0618743ba83a3077e033c08841c5871617aa0e0c0710fc106ee1bf81e2836b0ca442f419b86720cd20c8c0270541063604c89b081cb08ec07241678cfa07a207ec37501f90556b488fc682871bd434b40f9807203e2099c19103dd038623384a281bf086423140a587360c0418181e68043009c29c40018022037c14c829f0132179c2f6800107ca050c052835308fe56340108166814b0264000829f0022029415c814301be179c2f683e5053204cc2f7858f2d1e4d7401080e0814b004404c8001028617b42f3829d053e0a642f780df004e001c13780a52a66066c29f857f0b06291c4da84290726063410b821f06d21ec4582897b02aa34220cdc09906a6218cac6802103fd04ce008829f053a2bca06fc0df0021043e23081330949037e14e802701be001c17a80a50216179c04c829f0532043c5799511048e066c4d08583038a1b8c142419b853a009c06f800705ea029408580990002050c0cd84030bda0e9c39684fd1d59037e04c80010286037c0cdc09908de064e58281f08287050c7b740e1960a11bc69940df804e0264000827d0bda179c14e82990bde043c0c9821f01be0384201840d078e06ec13482f505da18dc32e87690b11064e04c8027000209f494385ed053a0e9c39686532ade0294a8891d905860b5a0b9d5272a5211844c7410f804e0a6414f8099053a179c2f685ef00220004a41810f02e609f49438193033606d426d85670cba02920dac2190e7625fc217419b896213820c9c011290610442128b0515e618d20b9c5e70bda043c2f7809905320a74a4180070b4a0294ab48333073a53b42088425160a18d2087c09900220a6414e94830bda179c14f8027021e2684003826f10c63ab4abd8ea90a6633fc8ec821f09b225fc6f2410f81320004013827d002217b42f3810f23b20b5c2068a510369043e04c801100025652052c02700cb0a7417780108043085c93b81f680274f2c836401180220264010829d0532164c2e98023197230c456e801304bd010612283190335004604c829d0532008400880270382004e2f78040802317bc2b580650022199c71380990c5a004c087846911ee0f8c04c80a4821f004400980990ad6199c31680650ed211bc3578447014b070c0874013802202642b586670c5600840098299053a0d940118ccf09c6118456e4013802202642b586670c5a389c03291e72d2e146c653820f2b1a56ac00983e9021d004600380271dba1a3c03280210532004404c829d00020e84a0280a512fe3a7453240a58042010468585128023009c76e91d70ece00443bd835280cb008401391610ad602642f3840f14f60eb49438217041e087c052862d00ca3b84087c0990042009c14c829d00821caa032c099004e1a3c9bc8213000e0a740328edd0e5a25fc5828e5f0a2502962b58021004e179c0da840e80cb14dc29f80a48043019401095d503ea) (ReplayFast.packedGroup 6 0x6ec1e986e50b7618a212ac3c1085909262308757149e1a8c4104243800628140174227a15a183485a94bb2009087e04c8001260e000414e851b23ce1464106872f05320da431a4205a7ce123203ac2ad11b601d201fc6f9007e1b542968ff083ff1374422417796ae2a5c2308b5881df4dfc1da82af2a6102f60148b9504323664b4e82191b3200a45ca8d5501de05dc05e80230ebe595c58781c319aa31c4064836d063505de22c8127006d03be0118d55161e242c40c879d017a08646cc8029172a595c606822f02ee362c0778d1b2d2e0e1c234806d0b8236020bbd1a5024b01b4081d3cb007503be6aa82191b3200a45ca9657181a2c3c011815708825a5c2348d80817b00a45ca833d19a900a6014816d0432366465b8d130d02561c66a4029820600a419f8cd480532c3c0118d55121620543fc8103046a05b46cf80291a360d140a6876f26d631c45878023121620443af83950bf2034494c84a9077e09fc1a886c7033e57c469e4029817a12fc6c582191b320f6c6c98b0f004635544858811235220643ce83950206009c11a83310d164c9401483c5202a36044d68c7101a20ab412c916701de05dc1df819f034e30341218487087903be58780d101de2222081c2191b322c3c0118d551216206440b879d024a040c6388f2b06224b6a081c0231aaa1d7c05e8b0f181a040c7bb8d81088205dc4cd4103981a2c3c0118d55121620448d48395046a08646cc8cb51b26069c63880d1055a040c1df418b88d2479a092ccd5161e008c6aa890b102246a440c823507120dfc6068d3d18e2034415681ab020709640a6814f1a3654cc6c540bd92ca009c05e8b0f046a008c6aa875f121607fc40a88190f561e740c5820501df03bc0578459086d02f66aa8c71161e01bc52480230ebe242c40a885b119a087c6cf80bd1b1606c40da814f02064dd4b42861b0882152a05ec21f1b3e33540118c710bf22c3c48588112352236c12c8815119a1fe43af80d1073601c411a82191b320f6c1138d931a3624fc0a6876f017a0aec1df8555034e0492113c3312a65087e66a833f12c908666aa8215172a2c3c01182190642344c10f806d030a21ec638421f842a008c58784610a12087c462850301a231c210fcb0f004654cc12c88a118e108666aa8b0f004611848c788190f3a08644448c708433040410a8b95161e008c2308d55120e230433f88e70a1205f466a833f0cba25ec2b08a0f0282246a10bc7b7034a261c0d54215842a04043418cd4842b04043088cd482b310dc21a841108dd04062848d9f02b2085c3e0810102d2454c23e8d93042a303419b8ce882b3070c6388d9f00461d745878461047a142452485f901a2355439f967b13862404808962d253220442ca8597235220040ac82ac842f2c3c01184611b3e39fc445881b042e463c6aa421786420bdc587802308c2367c73f8885116e446c43f91a9047a31c406882ad10061c3c079825900a651a401895330fb2362c3c38d551aae01da10acb0f0046292463881a988c21d7474f8885116e446c43f88012352222c0d384e7047a0e6c2fc80d107460ab48e28803061e4eaca4c80510aee024c059855303520442109c55300e23a3a0ffc237075620543d58e992cf507de19484bf029e06c49ba94a1135d003e687800e83b300c432c41d783b2202a0bcce4100ed047e1ed8aa2821b0fec011408f81fe52ac360407f83aa1e9c3c98227023d00ee01d8279203100ee80c817903ea01fc837803b011e3e14086856103ae41aa086d01902f207d403f906f0076023c7c2906b03b6413c14a90170b7245dc93f87c50df213a489a885120e247741a3848b1caa419c9ad9032811f0a5c14d9017209e109c831906b0d7a1bfc2b08f83134a24e42bc906720660d1c264810d27ce18e41369533091100ee0fa803b1f0a0a6c03f817920da109c827906f20d61bfc8319145115a1f3c15b403ba0d607dc14a904f03ea01fc83786ff007611640bc906d22ee1f743e687cb0f921e4c40688a70176251c047860b2cf60df20fbc03b00fe41bc9ea901683eb406483681f50006008c306807f20dd07d6136800320da0264837860d02f23fac6d78ea311363e1445382970a9a405a01cc1d700724f6a0f7c40b1eb507a62d2867d0d85079e2fc80d1073608f4aa085031cca0d2c087887f111601bc03891a9238a236c2dc8093035206beb5181a10de106a620383bf28d205243ec41a181a206940d0897c82b3014c088c5b9012600c403b86c50f021e1489a87c3095e0ad46ae4097802205640d4811117a6056466081af09ce32fc04b80111972079c66380f9119e330c56d8401082e273c26084bb169a32f490381e2835f05646618cc10eba025c0088adb08be034c083c107080206bc21a41e782b233040888bd3012e004456d8cc309d6041c20081a9886a079c216415999722b6c661809708be04ce23681f0822305649c48cc102222b6c0998b4d012e004466181e9042a05c465e84bd0352273a0f4c1592712330456d80970022330c08381a988023afa0acc8cf02b23c0465c415995b6330c04b8133169a330426089cf0802004475f411195b604cc5a680970022330c9108cc119721d7407c88cf0982273c931844e81f30d9c5b340e78706171204bccc315b6025c22c84611982479c66180e7119e2b6c04b84611982)) (q (ReplayFast.packedGroup 6 0xa9c12c83a102dd06ce3b088f51306057c01191f30366078c5ef42218ec2582c93289831032057c011888723e6078c5ef838f0365078e74f8cef03bb23ec0f1401f80362d64049801f24ca206444381bd00ce33f20decae7047a4dec8d88cef17be067e0dc8520803f0db42f58cfd06ea253c72b8bde8037024c3b08ae7047a05b400f88cf0036339c66e8517110a222c88d89071036053c0b6876115ce08f41908ee318762224b2f83a300da0db40cf80230bd633f44a78cf107d635cc1a0401b803e233c0b680930002006c1c6928119fa3b8c518817117bd006e00f801b119d007e4808092803733bc049801b17be16a42738cfd12320c843de401b8cfe33bc0b680931d8a032c67e84e512324b2c1908ee306da253c992916103e6007c24c801b150a4d5a0b0c759128a0384677410781a61d74083415195622f7c6e48bd68127024c1908cf5027a2b9404b816116ae3b2461e8ccf03ba0ca419186810b5e01b485c8c3902a20db42f586c31a2a32c488180191b7e006c7b741518bf208ec3af83a91572320440885530da605420b0cccf01260584778832119ea04f461c85f9119e2b9404b823b011205dc12c88db235222c438785930d4606f42338de4837b2b9461c8cf50bf2236c3f6884919b6534c1e283fa82ef015c044815d0a661a14a3187310e8209f42c985ad19020db424d416195ca025c11d8cf5027a05840bb8d970b26320461c4177812e2b9411d8cf50ebe05841d488190f3a04f40bb806d037905de32a8cf9012e024c1908cf5027a2b949688bdd147630e20b0c36d0bd6345472b8cb082931b3c0d2839702920c0c17e820b2b1d0526367839706b205dc40482fb26fd024e61c822115ca33d404b890b102e22dc4088801235220643ce823b072a04f44e585f901a2222494c88ff11b64b6c01880930b72154c2bb8053022206bc1df814d029205820d7c8db00a6024c01881ae84432b9467a80971216205c45b875f027a4eac61c41fba79643520eec09719ea2b9411a816d02063b2461e81dd0f2e446c8d4881724d20db42f58d15187217e446d82591285077604b8ae519ea04f40dec889187105de11789c4827b06f46858459031a06f40bb846108b2000468587af198a33b409e88cf096633e404b8a2b10de10040ee41bd827a3c4c4674177827a233c22c96c9027a233c0bb809908b21ebc57284b3198a2bac5718097031a28ac5ff8a18834739c420f852305a905de09e88cf08b25b24685413d827a2b740bb8459027a068c570868f28762a5caf584bf0905068e09e817708b20494575868f2d2e0f6c04b95eb23ce2b8c28c851b15621cc410781bc82ef04f422c8d0b0f5e2b940d183d12c7253dc1fa816307ee2b5c2c9806d09a621b40bb41a3827a11640008d0b0f5e33145718ae50346139c0c68a2a834700040d1813d15c219b4347822515ca08843068281110623346b4863b0e320db40fd4281a412025a110c00121ed068e09e868f044a068c22c80010f5e331414390f6834704f422c80010f5e33145718aeb0d9a0a1c570866d0d1e089457281a30df607ee8f8809683471d5c30686091ad20fcc46881fb110e250209ec459027a00043d78cc5027a1ebc685845903460f44a7b82208347025c11d839508c204f46728ced0f5e342c3ab868f08b2063451581a703ba068c5ab8b531d9256fc0a78ba1103203a410541dd800210b20d1cced00021004209886f19f202241ff83f70b4e12dc016413d856207741588281024a117c3ab8459196a025c11d8f2b2d2e00440718f1d078a00b4057863b027a068c0da8bd90c8233aa0d1c4d7164624245ae413d827a068cafa8ce285630a0422f8cd72cc61a3c4d3809716a23c2c25f81b1029e26bc141c63b08c90a06092845f08b20a04670809723ce2f5c14183db19b10a0e00881be850306b40eeccb5199a025c09280bd002211647958bd5037f1904463886e8347333466c8b55035a12fc6714155810a47aa09ec32916a904963b295450346197c32886550cc6147498384590eca488437684690bde4c3c003812504ea0d141358155027a0a6c14a938306421cf40119665037e1c54b168096837f06fc9e58f36837f4f2c81482b31fc904960d1930f0bde1954331851d0eca48843828ee1024a001c376827d1dd61c2414d85891e9e12dc2d993cb24fe41ba0aad69122ce53ac0aa41a3a60e1d9423481a3004a17bcafe829b0c61068e24b95fd260e11a428e8765244217bc1c595811c9618c2079c0011d19001647585f9153203441cd80050f2e1e748d488bb055a185410383010d2a3442002ca99046a0344475832101e6070c036818510ee271c0df808708da0012052c5f901a20e6c05282fe83432c9439e88eb0bf22a64068839b064228ec5c28b611276077433784c30346107488d87eb0baa03c407980b30341077647585f915320e6c5c28b610cde0bfa0dfc46d24ad001629a81bf092600120dfc09901960a047d9400584be1b3c4758751037e1cf45928afd034a2e5c65388eb0bf22a64068839b06420fe47c680070dca03b417a81ad000a04642f281dd0f720d620dfc09911d63c049838b2515fa09e49e58242810f329c47581c308da021c0e18ca70b5a169c0df425f939a2dbc69541bf8376070c106932e810f2a648f3873d01320ffca9b83f500da021c04083c5037e) (q (ReplayFast.packedGroup 6 0x2da2016d2cb11ce38e44fe8167068100a6007801915b2025c00fc00f1d8a2bac00d813d01260dc4965960b050e05c470d4019919e003c00c8a97003604f40498901012d006600d800f027a024c0b6809715ba36cc741824106420894483400f8032025c049801b0eba04f4000803d01f2233c0078059003d003e1c780cb2ca2149c8858a2500c2003a00fc03d0052006c09e8093003e30cc61b8bb908ce139c5f0401f803604f404b80930002006401e80f9119e2404376802d003e00c45918bd702360a4200fc4e7003d00b600d813d012e024c0008019007a03e4467890100522d5466c808908ce108c1fb83ff02c2001c016403d803200f403388ce807b00a400c8097003604f4049890118622d3c4dc8ccd035202445ea40298032025c00d809300020e344678029007a33249679273082251d423e85010e0a3ec201ec029003200041c688cf0dda025c049801b027a10e401e846f015e10cc618840106164bca014c01900020e3446780970126006c3ae813d0052016601e80af086a10046e48849139e293440c86a3121500f6069875d2022043c3518a7880530064070801b027a025c0498001071a233c48086ed072a08f43ae8c3316a226fc2fc80d10a1e2f5c00f80291f6249a4b309491254a096c40c88110aa615dc35181cd0416200494c8a6700b20442014cc3301a2006c09e8097012624045a8801900020db40ed92fb021e4acc25d8cd6803f08f43ae91bf29aa007c95588e710fe2214443815706de0c948d488b701d1006604b8093003604f40008019255e30fc4ee8029020206a401e8cf3099e041c67040298052006c049809700324abc61f80f7042a00f600d8093012e006495784e719e630fc18581c70eba04f400084cf19c24bcc2009271086a0e7c2a440298036024c04b8019255e30fc4ee813d16ba24040f388cf005206a40c1867f19e600cea9088fb26ba0f5c1a040198066093400c4033812e024c11e801b0eba04f45dc8be30436597c485839f014a1bfc10e93ab24e222ec42481508033006401e8033177100f600d80971216205c45b88190f3a04f4049875d2532086c4018889275623fc1098b5c8067025c00d813d0126239c4838c3f166a139448084bd186e023c4674019812e024c00d8321006617c42fb85f9186634fc61f8bb9166a0c8c6158681217200f4955836d06e230b400c8487036e07cc06f841b082a576a01ec09309ca30dc0dc929701964b342088485121e13348ac884108ad00ce049801b007a2ee45f18b230066058c0c284bd061e2f64940821c807b039c1b6803c81cf025c049823d00361d7409e92ab1f6249a440c88170f3a22dc30a86a3119e039c10d8889030a2d72073c093187e2cd427284bd186e023e0b88c34807b0c8404b808f1a7e30fc59a8371064630b461580cb03e606dc67886811286442c09f812f2172099c07f9105150a0d04054826f0079023e049823d003604f40528321012e039c5a580cb03e63844191910b1cbe16bc047815d1951039e19080970126006c09e80010196039c9e095c91c2212e42e7935681cf032c0f9813f064255c4939843501ce520c20084192a2e266413f94a504ca250c785411b88ce108c0b040cf819e046c1864163803604f4049895d03ce2ee20a8c4010822054208ed1d7000e25ea067d1bf11021ecc11e80cf023a0ed20aec3711939055e2fc887f110a222c8d4911b116e206c46d888911fe184c0fe83aa8063034411f85f911ea140c1958e65021e21fc018855323523a3c8e240a5ad3621fc8d48887111617e492594a30eba535418791c511b600c43f0834d069e0e8c26280a502ea1a5419687fb28d103de0498233003604f4b4d81c7012e4b2c2d4836d0bd62ffc4ee879b132d03a63ae85f911fe39942cb8695098a16d42ef88a3226a448c07482890012035434682ac81d30aac15480d904c5007e2ca85f51a61006e07480f7194a0e64049801f0eb21a3c00d87af1a1611640008cc5031a33bc5ef842302c2339c4c1815702b905861e8816309a60fda0aecae721fa034461d40e981ee32941cc8093003e1d64347801b0f5e342c22c8ae7047a00045ac817309820534662818d19de2f7c4a290fd110603a489540f78126007c3ac868f00361ebc685845915ce08f40008cc5031a58e46778bdf0846339c4c181a7128a222c0ae8b59066e015c07b820882bb2b9c0a783a31875007e04b801f119e17ac67e801b1a1611640b0837502b90586467801f0bd633f400d87af1a16116404980010366499200fc01b1a16007c0b084b3119d058604980970ec20db45738833003e0e14659838f17be025c00d87af1a1611640498001110e1edc0b0850b135610da00fc36d00361ebc685845901262b9c11e800119fa007c0b781b3903233140c68bdf117e33ba0b7c6ef012d007e67e809706da006c3d78d0b08b22b9c049801f09da49946738819110e1edc0c68bdf072213ac48e890d093a49cc677401f8036342c22c801f02bb06345ef401f8126025c1b6801b0f5e342c22c84eb034633748f8401b812e006c5ac8093003e33f42d48bdf02ba499440c8887037905761b6894f036e439a00fc01f00362d64049876115ce08f4000822106da06cc43f8885111646a488d881b07560c84433815d18764b6c44480af00da07ac3a491c915ce30ec06891e304fe) (ReplayFast.packedGroup 6 0x13ac284800118aa0364233810718ad03662308be08167118405940cf95a22b1c06784bd00de2b2a067c45b08c22b2205cc1ad178102ce22e8c78816331bc0e280bc815349942ec8819015e21246018434811f13a404740a5a51e0dd440c88bf198a322a04dc007084e01642e895a6812f06144464005800a068204ac1290331024e04993cb09e1024e7e586fb2796437200bceb3086d00561508015002e04841344013ac52004c9e5843f20c101860008061086d02460008158811f1b3494e858b23a902162fb912480e306943a8846109d6033a037c46703450186497846e80b30bbc007405785da003a02ac2f1001d00f606d89a70dc9007e17a800e8037003c00d8e5d1559006e54e801900362a9454980fd251d006e007803d0036000438584cf11f1006e00f8aad00322a4c54e928f102246a454a801b15363e2413f92ef196a2a8200dc01f155a00645498a9d251e00f45548a950bf2006c7898aaa807b2aa400f8aad0ea22a542fc84c900322a4c482803d154e003c54e873d06ea4a3c9508c81103220442eb85d5109246a44008cb51542037497792f304fe026c7c4883f15361b241e7861f06ad00f600f8aad00322a4c2d48a9c803f049455380010dba2d9c54e8a9f003e3974af58907024639cc47d95210d0e12da00fc12501c21c2a00dc81115521d441e7866d023d0066474800f812e006409e801f0266003a00cc03d001e049467e801917be0dd43aa965f003500f600f800f08da00645ef812519fa00f400d823b102a216c02a8cef01b6233caa2932f07b61cbc1068ce72b0a137a02ac8131186206440787b706ea1d5427481a7266e4a140f085d3118d00f600f800f007a036c467403d803e003c092803d134e2d7201ec03d001e007c008875b0032006c11d805516464a3c2368d03085a2d44200841110de2d5202ac00f134e007a01ec01f001e269c5ac402984760eac40a88cd10b61eac25f814f25225a140da9375135e0154038859507961e8c8ab40198032007e0148cc9001e007c3c688ce8053003c09280230ebe006c09e823b0bee034c0148615117622f43ce881b01e2597c057836d02122e9a014c029169e26e4007812519aa007c011875f003604f401884a12cbd00c606985f70ebe08ec1ca88191022205c3ce8849116e1704221968700de15d42eb85d5250616743648897040e20ac33883cc8053003c00f969d119d007e00d8023027a08ec0078125003e00a466485f701a600c40b6965717aa2e9c94794910a8e22a440c80b301621e7440788490b824a2422194330f0244ec0c784e914a900c600d801f1992034c01185f7137200a4347875f027a08ec1ca8ee1169e242c4cd89c3202a58b427d881510322044038806f0b2e16542ea885b10924a2404a81f7279e20b4365866b0a6100a600781250179007e0078125017a003c728800f0022007c65a8469037e333200fcb4f1372008c3af801b003e597c40b88b7102220048d488190f3a04f40148cad0d9e30c42fc870f2756222495287e711b60f3c2cb85d500de06bc3904029969e008c00d801f027a0d1c618875f2cbe205c45b8811235220643ce93ab11124a940e091c4803f003c092837507662f5200dcadd001e036c007801b00522a5a00dc01f119e2b9c007812515d61d440b68011012e57ac1ca803100362ac45ff83b709d220544088ae3119a0f6c57084bf0cda5a1408a8477214d00c600d88cf001e007c04b836d0902205442d812515d62ac41c884e915c60f6cad68ae0803f006c00f800f0053269c56e401f812e003c0928bff1562233c54b95eb003e2b74236905e803f003c0928aeb076e20643db810312ca05f425f89ff15c20f6c571401b95ba0066780800f801e00c45588019007a003c0188ab1005202bc00d813d01263b145758ac1003e0a1cafd8171012e386cb0586ff1cc9007e00f803d812608fc04b401f8036003c0188ab1158217e47628aeb005202bc09e80932d36492ca5180b910fe17543c591a9226a448c0828097152e007c47391dd06460aac15480d90d1900c604b80930466003c00d813d0b522bac01888cf12022a5c01e92cb11ce0db41b783212b5e2b6436f8ac115ba015c2ab8177027204ac1b48265051636fa01ec00f003604f40498031119e240454b85a915d600a427381db15c6582c112847d02be19cc47d8add091a0f5c25b4031801e024c00d813d0b522bac00085eb071a0db45358ae2805b187c8f64029801e024c0148ab1012e006c09e85a915d600b44678901152e2b74018836d2596582c273822515c6481c0ee4031801e006c09e802d119e025c0498901152e00a45588ac10bf22b742d48aeb072a1d740008031044a00f456b95af125619bc4738811040e139c36392fb141e2b8a01ec089066e286c87f9639264a1a2ca999161010a1b7c67881391f860f640544031801e006c09e802d119e025c0498901152e00a4558823315ba16a4575960b120e0dbc19095af15b2015c0bb808502aa04e41328eb6805b003c0148ab1005a2bac049801b027a16a404b402d801e00a4558801b027a024c00085eb071a025c1b68ae3147a532a014c00f003604f404980191d8a2bac0148e57012e2b641b892cb033e0a1a014c01b001e00647628aeb027a024c0008029036e0e0c678809701961e7c885802d050e05c49c78e1b0916)))) (q (q (ReplayFast.packedGroup 6 0x36c2368f01134e31845de8b37097e24846f284e908be316c2678c56805b006462a4029801e00a401680df067e00644ab8c54805b006407b8c628053317400cc029001e00b4033801901d256cc6354019805200640168031168100a600c800f006600a44748b20805300640198b39003200cc00d80a5024a2d1c94788131186206440787b7102a2334014837504761d7c236808f015100ce092800f2b66595c5df80bd001e56cc5638231014a003caca806d251e20643ce85c1067a11cc04291ef2d2e1cbc234931f18e900a60928019005a2d1464d965717960dd40384019803200a409280a515aa00b464d8c71013256fc11b875f2a8a11b499787310e66340c21b820f042231f422a9179078a06d46434029805a003c00c80f3006500660168031014a00a403395bf1032204c63587b7101e21244618019178e0dd4037808f191101be567800101660292014c237014a1d7c06680b10d9a00a4947837509d2069c4378641103220d496b8a1d080202bc40785d301720654060806f086502e627486cd034e094c26a4029801e00b401488e9179500a606680a52b7e0ca405882370ebe030401480cf003202e45df40cf98ce3c045e140c190221b34052875f072a17dc6818207095211b43368c41019e319a058c0a5019a08dc3af83950182036419495bf102a204440b88cd116e0384058866d036200a4b4284772d0d038600788e91789030605280cd046e00b43af928f102a233407080c11919038611b80cd251e038419488150f5602c425f81b1029e0a0c0c440e1814a00b43af8c6f196a11b46818c7a81b3003c0168bcb13123232067c00f0662555c8b080fd055e0dc496e88d6819b00b45698329014a1d7c1ca892d102a2044409885b119a230c00c8aaf06ea033406c80cf0cda12fc2d095432d0a2b1c03683c50b2611dc04c8b3281b300645578375014a1d7c274886f266e10042e98195158d03360168ad3065254bc40988c3102a2334052875f124e57dc06740c198d211b4054cd03015102c6052875f196a0f6c6338f7f18e501c6092802d014a2b4c5e58c9b00e231ec65a8c8d010b13a408040718ebe597c40b88b7103221243ce823b08be151c2ec94d322d6224c04240678062324a019c0e1192900c607b80e0805b00b42848001019a1a3c0528ac700622efc9578219016219540e887052556139c0604031819a00b42848ec5017a00c42728c6901960242018c0cd005a3b140198e5716720294563846111ce0c8c007819b188100b606680a501b200b4018845f18ca31ac3b3900a806300b40e380a501b2019c066868f18d626443b396570f06402c59c80fd00e2599446b803115e2205a016c0cd001e31ac01680dd867e1d9c0f485ab037608349bc402d814a019c06696c9005a2efa06cc0cd158d033e56583db1599019e03380bd019b16bc41b800e8167133c63b85d924c63722047c4e913fe046404740a5814a03dc64c40a5801e02944748bc8814b03345a18ad1038e02946218323019e324406c8a31016621f2067c0cd014a033c06e83450ece551401140dd819e03345a180a518860c8ca978811029a2b4411d89a3072a0cfc64b802301ba056c64140dd95a20f6c0d68c8b18f2069c37b40cf801e03345a180a518860c8ca978819029a0dd4568823b02062b444b2817d042e313c1bf8eea814b0dd456880cf0002324427580a52595033e0678c9706721a044a98022819f03345a183291346056c64183db02d21a2c25a83091915033606e802281535a5c0548c7516760f6c1948c7318ca06d44ca968481535a5c65a8b3f18d206b40718c7f078a06d2016cac708b203f43aa80cd102e22dc40c884910220dc403785f70a8e1764a698085079e26442ba802c80e331940c58bbe805b175c36789e9005a166a037c46918c900ce07080fd0066318c0388bcd00de0db407c800e80df00cc07e8c6300e22f3464c80e124ca206444380bd12f22d1c07f8c9915aa142400080e1015201bc63e407199322b541b792ab09ce323c6388c9915aa142400080a9099e31f2019c5090002038407e801900662b444d18c5f179202942fe40338e9603f436780cf08c200cc4c68bbd06e601c427591b1166e003c43f8881068620043d988c301de18ec8ea4033a55e041408384e5178a00cc590834309624c7c1158bbf041a214c9858a2c806712f45e18bbf0cfe00ca067cac515662abc27585a90212006c06791f08213116429d8ac6820f0dc4955410588c23c1207cc33f1245038607080f881ff2b5464384bd2ce502ce05984bd190503f607e8c5101ee038462680ff17763c046234101a51e204c4618819101e1edc1ba89ff124e4a7408c858a81ff2b0c62780f718a63114947822f01fa31440708c4d0eae311c2369545265e0264681842d0e66084462484012dca21bc62540fd80ce314c5618c4f01fa313407f8bbb255e311207fc187001d03f606d8c4681671184059806f004503e606f8c9a81ef397400740e981d2038419e963481d3198c070c0df18c6038464c846112022d1c06e80bc81cf103c20b848e81c3003c06f8ad50a1203ca06fc0df15a62b14070801b0652130443e8019155d038606f800f2b662b1a06fc01901b303645e58bbf177a2f24230890116420376ad9800e81b3142400080d918be16a4052c459014a02ca06cd2af08c2) (ReplayFast.packedGroup 6 0x448868001033a09443e588af002a169402285eb0b561a3c00c82a1014e06ec4da80170c2e19147f14015800a09f401f8011221a3f9c12887cd0f0e501412c80190d820fec08681c30bf240644b2803500ea1fa48d487f9102200540b6948d2866242c34d8d52802b070c39e961713e500460078011008a0abc003936304de001400e8125070e005404c8511172e58f402d806a802b049400a851108da09c200ec0072a22001c00093630032005472e8017808e2c9c2d78510802b067412887cb0ffe0bdc0028b9727963bacb1e81532131004601f801505c6004472a800504fa0994133810b008a00741c395810542122c9c780170869007601f801d005a01240618998805b0b8c0088045054204e4016401d85c6004472a83130216011400282472b0237441ae848b045233c48a995b906821acc0e94015800a09f4133803f02160064022804d070e007400895811ba215b400a401d800a09f41898045003a0124061803a80b70614775401da6c600141c3873d024a1b0413e825900b6174c04c8511172e27443dd801d01da2c3202dc2650ada0a84206828f078d0136000804d001e15b4002827d06260994022840d012a0a3c06182a0809b00042b6800504fa099c01f810b008a0134ac080151ba1013612380010ada001413e831304ca00fc022840d078e0274538403f808a007c003800f007e00141d0940507f600140cc801f0cc601349e580bd007a2af2023c005008d00fe022801f000e198c02282bf000a0664026803f0dad01360028b971cc200bc8da8eea808f2fcc55f887b17e1011602282df001d011624b82e1001d00fe9e5803d807240647af817f1e5900ee18a82c8807346ccb10403380663e9201bc039205900ce01f8f9e806300147948f2d1ece09ec7b04005800a003a016ce55150a4432015cfd70d463f4a002c005027600ac016846d01320204002836b078d00b601593cb0132020413a806d020609b413c80052c5209443e38771005a071c09680cb011a25bc7ce8f7b1cce3e82016c279005609d413680990d06020400283c72a6e030c019802d054202ac21a402daa6604c416f82eb052a103c6f1848e805709d4341806700560494002933500be542c136827504f2011c17b81652172080c18b82df05c61a241a9814b04a21f148918141000a4cd402693cb0a2200bc3468fee805709e413a802b2a1610ec0029335005a00c40a08033803209d40368e5d279600ec12f88eb1532271c3ca8b24806311bc000805f04da09d4023816508960c5c16f8427082648a2016c46f00c60174136827504f2129c22a80310d8100ae002804700da4f2c001803b299e00dc0e1808b12b5001613a8004804b435435190de800b09b40028279004a01b4081849708da4f2c001846d07ea0264a9b865304e2095401e4025800a022413c85450f8e1dc400280992c524f2c036810304da006411c80250056000c233802d11d62a644e3862901460924a3385ba805b001413680b51b8e030c05a9533013200ca015c09900da040c0ff8fbf084602d46e340258472006413682790a8a1f2c3ff87cd000a4f2c04c806d0206125c3478edd23ae009422c83ef0fbe0e042d9802d1c02011486f8fd700563e842ed832f00fe3202016c297084e3f6a012c099184e1a3c2a287c70ee21f24453962927960fd400180250e1600ac0f68a45200d00ae869817f1fad009632783c107a610c41c0829714e500760118b5b157250d457c4005800a0074015802d08d209e42a287c522460494036826d004a4f2c01d81c305ee0ee474485111fde24f484540258e3e001600e8005053a0a6c4798473004a00ce4aa9248800b0a541bf829d06da0074015802d08d2116413c812500da09b439e80190066125c170802327962d6c01d80050cca008c24780e7080209cc06480c71a910016475825f0a6a2a643a886cf01920012019c01d08760dfc13c865d006501161688144806700cc02a402d83e209e42a287c51056007492b805700b6011414f80c304da01840168063297e36fc12288f304022e7c08981970f5900b601193cb005a29741134061808a0494093843b297e018c06b8023279602f44ad8c8506ea090a02dc01d2d2e495c13c85450f9a0074092806d00b64f2c01d8a8f077214447308f8f12e2424a02dd6c9003900ce70b8767107a1e92018c00100c210d451a841307010076018846f092e016c019806f00ae007406580c3098e045c089929704f20004b148663279603d448d8fd4803b015c317807d0106000415084ff13ae09e42a287c522760004b14846f2a6e257c04893cb045a1da41b08739003a115c58d842b0b0e21c4256828f07ba03d47ec8f7304463f3a037c03300b6125c13682e123fa019e03693cb038600ea02dc49704f215143e6803108de1164036803300b6015c317809f00ce011421384f50cca08b2033c95f11d24f2c01d80670f5258f202dc033092e09e42a287c5224600c422c826d00da0e241c582e1013e4f2c01d805b00cf57145818a8b04be16a44e3405b9bb24004858805b208500ce32e8496806307c413c83df006219740164031a4ae0bd2016c06d279600dc0fa40299e3a37b200cc019005200c462c83db18b604946318c5f158a003c4748bbd09d200b423681ad17c2117c62b4031803231540148019024a318c62f8ac50132)) (q (ReplayFast.packedGroup 6 0x46a440082ad27020d442bd933a804f00447d28f7b1f0a3e047ce80218d3e061497b401f8f961ffc3e687871f163eac27c8e4d030a3e9c050832c8037008c3068002801b00540088055001a006c9e5800721bd006e01a8015049e1f343c3800d003601dc41387a729fa39047ec401b812e2722006c015001a006c01a824f0f9a1e9c3c381788037025c0bd8964801b003400a8005002201541d0826f27963f5a006c00d002a00142c984590ac2157c0cc80350022093c3e387710f961ffc3e688270f261f143f8805706da53f401e8fd31f7600ac00d852b2d3e3dac97686eb065a182c30380090016013c294823b254602ec15e81491fe100369e5800d002a00140088055074209bc7eb400d806a00542b085730abe0014008824f0f8e1dc43e687930f0e1f143f8805706da007c7ee876d1f7a38847b586a30a565a7c03c8009001a002c027805125da1bac30282bd0c1614a411d93a51fe2271405d4015a796003c0138005002a3d94135900704ee437c01a962904ae1f143e38771067a008414d8297205600a417490e3113e4352014c027002241240028f571eca437c8918261226a396c85f82a3054a0d24a348305060e1fc402980351fb203ec15e852d0a5e188cb5190df000a3d9401a8edb0196109c39e800308ea183c7094021801e009c00280151eca09dc01a962904ae1f2c40687cd0f263e8c01082e505d23d5c0c890e321b6076c3ed86fd217e23c41bd4021804e001400a8f6504ee00d4b1482570f9a3e8c3d3801120923f6407d93d321b500569e580050042003c00a82e5172e0ba446e8f6680434f2c13b8021006a00a400a800f05d2109c17282972042024c7f84029801e0054172803528fe1f2445387cb101a1f1489182e90abe009c190801104d600a446e8f35201243747d280731c8a13c40ed90e104c200b47094029886a1c640088e1d151a02f4014901a804309dc007801505d200440108003006a51fc3e3877105ca009c14b801f093d008613b8003006a51fc3e387710f9a1e4c2af801f028e3e8200ad3cb001e00140108015006200cc79682e7172e00142138f610d7a3d6a019c0110c9100c600a800f000a010ca3f87c9114e000c018827705ce3d8c3068005172e251c7b0403180220084324800e802b4f2c13b80150abe0044018817d00660ef48234033801e0cf400a803102fa006c002804328fe1f343c3855f1a5e02b4027805100a61e84007833d13b6005401080af000a010ca3f87c70ee209ac8048e3705ce3fbc0e5801f079100c60088031002a00848489043052e40940eb90d0802b00c4730800f002209dc7eb8e151f760084002804328fe1f2c40687c50fe2448c89a833d04d600547db8305060e098414b8fb91faa202c2dc83491d9e0a9415186ff13b6073c52583790c4611d2018c29b00434f2c01880051e523cb40088f3d01f600845cb81d5229d00c60198321001e0014021947f0f8a448c89d87cd104e008400882f30c7609dc1358031004200dc0089093208a38cc4654037800a010c4c0947e80670c840078005008651fc3e2912322761f34413802100220bcc31d827704d600c43e5880d1f1e06447cf8e3d0dfe1af41bd88f11f3100c62af80111cc23eec7b98fd700e600fc751803b087e3ee457b8fcd08163f3c2228dec804300c49e5800f05ce09dc0198005008651fc3e287f100223b5482390e12a0a09dc00782e721c20044823826b200a3e84a3f87cd0f26157c19e8027052a092c00c90290e7a00740ef86f5004100ce7eb8aff1ef100c6007803300720b9c002804328fe1f344139217006100ce01c800f06620dfc312833d052a009c125873d003209ac1738005008651fc3e688270f261f143f8801129fa00cc01b827b208a400c0229504806f00dc86e4045803a157c008827b208a409c30e9507060e0c140ef93db054a050c4e2403f84c253f47db4039801e0b9c14a8005008651fc3e688270f92229c01c403b800a010c0f891bd1d463dca01cc00503923d14a7e8fb91bfa3f52016d29906f900861528350803f1834a2e85291ded007606880d5016d005e2fc80748023004400740159fae3edca348f2c8023004416d82dd092d004600780110282011400f80070a8a1f343c38005074200440628017003a0b041328015090e01ec000401d800a010ca0283fb038640649e580392866418200bc0450e3d005600280450022031400f83a1062a199418982c9081a02fc5384011801e00fc008910d008a544401f8011221a011400b801d002a0a7c10280870059005600e8017002a00fc008910d008a011c1638021053200ea010c347000a4e0c7d982a103863c949e58f4f1dd6405c3c88020808f443402289b50a7e3ab4431809928364fda00ec017007e00448868019008a000400e80af005a00147df8a99138e23ac068875d10e900761238001002e005401f8011221a0114150801d058e00ee1468453038600b60ce82510f92229c3e588af279641bc82788d920e10076000910d021601144da8e031d5a05acab183ed086d005e01f8011221a042c52980170ece03743d24017807e00448868a53002a169408e85ab008a16bc13780190002007414b809b002e0b1c1428a730325005e000819d04a21f2c45787cd0f0e01142f5868f000a26d400b8617172e3bac3228ffb21322164854401d807e) (q (ReplayFast.packedGroup 5 0x4e0c00a80012032004400393cb1e7a3d9c7af869f2761002600a8005000240640088f311e7a245c7ac40038006026400a800504fa00442f9800880070054002827d0002004400482cd0f8a1f3489d882700060a4c0028439088a4f247b281ef1e51000e00282cd0f9a209c00093c91eca3ca40018f62801300149c182cd0f9a209c9e48005002a000480c8f5f1eb21df47b140039d46000a000c01500220024000804b00c90006004829f002a001413e8009002202642f98009000a04340008035049e1f1c3b887cd0f261e1c3e2882b27960032000c21f084a0054002829904fa0964000800f00220a7402b801703f2006200bc1370081003601a945b1f423e5c2ac8e22801300540088009001a002e003800a801b003401a8015000a09f4b1482570f961ffc00b80690b1e4f2c0fd906f004a0614452832c802f00d4004962904ae1f1c3b887cd0f0e1f1441580af001a00549e5906f21be42dc711953528aa50cca35953f030217dc06986a080170a6c02c4009801209bc003800d0022005401a819d04ae1f2c3ff93cb20de412480390d50042438a004c00d006a0054008962904ae4f2c0fd87c50f9a1f1c83790491f46437c0c28f6b0d461fc43c387930ee2051c03c80090016013c028859f25da1bac29580eb01760af40d585711176584a006c01d001a0054002801100b20e841378015000a004402c83a1052e007c00c839b002a00149e5801100b20e8412c803528fe1f343c380230be617e400b87eb003600b4836401b80464f2c01a947f0f8e1dc43e687870f8a20ac2af80150036109c8108ff1004e00a437f802b0a71009e84889f12115003600e8011002a016400380050742003400fc3fb002748342c7867b23b5003600e8011002a016400393cb00320e6c00283a104b218ec01a947f0f8e1dc43e687870f8a20ac2af800d0232008c2f985f9002e004c3f687eb0f3a007c0138029005600b68698e4d216900ae305857306b500a62da86f31fe1009e017963d03b2422a00fc0351f2e3e84711953501a20394078401d8536003c1c5800d05d60db414a80192796007c279801d04de00b413780030022001401383fb08ce0a4a013c2590032004405e85f30055007601a947f0f961ffc00a800504fa00a42c9801c803f4f2c01a947f0f8e1dc43e488a70f961ffc3e687870abe00547a780271f3a3e947be944f04de3c0c0c2847b009e007c0f68079274a1baa016c01d205100ae21a90b30802596c23c4029802240b47f290252026008480b401d806a51fc3e68793003a0e6c3e488a70f8a448c89a855f27ae4f6c8b781df04ba1b3c0d285f9224a1d4407588b10812) (ReplayFast.packedGroup 2 0x829f000500060018015000a0004008800d27963d94003800b002a0044002801304f9001e9e58001000a004479e83fb04de001c0048f671ec207943eb400d802a0044002800f04fa17cc006400f80060054008800a801b00540028001203258a412893cb0f8e3d8c7af8f590ee204d2001c0050006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35189 : (runProg 6 (evenMask 217) (s35189,get4 s35189 0) p35189).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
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
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 30] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z739 := (m.upC 14 0 [6, 46] (by decide))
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
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1619 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2466 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [56, 32] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2528 := (m.upC 48 1 [49, 32] (by decide))
  have Z2529 := (m.upC 48 1 [49, 16] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2532 := (m.upC 48 1 [50, 32] (by decide))
  have Z2533 := (m.upC 48 1 [50, 16] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [52, 32] (by decide))
  have Z2536 := (m.upC 48 1 [52, 16] (by decide))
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
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2718 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3084 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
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
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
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
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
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
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z3895 := (m.poolC true [7] [16, 32] 1 0 (by decide))
  have Z3903 := (m.poolC true [13] [16, 32] 1 0 (by decide))
  have Z3915 := (m.poolC true [22] [16, 32] 1 0 (by decide))
  have Z3931 := (m.poolC true [31] [16, 32] 1 0 (by decide))
  have Z3943 := (m.poolC true [38] [16, 32] 1 0 (by decide))
  have Z3959 := (m.poolC true [47] [16, 32] 1 0 (by decide))
  have Z3963 := (m.poolC true [55] [16, 32] 1 0 (by decide))
  have Z3971 := (m.poolC true [61] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 44] [16] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4331 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4359 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4371 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4375 := (m.poolC true [25, 28] [32] 0 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4383 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4391 := (m.poolC true [25, 38] [32] 0 0 (by decide))
  have Z4398 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4407 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4411 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4579 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4587 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4642 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4702 := (m.poolC true [44, 59] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [22, 35, 44] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [33] [30, 46] 0 1 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5983 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6129 := (m.poolC false [9, 33] [30] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6141 := (m.poolC false [9, 39] [30] 0 0 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6251 := (m.poolC false [18, 29] [46] 0 0 (by decide))
  have Z6253 := (m.poolC false [18, 33] [30] 0 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6263 := (m.poolC false [18, 36] [46] 0 0 (by decide))
  have Z6267 := (m.poolC false [18, 39] [46] 0 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6407 := (m.poolC false [24, 29] [46] 0 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [24, 39] [30] 1 0 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6451 := (m.poolC false [27, 29] [46] 0 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6459 := (m.poolC false [27, 34] [46] 0 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6473 := (m.poolC false [27, 43] [30] 0 0 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6475 := (m.poolC false [27, 43] [46] 0 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6479 := (m.poolC false [27, 45] [46] 0 0 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 39] [30] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6549 := (m.poolC false [33, 43] [30] 0 0 (by decide))
  have Z6550 := (m.poolC false [33, 43] [30] 1 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6561 := (m.poolC false [33, 53] [30] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6602 := (m.poolC false [36, 39] [30] 1 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6630 := (m.poolC false [39, 40] [30] 1 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6646 := (m.poolC false [39, 53] [30] 1 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6650 := (m.poolC false [39, 57] [30] 1 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [24, 29, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [24, 29, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h18 h26 h36 h38 h82 h84 h86 h88 h98 h102 h106 h108 h110
  have u18 := posOk (f:=f) (i:=18) ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mpr h18)
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u22 := (R u86 Z1076 86)
  have u24 := (R u88 Z1182 88)
  have u87 := (R u88 (R u86 (R u84 Z1209 84) 86) 88)
  have u96 := (R u88 (R u86 (R u84 Z1219 84) 86) 88)
  have u72 := (R u88 (R u86 (R u84 Z1220 84) 86) 88)
  have u120 := (R u88 (R u86 (R u84 Z1221 84) 86) 88)
  have u42 := (R u106 Z2136 106)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u17 := (R u49 (R u18 (R u1 Z821 1) 18) 49)
  have good : Claims4 f s35189 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3589,(R (R Z7357 u98 98) u108 108),(R u1 Z3 1)⟩,⟨(R u15 Z732 15),(R Z4474 u36 36),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1871,(R Z5149 u36 36),Z1871,Z1871⟩,⟨(R u127 Z2846 127),Z6028,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u84 Z177 84),Z3759,(R Z7673 u108 108),(R u84 Z177 84)⟩,⟨Z1037,Z4716,Z1037,Z1037⟩,⟨(R u106 Z2113 106),(R Z5495 u87 87),(R u106 Z2113 106),(R u106 Z2113 106)⟩,⟨(R u127 Z3051 127),(R Z6455 u98 98),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u1 Z423 1),Z3971,(R u1 Z423 1),(R u1 Z423 1)⟩,⟨Z1350,(R (R Z4857 u72 72) u96 96),Z1350,Z1350⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z5587 u96 96),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3199,Z6631,Z3199,Z3199⟩⟩,⟨⟨Z582,Z4186,Z582,Z582⟩,⟨Z1532,(R Z5008 u96 96),Z1532,Z1532⟩,⟨(R u113 Z2622 113),(R Z5767 u36 36),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3351,(R Z6961 u98 98),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3633,(R Z7445 u98 98),(R u65 Z25 65)⟩,⟨(R u79 Z752 79),(R Z4532 u96 96),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1917,Z5188,Z1917,Z1917⟩,⟨(R u49 Z2929 49),Z6141,(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R u65 Z227 65),Z3800,(R Z7714 u110 110),(R u65 Z227 65)⟩,⟨(R u86 (R Z1127 u82 82) 86),(R Z4743 u72 72),(R u86 (R Z1127 u82 82) 86),(R u86 (R Z1127 u82 82) 86)⟩,⟨Z2198,(R (R Z5511 u26 26) u36 36),Z2198,Z2198⟩,⟨Z3089,(R Z6495 u98 98),Z3089,Z3089⟩⟩,⟨⟨(R (R Z482 u26 26) u42 42),(R Z4036 u72 72),(R (R Z482 u26 26) u42 42),(R (R Z482 u26 26) u42 42)⟩,⟨Z1394,(R Z4906 u87 87),Z1394,Z1394⟩,⟨(R Z2505 u108 108),Z5630,(R Z2505 u108 108),(R Z2505 u108 108)⟩,⟨(R u63 Z3237 63),(R Z6700 u110 110),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u15 Z619 15),(R (R Z4358 u87 87) u120 120),(R u15 Z619 15),(R u15 Z619 15)⟩,⟨Z1619,Z5042,Z1619,Z1619⟩,⟨(R (R Z2673 u20 20) u36 36),Z5823,(R (R Z2673 u20 20) u36 36),(R (R Z2673 u20 20) u36 36)⟩,⟨Z3412,(R Z6998 u98 98),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3670,(R Z7590 u98 98),(R u1 Z44 1)⟩,⟨(R u79 Z785 79),(R (R Z4579 u36 36) u120 120),(R u79 Z785 79),(R u79 Z785 79)⟩,⟨Z2001,(R (R Z5433 u36 36) u87 87),Z2001,Z2001⟩,⟨(R Z2987 u26 26),Z6267,(R Z2987 u26 26),(R Z2987 u26 26)⟩⟩,⟨⟨(R u102 Z282 102),Z3842,(R Z7748 u98 98),(R u102 Z282 102)⟩,⟨Z1264,(R (R (R Z4799 u26 26) u72 72) u87 87),Z1264,Z1264⟩,⟨Z2261,(R (R Z5538 u26 26) u96 96),Z2261,Z2261⟩,⟨(R Z3121 u108 108),(R Z6546 u98 98),(R Z3121 u108 108),(R Z3121 u108 108)⟩⟩,⟨⟨(R u106 Z504 106),Z4092,(R u106 Z504 106),(R u106 Z504 106)⟩,⟨Z1436,(R Z4962 u87 87),Z1436,Z1436⟩,⟨(R u113 Z2532 113),Z5694,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u127 Z3257 127),(R Z6819 u98 98),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u79 Z659 79),(R Z4398 u26 26),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R (R Z1736 u36 36) u42 42),(R Z5094 u87 87),(R (R Z1736 u36 36) u42 42),(R (R Z1736 u36 36) u42 42)⟩,⟨(R u113 Z2727 113),(R Z5857 u120 120),(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3465,(R Z7108 u98 98),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3724,(R Z7643 u98 98),(R u65 Z117 65)⟩,⟨(R (R Z940 u17 17) u20 20),Z4680,(R (R Z940 u17 17) u20 20),(R (R Z940 u17 17) u20 20)⟩,⟨Z2050,(R (R Z5462 u87 87) u96 96),Z2050,Z2050⟩,⟨Z3009,Z6344,Z3009,Z3009⟩⟩,⟨⟨(R u79 Z344 79),Z3878,(R Z7767 u98 98),(R u79 Z344 79)⟩,⟨Z1321,(R (R Z4820 u26 26) u72 72),Z1321,Z1321⟩,⟨(R Z2345 u110 110),(R Z5565 u26 26),(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨(R u127 Z3162 127),(R Z6564 u98 98),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u79 Z550 79),Z4142,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1491,(R Z4980 u96 96),Z1491,Z1491⟩,⟨(R u49 Z2549 49),(R Z5731 u96 96),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨(R u63 Z3274 63),(R (R Z6844 u98 98) u110 110),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨Z695,Z4422,Z695,Z695⟩,⟨Z1811,(R Z5113 u26 26),Z1811,Z1811⟩,⟨(R (R Z2779 u22 22) u38 38),(R Z5991 u98 98),(R (R Z2779 u22 22) u38 38),(R (R Z2779 u22 22) u38 38)⟩,⟨Z3524,(R Z7165 u108 108),Z3524,Z3524⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3596,(R Z7361 u98 98),(R u1 Z8 1)⟩,⟨(R u15 Z739 15),Z4498,(R u15 Z739 15),(R u15 Z739 15)⟩,⟨(R Z1893 u38 38),(R (R Z5154 u36 36) u120 120),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨Z2862,(R Z6064 u98 98),Z2862,Z2862⟩⟩,⟨⟨(R u84 Z187 84),Z3763,(R Z7683 u110 110),(R u84 Z187 84)⟩,⟨(R (R Z1048 u17 17) u22 22),(R Z4724 u120 120),(R (R Z1048 u17 17) u22 22),(R (R Z1048 u17 17) u22 22)⟩,⟨Z2135,(R Z5499 u87 87),Z2135,Z2135⟩,⟨(R u127 Z3062 127),Z6464,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u65 Z437 65),(R Z3978 u72 72),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1357,(R (R Z4864 u36 36) u72 72),Z1357,Z1357⟩,⟨Z2454,(R Z5600 u96 96),Z2454,Z2454⟩,⟨Z3210,Z6650,Z3210,Z3210⟩⟩,⟨⟨Z588,(R Z4322 u87 87),Z588,Z588⟩,⟨(R u86 Z1543 86),(R Z5013 u36 36),(R u86 Z1543 86),(R u86 Z1543 86)⟩,⟨(R u113 Z2633 113),(R Z5777 u36 36),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3359,(R Z6978 u110 110),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3641,(R Z7450 u98 98),(R u65 Z31 65)⟩,⟨(R u79 Z757 79),(R Z4540 u96 96),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u102 Z1960 102),Z5192,(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨(R u113 Z2940 113),(R Z6156 u110 110),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u65 Z238 65),Z3814,(R Z7726 u108 108),(R u65 Z238 65)⟩,⟨(R Z1151 u24 24),(R (R Z4748 u72 72) u120 120),(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨Z2212,(R Z5520 u26 26),Z2212,Z2212⟩,⟨Z3094,(R Z6516 u108 108),Z3094,Z3094⟩⟩,⟨⟨Z488,(R Z4046 u72 72),Z488,Z488⟩,⟨Z1413,(R Z4910 u96 96),Z1413,Z1413⟩,⟨(R u49 Z2514 49),(R Z5650 u120 120),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u63 Z3242 63),(R Z6721 u98 98),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R u15 Z630 15),(R Z4370 u26 26),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨(R Z1630 u24 24),Z5049,(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨Z2687,Z5827,Z2687,Z2687⟩,⟨Z3420,(R Z7018 u110 110),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3686,(R Z7595 u98 98),(R u65 Z66 65)⟩,⟨(R u113 (R u65 Z853 65) 113),(R Z4587 u36 36),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z2010,(R Z5446 u87 87),Z2010,Z2010⟩,⟨(R (R Z2991 u26 26) u42 42),Z6284,(R (R Z2991 u26 26) u42 42),(R (R Z2991 u26 26) u42 42)⟩⟩,⟨⟨(R u102 (R u86 Z292 86) 102),Z3854,(R Z7752 u98 98),(R u102 (R u86 Z292 86) 102)⟩,⟨Z1273,(R (R Z4805 u72 72) u87 87),Z1273,Z1273⟩,⟨Z2295,(R (R Z5543 u26 26) u36 36),Z2295,Z2295⟩,⟨(R u63 Z3125 63),(R (R Z6550 u98 98) u108 108),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u15 Z513 15),Z4106,(R u15 Z513 15),(R u15 Z513 15)⟩,⟨Z1452,(R Z4966 u26 26),Z1452,Z1452⟩,⟨(R u113 Z2536 113),(R (R Z5709 u36 36) u96 96),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨(R u127 Z3261 127),Z6827,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨Z676,(R Z4406 u26 26),Z676,Z676⟩,⟨(R Z1787 u36 36),(R (R Z5099 u87 87) u120 120),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u113 Z2739 113),(R Z5867 u120 120),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3491,Z7121,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3730,(R (R Z7647 u98 98) u108 108),(R u65 Z130 65)⟩,⟨(R Z969 u87 87),Z4690,(R Z969 u87 87),(R Z969 u87 87)⟩,⟨(R u102 Z2058 102),(R (R Z5468 u36 36) u87 87),(R u102 Z2058 102),(R u102 Z2058 102)⟩,⟨Z3018,(R Z6411 u98 98),Z3018,Z3018⟩⟩,⟨⟨Z360,Z3882,(R Z7789 u108 108),Z360⟩,⟨Z1330,(R (R Z4824 u26 26) u72 72),Z1330,Z1330⟩,⟨Z2358,(R Z5575 u26 26),Z2358,Z2358⟩,⟨(R u127 Z3166 127),Z6570,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u79 Z557 79),(R Z4152 u36 36),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1497,Z4987,Z1497,Z1497⟩,⟨(R u113 Z2569 113),(R Z5742 u96 96),(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨(R (R Z3316 u96 96) u120 120),(R Z6864 u108 108),(R (R Z3316 u96 96) u120 120),(R (R Z3316 u96 96) u120 120)⟩⟩,⟨⟨Z709,(R Z4432 u36 36),Z709,Z709⟩,⟨Z1815,(R Z5117 u36 36),Z1815,Z1815⟩,⟨(R u102 Z2796 102),Z5996,(R u102 Z2796 102),(R u102 Z2796 102)⟩,⟨Z3539,Z7332,Z3539,Z3539⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3614,Z7412,(R u1 Z16 1)⟩,⟨(R u79 Z744 79),Z4506,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u102 Z1899 102),Z5167,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R Z2881 u24 24),Z6100,(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨(R u1 Z199 1),Z3769,(R (R Z7692 u98 98) u108 108),(R u1 Z199 1)⟩,⟨Z1069,Z4732,Z1069,Z1069⟩,⟨(R (R (R u106 Z2185 106) u108 108) u110 110),(R (R Z5503 u87 87) u120 120),(R (R (R u106 Z2185 106) u108 108) u110 110),(R (R (R u106 Z2185 106) u108 108) u110 110)⟩,⟨Z3075,(R Z6473 u108 108),Z3075,Z3075⟩⟩,⟨⟨(R u65 Z447 65),(R Z4002 u72 72),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1369,(R Z4879 u72 72),Z1369,Z1369⟩,⟨Z2475,(R Z5606 u96 96),Z2475,Z2475⟩,⟨(R Z3224 u110 110),Z6670,(R Z3224 u110 110),(R Z3224 u110 110)⟩⟩,⟨⟨Z605,(R (R Z4331 u36 36) u87 87),Z605,Z605⟩,⟨(R Z1549 u96 96),(R (R Z5018 u36 36) u120 120),(R Z1549 u96 96),(R Z1549 u96 96)⟩,⟨Z2645,(R Z5781 u36 36),Z2645,Z2645⟩,⟨Z3376,Z6985,Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3647,Z7567,(R u1 Z36 1)⟩,⟨(R u15 Z761 15),(R Z4548 u96 96),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u102 (R Z1973 u98 98) 102),(R (R (R Z5421 u26 26) u36 36) u87 87),(R u102 (R Z1973 u98 98) 102),(R u102 (R Z1973 u98 98) 102)⟩,⟨(R u113 Z2952 113),Z6244,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z249,Z3826,(R (R Z7736 u98 98) u108 108),Z249⟩,⟨Z1247,(R (R Z4754 u26 26) u72 72),Z1247,Z1247⟩,⟨(R Z2236 u108 108),(R Z5528 u26 26),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3099,(R Z6536 u98 98),Z3099,Z3099⟩⟩,⟨⟨(R u106 Z495 106),(R Z4068 u26 26),(R u106 Z495 106),(R u106 Z495 106)⟩,⟨(R u84 Z1422 84),Z4919,(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R u49 (R Z2524 u17 17) 49),(R Z5659 u96 96),(R u49 (R Z2524 u17 17) 49),(R u49 (R Z2524 u17 17) 49)⟩,⟨(R u127 Z3249 127),(R Z6769 u98 98),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z643,(R (R Z4378 u26 26) u96 96),Z643,Z643⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5053,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R Z2694 u120 120),Z5831,(R Z2694 u120 120),(R Z2694 u120 120)⟩,⟨Z3451,(R Z7032 u110 110),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3697,Z7634,(R u1 Z90 1)⟩,⟨(R (R (R (R u18 (R Z886 u17 17) 18) u20 20) u22 22) u26 26),Z4636,(R (R (R (R u18 (R Z886 u17 17) 18) u20 20) u22 22) u26 26),(R (R (R (R u18 (R Z886 u17 17) 18) u20 20) u22 22) u26 26)⟩,⟨Z2025,(R Z5452 u87 87),Z2025,Z2025⟩,⟨(R u106 Z2997 106),(R Z6312 u98 98),(R u106 Z2997 106),(R u106 Z2997 106)⟩⟩,⟨⟨(R u15 Z308 15),Z3863,(R (R (R Z7759 u98 98) u108 108) u110 110),(R u15 Z308 15)⟩,⟨Z1283,(R (R (R Z4810 u72 72) u87 87) u120 120),Z1283,Z1283⟩,⟨Z2304,(R (R (R Z5548 u26 26) u36 36) u120 120),Z2304,Z2304⟩,⟨(R u63 Z3136 63),(R (R Z6555 u98 98) u110 110),(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨(R u15 Z524 15),Z4114,(R u15 Z524 15),(R u15 Z524 15)⟩,⟨Z1464,(R Z4971 u26 26),Z1464,Z1464⟩,⟨Z2541,(R (R (R Z5714 u36 36) u96 96) u120 120),Z2541,Z2541⟩,⟨(R u63 Z3266 63),Z6833,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨Z682,(R (R Z4411 u26 26) u120 120),Z682,Z682⟩,⟨Z1796,(R Z5103 u26 26),Z1796,Z1796⟩,⟨Z2750,(R Z5914 u98 98),Z2750,Z2750⟩,⟨Z3498,(R Z7130 u98 98),Z3498,Z3498⟩⟩⟩,⟨⟨⟨Z152,Z3739,(R Z7651 u98 98),Z152⟩,⟨(R u84 Z1004 84),(R Z4698 u120 120),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z2083,(R (R Z5472 u36 36) u87 87),Z2083,Z2083⟩,⟨(R u63 Z3030 63),Z6422,(R u63 Z3030 63),(R u63 Z3030 63)⟩⟩,⟨⟨(R Z377 u24 24),Z3886,(R Z7826 u108 108),(R Z377 u24 24)⟩,⟨(R Z1338 u82 82),(R Z4836 u72 72),(R Z1338 u82 82),(R Z1338 u82 82)⟩,⟨(R Z2372 u38 38),(R Z5579 u26 26),(R Z2372 u38 38),(R Z2372 u38 38)⟩,⟨Z3185,(R Z6588 u110 110),Z3185,Z3185⟩⟩,⟨⟨Z568,Z4170,Z568,Z568⟩,⟨Z1504,(R Z4991 u96 96),Z1504,Z1504⟩,⟨(R u49 Z2595 49),(R (R Z5750 u96 96) u120 120),(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3320,Z6889,Z3320,Z3320⟩⟩,⟨⟨(R Z721 u110 110),Z4454,(R Z721 u110 110),(R Z721 u110 110)⟩,⟨Z1854,Z5134,Z1854,Z1854⟩,⟨Z2806,Z6007,Z2806,Z2806⟩,⟨Z3553,Z7344,Z3553,Z3553⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3618,(R Z7429 u108 108),(R u65 Z21 65)⟩,⟨(R u79 Z748 79),(R (R Z4516 u36 36) u96 96),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u102 Z1906 102),Z5178,(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R u49 Z2914 49),(R Z6131 u98 98),(R u49 Z2914 49),(R u49 Z2914 49)⟩⟩,⟨⟨(R u1 Z212 1),Z3794,(R Z7696 u98 98),(R u1 Z212 1)⟩,⟨(R u88 (R u86 Z1106 86) 88),(R Z4738 u72 72),(R u88 (R u86 Z1106 86) 88),(R u88 (R u86 Z1106 86) 88)⟩,⟨Z2189,(R (R Z5507 u87 87) u120 120),Z2189,Z2189⟩,⟨Z3084,(R Z6479 u110 110),Z3084,Z3084⟩⟩,⟨⟨Z459,(R Z4018 u72 72),Z459,Z459⟩,⟨Z1389,(R Z4893 u72 72),Z1389,Z1389⟩,⟨(R (R Z2501 u108 108) u110 110),(R Z5615 u36 36),(R (R Z2501 u108 108) u110 110),(R (R Z2501 u108 108) u110 110)⟩,⟨(R Z3228 u110 110),(R Z6683 u108 108),(R Z3228 u110 110),(R Z3228 u110 110)⟩⟩,⟨⟨(R Z615 u108 108),(R Z4346 u87 87),(R Z615 u108 108),(R Z615 u108 108)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5031,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R Z2669 u20 20),(R Z5785 u36 36),(R Z2669 u20 20),(R Z2669 u20 20)⟩,⟨Z3394,(R Z6993 u98 98),Z3394,Z3394⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3663,Z7580,(R u1 Z40 1)⟩,⟨(R u15 Z765 15),(R Z4570 u36 36),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1977,(R (R Z5427 u26 26) u87 87),Z1977,Z1977⟩,⟨(R u113 Z2958 113),(R Z6254 u98 98),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R (R Z271 u22 22) u38 38),Z3830,(R Z7740 u98 98),(R (R Z271 u22 22) u38 38)⟩,⟨(R (R Z1257 u17 17) u26 26),(R Z4760 u72 72),(R (R Z1257 u17 17) u26 26),(R (R Z1257 u17 17) u26 26)⟩,⟨Z2241,(R (R (R Z5532 u26 26) u36 36) u96 96),Z2241,Z2241⟩,⟨Z3112,(R Z6541 u98 98),Z3112,Z3112⟩⟩,⟨⟨(R u106 Z500 106),(R Z4078 u96 96),(R u106 Z500 106),(R u106 Z500 106)⟩,⟨(R u84 Z1429 84),(R (R Z4956 u36 36) u87 87),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R u113 Z2528 113),(R (R Z5669 u36 36) u120 120),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u127 Z3253 127),Z6806,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u79 Z648 79),(R (R Z4383 u26 26) u36 36),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5088 u26 26) u87 87),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2707 49),Z5853,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3458,(R Z7072 u98 98),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3716,(R Z7639 u110 110),(R u1 Z102 1)⟩,⟨Z917,Z4646,Z917,Z917⟩,⟨Z2030,(R (R Z5458 u87 87) u96 96),Z2030,Z2030⟩,⟨(R u106 Z3005 106),Z6323,(R u106 Z3005 106),(R u106 Z3005 106)⟩⟩,⟨⟨(R u15 Z317 15),Z3873,(R (R Z7763 u98 98) u110 110),(R u15 Z317 15)⟩,⟨Z1315,(R (R Z4814 u26 26) u72 72),Z1315,Z1315⟩,⟨Z2339,(R Z5561 u26 26),Z2339,Z2339⟩,⟨(R u127 Z3151 127),(R Z6560 u98 98),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u79 Z539 79),(R Z4130 u87 87),(R u79 Z539 79),(R u79 Z539 79)⟩,⟨Z1471,(R (R Z4976 u26 26) u120 120),Z1471,Z1471⟩,⟨(R u49 (R u18 Z2545 18) 49),(R Z5727 u96 96),(R u49 (R u18 Z2545 18) 49),(R u49 (R u18 Z2545 18) 49)⟩,⟨(R u63 Z3270 63),(R Z6839 u98 98),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨Z690,(R Z4416 u26 26),Z690,Z690⟩,⟨Z1800,(R Z5109 u26 26),Z1800,Z1800⟩,⟨(R Z2775 u22 22),Z5968,(R Z2775 u22 22),(R Z2775 u22 22)⟩,⟨Z3505,(R Z7135 u98 98),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R (R Z166 u20 20) u36 36),Z3747,(R Z7662 u108 108),(R (R Z166 u20 20) u36 36)⟩,⟨(R u88 (R u84 Z1015 84) 88),Z4708,(R u88 (R u84 Z1015 84) 88),(R u88 (R u84 Z1015 84) 88)⟩,⟨(R Z2107 u42 42),(R (R Z5485 u87 87) u120 120),(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R u63 Z3037 63),(R Z6436 u110 110),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u1 Z411 1),(R Z3931 u96 96),(R Z7846 u108 108),(R u1 Z411 1)⟩,⟨Z1343,(R (R (R Z4849 u36 36) u72 72) u96 96),Z1343,Z1343⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z5583 u26 26),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3194,Z6603,Z3194,Z3194⟩⟩,⟨⟨Z577,(R Z4178 u120 120),Z577,Z577⟩,⟨(R (R Z1522 u22 22) u26 26),(R (R Z5002 u36 36) u96 96),(R (R Z1522 u22 22) u26 26),(R (R Z1522 u22 22) u26 26)⟩,⟨(R u49 Z2608 49),(R Z5763 u36 36),(R u49 Z2608 49),(R u49 Z2608 49)⟩,⟨Z3325,Z6898,Z3325,Z3325⟩⟩,⟨⟨(R u15 Z728 15),Z4464,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R Z1867 u98 98),(R Z5140 u96 96),(R Z1867 u98 98),(R Z1867 u98 98)⟩,⟨(R u63 Z2815 63),Z6018,(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3575,Z7351,Z3575,Z3575⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3591,(R (R Z7358 u98 98) u110 110),(R u1 Z4 1)⟩,⟨(R u15 Z734 15),Z4482,(R u15 Z734 15),(R u15 Z734 15)⟩,⟨Z1885,(R Z5151 u36 36),Z1885,Z1885⟩,⟨(R u127 Z2849 127),Z6056,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u84 Z181 84),Z3760,(R (R Z7678 u108 108) u110 110),(R u84 Z181 84)⟩,⟨Z1038,Z4718,Z1038,Z1038⟩,⟨(R u106 Z2115 106),(R (R Z5496 u87 87) u120 120),(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨(R u127 Z3056 127),(R Z6456 u98 98),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u1 Z424 1),(R Z3974 u72 72),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1351,(R (R Z4858 u72 72) u96 96),Z1351,Z1351⟩,⟨(R u127 (R u79 Z2443 79) 127),Z5596,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3200,(R Z6639 u110 110),Z3200,Z3200⟩⟩,⟨⟨Z583,Z4188,Z583,Z583⟩,⟨(R u86 Z1534 86),(R (R Z5009 u96 96) u120 120),(R u86 Z1534 86),(R u86 Z1534 86)⟩,⟨(R u113 Z2623 113),(R Z5774 u36 36),(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3352,Z6971,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3635,(R Z7446 u98 98),(R u65 Z26 65)⟩,⟨(R u79 Z753 79),(R Z4534 u96 96),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1923,Z5189,Z1923,Z1923⟩,⟨(R u49 Z2930 49),Z6142,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3810,Z7715,(R u65 Z232 65)⟩,⟨Z1141,(R Z4745 u72 72),Z1141,Z1141⟩,⟨Z2203,(R Z5517 u26 26),Z2203,Z2203⟩,⟨Z3091,(R Z6496 u98 98),Z3091,Z3091⟩⟩,⟨⟨(R (R Z483 u26 26) u42 42),(R (R Z4038 u72 72) u120 120),(R (R Z483 u26 26) u42 42),(R (R Z483 u26 26) u42 42)⟩,⟨Z1400,(R Z4907 u26 26),Z1400,Z1400⟩,⟨(R u49 Z2509 49),Z5645,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u63 Z3238 63),Z6703,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u15 Z620 15),(R (R Z4359 u87 87) u120 120),(R u15 Z620 15),(R u15 Z620 15)⟩,⟨(R Z1627 u24 24),(R Z5044 u120 120),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨Z2681,Z5824,Z2681,Z2681⟩,⟨Z3413,(R Z6999 u98 98),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z45 1) 18),Z3680,(R (R Z7592 u98 98) u108 108),(R u18 (R u1 Z45 1) 18)⟩,⟨(R u79 Z788 79),(R (R Z4580 u36 36) u120 120),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z2002,(R (R Z5440 u87 87) u120 120),Z2002,Z2002⟩,⟨(R (R Z2988 u26 26) u42 42),Z6272,(R (R Z2988 u26 26) u42 42),(R (R Z2988 u26 26) u42 42)⟩⟩,⟨⟨(R u102 (R u86 Z283 86) 102),Z3847,(R (R Z7749 u98 98) u108 108),(R u102 (R u86 Z283 86) 102)⟩,⟨Z1265,(R (R Z4801 u72 72) u87 87),Z1265,Z1265⟩,⟨(R (R Z2263 u36 36) u42 42),(R (R (R Z5539 u26 26) u96 96) u120 120),(R (R Z2263 u36 36) u42 42),(R (R Z2263 u36 36) u42 42)⟩,⟨(R Z3122 u108 108),(R Z6547 u98 98),(R Z3122 u108 108),(R Z3122 u108 108)⟩⟩,⟨⟨(R u106 Z505 106),Z4098,(R u106 Z505 106),(R u106 Z505 106)⟩,⟨(R u84 Z1440 84),(R (R Z4963 u87 87) u120 120),(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨(R u113 Z2533 113),Z5704,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u127 Z3258 127),Z6821,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u79 Z660 79),(R Z4400 u26 26),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R (R Z1737 u38 38) u42 42),(R Z5096 u87 87),(R (R Z1737 u38 38) u42 42),(R (R Z1737 u38 38) u42 42)⟩,⟨(R u113 Z2731 113),Z5859,(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3467,Z7111,Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3726,(R Z7644 u98 98),(R u65 Z118 65)⟩,⟨(R (R Z941 u17 17) u20 20),(R Z4682 u120 120),(R (R Z941 u17 17) u20 20),(R (R Z941 u17 17) u20 20)⟩,⟨(R (R Z2051 u36 36) u38 38),(R (R Z5463 u87 87) u96 96),(R (R Z2051 u36 36) u38 38),(R (R Z2051 u36 36) u38 38)⟩,⟨(R u106 Z3010 106),Z6404,(R u106 Z3010 106),(R u106 Z3010 106)⟩⟩,⟨⟨(R (R Z349 u72 72) u87 87),Z3879,(R Z7768 u98 98),(R (R Z349 u72 72) u87 87)⟩,⟨Z1324,(R (R Z4821 u26 26) u72 72),Z1324,Z1324⟩,⟨Z2347,(R Z5572 u26 26),Z2347,Z2347⟩,⟨(R u127 Z3163 127),(R Z6566 u98 98),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u79 Z551 79),(R Z4146 u96 96),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1494,(R Z4981 u36 36),Z1494,Z1494⟩,⟨(R u49 (R u18 Z2550 18) 49),(R Z5738 u96 96),(R u49 (R u18 Z2550 18) 49),(R u49 (R u18 Z2550 18) 49)⟩,⟨(R u127 Z3291 127),(R Z6845 u98 98),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨Z696,(R Z4426 u96 96),Z696,Z696⟩,⟨Z1812,(R Z5114 u26 26),Z1812,Z1812⟩,⟨(R u102 Z2787 102),(R Z5992 u98 98),(R u102 Z2787 102),(R u102 Z2787 102)⟩,⟨Z3525,Z7296,Z3525,Z3525⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3598,Z7363,(R u1 Z9 1)⟩,⟨(R u15 Z741 15),Z4500,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R Z1894 u38 38),(R Z5155 u36 36),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨Z2870,Z6075,Z2870,Z2870⟩⟩,⟨⟨(R Z189 u72 72),Z3764,(R Z7688 u98 98),(R Z189 u72 72)⟩,⟨(R u86 Z1057 86),(R Z4726 u120 120),(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨(R u106 Z2172 106),(R (R Z5500 u87 87) u120 120),(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨(R u127 Z3063 127),Z6466,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z3990 u72 72) u87 87),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1361,(R (R (R Z4865 u36 36) u72 72) u120 120),Z1361,Z1361⟩,⟨Z2465,(R Z5602 u96 96),Z2465,Z2465⟩,⟨Z3214,(R Z6660 u110 110),Z3214,Z3214⟩⟩,⟨⟨Z590,(R (R Z4326 u87 87) u96 96),Z590,Z590⟩,⟨(R u86 Z1544 86),(R Z5015 u36 36),(R u86 Z1544 86),(R u86 Z1544 86)⟩,⟨(R u113 Z2634 113),(R Z5778 u36 36),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3372,Z6979,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3642,(R Z7451 u98 98),(R u65 Z32 65)⟩,⟨Z758,(R (R Z4542 u96 96) u120 120),Z758,Z758⟩,⟨(R u102 Z1966 102),(R (R Z5418 u26 26) u87 87),(R u102 Z1966 102),(R u102 Z1966 102)⟩,⟨(R u113 Z2943 113),Z6159,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3816,(R Z7728 u110 110),(R u65 Z239 65)⟩,⟨(R Z1153 u24 24),(R Z4749 u72 72),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2214,(R (R Z5521 u26 26) u96 96),Z2214,Z2214⟩,⟨Z3095,Z6532,Z3095,Z3095⟩⟩,⟨⟨(R u106 Z489 106),(R Z4048 u72 72),(R u106 Z489 106),(R u106 Z489 106)⟩,⟨(R (R Z1416 u20 20) u26 26),(R Z4911 u36 36),(R (R Z1416 u20 20) u26 26),(R (R Z1416 u20 20) u26 26)⟩,⟨(R u49 Z2515 49),Z5652,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u63 Z3244 63),Z6737,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u15 Z631 15),(R Z4371 u26 26),(R u15 Z631 15),(R u15 Z631 15)⟩,⟨(R Z1631 u24 24),Z5050,(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u84 Z2688 84),Z5828,(R u84 Z2688 84),(R u84 Z2688 84)⟩,⟨Z3434,(R Z7028 u108 108),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R (R Z87 u82 82) u98 98),Z3688,(R Z7596 u98 98),(R (R Z87 u82 82) u98 98)⟩,⟨(R u113 (R u65 Z856 65) 113),(R Z4588 u36 36),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z2015,(R Z5449 u87 87),Z2015,Z2015⟩,⟨Z2992,Z6300,Z2992,Z2992⟩⟩,⟨⟨(R u102 (R u86 Z293 86) 102),Z3858,(R Z7753 u98 98),(R u102 (R u86 Z293 86) 102)⟩,⟨Z1274,(R (R Z4807 u72 72) u87 87),Z1274,Z1274⟩,⟨Z2300,(R (R Z5545 u26 26) u36 36),Z2300,Z2300⟩,⟨(R u63 Z3126 63),(R (R Z6551 u98 98) u108 108),(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R u15 Z517 15),Z4108,(R u15 Z517 15),(R u15 Z517 15)⟩,⟨Z1454,(R Z4967 u26 26),Z1454,Z1454⟩,⟨(R u113 Z2537 113),(R (R Z5711 u36 36) u96 96),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u127 Z3263 127),(R Z6829 u98 98),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨Z677,(R Z4407 u26 26),Z677,Z677⟩,⟨(R Z1788 u36 36),(R Z5100 u87 87),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u113 Z2743 113),(R Z5869 u120 120),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3493,(R Z7123 u108 108),Z3493,Z3493⟩⟩⟩,⟨⟨⟨Z139,Z3732,(R (R Z7648 u98 98) u110 110),Z139⟩,⟨(R u88 (R u84 Z1001 84) 88),Z4692,(R u88 (R u84 Z1001 84) 88),(R u88 (R u84 Z1001 84) 88)⟩,⟨Z2061,(R (R Z5469 u36 36) u87 87),Z2061,Z2061⟩,⟨(R u63 Z3019 63),(R Z6412 u98 98),(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨Z364,Z3883,(R Z7818 u108 108),Z364⟩,⟨Z1333,(R (R Z4825 u26 26) u72 72),Z1333,Z1333⟩,⟨Z2364,(R Z5576 u26 26),Z2364,Z2364⟩,⟨Z3175,Z6574,Z3175,Z3175⟩⟩,⟨⟨Z562,Z4158,Z562,Z562⟩,⟨Z1499,(R Z4988 u120 120),Z1499,Z1499⟩,⟨(R u113 Z2572 113),(R (R Z5747 u96 96) u120 120),(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3317,(R Z6865 u110 110),Z3317,Z3317⟩⟩,⟨⟨Z718,Z4438,Z718,Z718⟩,⟨Z1817,Z5123,Z1817,Z1817⟩,⟨(R u86 Z2797 86),Z5999,(R u86 Z2797 86),(R u86 Z2797 86)⟩,⟨Z3540,(R Z7333 u98 98),Z3540,Z3540⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u17 17),Z3615,(R Z7413 u98 98),(R (R u1 Z18 1) u17 17)⟩,⟨(R u79 Z745 79),Z4510,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u102 Z1900 102),Z5168,(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R Z2883 u24 24),Z6128,(R Z2883 u24 24),(R Z2883 u24 24)⟩⟩,⟨⟨(R u1 Z200 1),Z3773,(R (R Z7693 u98 98) u110 110),(R u1 Z200 1)⟩,⟨(R Z1075 u87 87),(R Z4733 u72 72),(R Z1075 u87 87),(R Z1075 u87 87)⟩,⟨(R (R u106 (R Z2186 u98 98) 106) u108 108),(R Z5504 u87 87),(R (R u106 (R Z2186 u98 98) 106) u108 108),(R (R u106 (R Z2186 u98 98) 106) u108 108)⟩,⟨Z3079,(R Z6474 u108 108),Z3079,Z3079⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z4006 u72 72) u96 96),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1381,(R Z4881 u72 72),Z1381,Z1381⟩,⟨Z2477,(R Z5607 u96 96),Z2477,Z2477⟩,⟨Z3225,(R (R Z6675 u108 108) u110 110),Z3225,Z3225⟩⟩,⟨⟨Z612,(R (R Z4332 u36 36) u87 87),Z612,Z612⟩,⟨Z1553,(R Z5019 u36 36),Z1553,Z1553⟩,⟨Z2647,(R Z5782 u36 36),Z2647,Z2647⟩,⟨Z3378,(R Z6987 u108 108),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3649,(R Z7568 u98 98),(R u1 Z37 1)⟩,⟨(R u15 Z762 15),(R Z4550 u96 96),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R (R u102 Z1974 102) u110 110),(R (R Z5423 u26 26) u87 87),(R (R u102 Z1974 102) u110 110),(R (R u102 Z1974 102) u110 110)⟩,⟨(R u113 Z2953 113),Z6248,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z258,Z3827,(R (R Z7737 u98 98) u110 110),Z258⟩,⟨Z1248,(R Z4756 u72 72),Z1248,Z1248⟩,⟨(R Z2237 u108 108),(R (R Z5529 u26 26) u120 120),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3101,(R Z6538 u98 98),Z3101,Z3101⟩⟩,⟨⟨Z497,Z4070,Z497,Z497⟩,⟨Z1423,Z4920,Z1423,Z1423⟩,⟨(R u113 Z2525 113),(R (R Z5660 u96 96) u120 120),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u127 Z3250 127),Z6781,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u79 Z645 79),(R (R Z4379 u26 26) u96 96),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5054 u120 120),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2700,(R Z5832 u120 120),Z2700,Z2700⟩,⟨Z3452,(R Z7033 u110 110),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3699,Z7635,(R u1 Z91 1)⟩,⟨(R (R (R u18 (R Z887 u17 17) 18) u20 20) u22 22),(R Z4638 u120 120),(R (R (R u18 (R Z887 u17 17) 18) u20 20) u22 22),(R (R (R u18 (R Z887 u17 17) 18) u20 20) u22 22)⟩,⟨Z2027,(R Z5453 u87 87),Z2027,Z2027⟩,⟨(R u106 Z3001 106),Z6314,(R u106 Z3001 106),(R u106 Z3001 106)⟩⟩,⟨⟨(R u15 Z309 15),Z3864,(R (R Z7760 u98 98) u108 108),(R u15 Z309 15)⟩,⟨Z1285,(R (R Z4811 u72 72) u87 87),Z1285,Z1285⟩,⟨Z2314,(R (R Z5549 u26 26) u36 36),Z2314,Z2314⟩,⟨(R u63 Z3137 63),(R (R Z6556 u98 98) u110 110),(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R u15 Z525 15),Z4116,(R u15 Z525 15),(R u15 Z525 15)⟩,⟨Z1465,(R Z4973 u26 26),Z1465,Z1465⟩,⟨(R u49 Z2542 49),(R (R Z5715 u36 36) u96 96),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R u63 Z3267 63),(R Z6834 u108 108),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨Z685,(R (R Z4412 u26 26) u120 120),Z685,Z685⟩,⟨Z1797,(R (R Z5104 u26 26) u96 96),Z1797,Z1797⟩,⟨Z2753,(R Z5915 u98 98),Z2753,Z2753⟩,⟨Z3500,(R (R Z7132 u98 98) u108 108),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3742,(R Z7655 u108 108),(R Z162 u20 20)⟩,⟨(R u84 Z1006 84),Z4702,(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨Z2099,(R Z5482 u87 87),Z2099,Z2099⟩,⟨(R u63 Z3031 63),Z6423,(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R Z378 u24 24),(R Z3895 u72 72),(R Z7827 u110 110),(R Z378 u24 24)⟩,⟨(R Z1339 u82 82),(R (R Z4838 u72 72) u96 96),(R Z1339 u82 82),(R Z1339 u82 82)⟩,⟨(R (R Z2373 u38 38) u42 42),(R Z5580 u26 26),(R (R Z2373 u38 38) u42 42),(R (R Z2373 u38 38) u42 42)⟩,⟨Z3186,Z6591,Z3186,Z3186⟩⟩,⟨⟨Z569,Z4172,Z569,Z569⟩,⟨Z1510,(R Z4992 u36 36),Z1510,Z1510⟩,⟨(R u49 Z2596 49),(R (R Z5751 u96 96) u120 120),(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3321,(R Z6891 u98 98),Z3321,Z3321⟩⟩,⟨⟨(R Z722 u110 110),(R Z4458 u120 120),(R Z722 u110 110),(R Z722 u110 110)⟩,⟨Z1863,(R Z5135 u120 120),Z1863,Z1863⟩,⟨(R u63 Z2808 63),Z6008,(R u63 Z2808 63),(R u63 Z2808 63)⟩,⟨Z3555,Z7346,Z3555,Z3555⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3619,(R Z7434 u98 98),(R u65 Z22 65)⟩,⟨(R u79 Z749 79),(R Z4522 u96 96),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u102 Z1907 102),Z5179,(R u102 Z1907 102),(R u102 Z1907 102)⟩,⟨(R u49 Z2920 49),(R Z6132 u98 98),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u1 Z213 1),Z3795,Z7698,(R u1 Z213 1)⟩,⟨(R u88 (R u86 Z1116 86) 88),(R Z4739 u72 72),(R u88 (R u86 Z1116 86) 88),(R u88 (R u86 Z1116 86) 88)⟩,⟨Z2191,(R Z5508 u87 87),Z2191,Z2191⟩,⟨Z3085,Z6487,Z3085,Z3085⟩⟩,⟨⟨Z460,(R Z4026 u72 72),Z460,Z460⟩,⟨Z1390,(R (R Z4898 u72 72) u120 120),Z1390,Z1390⟩,⟨(R (R Z2502 u108 108) u110 110),(R Z5616 u36 36),(R (R Z2502 u108 108) u110 110),(R (R Z2502 u108 108) u110 110)⟩,⟨(R Z3229 u110 110),(R Z6684 u108 108),(R Z3229 u110 110),(R Z3229 u110 110)⟩⟩,⟨⟨(R Z616 u108 108),(R Z4350 u87 87),(R Z616 u108 108),(R Z616 u108 108)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5032,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R (R Z2670 u20 20) u36 36),(R (R Z5786 u36 36) u120 120),(R (R Z2670 u20 20) u36 36),(R (R Z2670 u20 20) u36 36)⟩,⟨Z3395,(R Z6994 u98 98),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z41 1) 18),Z3665,Z7581,(R u18 (R u1 Z41 1) 18)⟩,⟨(R u15 Z766 15),(R Z4574 u36 36),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1978,(R (R (R Z5428 u26 26) u87 87) u120 120),Z1978,Z1978⟩,⟨Z2965,(R Z6255 u98 98),Z2965,Z2965⟩⟩,⟨⟨(R (R Z272 u22 22) u38 38),Z3831,(R Z7741 u98 98),(R (R Z272 u22 22) u38 38)⟩,⟨(R (R Z1259 u17 17) u26 26),(R Z4764 u72 72),(R (R Z1259 u17 17) u26 26),(R (R Z1259 u17 17) u26 26)⟩,⟨Z2248,(R (R Z5534 u26 26) u96 96),Z2248,Z2248⟩,⟨(R Z3118 u108 108),(R Z6542 u98 98),(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨(R u106 Z501 106),(R Z4079 u96 96),(R u106 Z501 106),(R u106 Z501 106)⟩,⟨Z1430,(R Z4958 u87 87),Z1430,Z1430⟩,⟨(R u113 Z2529 113),(R Z5670 u36 36),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u127 Z3254 127),Z6807,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u79 Z656 79),(R (R Z4384 u26 26) u36 36),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R (R (R Z1733 u36 36) u38 38) u42 42),(R Z5090 u87 87),(R (R (R Z1733 u36 36) u38 38) u42 42),(R (R (R Z1733 u36 36) u38 38) u42 42)⟩,⟨(R u49 Z2713 49),(R Z5854 u120 120),(R u49 Z2713 49),(R u49 Z2713 49)⟩,⟨Z3460,(R Z7097 u98 98),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3719,Z7640,(R u1 Z104 1)⟩,⟨Z934,Z4674,Z934,Z934⟩,⟨Z2038,(R (R Z5459 u87 87) u96 96),Z2038,Z2038⟩,⟨Z3006,Z6328,Z3006,Z3006⟩⟩,⟨⟨(R u15 Z318 15),Z3874,(R (R Z7764 u98 98) u110 110),(R u15 Z318 15)⟩,⟨Z1317,(R (R (R Z4815 u26 26) u72 72) u96 96),Z1317,Z1317⟩,⟨(R Z2342 u110 110),(R Z5562 u26 26),(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨(R u127 Z3152 127),(R Z6561 u98 98),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u79 Z543 79),(R Z4134 u26 26),(R u79 Z543 79),(R u79 Z543 79)⟩,⟨Z1478,(R Z4977 u26 26),Z1478,Z1478⟩,⟨(R u49 Z2546 49),(R Z5728 u96 96),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨(R u63 Z3271 63),(R Z6840 u98 98),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨Z691,(R Z4418 u26 26),Z691,Z691⟩,⟨Z1808,(R Z5110 u26 26),Z1808,Z1808⟩,⟨(R (R Z2776 u22 22) u38 38),Z5980,(R (R Z2776 u22 22) u38 38),(R (R Z2776 u22 22) u38 38)⟩,⟨Z3506,(R Z7136 u98 98),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R (R Z167 u20 20) u36 36),Z3749,(R Z7668 u108 108),(R (R Z167 u20 20) u36 36)⟩,⟨(R u84 Z1016 84),(R Z4710 u120 120),(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨(R Z2108 u42 42),(R Z5486 u87 87),(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨(R u127 Z3045 127),Z6442,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u1 Z414 1),Z3943,Z7852,(R u1 Z414 1)⟩,⟨Z1344,(R (R Z4851 u72 72) u96 96),Z1344,Z1344⟩,⟨(R u63 (R u15 Z2417 15) 63),(R (R Z5584 u26 26) u120 120),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3195,(R Z6616 u110 110),Z3195,Z3195⟩⟩,⟨⟨Z579,(R Z4180 u120 120),Z579,Z579⟩,⟨(R (R Z1525 u22 22) u26 26),(R Z5004 u96 96),(R (R Z1525 u22 22) u26 26),(R (R Z1525 u22 22) u26 26)⟩,⟨(R u49 Z2609 49),(R Z5764 u36 36),(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3326,(R Z6922 u98 98),Z3326,Z3326⟩⟩,⟨⟨(R u15 Z729 15),Z4466,(R u15 Z729 15),(R u15 Z729 15)⟩,⟨(R (R Z1868 u98 98) u108 108),(R Z5144 u96 96),(R (R Z1868 u98 98) u108 108),(R (R Z1868 u98 98) u108 108)⟩,⟨(R u63 Z2820 63),Z6019,(R u63 Z2820 63),(R u63 Z2820 63)⟩,⟨Z3581,Z7352,Z3581,Z3581⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3594,(R Z7359 u98 98),(R u1 Z5 1)⟩,⟨(R u15 Z735 15),Z4490,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1886,(R Z5152 u36 36),Z1886,Z1886⟩,⟨(R (R Z2855 u87 87) u120 120),(R Z6062 u98 98),(R (R Z2855 u87 87) u120 120),(R (R Z2855 u87 87) u120 120)⟩⟩,⟨⟨Z182,Z3761,(R Z7679 u108 108),Z182⟩,⟨(R (R Z1044 u17 17) u22 22),Z4720,(R (R Z1044 u17 17) u22 22),(R (R Z1044 u17 17) u22 22)⟩,⟨(R u106 Z2116 106),(R Z5497 u87 87),(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨(R u127 Z3057 127),Z6459,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u1 Z426 1),(R Z3975 u72 72),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1355,(R (R Z4860 u36 36) u72 72),Z1355,Z1355⟩,⟨(R u127 (R u79 Z2446 79) 127),Z5597,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3201,Z6646,Z3201,Z3201⟩⟩,⟨⟨Z585,(R (R Z4314 u26 26) u87 87),Z585,Z585⟩,⟨(R u86 Z1535 86),(R Z5010 u96 96),(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨(R u113 Z2624 113),(R Z5775 u36 36),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3353,(R Z6972 u98 98),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3637,(R (R Z7448 u98 98) u108 108),(R u65 Z28 65)⟩,⟨(R u79 Z754 79),(R Z4536 u96 96),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u102 Z1953 102),(R Z5190 u120 120),(R u102 Z1953 102),(R u102 Z1953 102)⟩,⟨(R u49 Z2932 49),Z6143,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u65 Z233 65),Z3811,(R Z7724 u108 108),(R u65 Z233 65)⟩,⟨Z1142,(R Z4746 u72 72),Z1142,Z1142⟩,⟨Z2204,(R (R Z5518 u26 26) u120 120),Z2204,Z2204⟩,⟨Z3092,Z6507,Z3092,Z3092⟩⟩,⟨⟨(R (R Z484 u26 26) u42 42),(R Z4042 u72 72),(R (R Z484 u26 26) u42 42),(R (R Z484 u26 26) u42 42)⟩,⟨Z1401,Z4908,Z1401,Z1401⟩,⟨(R u49 Z2510 49),(R Z5647 u120 120),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u63 Z3239 63),Z6712,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u15 Z621 15),(R Z4362 u87 87),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R Z1628 u24 24),Z5045,(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u84 Z2682 84),(R Z5825 u120 120),(R u84 Z2682 84),(R u84 Z2682 84)⟩,⟨Z3417,(R Z7000 u98 98),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3683,(R (R Z7593 u98 98) u110 110),(R u65 Z62 65)⟩,⟨(R u79 Z791 79),(R Z4584 u36 36),(R u79 Z791 79),(R u79 Z791 79)⟩,⟨Z2004,(R (R Z5443 u87 87) u96 96),Z2004,Z2004⟩,⟨(R (R Z2989 u26 26) u42 42),(R Z6280 u110 110),(R (R Z2989 u26 26) u42 42),(R (R Z2989 u26 26) u42 42)⟩⟩,⟨⟨(R u86 Z290 86),Z3848,(R (R Z7750 u98 98) u110 110),(R u86 Z290 86)⟩,⟨Z1267,(R (R (R Z4802 u72 72) u87 87) u96 96),Z1267,Z1267⟩,⟨(R (R Z2264 u36 36) u42 42),(R (R Z5540 u26 26) u96 96),(R (R Z2264 u36 36) u42 42),(R (R Z2264 u36 36) u42 42)⟩,⟨(R Z3123 u108 108),(R Z6548 u98 98),(R Z3123 u108 108),(R Z3123 u108 108)⟩⟩,⟨⟨Z506,Z4100,Z506,Z506⟩,⟨(R Z1443 u96 96),(R Z4964 u87 87),(R Z1443 u96 96),(R Z1443 u96 96)⟩,⟨(R u113 Z2534 113),(R Z5706 u120 120),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u127 Z3259 127),Z6822,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨Z669,(R Z4402 u26 26),Z669,Z669⟩,⟨Z1765,(R Z5097 u87 87),Z1765,Z1765⟩,⟨(R u113 Z2732 113),(R Z5860 u120 120),(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3488,(R Z7114 u110 110),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3727,(R Z7645 u98 98),(R u65 Z127 65)⟩,⟨(R u84 Z951 84),Z4686,(R u84 Z951 84),(R u84 Z951 84)⟩,⟨(R (R Z2052 u36 36) u38 38),(R (R Z5465 u36 36) u87 87),(R (R Z2052 u36 36) u38 38),(R (R Z2052 u36 36) u38 38)⟩,⟨(R u106 Z3011 106),Z6407,(R u106 Z3011 106),(R u106 Z3011 106)⟩⟩,⟨⟨Z354,Z3880,(R Z7777 u108 108),Z354⟩,⟨Z1326,(R (R Z4822 u26 26) u72 72),Z1326,Z1326⟩,⟨Z2351,(R Z5573 u26 26),Z2351,Z2351⟩,⟨(R u127 Z3164 127),(R Z6567 u98 98),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u79 Z555 79),(R Z4148 u96 96),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1495,Z4983,Z1495,Z1495⟩,⟨(R u49 (R u18 Z2551 18) 49),(R Z5739 u96 96),(R u49 (R u18 Z2551 18) 49),(R u49 (R u18 Z2551 18) 49)⟩,⟨(R u127 Z3293 127),(R Z6846 u98 98),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨Z697,(R Z4428 u96 96),Z697,Z697⟩,⟨Z1813,Z5115,Z1813,Z1813⟩,⟨(R u86 Z2788 86),Z5994,(R u86 Z2788 86),(R u86 Z2788 86)⟩,⟨Z3536,(R Z7297 u98 98),Z3536,Z3536⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3602,(R Z7378 u108 108),(R u1 Z11 1)⟩,⟨(R u79 Z742 79),(R Z4502 u120 120),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R Z1896 u38 38),(R Z5156 u36 36),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨Z2871,(R Z6084 u108 108),Z2871,Z2871⟩⟩,⟨⟨Z194,Z3765,(R Z7690 u98 98),Z194⟩,⟨(R u86 Z1058 86),(R Z4728 u120 120),(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨(R (R (R u106 (R Z2183 u98 98) 106) u108 108) u110 110),(R Z5501 u87 87),(R (R (R u106 (R Z2183 u98 98) 106) u108 108) u110 110),(R (R (R u106 (R Z2183 u98 98) 106) u108 108) u110 110)⟩,⟨Z3068,Z6467,Z3068,Z3068⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z3994 u26 26) u72 72),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1364,(R (R Z4866 u36 36) u72 72),Z1364,Z1364⟩,⟨Z2466,(R Z5604 u96 96),Z2466,Z2466⟩,⟨Z3216,Z6663,Z3216,Z3216⟩⟩,⟨⟨Z593,(R (R Z4327 u87 87) u96 96),Z593,Z593⟩,⟨Z1545,(R Z5016 u36 36),Z1545,Z1545⟩,⟨(R u113 Z2635 113),(R Z5779 u36 36),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3373,Z6981,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3644,(R Z7452 u98 98),(R u65 Z34 65)⟩,⟨(R u15 Z759 15),(R (R Z4544 u96 96) u120 120),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R (R u102 (R Z1971 u98 98) 102) u110 110),(R (R Z5419 u26 26) u87 87),(R (R u102 (R Z1971 u98 98) 102) u110 110),(R (R u102 (R Z1971 u98 98) 102) u110 110)⟩,⟨(R u113 Z2946 113),Z6162,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨Z244,Z3817,Z7730,Z244⟩,⟨(R Z1154 u24 24),(R Z4750 u72 72),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2229,(R (R Z5522 u26 26) u36 36),Z2229,Z2229⟩,⟨Z3096,(R Z6534 u98 98),Z3096,Z3096⟩⟩,⟨⟨Z491,Z4052,Z491,Z491⟩,⟨(R (R Z1418 u20 20) u26 26),Z4916,(R (R Z1418 u20 20) u26 26),(R (R Z1418 u20 20) u26 26)⟩,⟨(R u49 Z2518 49),(R (R Z5653 u36 36) u96 96),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u63 Z3247 63),(R Z6738 u98 98),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u15 Z632 15),(R Z4374 u26 26),(R u15 Z632 15),(R u15 Z632 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5051 u120 120),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u84 Z2689 84),(R Z5829 u120 120),(R u84 Z2689 84),(R u84 Z2689 84)⟩,⟨Z3437,(R Z7029 u108 108),Z3437,Z3437⟩⟩⟩,⟨⟨⟨Z88,Z3689,(R Z7613 u108 108),Z88⟩,⟨(R u113 (R u65 Z857 65) 113),Z4626,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z2016,(R Z5450 u87 87),Z2016,Z2016⟩,⟨(R u106 Z2994 106),(R Z6310 u98 98),(R u106 Z2994 106),(R u106 Z2994 106)⟩⟩,⟨⟨Z300,Z3860,(R (R Z7754 u98 98) u108 108),Z300⟩,⟨Z1277,(R (R Z4808 u72 72) u87 87),Z1277,Z1277⟩,⟨Z2301,(R (R Z5546 u26 26) u36 36),Z2301,Z2301⟩,⟨(R u63 Z3127 63),(R (R Z6552 u98 98) u108 108),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u15 Z518 15),(R Z4110 u120 120),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1455,(R (R Z4968 u26 26) u96 96),Z1455,Z1455⟩,⟨(R u113 Z2538 113),(R (R Z5712 u36 36) u96 96),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3264,Z6830,Z3264,Z3264⟩⟩,⟨⟨Z680,(R Z4408 u26 26),Z680,Z680⟩,⟨(R Z1789 u36 36),(R Z5101 u87 87),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u113 Z2744 113),(R Z5870 u120 120),(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3495,(R Z7128 u98 98),Z3495,Z3495⟩⟩⟩,⟨⟨⟨Z141,Z3733,(R Z7649 u98 98),Z141⟩,⟨(R u88 (R u84 Z1002 84) 88),Z4694,(R u88 (R u84 Z1002 84) 88),(R u88 (R u84 Z1002 84) 88)⟩,⟨(R u102 Z2067 102),(R (R (R Z5470 u36 36) u87 87) u120 120),(R u102 Z2067 102),(R u102 Z2067 102)⟩,⟨(R u63 Z3024 63),Z6414,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z366,Z3884,(R Z7824 u108 108),Z366⟩,⟨(R Z1335 u82 82),(R (R Z4827 u72 72) u96 96),(R Z1335 u82 82),(R Z1335 u82 82)⟩,⟨(R (R Z2369 u38 38) u42 42),(R Z5577 u26 26),(R (R Z2369 u38 38) u42 42),(R (R Z2369 u38 38) u42 42)⟩,⟨Z3177,(R Z6584 u108 108),Z3177,Z3177⟩⟩,⟨⟨Z565,Z4166,Z565,Z565⟩,⟨Z1500,Z4989,Z1500,Z1500⟩,⟨(R (R Z2593 u82 82) u98 98),(R Z5748 u96 96),(R (R Z2593 u82 82) u98 98),(R (R Z2593 u82 82) u98 98)⟩,⟨Z3318,(R (R Z6874 u108 108) u110 110),Z3318,Z3318⟩⟩,⟨⟨(R Z719 u110 110),Z4446,(R Z719 u110 110),(R Z719 u110 110)⟩,⟨Z1850,Z5125,Z1850,Z1850⟩,⟨(R u102 (R u86 Z2798 86) 102),Z6002,(R u102 (R u86 Z2798 86) 102),(R u102 (R u86 Z2798 86) 102)⟩,⟨Z3542,(R Z7339 u110 110),Z3542,Z3542⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3616,Z7423,(R u65 Z19 65)⟩,⟨(R u79 Z746 79),(R (R Z4514 u36 36) u96 96),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u102 Z1901 102),(R Z5169 u120 120),(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨(R Z2884 u24 24),(R Z6129 u98 98),(R Z2884 u24 24),(R Z2884 u24 24)⟩⟩,⟨⟨(R u1 Z201 1),Z3774,(R Z7694 u98 98),(R u1 Z201 1)⟩,⟨(R u88 (R u86 Z1104 86) 88),(R (R Z4736 u72 72) u87 87),(R u88 (R u86 Z1104 86) 88),(R u88 (R u86 Z1104 86) 88)⟩,⟨(R (R u106 (R Z2187 u98 98) 106) u110 110),(R Z5505 u87 87),(R (R u106 (R Z2187 u98 98) 106) u110 110),(R (R u106 (R Z2187 u98 98) 106) u110 110)⟩,⟨Z3080,(R Z6475 u108 108),Z3080,Z3080⟩⟩,⟨⟨(R u65 Z450 65),(R (R Z4008 u72 72) u96 96),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1382,(R Z4890 u72 72),Z1382,Z1382⟩,⟨Z2478,(R Z5613 u36 36),Z2478,Z2478⟩,⟨(R Z3226 u110 110),(R (R Z6676 u108 108) u110 110),(R Z3226 u110 110),(R Z3226 u110 110)⟩⟩,⟨⟨(R Z613 u108 108),(R Z4338 u87 87),(R Z613 u108 108),(R Z613 u108 108)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5020 u36 36),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨Z2652,(R (R Z5783 u36 36) u120 120),Z2652,Z2652⟩,⟨Z3380,Z6989,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z38 1) 18),Z3651,(R Z7578 u98 98),(R u18 (R u1 Z38 1) 18)⟩,⟨(R u15 Z763 15),(R Z4552 u96 96),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R (R u102 (R Z1975 u98 98) 102) u110 110),(R (R Z5425 u26 26) u87 87),(R (R u102 (R Z1975 u98 98) 102) u110 110),(R (R u102 (R Z1975 u98 98) 102) u110 110)⟩,⟨(R u113 Z2955 113),Z6251,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R Z268 u22 22),Z3828,(R Z7738 u98 98),(R Z268 u22 22)⟩,⟨Z1254,(R (R Z4757 u72 72) u96 96),Z1254,Z1254⟩,⟨(R Z2238 u108 108),(R Z5530 u26 26),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3108,(R Z6539 u98 98),Z3108,Z3108⟩⟩,⟨⟨(R u106 Z498 106),Z4072,(R u106 Z498 106),(R u106 Z498 106)⟩,⟨Z1424,(R (R Z4952 u26 26) u87 87),Z1424,Z1424⟩,⟨(R u113 Z2526 113),(R Z5661 u96 96),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u127 Z3251 127),Z6782,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u79 Z646 79),(R (R Z4380 u26 26) u96 96),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5055 u120 120),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2705 49),Z5833,(R u49 Z2705 49),(R u49 Z2705 49)⟩,⟨Z3455,Z7035,Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3701,Z7637,(R u1 Z92 1)⟩,⟨(R (R (R u18 (R Z888 u17 17) 18) u20 20) u26 26),Z4642,(R (R (R u18 (R Z888 u17 17) 18) u20 20) u26 26),(R (R (R u18 (R Z888 u17 17) 18) u20 20) u26 26)⟩,⟨Z2028,(R (R (R Z5454 u36 36) u87 87) u96 96),Z2028,Z2028⟩,⟨(R u106 Z3003 106),Z6320,(R u106 Z3003 106),(R u106 Z3003 106)⟩⟩,⟨⟨(R u15 Z314 15),Z3866,(R (R Z7761 u98 98) u108 108),(R u15 Z314 15)⟩,⟨Z1286,(R (R Z4812 u72 72) u87 87),Z1286,Z1286⟩,⟨Z2318,(R (R Z5550 u26 26) u36 36),Z2318,Z2318⟩,⟨(R u63 Z3139 63),(R Z6558 u98 98),(R u63 Z3139 63),(R u63 Z3139 63)⟩⟩,⟨⟨(R u15 Z529 15),Z4118,(R u15 Z529 15),(R u15 Z529 15)⟩,⟨Z1467,(R Z4974 u26 26),Z1467,Z1467⟩,⟨(R u49 Z2543 49),(R (R Z5716 u36 36) u96 96),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨(R u63 Z3268 63),(R Z6835 u110 110),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨Z688,(R Z4414 u26 26),Z688,Z688⟩,⟨Z1798,(R (R Z5105 u26 26) u36 36),Z1798,Z1798⟩,⟨Z2755,Z5959,Z2755,Z2755⟩,⟨Z3501,(R (R Z7133 u98 98) u110 110),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z3745,Z7657,(R (R Z164 u20 20) u36 36)⟩,⟨(R u88 (R u84 Z1013 84) 88),Z4704,(R u88 (R u84 Z1013 84) 88),(R u88 (R u84 Z1013 84) 88)⟩,⟨(R Z2104 u42 42),(R Z5483 u87 87),(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨(R u63 Z3035 63),Z6428,(R u63 Z3035 63),(R u63 Z3035 63)⟩⟩,⟨⟨Z406,Z3903,Z7831,Z406⟩,⟨(R Z1340 u82 82),(R (R Z4839 u36 36) u72 72),(R Z1340 u82 82),(R Z1340 u82 82)⟩,⟨(R (R Z2374 u38 38) u42 42),(R (R Z5581 u26 26) u120 120),(R (R Z2374 u38 38) u42 42),(R (R Z2374 u38 38) u42 42)⟩,⟨Z3188,Z6595,Z3188,Z3188⟩⟩,⟨⟨Z573,Z4174,Z573,Z573⟩,⟨Z1516,Z5000,Z1516,Z1516⟩,⟨(R u49 Z2597 49),(R Z5752 u96 96),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3323,Z6894,Z3323,Z3323⟩⟩,⟨⟨(R Z723 u110 110),(R Z4460 u120 120),(R Z723 u110 110),(R Z723 u110 110)⟩,⟨(R (R Z1865 u98 98) u108 108),Z5136,(R (R Z1865 u98 98) u108 108),(R (R Z1865 u98 98) u108 108)⟩,⟨(R u63 Z2811 63),(R Z6012 u108 108),(R u63 Z2811 63),(R u63 Z2811 63)⟩,⟨Z3557,(R Z7348 u108 108),Z3557,Z3557⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3620,Z7437,(R u65 Z23 65)⟩,⟨(R u79 Z750 79),(R Z4524 u96 96),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1911,(R Z5184 u120 120),Z1911,Z1911⟩,⟨(R u49 Z2921 49),Z6136,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3797,(R Z7708 u110 110),(R u65 Z221 65)⟩,⟨(R u88 (R u86 Z1117 86) 88),(R (R Z4740 u72 72) u96 96),(R u88 (R u86 Z1117 86) 88),(R u88 (R u86 Z1117 86) 88)⟩,⟨Z2193,(R Z5509 u26 26),Z2193,Z2193⟩,⟨Z3086,Z6492,Z3086,Z3086⟩⟩,⟨⟨Z470,(R Z4030 u72 72),Z470,Z470⟩,⟨Z1392,(R Z4899 u72 72),Z1392,Z1392⟩,⟨(R (R Z2503 u108 108) u110 110),Z5627,(R (R Z2503 u108 108) u110 110),(R (R Z2503 u108 108) u110 110)⟩,⟨(R u63 Z3233 63),(R Z6688 u108 108),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R Z617 u108 108),(R Z4354 u87 87),(R Z617 u108 108),(R Z617 u108 108)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5033 u120 120),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R (R Z2671 u20 20) u36 36),(R (R Z5787 u36 36) u120 120),(R (R Z2671 u20 20) u36 36),(R (R Z2671 u20 20) u36 36)⟩,⟨Z3397,(R (R Z6996 u98 98) u108 108),Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3666,Z7585,(R u1 Z42 1)⟩,⟨(R u15 Z767 15),(R Z4576 u36 36),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1989,(R (R Z5429 u26 26) u87 87),Z1989,Z1989⟩,⟨Z2966,(R Z6256 u98 98),Z2966,Z2966⟩⟩,⟨⟨(R (R Z273 u22 22) u38 38),Z3832,(R Z7745 u98 98),(R (R Z273 u22 22) u38 38)⟩,⟨(R (R Z1260 u17 17) u26 26),(R (R Z4765 u72 72) u120 120),(R (R Z1260 u17 17) u26 26),(R (R Z1260 u17 17) u26 26)⟩,⟨Z2249,(R (R Z5536 u26 26) u96 96),Z2249,Z2249⟩,⟨Z3119,(R Z6543 u98 98),Z3119,Z3119⟩⟩,⟨⟨Z502,(R Z4080 u96 96),Z502,Z502⟩,⟨(R u84 Z1434 84),(R Z4960 u87 87),(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨(R u113 Z2530 113),(R Z5671 u36 36),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u127 Z3255 127),(R Z6808 u98 98),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u79 Z657 79),(R Z4390 u26 26),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R (R (R Z1734 u36 36) u38 38) u42 42),(R (R Z5091 u87 87) u96 96),(R (R (R Z1734 u36 36) u38 38) u42 42),(R (R (R Z1734 u36 36) u38 38) u42 42)⟩,⟨(R u49 Z2718 49),Z5855,(R u49 Z2718 49),(R u49 Z2718 49)⟩,⟨Z3463,Z7100,Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3721,Z7641,(R u65 Z115 65)⟩,⟨Z935,Z4676,Z935,Z935⟩,⟨Z2039,(R (R Z5460 u87 87) u96 96),Z2039,Z2039⟩,⟨(R u106 Z3007 106),(R Z6332 u108 108),(R u106 Z3007 106),(R u106 Z3007 106)⟩⟩,⟨⟨(R u15 Z320 15),Z3875,(R (R Z7765 u98 98) u110 110),(R u15 Z320 15)⟩,⟨Z1318,(R (R (R Z4816 u26 26) u36 36) u72 72),Z1318,Z1318⟩,⟨(R Z2343 u110 110),(R (R Z5563 u26 26) u120 120),(R Z2343 u110 110),(R Z2343 u110 110)⟩,⟨(R u127 Z3153 127),(R Z6562 u98 98),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u79 Z544 79),(R Z4135 u26 26),(R u79 Z544 79),(R u79 Z544 79)⟩,⟨Z1479,(R Z4978 u26 26),Z1479,Z1479⟩,⟨(R u49 Z2547 49),(R (R Z5729 u96 96) u120 120),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨(R u63 Z3272 63),(R Z6841 u98 98),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨Z692,(R Z4419 u26 26),Z692,Z692⟩,⟨Z1809,(R Z5111 u26 26),Z1809,Z1809⟩,⟨(R (R Z2777 u22 22) u38 38),Z5983,(R (R Z2777 u22 22) u38 38),(R (R Z2777 u22 22) u38 38)⟩,⟨Z3517,(R Z7153 u108 108),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u84 Z175 84),Z3756,Z7670,(R u84 Z175 84)⟩,⟨(R u84 (R Z1020 u82 82) 84),(R Z4712 u120 120),(R u84 (R Z1020 u82 82) 84),(R u84 (R Z1020 u82 82) 84)⟩,⟨(R u106 Z2110 106),(R Z5487 u87 87),(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨(R u127 Z3049 127),Z6451,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u1 Z415 1),Z3959,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1345,(R (R Z4855 u72 72) u96 96),Z1345,Z1345⟩,⟨(R u63 (R u15 Z2420 15) 63),(R (R Z5585 u26 26) u120 120),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3196,Z6623,Z3196,Z3196⟩⟩,⟨⟨Z580,Z4182,Z580,Z580⟩,⟨(R (R Z1526 u22 22) u26 26),(R Z5006 u96 96),(R (R Z1526 u22 22) u26 26),(R (R Z1526 u22 22) u26 26)⟩,⟨(R u49 Z2610 49),(R (R Z5765 u36 36) u120 120),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3327,(R Z6936 u98 98),Z3327,Z3327⟩⟩,⟨⟨(R u15 Z730 15),(R Z4470 u96 96),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R Z1869 u108 108),(R (R Z5145 u96 96) u120 120),(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R u63 Z2824 63),Z6022,(R u63 Z2824 63),(R u63 Z2824 63)⟩,⟨Z3582,(R Z7353 u98 98),Z3582,Z3582⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3595,(R Z7360 u98 98),(R u1 Z7 1)⟩,⟨(R u15 Z737 15),Z4494,(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R Z1892 u38 38),(R Z5153 u36 36),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨Z2860,(R Z6063 u98 98),Z2860,Z2860⟩⟩,⟨⟨(R u84 Z183 84),Z3762,(R Z7680 u108 108),(R u84 Z183 84)⟩,⟨(R (R Z1046 u17 17) u22 22),(R Z4722 u120 120),(R (R Z1046 u17 17) u22 22),(R (R Z1046 u17 17) u22 22)⟩,⟨Z2122,(R Z5498 u87 87),Z2122,Z2122⟩,⟨(R u127 Z3061 127),Z6460,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u65 Z434 65),(R Z3976 u72 72),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1356,(R (R Z4863 u36 36) u72 72),Z1356,Z1356⟩,⟨(R u127 (R u79 Z2447 79) 127),(R (R Z5598 u36 36) u96 96),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3208,Z6647,Z3208,Z3208⟩⟩,⟨⟨Z586,(R Z4318 u87 87),Z586,Z586⟩,⟨Z1536,(R Z5011 u96 96),Z1536,Z1536⟩,⟨(R u113 Z2632 113),(R (R Z5776 u36 36) u120 120),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3357,(R Z6977 u108 108),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3639,(R (R Z7449 u98 98) u110 110),(R u65 Z29 65)⟩,⟨(R u79 Z755 79),(R Z4538 u96 96),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u102 Z1954 102),(R Z5191 u120 120),(R u102 Z1954 102),(R u102 Z1954 102)⟩,⟨Z2935,(R Z6152 u108 108),Z2935,Z2935⟩⟩,⟨⟨(R u65 Z237 65),Z3813,(R Z7725 u108 108),(R u65 Z237 65)⟩,⟨(R Z1150 u24 24),(R Z4747 u72 72),(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨Z2211,(R Z5519 u26 26),Z2211,Z2211⟩,⟨Z3093,Z6512,Z3093,Z3093⟩⟩,⟨⟨(R (R Z485 u26 26) u42 42),(R Z4044 u72 72),(R (R Z485 u26 26) u42 42),(R (R Z485 u26 26) u42 42)⟩,⟨Z1404,Z4909,Z1404,Z1404⟩,⟨(R u49 Z2511 49),Z5648,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u63 Z3241 63),Z6719,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u15 Z622 15),(R Z4366 u87 87),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1629,Z5047,Z1629,Z1629⟩,⟨(R u84 Z2683 84),Z5826,(R u84 Z2683 84),(R u84 Z2683 84)⟩,⟨Z3418,Z7006,Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3684,(R Z7594 u98 98),(R u65 Z63 65)⟩,⟨(R (R Z810 u72 72) u96 96),(R Z4586 u36 36),(R (R Z810 u72 72) u96 96),(R (R Z810 u72 72) u96 96)⟩,⟨Z2009,(R (R Z5444 u36 36) u87 87),Z2009,Z2009⟩,⟨(R (R Z2990 u26 26) u42 42),Z6283,(R (R Z2990 u26 26) u42 42),(R (R Z2990 u26 26) u42 42)⟩⟩,⟨⟨(R u102 Z291 102),Z3849,(R Z7751 u98 98),(R u102 Z291 102)⟩,⟨Z1268,(R (R (R Z4803 u36 36) u72 72) u87 87),Z1268,Z1268⟩,⟨(R Z2267 u36 36),(R (R Z5541 u26 26) u96 96),(R Z2267 u36 36),(R Z2267 u36 36)⟩,⟨Z3124,(R (R Z6549 u98 98) u108 108),Z3124,Z3124⟩⟩,⟨⟨Z512,Z4102,Z512,Z512⟩,⟨Z1447,(R Z4965 u87 87),Z1447,Z1447⟩,⟨(R u113 Z2535 113),Z5707,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u127 Z3260 127),(R Z6825 u110 110),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨Z671,(R Z4404 u26 26),Z671,Z671⟩,⟨(R Z1786 u36 36),(R Z5098 u87 87),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u113 Z2738 113),Z5864,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3489,(R Z7118 u98 98),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3729,(R Z7646 u98 98),(R u65 Z129 65)⟩,⟨(R u84 Z952 84),Z4688,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R u102 Z2057 102),(R (R Z5467 u36 36) u87 87),(R u102 Z2057 102),(R u102 Z2057 102)⟩,⟨Z3013,(R Z6410 u98 98),Z3013,Z3013⟩⟩,⟨⟨Z357,Z3881,(R (R Z7787 u108 108) u110 110),Z357⟩,⟨Z1327,(R (R (R Z4823 u26 26) u72 72) u120 120),Z1327,Z1327⟩,⟨Z2352,(R (R Z5574 u26 26) u120 120),Z2352,Z2352⟩,⟨(R u127 Z3165 127),(R Z6568 u98 98),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u79 Z556 79),(R Z4150 u36 36),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1496,Z4985,Z1496,Z1496⟩,⟨(R u113 Z2568 113),(R Z5741 u96 96),(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨(R u127 Z3296 127),(R Z6847 u98 98),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨Z703,(R Z4430 u36 36),Z703,Z703⟩,⟨Z1814,(R Z5116 u96 96),Z1814,Z1814⟩,⟨(R u102 (R u86 Z2789 86) 102),Z5995,(R u102 (R u86 Z2789 86) 102),(R u102 (R u86 Z2789 86) 102)⟩,⟨Z3538,Z7321,Z3538,Z3538⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3613,(R (R Z7388 u108 108) u110 110),(R u1 Z12 1)⟩,⟨(R u79 Z743 79),(R Z4504 u120 120),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1897,Z5166,Z1897,Z1897⟩,⟨Z2876,Z6092,Z2876,Z2876⟩⟩,⟨⟨(R u1 Z195 1),Z3767,(R Z7691 u98 98),(R u1 Z195 1)⟩,⟨(R u86 Z1059 86),Z4730,(R u86 Z1059 86),(R u86 Z1059 86)⟩,⟨(R (R (R u106 (R Z2184 u98 98) 106) u108 108) u110 110),(R Z5502 u87 87),(R (R (R u106 (R Z2184 u98 98) 106) u108 108) u110 110),(R (R (R u106 (R Z2184 u98 98) 106) u108 108) u110 110)⟩,⟨Z3071,Z6472,Z3071,Z3071⟩⟩,⟨⟨(R u65 Z446 65),(R Z3998 u72 72),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1366,(R (R Z4867 u36 36) u72 72),Z1366,Z1366⟩,⟨Z2467,(R (R Z5605 u96 96) u120 120),Z2467,Z2467⟩,⟨Z3221,Z6667,Z3221,Z3221⟩⟩,⟨⟨Z602,(R (R Z4328 u87 87) u96 96),Z602,Z602⟩,⟨(R u86 Z1546 86),(R Z5017 u36 36),(R u86 Z1546 86),(R u86 Z1546 86)⟩,⟨(R u113 Z2636 113),(R (R Z5780 u36 36) u120 120),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3375,(R Z6982 u98 98),Z3375,Z3375⟩⟩⟩,⟨⟨⟨Z35,Z3645,(R Z7469 u108 108),Z35⟩,⟨(R u15 Z760 15),(R Z4546 u96 96),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R (R u102 (R Z1972 u98 98) 102) u110 110),(R (R (R Z5420 u26 26) u87 87) u96 96),(R (R u102 (R Z1972 u98 98) 102) u110 110),(R (R u102 (R Z1972 u98 98) 102) u110 110)⟩,⟨(R u113 Z2947 113),Z6164,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨Z247,Z3823,Z7731,Z247⟩,⟨Z1235,(R (R Z4753 u72 72) u87 87),Z1235,Z1235⟩,⟨Z2230,(R Z5526 u26 26),Z2230,Z2230⟩,⟨Z3097,(R Z6535 u98 98),Z3097,Z3097⟩⟩,⟨⟨(R u106 Z492 106),(R Z4062 u87 87),(R u106 Z492 106),(R u106 Z492 106)⟩,⟨(R (R Z1420 u20 20) u26 26),Z4917,(R (R Z1420 u20 20) u26 26),(R (R Z1420 u20 20) u26 26)⟩,⟨(R u49 Z2521 49),(R Z5655 u96 96),(R u49 Z2521 49),(R u49 Z2521 49)⟩,⟨(R u127 Z3248 127),Z6741,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u15 Z634 15),(R Z4375 u26 26),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5052,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u84 Z2693 84),Z5830,(R u84 Z2693 84),(R u84 Z2693 84)⟩,⟨Z3445,(R Z7030 u108 108),Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3692,(R Z7633 u98 98),(R u1 Z89 1)⟩,⟨(R (R (R (R u18 (R Z885 u17 17) 18) u20 20) u22 22) u26 26),Z4634,(R (R (R (R u18 (R Z885 u17 17) 18) u20 20) u22 22) u26 26),(R (R (R (R u18 (R Z885 u17 17) 18) u20 20) u22 22) u26 26)⟩,⟨Z2024,(R (R Z5451 u87 87) u120 120),Z2024,Z2024⟩,⟨Z2995,(R Z6311 u98 98),Z2995,Z2995⟩⟩,⟨⟨(R u15 Z305 15),Z3861,(R Z7756 u98 98),(R u15 Z305 15)⟩,⟨Z1282,(R (R Z4809 u72 72) u87 87),Z1282,Z1282⟩,⟨Z2303,(R (R Z5547 u26 26) u36 36),Z2303,Z2303⟩,⟨(R u63 Z3128 63),(R (R Z6554 u98 98) u110 110),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u15 Z519 15),(R Z4112 u120 120),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1456,(R (R Z4969 u26 26) u36 36),Z1456,Z1456⟩,⟨(R u113 Z2540 113),(R (R Z5713 u36 36) u96 96),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨(R u63 Z3265 63),Z6832,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨Z681,(R (R Z4410 u26 26) u120 120),Z681,Z681⟩,⟨Z1791,(R Z5102 u26 26),Z1791,Z1791⟩,⟨(R u113 Z2745 113),(R Z5872 u120 120),(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3496,(R Z7129 u98 98),Z3496,Z3496⟩⟩⟩,⟨⟨⟨Z146,Z3735,(R Z7650 u98 98),Z146⟩,⟨(R u88 (R u84 Z1003 84) 88),Z4696,(R u88 (R u84 Z1003 84) 88),(R u88 (R u84 Z1003 84) 88)⟩,⟨(R (R Z2081 u72 72) u120 120),(R (R Z5471 u36 36) u87 87),(R (R Z2081 u72 72) u120 120),(R (R Z2081 u72 72) u120 120)⟩,⟨(R u63 Z3025 63),Z6416,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R Z374 u24 24),Z3885,(R Z7825 u108 108),(R Z374 u24 24)⟩,⟨(R Z1336 u82 82),(R (R Z4828 u36 36) u72 72),(R Z1336 u82 82),(R Z1336 u82 82)⟩,⟨(R (R Z2370 u38 38) u42 42),(R (R Z5578 u26 26) u120 120),(R (R Z2370 u38 38) u42 42),(R (R Z2370 u38 38) u42 42)⟩,⟨Z3182,(R Z6587 u110 110),Z3182,Z3182⟩⟩,⟨⟨Z567,Z4168,Z567,Z567⟩,⟨Z1503,Z4990,Z1503,Z1503⟩,⟨Z2594,(R Z5749 u96 96),Z2594,Z2594⟩,⟨Z3319,(R Z6876 u108 108),Z3319,Z3319⟩⟩,⟨⟨(R Z720 u110 110),Z4450,(R Z720 u110 110),(R Z720 u110 110)⟩,⟨Z1851,(R Z5128 u36 36),Z1851,Z1851⟩,⟨(R u102 (R u86 Z2799 86) 102),Z6003,(R u102 (R u86 Z2799 86) 102),(R u102 (R u86 Z2799 86) 102)⟩,⟨Z3543,(R Z7343 u98 98),Z3543,Z3543⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3617,(R Z7424 u98 98),(R u65 Z20 65)⟩,⟨(R u79 Z747 79),(R (R Z4515 u36 36) u96 96),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u102 Z1905 102),Z5170,(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨Z2912,(R Z6130 u98 98),Z2912,Z2912⟩⟩,⟨⟨(R u1 Z211 1),Z3793,(R Z7695 u98 98),(R u1 Z211 1)⟩,⟨(R u88 (R u86 Z1105 86) 88),(R (R Z4737 u26 26) u72 72),(R u88 (R u86 Z1105 86) 88),(R u88 (R u86 Z1105 86) 88)⟩,⟨(R (R (R u106 (R Z2188 u98 98) 106) u108 108) u110 110),(R (R Z5506 u87 87) u120 120),(R (R (R u106 (R Z2188 u98 98) 106) u108 108) u110 110),(R (R (R u106 (R Z2188 u98 98) 106) u108 108) u110 110)⟩,⟨Z3082,(R Z6476 u108 108),Z3082,Z3082⟩⟩,⟨⟨(R u65 Z452 65),(R (R Z4010 u36 36) u72 72),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1388,(R Z4892 u72 72),Z1388,Z1388⟩,⟨Z2479,(R (R Z5614 u36 36) u120 120),Z2479,Z2479⟩,⟨(R Z3227 u110 110),(R Z6679 u108 108),(R Z3227 u110 110),(R Z3227 u110 110)⟩⟩,⟨⟨(R Z614 u108 108),(R Z4340 u87 87),(R Z614 u108 108),(R Z614 u108 108)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5030,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2658,(R Z5784 u36 36),Z2658,Z2658⟩,⟨Z3392,(R Z6992 u98 98),Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3661,Z7579,(R u1 Z39 1)⟩,⟨(R u15 Z764 15),(R Z4558 u36 36),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R (R u102 (R Z1976 u98 98) 102) u110 110),(R (R Z5426 u26 26) u87 87),(R (R u102 (R Z1976 u98 98) 102) u110 110),(R (R u102 (R Z1976 u98 98) 102) u110 110)⟩,⟨(R u113 Z2956 113),(R Z6253 u98 98),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R (R Z270 u22 22) u38 38),Z3829,(R Z7739 u98 98),(R (R Z270 u22 22) u38 38)⟩,⟨(R (R Z1256 u17 17) u26 26),(R (R Z4758 u36 36) u72 72),(R (R Z1256 u17 17) u26 26),(R (R Z1256 u17 17) u26 26)⟩,⟨(R Z2240 u108 108),(R Z5531 u26 26),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3110,(R Z6540 u98 98),Z3110,Z3110⟩⟩,⟨⟨Z499,Z4074,Z499,Z499⟩,⟨(R u84 Z1428 84),(R (R Z4955 u87 87) u96 96),(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨(R u113 Z2527 113),(R Z5668 u36 36),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u127 Z3252 127),(R Z6783 u98 98),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u79 Z647 79),(R (R Z4382 u26 26) u36 36),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5056,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2706 49),(R Z5835 u120 120),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3456,(R Z7058 u98 98),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3703,(R Z7638 u108 108),(R u1 Z100 1)⟩,⟨(R (R (R u18 (R Z889 u17 17) 18) u22 22) u26 26),Z4644,(R (R (R u18 (R Z889 u17 17) 18) u22 22) u26 26),(R (R (R u18 (R Z889 u17 17) 18) u22 22) u26 26)⟩,⟨Z2029,(R (R Z5456 u87 87) u96 96),Z2029,Z2029⟩,⟨Z3004,Z6322,Z3004,Z3004⟩⟩,⟨⟨(R u15 Z315 15),Z3868,(R (R Z7762 u98 98) u108 108),(R u15 Z315 15)⟩,⟨Z1287,(R (R Z4813 u26 26) u72 72),Z1287,Z1287⟩,⟨Z2319,(R Z5560 u26 26),Z2319,Z2319⟩,⟨(R u63 Z3140 63),(R Z6559 u98 98),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u15 Z531 15),Z4120,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1470,(R Z4975 u26 26),Z1470,Z1470⟩,⟨(R u49 Z2544 49),(R Z5726 u96 96),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨(R u63 Z3269 63),Z6837,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨Z689,(R Z4415 u26 26),Z689,Z689⟩,⟨Z1799,(R Z5107 u26 26),Z1799,Z1799⟩,⟨Z2764,Z5960,Z2764,Z2764⟩,⟨Z3503,(R Z7134 u98 98),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),Z3746,Z7659,(R (R Z165 u20 20) u36 36)⟩,⟨(R u88 (R u84 Z1014 84) 88),Z4706,(R u88 (R u84 Z1014 84) 88),(R u88 (R u84 Z1014 84) 88)⟩,⟨(R Z2105 u42 42),(R Z5484 u87 87),(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨(R u63 Z3036 63),(R Z6432 u108 108),(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u1 Z408 1),(R Z3915 u87 87),(R (R Z7844 u108 108) u110 110),(R u1 Z408 1)⟩,⟨Z1341,(R Z4848 u72 72),Z1341,Z1341⟩,⟨Z2401,(R Z5582 u26 26),Z2401,Z2401⟩,⟨Z3190,Z6602,Z3190,Z3190⟩⟩,⟨⟨Z574,Z4176,Z574,Z574⟩,⟨(R (R Z1521 u22 22) u26 26),Z5001,(R (R Z1521 u22 22) u26 26),(R (R Z1521 u22 22) u26 26)⟩,⟨(R u49 Z2598 49),(R Z5762 u36 36),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3324,(R Z6896 u108 108),Z3324,Z3324⟩⟩,⟨⟨(R u15 Z726 15),Z4462,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R (R Z1866 u98 98) u108 108),(R (R Z5138 u36 36) u96 96),(R (R Z1866 u98 98) u108 108),(R (R Z1866 u98 98) u108 108)⟩,⟨(R u63 Z2814 63),(R Z6015 u110 110),(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3559,(R Z7349 u110 110),Z3559,Z3559⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3632,Z7441,(R u65 Z24 65)⟩,⟨(R u79 Z751 79),(R Z4530 u96 96),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1912,(R Z5187 u120 120),Z1912,Z1912⟩,⟨(R u49 Z2927 49),Z6140,(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R u65 Z225 65),Z3799,(R Z7713 u108 108),(R u65 Z225 65)⟩,⟨(R u88 (R u86 Z1118 86) 88),(R (R Z4741 u36 36) u72 72),(R u88 (R u86 Z1118 86) 88),(R u88 (R u86 Z1118 86) 88)⟩,⟨Z2197,(R (R Z5510 u26 26) u96 96),Z2197,Z2197⟩,⟨Z3087,(R Z6494 u98 98),Z3087,Z3087⟩⟩,⟨⟨(R Z480 u26 26),(R Z4034 u72 72),(R Z480 u26 26),(R Z480 u26 26)⟩,⟨Z1393,(R (R Z4901 u72 72) u120 120),Z1393,Z1393⟩,⟨(R Z2504 u110 110),Z5628,(R Z2504 u110 110),(R Z2504 u110 110)⟩,⟨(R u63 Z3235 63),(R Z6691 u110 110),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨Z618,(R Z4356 u87 87),Z618,Z618⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5034,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R (R Z2672 u20 20) u36 36),(R Z5788 u36 36),(R (R Z2672 u20 20) u36 36),(R (R Z2672 u20 20) u36 36)⟩,⟨Z3399,(R (R Z6997 u98 98) u110 110),Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z43 1) 18),Z3668,Z7586,(R u18 (R u1 Z43 1) 18)⟩,⟨(R u15 Z768 15),(R (R Z4578 u36 36) u120 120),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z1990,(R (R Z5430 u26 26) u87 87),Z1990,Z1990⟩,⟨(R Z2986 u42 42),Z6263,(R Z2986 u42 42),(R Z2986 u42 42)⟩⟩,⟨⟨(R u86 Z281 86),Z3840,(R Z7746 u98 98),(R u86 Z281 86)⟩,⟨Z1262,(R Z4767 u72 72),Z1262,Z1262⟩,⟨Z2252,(R (R Z5537 u26 26) u96 96),Z2252,Z2252⟩,⟨(R Z3120 u108 108),(R Z6544 u98 98),(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨(R u106 Z503 106),(R Z4084 u36 36),(R u106 Z503 106),(R u106 Z503 106)⟩,⟨(R u84 Z1435 84),(R Z4961 u87 87),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R u113 Z2531 113),Z5686,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u127 Z3256 127),Z6818,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u79 Z658 79),(R Z4391 u26 26),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R (R Z1735 u36 36) u38 38),(R (R Z5092 u36 36) u87 87),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R u49 Z2719 49),Z5856,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3464,Z7107,Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3722,Z7642,(R u65 Z116 65)⟩,⟨Z937,Z4678,Z937,Z937⟩,⟨Z2040,(R (R (R Z5461 u87 87) u96 96) u120 120),Z2040,Z2040⟩,⟨(R u106 Z3008 106),(R Z6336 u110 110),(R u106 Z3008 106),(R u106 Z3008 106)⟩⟩,⟨⟨(R u79 Z341 79),Z3877,(R Z7766 u98 98),(R u79 Z341 79)⟩,⟨Z1320,(R (R Z4818 u26 26) u72 72),Z1320,Z1320⟩,⟨(R Z2344 u110 110),(R Z5564 u26 26),(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨(R u127 Z3154 127),(R Z6563 u98 98),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u79 Z545 79),Z4138,(R u79 Z545 79),(R u79 Z545 79)⟩,⟨Z1490,Z4979,Z1490,Z1490⟩,⟨(R u49 (R u18 Z2548 18) 49),(R Z5730 u96 96),(R u49 (R u18 Z2548 18) 49),(R u49 (R u18 Z2548 18) 49)⟩,⟨(R u63 Z3273 63),(R (R Z6843 u98 98) u108 108),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨Z694,(R Z4420 u26 26),Z694,Z694⟩,⟨Z1810,(R (R Z5112 u26 26) u120 120),Z1810,Z1810⟩,⟨(R (R Z2778 u22 22) u38 38),(R Z5990 u98 98),(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩,⟨Z3521,(R Z7154 u110 110),Z3521,Z3521⟩⟩⟩,⟨⟨⟨Z176,Z3758,Z7672,Z176⟩,⟨Z1023,Z4714,Z1023,Z1023⟩,⟨(R u106 Z2112 106),(R Z5494 u87 87),(R u106 Z2112 106),(R u106 Z2112 106)⟩,⟨(R u127 Z3050 127),(R Z6454 u98 98),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u1 Z420 1),(R Z3963 u120 120),(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1349,(R (R (R Z4856 u72 72) u96 96) u120 120),Z1349,Z1349⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z5586 u26 26),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3197,Z6630,Z3197,Z3197⟩⟩,⟨⟨Z581,Z4184,Z581,Z581⟩,⟨(R u86 Z1531 86),(R Z5007 u96 96),(R u86 Z1531 86),(R u86 Z1531 86)⟩,⟨(R u113 Z2621 113),(R Z5766 u36 36),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3328,Z6960,Z3328,Z3328⟩⟩,⟨⟨(R u15 Z731 15),(R Z4472 u96 96),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R (R Z1870 u98 98) u108 108),(R Z5146 u96 96),(R (R Z1870 u98 98) u108 108),(R (R Z1870 u98 98) u108 108)⟩,⟨(R u63 Z2826 63),Z6023,(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3585,(R Z7355 u98 98),Z3585,Z3585⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35189 ok35189)
