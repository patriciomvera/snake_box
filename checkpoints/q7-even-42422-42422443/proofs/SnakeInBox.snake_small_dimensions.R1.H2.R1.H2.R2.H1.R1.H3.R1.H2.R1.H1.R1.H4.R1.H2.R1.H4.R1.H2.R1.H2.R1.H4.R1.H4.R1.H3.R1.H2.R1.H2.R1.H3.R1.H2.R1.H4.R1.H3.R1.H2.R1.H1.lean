import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H3_R1_H2_R1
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
private def s29071 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 878304192388087836) (lf 57349) (lf 57349)) (node (lf 10847144912192639614982) (lf 1135039060378615872) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 131405666967695) (lf 13557555274) (lf 131405666967695) (lf 131405666967695)) (node (lf 141303956283577) (lf 936852081955274800) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 1206980094371930122) (lf 9297843639466133225488) (lf 1206980094371930122) (lf 1206980094371930122)) (node (lf 133602945163411) (lf 1099000913752653832) (lf 133602945163411) (lf 133602945163411)) (node (lf 9076798001593970114710) (lf 1098953083654111240) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2023615) (lf 111063023042616) (lf 2023615) (lf 2023615))) (node (node (lf 3691192343) (lf 9297996766251510611992) (lf 3691192343) (lf 3691192343)) (node (lf 9224227824150619963546) (lf 1004400584578973734) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 7315726437) (lf 8707800028486463782924) (lf 7315726437) (lf 7315726437)) (node (lf 3195179) (lf 8707809073069113884752) (lf 3195179) (lf 3195179))) (node (node (lf 121506572230805) (lf 9150422825756193669166) (lf 121506572230805) (lf 121506572230805)) (node (lf 8486466157489704943750) (lf 1004410480989077554) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16175194343) (lf 134150351650836) (lf 16175194343) (lf 16175194343)) (lf 3473761))) (node (node (node (lf 4630683653) (lf 1116999922186387510) (lf 4630683653) (lf 4630683653)) (node (lf 127555698213000) (lf 8265123247394833252438) (lf 127555698213000) (lf 127555698213000)) (node (lf 1712335) (lf 14093639762) (lf 1712335) (lf 1712335)) (node (lf 16980598971) (lf 1062960569982206000) (lf 16980598971) (lf 16980598971))) (node (node (lf 13892706443) (lf 1080959577744588816) (lf 13892706443) (lf 13892706443)) (node (lf 7852236821) (lf 1004411577950584844) (lf 7852236821) (lf 7852236821)) (node (lf 6241869853) (lf 8117504215927661133832) (lf 6241869853) (lf 6241869853)) (node (lf 17249018097) (lf 9002893916859104002108) (lf 17249018097) (lf 17249018097))) (node (node (lf 10330320810210796666888) (lf 1080983767537631256) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 12685107357) (lf 1098983323579875366) (lf 12685107357) (lf 12685107357)) (node (lf 16577781959) (lf 8707628896098669903892) (lf 16577781959) (lf 16577781959)) (node (lf 3359031) (lf 127558113624156) (lf 3359031) (lf 3359031))) (node (node (lf 221199) (lf 1117024660661141550) (lf 221199) (lf 221199)) (node (lf 127557309071496) (lf 1004418177973239864) (lf 127557309071496) (lf 127557309071496)) (node (lf 7852679251) (lf 7305757421183091310630) (lf 7852679251) (lf 7852679251)) (lf 3244397))) (node (node (node (lf 7305658333200028598407) (lf 1116999922857476160) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 12684976269) (lf 105013293342740) (lf 12684976269) (lf 12684976269)) (node (lf 63228026183699) (lf 16375513183) (lf 63228026183699) (lf 63228026183699)) (node (lf 139105067245789) (lf 1098999263142838320) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 720655664502898824) (lf 9150449830861283524624) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 9076653868811560468630) (lf 860280997248581652) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1135030266232520860) (lf 8117234002149041668108) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 3211529) (lf 129754989428796) (lf 3211529) (lf 3211529))) (node (node (lf 828750302635262088) (lf 8264979100320919928860) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 1581121) (lf 12819185706) (lf 1581121) (lf 1581121)) (node (lf 1974505) (lf 7305712375291212873748) (lf 1974505) (lf 1974505)) (lf 3547567)) (node (node (lf 1564815) (lf 1117024661198012470) (lf 1564815) (lf 1564815)) (node (lf 15906513099) (lf 1062972120223285308) (lf 15906513099) (lf 15906513099)) (node (lf 8389599349) (lf 11408900138) (lf 8389599349) (lf 8389599349)) (lf 3506557))) (node (node (node (lf 1812045835) (lf 1135026965952036954) (lf 1812045835) (lf 1812045835)) (node (lf 1071961176664260774) (lf 891817738707189768) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 7852499013) (lf 6789068426640514777096) (lf 7852499013) (lf 7852499013)) (node (lf 1056863) (lf 114361155321906) (lf 1056863) (lf 1056863))) (node (node (lf 14161436819) (lf 6862891440528599253016) (lf 14161436819) (lf 14161436819)) (node (lf 16711622839) (lf 1004413777510744084) (lf 16711622839) (lf 16711622839)) (node (lf 1153045214564942032) (lf 1062926485121531916) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3375389) (lf 8707800060372300988486) (lf 3375389) (lf 3375389))) (node (node (lf 15944730714125) (lf 1080983767806066716) (lf 15944730714125) (lf 15944730714125)) (node (lf 1614019) (lf 111063492804656) (lf 1614019) (lf 1614019)) (node (lf 1941613) (lf 9002857866071852417044) (lf 1941613) (lf 1941613)) (lf 3178833)) (node (node (lf 12953329821) (lf 9298276008120105762874) (lf 12953329821) (lf 12953329821)) (node (lf 15906611341) (lf 1062972120760156228) (lf 15906611341) (lf 15906611341)) (node (lf 16577880279) (lf 8707854088174666743850) (lf 16577880279) (lf 16577880279)) (lf 1008913528579162128)))) (node (node (node (node (lf 90119) (lf 1008913529384468508) (lf 90119) (lf 90119)) (node (lf 12282290311) (lf 1080981572138221646) (lf 12282290311) (lf 12282290311)) (node (lf 131405532684431) (lf 1044946177043005514) (lf 131405532684431) (lf 131405532684431)) (node (lf 1153058410315284664) (lf 1062952873400696880) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 10537246859) (lf 7895909104260166680592) (lf 10537246859) (lf 10537246859)) (node (lf 133053122240658) (lf 1004393985764278284) (lf 133053122240658) (lf 133053122240658)) (node (lf 104576584825608357357895706) (lf 7674674271766769500168) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 9445859000902036996286) (lf 9002947957855609290808) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 10268893319) (lf 1080969473886257176) (lf 10268893319) (lf 10268893319)) (node (lf 35738222026781) (lf 1004406082137194534) (lf 35738222026781) (lf 35738222026781)) (node (lf 7315693637) (lf 120955675049996) (lf 7315693637) (lf 7315693637)) (node (lf 3359023) (lf 129756331606096) (lf 3359023) (lf 3359023))) (node (node (lf 121506572181645) (lf 9150449847353957941294) (lf 121506572181645) (lf 121506572181645)) (node (lf 15638077639) (lf 1004423675128807474) (lf 15638077639) (lf 15638077639)) (node (lf 16040943791) (lf 8707628905994274553894) (lf 16040943791) (lf 16040943791)) (lf 3162467))) (node (node (node (lf 2617368583) (lf 963877535123947578) (lf 2617368583) (lf 2617368583)) (node (lf 10994736874783047434250) (lf 1080987070233313366) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 1974481) (lf 1098993770618060882) (lf 1974481) (lf 1974481)) (node (lf 16846250171) (lf 1062963868517138480) (lf 16846250171) (lf 16846250171))) (node (node (lf 7600842263877932630150) (lf 7896026197850478526480) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 1387172460931465236) (lf 1004418175020449804) (lf 1387172460931465236) (lf 1387172460931465236)) (node (lf 68725987057693) (lf 115457848393736) (lf 68725987057693) (lf 68725987057693)) (node (lf 17248952513) (lf 7674755365147364638780) (lf 17248952513) (lf 17248952513))) (node (node (lf 10330428900450345582600) (lf 1117024659184746520) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 16980123837) (lf 860285396771553322) (lf 16980123837) (lf 16980123837)) (node (lf 1908841) (lf 882786895388868628) (lf 1908841) (lf 1908841)) (node (lf 3522871) (lf 134155988795496) (lf 3522871) (lf 3522871))) (node (node (lf 1319067) (lf 1080966177364590646) (lf 1319067) (lf 1319067)) (node (lf 12175328513094792527882) (lf 1044940129259290680) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 16846332147) (lf 107763280150566) (lf 16846332147) (lf 16846332147)) (lf 3252619))) (node (node (node (lf 1188963496369373188) (lf 1008919579315667022) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 1941645) (lf 860278797419986952) (lf 1941645) (lf 1941645)) (node (lf 133605361344659) (lf 1062977068226936936) (lf 133605361344659) (lf 133605361344659)) (node (lf 141304224719037) (lf 6936804531906789441586) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 936836693155233928) (lf 8265105194513416765456) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 8120639543) (lf 860288693830090772) (lf 8120639543) (lf 8120639543)) (node (lf 778327) (lf 91268860657676) (lf 778327) (lf 778327)) (node (lf 3178765) (lf 9003002003250161090620) (lf 3178765) (lf 3178765))) (node (node (lf 6107144219) (lf 8043645193033766928412) (lf 6107144219) (lf 6107144219)) (node (lf 96718788228421268288176160) (lf 1062954526829281322) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 7315742795) (lf 9002812830075578630164) (lf 7315742795) (lf 7315742795)) (lf 3342661)) (node (node (lf 2214830105) (lf 9150449853951027707962) (lf 2214830105) (lf 2214830105)) (node (lf 13624713357) (lf 909834889686761540) (lf 13624713357) (lf 13624713357)) (node (lf 138555110105330) (lf 9002812842170206535722) (lf 138555110105330) (lf 138555110105330)) (lf 3408255))) (node (node (node (lf 9597722763) (lf 136355549569144) (lf 9597722763) (lf 9597722763)) (node (lf 167130062790702) (lf 936853734980976648) (lf 167130062790702) (lf 167130062790702)) (node (lf 1531287651155066900) (lf 7674593206973476683784) (lf 1531287651155066900) (lf 1531287651155066900)) (node (lf 115457138689183988937637950) (lf 9002956961756329164850) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 1946361877) (lf 9150287705672744402968) (lf 1946361877) (lf 1946361877)) (node (lf 136902151184537) (lf 12819005460) (lf 136902151184537) (lf 136902151184537)) (node (lf 1153045214564843680) (lf 101164465455116) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 3522845) (lf 114362765934666) (lf 3522845) (lf 3522845))) (node (node (lf 33537050976269) (lf 1117024659453181980) (lf 33537050976269) (lf 33537050976269)) (node (lf 1613893) (lf 122609640030256) (lf 1613893) (lf 1613893)) (node (lf 200119438647402) (lf 9002893894868871446548) (lf 200119438647402) (lf 200119438647402)) (lf 3424597)) (node (node (lf 15100813465) (lf 1080977173152120896) (lf 15100813465) (lf 15100813465)) (node (lf 1062970472298791052) (lf 936857586962661446) (lf 1062970472298791052) (lf 1062970472298791052)) (node (lf 16577650871) (lf 882803388063301680) (lf 16577650871) (lf 16577650871)) (lf 878287699444989976)))) (node (node (node (node (lf 1204363) (lf 131954482987054) (lf 1204363) (lf 1204363)) (node (lf 1368201) (lf 1080983771161509966) (lf 1368201) (lf 1368201)) (node (lf 8781650092566125265038) (lf 13959422032) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 2056315) (lf 990899676335603760) (lf 2056315) (lf 2056315))) (node (node (lf 1187981) (lf 9150287701274697891856) (lf 1187981) (lf 1187981)) (node (lf 3825623061) (lf 122604942131212) (lf 3825623061) (lf 3825623061)) (node (lf 9224371956933029675162) (lf 103363220307976) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 8658067521) (lf 129754720993336) (lf 8658067521) (lf 8658067521))) (node (node (lf 14429642899) (lf 8043708241229526974488) (lf 14429642899) (lf 14429642899)) (node (lf 68723570860061) (lf 936853736994242598) (lf 68723570860061) (lf 68723570860061)) (node (lf 7047274535) (lf 9003001976861882023948) (lf 7047274535) (lf 7047274535)) (node (lf 3244337) (lf 8707908152260916215888) (lf 3244337) (lf 3244337))) (node (node (lf 8117414157133615939732) (lf 9298086850338686091310) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 14027366537) (lf 1098976173398417458) (lf 14027366537) (lf 14027366537)) (node (lf 8855513644349823500462) (lf 11140464678) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3342691))) (node (node (node (lf 10134560903) (lf 1116999922454822970) (lf 10134560903) (lf 10134560903)) (node (lf 15772016811) (lf 1135039061855010902) (lf 15772016811) (lf 15772016811)) (node (lf 16175079633) (lf 14967079004) (lf 16175079633) (lf 16175079633)) (node (lf 68727329366109) (lf 1044950569250865200) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 26939175837705) (lf 8264979093723850162192) (lf 26939175837705) (lf 26939175837705)) (node (lf 31339772698647) (lf 1004423672578670604) (lf 31339772698647) (lf 31339772698647)) (node (lf 123709890977949) (lf 134149546344456) (lf 123709890977949) (lf 123709890977949)) (node (lf 3187075) (lf 8117504244514963456060) (lf 3187075) (lf 3187075))) (node (node (lf 101715631349909) (lf 8264925057125391384604) (lf 101715631349909) (lf 101715631349909)) (node (lf 532543) (lf 1004406082405629994) (lf 532543) (lf 532543)) (node (lf 1621361843598311524) (lf 9932505108) (lf 1621361843598311524) (lf 1621361843598311524)) (lf 3506491)) (node (node (lf 1826977) (lf 9150449851752004452406) (lf 1826977) (lf 1826977)) (node (lf 13893197963) (lf 1004410481660166204) (lf 13893197963) (lf 13893197963)) (node (lf 16577880243) (lf 120957419880486) (lf 16577880243) (lf 16577880243)) (lf 3506553))) (node (node (node (lf 10268778631) (lf 1135020368882270286) (lf 10268778631) (lf 10268778631)) (node (lf 26941189316623) (lf 860285394489851912) (lf 26941189316623) (lf 26941189316623)) (node (lf 1089990970752647314) (lf 6124949611188743929864) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 139104127525053) (lf 7231970451485188653106) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 5570207763) (lf 9298140877041540218896) (lf 5570207763) (lf 5570207763)) (node (lf 4362543129) (lf 846758100181942292) (lf 4362543129) (lf 4362543129)) (node (lf 1827031) (lf 801717702841729036) (lf 1827031) (lf 1827031)) (node (lf 3326221) (lf 115461874925636) (lf 3326221) (lf 3326221))) (node (node (lf 12550643867) (lf 9298023790048298139676) (lf 12550643867) (lf 12550643867)) (node (lf 1153027620231151800) (lf 105015708942384) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 16846266603) (lf 9002839851673342902292) (lf 16846266603) (lf 16846266603)) (lf 3293511)) (node (node (lf 2214797329) (lf 8265105217603160948794) (lf 2214797329) (lf 2214797329)) (node (lf 15906513093) (lf 945863680263340100) (lf 15906513093) (lf 15906513093)) (node (lf 16913465589) (lf 8707709972986590625834) (lf 16913465589) (lf 16913465589)) (lf 878285499884830736))) (node (node (node (lf 11476787339) (lf 6715299469142098378768) (lf 11476787339) (lf 11476787339)) (node (lf 1466419) (lf 9127583752) (lf 1466419) (lf 1466419)) (node (lf 65426781003847) (lf 828737101985349640) (lf 65426781003847) (lf 65426781003847)) (node (lf 2105567) (lf 9003074055346641010738) (lf 2105567) (lf 2105567))) (node (node (lf 237589) (lf 9150368770466037219352) (lf 237589) (lf 237589)) (node (lf 33539064487979) (lf 1044916484390510612) (lf 33539064487979) (lf 33539064487979)) (node (lf 106994141370981130044981282) (lf 8117414146134136815628) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3490079) (lf 120959835799626) (lf 3490079) (lf 3490079))) (node (node (lf 85835946946058649289785356) (lf 8264961095818015064110) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 12027664488512300269574) (lf 127556167467056) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 1941739) (lf 8117504222524730900500) (lf 1941739) (lf 1941739)) (lf 3490135)) (node (node (lf 8265006124671490523280) (lf 1080981571198697536) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 44535523139655) (lf 1004423676470984774) (lf 44535523139655) (lf 44535523139655)) (node (lf 13872528070710259515496) (lf 1062947375842476080) (lf 13872528070710259515496) (lf 13872528070710259515496)) (lf 927848735823216664)))) (node (node (node (node (lf 1409359877) (lf 963877534855512118) (lf 1409359877) (lf 1409359877)) (node (lf 15637733513) (lf 9150593980134220103758) (lf 15637733513) (lf 15637733513)) (node (lf 184724396580942) (lf 1062963874087403600) (lf 184724396580942) (lf 184724396580942)) (node (lf 8255135803) (lf 1098987168514752560) (lf 8255135803) (lf 8255135803))) (node (node (lf 5301985295) (lf 7084333429808762830864) (lf 5301985295) (lf 5301985295)) (node (lf 7852154901) (lf 1004406080392364044) (lf 7852154901) (lf 7852154901)) (node (lf 6510321755) (lf 107761266884616) (lf 6510321755) (lf 6510321755)) (node (lf 17249050873) (lf 9003056044246666379320) (lf 17249050873) (lf 17249050873))) (node (node (lf 7896026202252887867526) (lf 8043744270026546003992) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 8389107741) (lf 1044940128051331110) (lf 8389107741) (lf 8389107741)) (node (lf 15638257863) (lf 91269397528596) (lf 15638257863) (lf 15638257863)) (node (lf 3375413) (lf 134154512400466) (lf 3375413) (lf 3375413))) (node (node (lf 270363) (lf 9298140893534214635566) (lf 270363) (lf 270363)) (node (lf 114362498449544) (lf 882810542673657912) (lf 114362498449544) (lf 114362498449544)) (node (lf 1153054011731837136) (lf 9002812839971183280166) (lf 1153054011731837136) (lf 1153054011731837136)) (lf 3309929))) (node (node (node (lf 13355835527) (lf 1008913531800387648) (lf 13355835527) (lf 13355835527)) (node (lf 1053944579064422538) (lf 1135039062123446362) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 7718264915) (lf 15839256684) (lf 7718264915) (lf 7718264915)) (node (lf 114852675792889672658419772) (lf 15838576688) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 44533509529617) (lf 7896071233846752313360) (lf 44533509529617) (lf 44533509529617)) (node (lf 7010591510958326464662) (lf 1098983321835044876) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 16980386013) (lf 9003074032256896827400) (lf 16980386013) (lf 16980386013)) (node (lf 3293443) (lf 115461338054716) (lf 3293443) (lf 3293443))) (node (node (lf 720660063086346376) (lf 6863008536317934354460) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 1581247) (lf 909832139498405930) (lf 1581247) (lf 1581247)) (node (lf 16712016103) (lf 1098959680723877908) (lf 16712016103) (lf 16712016103)) (lf 3408193)) (node (node (lf 1826971) (lf 8265123229802647207990) (lf 1826971) (lf 1826971)) (node (lf 129207314768011) (lf 12819333180) (lf 129207314768011) (lf 129207314768011)) (node (lf 9224480056519836713138) (lf 8707908129171172032550) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 3375485))) (node (node (node (lf 1187977) (lf 1117010368419266646) (lf 1187977) (lf 1187977)) (node (lf 91277957943849737030778894) (lf 860290892048072712) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 6241804309) (lf 76974940848136) (lf 6241804309) (lf 6241804309)) (node (lf 9445872513899808129212) (lf 9002893911361545863218) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 12013707411) (lf 1117024658647875600) (lf 12013707411) (lf 12013707411)) (node (lf 12953526455) (lf 1004410478975811604) (lf 12953526455) (lf 12953526455)) (node (lf 12986944728738600452128) (lf 891789696731316236) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 3375385) (lf 127556503011396) (lf 3375385) (lf 3375385))) (node (node (lf 12550627467) (lf 1080977170736201756) (lf 12550627467) (lf 12550627467)) (node (lf 565315) (lf 107764957872176) (lf 565315) (lf 565315)) (node (lf 16846250187) (lf 7748479269057321205780) (lf 16846250187) (lf 16846250187)) (lf 3293515)) (node (node (lf 6509830161) (lf 1080987068354265146) (lf 6509830161) (lf 6509830161)) (node (lf 15906513037) (lf 990899676537126980) (lf 15906513037) (lf 15906513037)) (node (lf 16712130803) (lf 8707800044979138199594) (lf 16712130803) (lf 16712130803)) (lf 878304191582781456))) (node (node (node (lf 7453250302387237781643) (lf 8043465042451602014224) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 7717937171) (lf 1062924286098399240) (lf 7717937171) (lf 7717937171)) (node (lf 1108007568553951430) (lf 9127198728) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 2056415) (lf 8707709980683172020280) (lf 2056415) (lf 2056415))) (node (node (lf 10201768082) (lf 9150404799263056248856) (lf 10201768082) (lf 10201768082)) (node (lf 103916399648923) (lf 1099000914557960212) (lf 103916399648923) (lf 103916399648923)) (node (lf 1990891) (lf 8707773006888699510796) (lf 1990891) (lf 1990891)) (node (lf 3227943) (lf 8707908148962381332554) (lf 3227943) (lf 3227943))) (node (node (lf 85837127663780156267462668) (lf 7084387489496965791790) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 15503843527) (lf 860288695843356722) (lf 15503843527) (lf 15503843527)) (node (lf 2072813) (lf 9002956945263654748180) (lf 2072813) (lf 2072813)) (lf 3318163)) (node (node (lf 1368103) (lf 9298140903429819285568) (lf 1368103) (lf 1368103)) (node (lf 100949364644900102929432590) (lf 1099000917913403462) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 13872528070710125199416) (lf 12348489776) (lf 13872528070710125199416) (lf 13872528070710125199416)) (lf 131954482806808))))) (node (node (node (node (node (lf 90117) (lf 878307490923020316) (lf 90117) (lf 90117)) (node (lf 12282355879) (lf 9298276011418640646208) (lf 12282355879) (lf 12282355879)) (node (lf 131405532717255) (lf 13556768842) (lf 131405532717255) (lf 131405532717255)) (node (lf 136905641238713) (lf 945859281344233520) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 1206980094170578948) (lf 6420169578360718196752) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 133603213598867) (lf 860268902083624972) (lf 133603213598867) (lf 133603213598867)) (node (lf 1794139) (lf 7674647250169005228040) (lf 1794139) (lf 1794139)) (node (lf 1958111) (lf 114361557975096) (lf 1958111) (lf 1958111))) (node (node (lf 5838675991) (lf 7896071238244798824472) (lf 5838675991) (lf 5838675991)) (node (lf 9224227823600260169882) (lf 860288695038050342) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 7852597349) (lf 9002947933666353479692) (lf 7852597349) (lf 7852597349)) (node (lf 3244331) (lf 9002956978249003581520) (lf 3244331) (lf 3244331))) (node (node (lf 103914654638229) (lf 9297996778346138517550) (lf 103914654638229) (lf 103914654638229)) (node (lf 14027382981) (lf 1004418177570586674) (lf 14027382981) (lf 14027382981)) (node (lf 16175194319) (lf 8707854076080038838292) (lf 16175194319) (lf 16175194319)) (lf 3490145))) (node (node (node (lf 1105927) (lf 1135014320695902262) (lf 1105927) (lf 1105927)) (node (lf 1400875) (lf 1080983771698380886) (lf 1400875) (lf 1400875)) (node (lf 15101206735) (lf 14966997074) (lf 15101206735) (lf 15101206735)) (node (lf 16846315739) (lf 13959299120) (lf 16846315739) (lf 16846315739))) (node (node (lf 11745222791) (lf 9150368766067990708240) (lf 11745222791) (lf 11745222791)) (node (lf 1387141674337452052) (lf 909832137485139980) (lf 1387141674337452052) (lf 1387141674337452052)) (node (lf 68725718605853) (lf 8560226073697495678984) (lf 68725718605853) (lf 68725718605853)) (node (lf 17249018081) (lf 7674737350748855124028) (lf 17249018081) (lf 17249018081))) (node (node (lf 10330428900450345598996) (lf 9150566928849641881624) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 16980091067) (lf 1099000915765919782) (lf 16980091067) (lf 16980091067)) (node (lf 16577781927) (lf 801722100888240148) (lf 16577781927) (lf 16577781927)) (node (lf 3408183) (lf 129757136912476) (lf 3408183) (lf 3408183))) (node (node (lf 778267) (lf 1135039059170656302) (lf 778267) (lf 778267)) (node (lf 1663051) (lf 12348547128) (lf 1663051) (lf 1663051)) (node (lf 7852679219) (lf 103365233573926) (lf 7852679219) (lf 7852679219)) (lf 3309933))) (node (node (node (lf 1122313) (lf 1135014321366990912) (lf 1122313) (lf 1122313)) (node (lf 15906349227) (lf 860264503768612872) (lf 15906349227) (lf 15906349227)) (node (lf 133605361377491) (lf 16376389748) (lf 133605361377491) (lf 133605361377491)) (node (lf 139105067245757) (lf 1062977062656868400) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 7674566190327676371080) (lf 9298023783451228373008) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 1515577) (lf 105013292957716) (lf 1515577) (lf 1515577)) (node (lf 1826911) (lf 8559955859918876213260) (lf 1826911) (lf 1826911)) (node (lf 3227913) (lf 134153036005436) (lf 3227913) (lf 3227913))) (node (node (lf 1269787) (lf 1080966175619760156) (lf 1269787) (lf 1269787)) (node (lf 35738222010417) (lf 14966669354) (lf 35738222010417) (lf 35738222010417)) (node (lf 2040041) (lf 7674647256766074994708) (lf 2040041) (lf 2040041)) (lf 3178821)) (node (node (lf 1826959) (lf 1135039059707527222) (lf 1826959) (lf 1826959)) (node (lf 14027415693) (lf 1099000917242314812) (lf 14027415693) (lf 14027415693)) (node (lf 991349) (lf 1044928579018031146) (lf 991349) (lf 991349)) (lf 3539325))) (node (node (node (lf 2885787659) (lf 131956429316192) (lf 2885787659) (lf 2885787659)) (node (lf 1071961176664260750) (lf 1004411577682149384) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 6241689621) (lf 81372987424776) (lf 6241689621) (lf 6241689621)) (node (lf 1007735) (lf 8560226096787239862322) (lf 1007735) (lf 1007735))) (node (node (lf 7748434236364146507923) (lf 7084252369413516525592) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 136901614297241) (lf 1004417076045676564) (lf 136901614297241) (lf 136901614297241)) (node (lf 1013431976714698912) (lf 1098955282677366796) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3391773) (lf 9002947965552190685254) (lf 3391773) (lf 3391773))) (node (node (lf 33537051025421) (lf 9298140883638609985564) (lf 33537051025421) (lf 33537051025421)) (node (lf 1630403) (lf 122609103093808) (lf 1630403) (lf 1630403)) (node (lf 1639378441399517284) (lf 7748515297854340235284) (lf 1639378441399517284) (lf 1639378441399517284)) (lf 3211601)) (node (node (lf 15100813469) (lf 7896134310629814681664) (lf 15100813469) (lf 15100813469)) (node (lf 1062970472298791108) (lf 1098986074036666436) (lf 1062970472298791108) (lf 1062970472298791108)) (node (lf 16577880247) (lf 8707908131370195288106) (lf 16577880247) (lf 16577880247)) (lf 131954482741264)))) (node (node (node (node (lf 77978150488493595035746308) (lf 131954482839580) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 15503646887) (lf 9150548944137946316878) (lf 15503646887) (lf 15503646887)) (node (lf 8781650092566125297862) (lf 1062960575552520266) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 1121531563521933496) (lf 1098981670956531760) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 1155211) (lf 8043483056850111528976) (lf 1155211) (lf 1155211)) (node (lf 133053390676114) (lf 860280996711710732) (lf 133053390676114) (lf 133053390676114)) (node (lf 121510733439179) (lf 101164197019656) (lf 121510733439179) (lf 121510733439179)) (node (lf 2105473) (lf 115461069619256) (lf 2105473) (lf 2105473))) (node (node (lf 12282175639) (lf 9150449835259330035736) (lf 12282175639) (lf 12282175639)) (node (lf 68723839311931) (lf 1004410480183771174) (lf 68723839311931) (lf 68723839311931)) (node (lf 7852564549) (lf 129751768203276) (lf 7852564549) (lf 7852564549)) (node (lf 3522863) (lf 134154378182736) (lf 3522863) (lf 3522863))) (node (node (lf 121508719730837) (lf 8265069182209072152622) (lf 121508719730837) (lf 121508719730837)) (node (lf 14027382921) (lf 1044940128856637490) (lf 14027382921) (lf 14027382921)) (node (lf 16040911055) (lf 846767993437683750) (lf 16040911055) (lf 16040911055)) (lf 3195235))) (node (node (node (lf 2617434119) (lf 981891933633462330) (lf 2617434119) (lf 2617434119)) (node (lf 10994736881380117200906) (lf 9150593984532266614870) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 1712273) (lf 1099000918718709842) (lf 1712273) (lf 1712273)) (node (lf 16846119099) (lf 1098992666072973360) (lf 16846119099) (lf 16846119099))) (node (node (lf 26939175854093) (lf 1080963975791165456) (lf 26939175854093) (lf 26939175854093)) (node (lf 1387172460931514388) (lf 12818939916) (lf 1387172460931514388) (lf 1387172460931514388)) (node (lf 8389369885) (lf 8707809033486695284744) (lf 8389369885) (lf 8389369885)) (node (lf 17248821441) (lf 111063291478076) (lf 17248821441) (lf 17248821441))) (node (node (lf 84122774184073) (lf 1135039057694261272) (lf 84122774184073) (lf 84122774184073)) (node (lf 139101174472861) (lf 1004400584847409194) (lf 139101174472861) (lf 139101174472861)) (node (lf 1621361843598311524) (lf 891794094777827348) (lf 1621361843598311524) (lf 1621361843598311524)) (node (lf 3359035) (lf 134156257230956) (lf 3359035) (lf 3359035))) (node (node (lf 1319063) (lf 7896071254737473241142) (lf 1319063) (lf 1319063)) (node (lf 12175328519691862294538) (lf 1062954527768805432) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 16443662547) (lf 108862791794726) (lf 16443662547) (lf 16443662547)) (lf 3375481))) (node (node (node (lf 1188963496839159814) (lf 131955220398115) (lf 1188963496839159814) (lf 1188963496839159814)) (node (lf 129754989936780) (lf 860280996443275272) (lf 129754989936780) (lf 129754989936780)) (node (lf 1089990970954113218) (lf 1099008064269221996) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 139104664527069) (lf 7674674294856513683506) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 936836693155217544) (lf 1080981567977472016) (lf 936836693155217544) (lf 936836693155217544)) (node (lf 35737953558553) (lf 828743701672427540) (lf 35737953558553) (lf 35737953558553)) (node (lf 778319) (lf 8707610877302113878028) (lf 778319) (lf 778319)) (node (lf 3195149) (lf 8707908141265799938108) (lf 3195149) (lf 3195149))) (node (node (lf 6107389979) (lf 8265006121918684200988) (lf 6107389979) (lf 6107389979)) (node (lf 96718788228421268019740704) (lf 1062972119015325738) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 7315742763) (lf 6936804515414115024916) (lf 7315742763) (lf 7315742763)) (lf 3162439)) (node (node (lf 2214830097) (lf 9298023806540972556346) (lf 2214830097) (lf 2214830097)) (node (lf 15906611403) (lf 1004413780731969604) (lf 15906611403) (lf 15906611403)) (node (lf 138555110105330) (lf 7674674290458467172394) (lf 138555110105330) (lf 138555110105330)) (lf 3441023))) (node (node (node (lf 10403029131) (lf 138554572824700) (lf 10403029131) (lf 10403029131)) (node (lf 167129056133136) (lf 1004417075240370184) (lf 167129056133136) (lf 167129056133136)) (node (lf 1531287650483863572) (lf 8707610875103090622472) (lf 1531287650483863572) (lf 1531287650483863572)) (node (lf 2105595) (lf 134152364916786) (lf 2105595) (lf 2105595))) (node (node (lf 1946361877) (lf 6715398552731947221016) (lf 1946361877) (lf 1946361877)) (node (lf 16711622809) (lf 9932890132) (lf 16711622809) (lf 16711622809)) (node (lf 843877) (lf 9002839847275296391180) (lf 843877) (lf 843877)) (node (lf 3359007) (lf 8560226109981379395658) (lf 3359007) (lf 3359007))) (node (node (lf 51129237020685) (lf 1135039057962696732) (lf 51129237020685) (lf 51129237020685)) (node (lf 1459221259480481796) (lf 1564720) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 1639378441399517284) (lf 9002920916466635718676) (lf 1639378441399517284) (lf 1639378441399517284)) (lf 3490133)) (node (node (lf 12953329809) (lf 9150512907644345892928) (lf 12953329809) (lf 12953329809)) (node (lf 1062970471896088716) (lf 1004418178912763974) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 2039929) (lf 945853783786012720) (lf 2039929) (lf 2039929)) (lf 878301993096364056)))) (node (node (node (node (lf 1597587) (lf 1116999921649516590) (lf 1597587) (lf 1597587)) (node (lf 1908903) (lf 9150566958536455831630) (lf 1908903) (lf 1908903)) (node (lf 8781650092016033906830) (lf 14966980688) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 8389615731) (lf 945864778902454320) (lf 8389615731) (lf 8389615731))) (node (node (lf 1286285) (lf 9297861653864642740240) (lf 1286285) (lf 1286285)) (node (lf 7852204083) (lf 1004400582834143244) (lf 7852204083) (lf 7852204083)) (node (lf 9224371956933029609626) (lf 8117414143935113560072) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 8658034785) (lf 134152767569976) (lf 8658034785) (lf 8658034785))) (node (node (lf 12282159239) (lf 8265069170114444247064) (lf 12282159239) (lf 12282159239)) (node (lf 4362575901) (lf 14966636582) (lf 4362575901) (lf 4362575901)) (node (lf 6912794663) (lf 8707908114877520871436) (lf 6912794663) (lf 6912794663)) (node (lf 3309873) (lf 9003056057440805912656) (lf 3309873) (lf 3309873))) (node (node (lf 8117414157133615939724) (lf 1080981569990737966) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 15637979273) (lf 1098976173398679602) (lf 15637979273) (lf 15637979273)) (node (lf 9445818464107210014928) (lf 990883183661023270) (lf 9445818464107210014928) (lf 9445818464107210014928)) (lf 3178857))) (node (node (node (lf 11208302727) (lf 1135014320964337722) (lf 11208302727) (lf 11208302727)) (node (lf 12550758539) (lf 1080987070501748826) (lf 12550758539) (lf 12550758539)) (node (lf 1728595) (lf 15570821224) (lf 1728595) (lf 1728595)) (node (lf 68727329366077) (lf 1062964968028782640) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 44531361882121) (lf 1080966174814453776) (lf 44531361882121) (lf 44531361882121)) (node (lf 65424767508519) (lf 1044940126306500620) (lf 65424767508519) (lf 65424767508519)) (node (lf 16980353243) (lf 8707854069482969071624) (lf 16980353243) (lf 16980353243)) (node (lf 3195139) (lf 8560226102284798001212) (lf 3195139) (lf 3195139))) (node (node (lf 101715094446217) (lf 1080959578549895196) (lf 101715094446217) (lf 101715094446217)) (node (lf 516155) (lf 882810541734133802) (lf 516155) (lf 516155)) (node (lf 197920146923622) (lf 990873288056373268) (lf 197920146923622) (lf 197920146923622)) (lf 3522875)) (node (node (lf 1269911) (lf 8265069186607118663734) (lf 1269911) (lf 1269911)) (node (lf 15772377291) (lf 1004413780195098684) (lf 15772377291) (lf 15772377291)) (node (lf 16846315731) (lf 127554489745446) (lf 16846315731) (lf 16846315731)) (lf 3539321))) (node (node (node (lf 1122439) (lf 1008923977362178134) (lf 1122439) (lf 1122439)) (node (lf 61026184060967) (lf 1004400582565707784) (lf 61026184060967) (lf 61026184060967)) (node (lf 8929206034056095482002) (lf 6272523563778688778248) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 9445872513900345131228) (lf 7674692309255023198258) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 5570453523) (lf 1080987065535692816) (lf 5570453523) (lf 5570453523)) (node (lf 8120705081) (lf 1004406080929234964) (lf 8120705081) (lf 8120705081)) (node (lf 1827023) (lf 828739301008605196) (lf 1827023) (lf 1827023)) (node (lf 3375377) (lf 8117513256112264724548) (lf 3375377) (lf 3375377))) (node (node (lf 14698127515) (lf 7896134290838605381660) (lf 14698127515) (lf 14698127515)) (node (lf 9445602264933595545760) (lf 122607894986800) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 15906726091) (lf 7231970434992514236436) (lf 15906726091) (lf 15906726091)) (lf 3162443)) (node (node (lf 4362346521) (lf 1080981570796044346) (lf 4362346521) (lf 4362346521)) (node (lf 14027366541) (lf 1004418178778546244) (lf 14027366541) (lf 14027366541)) (node (lf 8121147479) (lf 9002857878166480322602) (lf 8121147479) (lf 8121147479)) (lf 878287698908119056))) (node (node (node (lf 13624270987) (lf 6862873421732043227152) (lf 13624270987) (lf 13624270987)) (node (lf 3959873587) (lf 14966390792) (lf 3959873587) (lf 3959873587)) (node (lf 12618104422856248672278) (lf 846751500763267080) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 2105535) (lf 7674692312553558081592) (lf 2105535) (lf 2105535))) (node (node (lf 86321931657363) (lf 7084369463003828371480) (lf 86321931657363) (lf 86321931657363)) (node (lf 94902964506261946789871642) (lf 1062954525352886292) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 1925351) (lf 8707709956493916209164) (lf 1925351) (lf 1925351)) (node (lf 3522847) (lf 127556905664586) (lf 3522847) (lf 3522847))) (node (node (lf 85837127537679366701088780) (lf 1080963977804431406) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 12027736546106338197510) (lf 129755190755376) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 16980517101) (lf 9002947938064399990804) (lf 16980517101) (lf 16980517101)) (lf 3359067)) (node (node (lf 319523) (lf 9298122889031309770816) (lf 319523) (lf 319523)) (node (lf 61028197556295) (lf 1044943978019749958) (lf 61028197556295) (lf 61028197556295)) (node (lf 13872528070710259515448) (lf 1098976173398310960) (lf 13872528070710259515448) (lf 13872528070710259515448)) (lf 963877532842246168)))) (node (node (node (node (lf 4630585349) (lf 981891933365026870) (lf 4630585349) (lf 4630585349)) (node (lf 1515657) (lf 9298167932724164952142) (lf 1515657) (lf 1515657)) (node (lf 1513262256791076880) (lf 1062972121565462608) (lf 1513262256791076880) (lf 1513262256791076880)) (node (lf 16980599027) (lf 13556596784) (lf 16980599027) (lf 16980599027))) (node (node (lf 11745239183) (lf 7895990169053459496976) (lf 11745239183) (lf 11745239183)) (node (lf 4094107669) (lf 882810539720867852) (lf 4094107669) (lf 4094107669)) (node (lf 68725987057755) (lf 7674755336560062316552) (lf 68725987057755) (lf 68725987057755)) (node (lf 17249050865) (lf 9003074058645175894072) (lf 17249050865) (lf 17249050865))) (node (node (lf 1253401) (lf 8265105198911463276568) (lf 1253401) (lf 1253401)) (node (lf 12953559227) (lf 1044957720237375526) (lf 12953559227) (lf 12953559227)) (node (lf 15638257831) (lf 8707610881700160389140) (lf 15638257831) (lf 15638257831)) (node (lf 3391797) (lf 9003002015344788996178) (lf 3391797) (lf 3391797))) (node (node (lf 270359) (lf 1080987067548958766) (lf 270359) (lf 270359)) (node (lf 1044949476048404616) (lf 1004410481391730744) (lf 1044949476048404616) (lf 1044949476048404616)) (node (lf 1153054011731804368) (lf 7674674288259443916838) (lf 1153054011731804368) (lf 1153054011731804368)) (lf 3342697))) (node (node (node (lf 11208417415) (lf 131954483134528) (lf 11208417415) (lf 11208417415)) (node (lf 1548459) (lf 1117024664016584800) (lf 1548459) (lf 1548459)) (node (lf 6107586579) (lf 15838576735) (lf 6107586579) (lf 6107586579)) (node (lf 114852675792889672658288700) (lf 16375513136) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 82209907356971112272592904) (lf 8043645186436697161744) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 9076653869361651925158) (lf 1099000914021089292) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 15101304989) (lf 666609713886167052) (lf 15101304989) (lf 15101304989)) (node (lf 3318163) (lf 9002956967253887303740) (lf 3318163) (lf 3318163))) (node (node (lf 828750302635278484) (lf 1080963976596471836) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 1564859) (lf 1004413778987139114) (lf 1564859) (lf 1564859)) (node (lf 16712016103) (lf 6789203541226405904404) (lf 16712016103) (lf 16712016103)) (lf 3440961)) (node (node (lf 1237135) (lf 1080983769550897206) (lf 1237135) (lf 1237135)) (node (lf 8634058124478159274122) (lf 14966816828) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 2007157) (lf 882798990016774186) (lf 2007157) (lf 2007157)) (lf 3391869))) (node (node (node (lf 1253513) (lf 1135024766928781398) (lf 1253513) (lf 1253513)) (node (lf 96218744414351) (lf 1004406080123928584) (lf 96218744414351) (lf 96218744414351)) (node (lf 7852417093) (lf 8707493781512778776584) (lf 7852417093) (lf 7852417093)) (node (lf 9335178535360133824700) (lf 8117459203021131530290) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 14161191059) (lf 1135039057157390352) (lf 14161191059) (lf 14161191059)) (node (lf 106115288719513) (lf 891794096455729172) (lf 106115288719513) (lf 106115288719513)) (node (lf 12987084341976450695200) (lf 9395634188) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 3408153) (lf 129755526299716) (lf 3408153) (lf 3408153))) (node (node (lf 14698111115) (lf 8043744272225569259548) (lf 14698111115) (lf 14698111115)) (node (lf 581699) (lf 122608700391472) (lf 581699) (lf 581699)) (node (lf 16846250155) (lf 103364025614356) (lf 16846250155) (lf 16846250155)) (lf 3359055)) (node (node (lf 6510092321) (lf 9298167921729048674362) (lf 6510092321) (lf 6510092321)) (node (lf 15906611397) (lf 1004423676336767044) (lf 15906611397) (lf 15906611397)) (node (lf 16712130791) (lf 120957688315946) (lf 16712130791) (lf 16712130791)) (lf 878307490117713936))) (node (node (node (lf 1155085) (lf 8264825971336519286800) (lf 1155085) (lf 1155085)) (node (lf 92487031319406406267060242) (lf 1062954524547579912) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 999917328870719638) (lf 990866690986606600) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 2056383) (lf 9002857885863061717048) (lf 2056383) (lf 2056383))) (node (node (lf 10470203538) (lf 7084387477402337886232) (lf 10470203538) (lf 10470203538)) (node (lf 7010609527555859234970) (lf 860280998456541222) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1925315) (lf 114358605185036) (lf 1925315) (lf 1925315)) (node (lf 3309863) (lf 115462680232016) (lf 3309863) (lf 3309863))) (node (node (lf 85837127663781805736230924) (lf 8043618181331607306286) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 13893165191) (lf 846774592856358962) (lf 13893165191) (lf 13893165191)) (node (lf 1957999) (lf 120956211920916) (lf 1957999) (lf 1957999)) (lf 3375457)) (node (node (lf 10846928735012479320070) (lf 1080987068756918336) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 114912858300615) (lf 936859785985917002) (lf 114912858300615) (lf 114912858300615)) (node (lf 136905775554793) (lf 1098979471933243440) (lf 136905775554793) (lf 136905775554793)) (lf 1116999920173121560))))) (node (node (node (node (node (lf 286725) (lf 927848736091652124) (lf 286725) (lf 286725)) (node (lf 11745419399) (lf 8043744299713359953998) (lf 11745419399) (lf 11745419399)) (node (lf 113813078204559) (lf 14966931530) (lf 113813078204559) (lf 113813078204559)) (node (lf 1153058410315284712) (lf 12616958000) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 1206980094371930116) (lf 6862891436130552741904) (lf 1206980094371930116) (lf 1206980094371930116)) (node (lf 102266796662930) (lf 1004384090159480844) (lf 102266796662930) (lf 102266796662930)) (node (lf 51133398278219) (lf 8707664918298619166728) (lf 51133398278219) (lf 51133398278219)) (node (lf 1958079) (lf 8117504242315940200504) (lf 1958079) (lf 1958079))) (node (node (lf 5838921751) (lf 8043645190834743672856) (lf 5838921751) (lf 5838921751)) (node (lf 1548349) (lf 1004403883113906214) (lf 1548349) (lf 1548349)) (node (lf 7047258181) (lf 115458116829196) (lf 7047258181) (lf 7047258181)) (node (lf 3309867) (lf 120960238452816) (lf 3309867) (lf 3309867))) (node (node (lf 121506840682645) (lf 8265006131814288850990) (lf 121506840682645) (lf 121506840682645)) (node (lf 15637995717) (lf 12819251250) (lf 15637995717) (lf 15637995717)) (node (lf 16175194287) (lf 9003001981259928535060) (lf 16175194287) (lf 16175194287)) (lf 3514795))) (node (node (node (lf 2617319431) (lf 878307492936286266) (lf 2617319431) (lf 2617319431)) (node (lf 10994520702000933650442) (lf 9150566962934502342742) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 15101206735) (lf 1004423677276291154) (lf 15101206735) (lf 15101206735)) (node (lf 16846315707) (lf 990906273405468720) (lf 16846315707) (lf 16846315707))) (node (node (lf 13892706439) (lf 9297942718657935556624) (lf 13892706439) (lf 13892706439)) (node (lf 1387172460931514418) (lf 936853735249412108) (lf 1387172460931514418) (lf 1387172460931514418)) (node (lf 8389402717) (lf 8707800026287440527368) (lf 8389402717) (lf 8389402717)) (node (lf 17249018049) (lf 108864268189756) (lf 17249018049) (lf 17249018049))) (node (node (lf 10330428896601853558792) (lf 9298140881439586730008) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 139100906021021) (lf 105014769352746) (lf 139100906021021) (lf 139100906021021)) (node (lf 15503777959) (lf 828743699055116308) (lf 15503777959) (lf 15503777959)) (node (lf 3424567) (lf 134155183489116) (lf 3424567) (lf 3424567))) (node (node (lf 778263) (lf 9298276001523035996206) (lf 778263) (lf 778263)) (node (lf 12175328519692063694914) (lf 12819300408) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 7718199347) (lf 8707709970787567370278) (lf 7718199347) (lf 7718199347)) (lf 3342701))) (node (node (node (lf 9739988966106397196292) (lf 963883583041880142) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 1548429) (lf 666607518017028104) (lf 1548429) (lf 1548429)) (node (lf 120410953375891) (lf 1062972122370768988) (lf 120410953375891) (lf 120410953375891)) (node (lf 141304224719085) (lf 1099005860212703280) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 936828446616682632) (lf 8265069165716397735952) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 4362543159) (lf 122605479002132) (lf 4362543159) (lf 4362543159)) (node (lf 794719) (lf 8707529812508821061644) (lf 794719) (lf 794719)) (node (lf 3293449) (lf 8560280145480326545468) (lf 3293449) (lf 3293449))) (node (node (lf 1946378251) (lf 9150422815860589019164) (lf 1946378251) (lf 1946378251)) (node (lf 96716463925156082222497824) (lf 1004423674591936554) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 1925227) (lf 7748434233061047418900) (lf 1925227) (lf 1925227)) (lf 3195205)) (node (node (lf 8191210140627507527822) (lf 8265006138411358617658) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 14832722117) (lf 891820491177246788) (lf 14832722117) (lf 14832722117)) (node (lf 1024117) (lf 1062942977795948586) (lf 1024117) (lf 1024117)) (lf 3359103))) (node (node (node (lf 5033271307) (lf 1117015865977405536) (lf 5033271307) (lf 5033271307)) (node (lf 1071961176664227982) (lf 909832137216704520) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 7852498965) (lf 8559955857719852957704) (lf 7852498965) (lf 7852498965)) (node (lf 1007711) (lf 8707800049377184710706) (lf 1007711) (lf 1007711))) (node (node (lf 1220629) (lf 8264843990133075312664) (lf 1220629) (lf 1220629)) (node (lf 12953526425) (lf 945837291984273428) (lf 12953526425) (lf 12953526425)) (node (lf 1153045214564941984) (lf 9002812825677532119052) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3440925) (lf 120959567364166) (lf 3440925) (lf 3440925))) (node (node (lf 18143888187405) (lf 1080987066340999196) (lf 18143888187405) (lf 18143888187405)) (node (lf 1663171) (lf 114362027737136) (lf 1663171) (lf 1663171)) (node (lf 1639378441399517284) (lf 107762072190996) (lf 1639378441399517284) (lf 1639378441399517284)) (lf 3293521)) (node (node (lf 10805780625) (lf 8043708263219759530048) (lf 10805780625) (lf 10805780625)) (node (lf 990906280788394124) (lf 1099000917779185732) (lf 990906280788394124) (lf 990906280788394124)) (node (lf 16577781975) (lf 828760191729549360) (lf 16577781975) (lf 16577781975)) (lf 1116999919636250640)))) (node (node (node (node (lf 1138823) (lf 1116999920441557020) (lf 1138823) (lf 1138823)) (node (lf 1035927981531652230) (lf 9298122896727891165262) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 8191291231262545068174) (lf 1099000918181838922) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 1153058410315186360) (lf 945863679390810160) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 10537279629) (lf 8264843985735028801552) (lf 10537279629) (lf 10537279629)) (node (lf 1089973376620322962) (lf 1004396184787566604) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 9224371956933029675210) (lf 9002839845076273135624) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 8658067577) (lf 120958627840056) (lf 8658067577) (lf 8658067577))) (node (node (lf 14429659287) (lf 9298023787849274884120) (lf 14429659287) (lf 14429659287)) (node (lf 4094124061) (lf 1004411579695415334) (lf 4094124061) (lf 4094124061)) (node (lf 1892455) (lf 134149814779916) (lf 1892455) (lf 1892455)) (node (lf 3178801) (lf 8707854109065387671632) (lf 3178801) (lf 3178801))) (node (node (lf 6936696433977169445004) (lf 1080977171944161326) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 15637995657) (lf 1062954527366152242) (lf 15637995657) (lf 15637995657)) (node (lf 16040911023) (lf 891803990382477350) (lf 16040911023) (lf 16040911023)) (lf 3228003))) (node (node (node (lf 4765048839) (lf 1008913531397734458) (lf 4765048839) (lf 4765048839)) (node (lf 12550791339) (lf 9298167937122211463254) (lf 12550791339) (lf 12550791339)) (node (lf 16175079633) (lf 14765514844) (lf 16175079633) (lf 16175079633)) (node (lf 2072701) (lf 14093533232) (lf 2072701) (lf 2072701))) (node (node (lf 26939175854089) (lf 9150404794865009737744) (lf 26939175854089) (lf 26939175854089)) (node (lf 1499191) (lf 9396019212) (lf 1499191) (lf 1499191)) (node (lf 15101305051) (lf 120955406614536) (lf 15101305051) (lf 15101305051)) (node (lf 9482761497348356702400) (lf 8707773033276978577468) (lf 9482761497348356702400) (lf 9482761497348356702400))) (node (node (lf 101715094462613) (lf 9298275989428408090648) (lf 101715094462613) (lf 101715094462613)) (node (lf 16980091037) (lf 1004403883382341674) (lf 16980091037) (lf 16980091037)) (node (lf 1621361843598311524) (lf 909808493555744788) (lf 1621361843598311524) (lf 1621361843598311524)) (node (lf 3391803) (lf 9003074078436385194076) (lf 3391803) (lf 3391803))) (node (node (lf 1319055) (lf 8265006136212335362102) (lf 1319055) (lf 1319055)) (node (lf 14698537163) (lf 1062972119954849848) (lf 14698537163) (lf 14698537163)) (node (lf 16443662515) (lf 114360350015526) (lf 16443662515) (lf 16443662515)) (lf 3424633))) (node (node (node (lf 1188963496839159812) (lf 131955221356622) (lf 1188963496839159812) (lf 1188963496839159812)) (node (lf 1433647) (lf 105012487651336) (lf 1433647) (lf 1433647)) (node (lf 981902380672499858) (lf 1099008066416705644) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 139104664527037) (lf 101167015591986) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 1204243) (lf 8265123208911926280208) (lf 1204243) (lf 1204243)) (node (lf 66524816023607) (lf 1004403881905946644) (lf 66524816023607) (lf 66524816023607)) (node (lf 1843423) (lf 765688905688498188) (lf 1843423) (lf 1843423)) (node (lf 3244301) (lf 9003074060844199149628) (lf 3244301) (lf 3244301))) (node (node (lf 10537361555) (lf 1080969474154692636) (lf 10537361555) (lf 10537361555)) (node (lf 106115557171361) (lf 1099000916034355242) (lf 106115557171361) (lf 106115557171361)) (node (lf 7181262891) (lf 7674674278363839266836) (lf 7181262891) (lf 7181262891)) (lf 3211591)) (node (node (lf 4362346525) (lf 8265069188806141919290) (lf 4362346525) (lf 4362346525)) (node (lf 14832722061) (lf 1004417079266902084) (lf 14832722061) (lf 14832722061)) (node (lf 16645005554) (lf 101166478721066) (lf 16645005554) (lf 16645005554)) (lf 3506559))) (node (node (node (lf 11476770955) (lf 1135043458626453624) (lf 11476770955) (lf 11476770955)) (node (lf 1369129474381430800) (lf 1004418174752014344) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 1531287651154952212) (lf 8707628889501600137224) (lf 1531287651154952212) (lf 1531287651154952212)) (node (lf 2105591) (lf 9003001997752602951730) (lf 2105591) (lf 2105591))) (node (node (lf 204821) (lf 8264925054926368129048) (lf 204821) (lf 204821)) (node (lf 1116998273120780440) (lf 14966489108) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 876645) (lf 7674692288364302270476) (lf 876645) (lf 876645)) (node (lf 3408159) (lf 8707800062571324244042) (lf 3408159) (lf 3408159))) (node (node (lf 51131384569877) (lf 9298275991627431346204) (lf 51131384569877) (lf 51131384569877)) (node (lf 1630279) (lf 1826864) (lf 1630279) (lf 1630279)) (node (lf 200119438647396) (lf 7748569341049868779540) (lf 200119438647396) (lf 200119438647396)) (lf 3408215)) (node (node (lf 15100813457) (lf 8043744292016778559552) (lf 15100813457) (lf 15100813457)) (node (lf 1062970472298741900) (lf 13288333382) (lf 1062970472298741900) (lf 1062970472298741900)) (node (lf 66528306077753) (lf 11945787440) (lf 66528306077753) (lf 66528306077753)) (lf 878304192119652376)))) (node (node (node (node (lf 106662426919046) (lf 878304194132918326) (lf 106662426919046) (lf 106662426919046)) (node (lf 12416508041) (lf 9298140911126400680014) (lf 12416508041) (lf 12416508041)) (node (lf 1712209) (lf 1004423677142073424) (lf 1712209) (lf 1712209)) (node (lf 8389615707) (lf 13288128560) (lf 8389615707) (lf 8389615707))) (node (node (lf 3154255887) (lf 6715398548333900709904) (lf 3154255887) (lf 3154255887)) (node (lf 4094058517) (lf 1004403881369075724) (lf 4094058517) (lf 4094058517)) (node (lf 9224371956382669815962) (lf 8707709954294892953608) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 8658034753) (lf 8707854095871248138296) (lf 8658034753) (lf 8658034753))) (node (node (lf 14429642887) (lf 1080977170467766296) (lf 14429642887) (lf 14429642887)) (node (lf 8389140541) (lf 990896932522786854) (lf 8389140541) (lf 8389140541)) (node (lf 16040927463) (lf 9003074034455920082956) (lf 16040927463) (lf 16040927463)) (node (lf 3326257) (lf 9003074071839315427408) (lf 3326257) (lf 3326257))) (node (node (lf 8117414155484147122316) (lf 8265123225404600696878) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 15638077577) (lf 1099000916571226162) (lf 15638077577) (lf 15638077577)) (node (lf 1153054011731837160) (lf 1044926379994775590) (lf 1153054011731837160) (lf 1153054011731837160)) (lf 3211625))) (node (node (node (lf 13355786375) (lf 927848738507571264) (lf 13355786375) (lf 13355786375)) (node (lf 15772115115) (lf 9298167939321234718810) (lf 15772115115) (lf 15772115115)) (node (lf 6107619411) (lf 15570108511) (lf 6107619411) (lf 6107619411)) (node (lf 68727329235005) (lf 14764703792) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 44533509398541) (lf 9150422809263519252496) (lf 44533509398541) (lf 44533509398541)) (node (lf 93696104730989123407855638) (lf 1062954524816015372) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 14832853149) (lf 9003001974662858768392) (lf 14832853149) (lf 14832853149)) (node (lf 3219847) (lf 8707800054874742849596) (lf 3219847) (lf 3219847))) (node (node (lf 101715631349897) (lf 9150368772665060474908) (lf 101715631349897) (lf 101715631349897)) (node (lf 516151) (lf 1004410480452206634) (lf 516151) (lf 516151)) (node (lf 197920146923620) (lf 1044916484390125588) (lf 197920146923620) (lf 197920146923620)) (lf 3350935)) (node (node (lf 1269903) (lf 8265105215404137693238) (lf 1269903) (lf 1269903)) (node (lf 14698504331) (lf 1004417078730031164) (lf 14698504331) (lf 14698504331)) (node (lf 16846315699) (lf 129753513033766) (lf 16846315699) (lf 16846315699)) (lf 3187075))) (node (node (node (lf 10268844169) (lf 131955757334563) (lf 10268844169) (lf 10268844169)) (node (lf 91277957943850287122169870) (lf 860288693024784392) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 6241804357) (lf 6789032397843495747592) (lf 6241804357) (lf 6241804357)) (node (lf 9445872513900345131196) (lf 103366038880306) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 10134659219) (lf 9150593946049359642640) (lf 10134659219) (lf 10134659219)) (node (lf 8120639513) (lf 882810540257738772) (lf 8120639513) (lf 8120639513)) (node (lf 1843297) (lf 846753699786522636) (lf 1843297) (lf 1843297)) (node (lf 3408145) (lf 9002956971651933814852) (lf 3408145) (lf 3408145))) (node (node (lf 12550627475) (lf 8043708243428550230044) (lf 12550627475) (lf 12550627475)) (node (lf 1153027620231151776) (lf 105015977410608) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 16040943819) (lf 7453331363877431509012) (lf 16040943819) (lf 16040943819)) (lf 3195211)) (node (node (lf 6509830169) (lf 8265123232001670463546) (lf 6509830169) (lf 6509830169)) (node (lf 15906611409) (lf 13154115652) (lf 15906611409) (lf 15906611409)) (node (lf 8121147447) (lf 107763548586026) (lf 8121147447) (lf 8121147447)) (lf 783705504496336912))) (node (node (node (lf 11476885643) (lf 7084234350616960499728) (lf 11476885643) (lf 11476885643)) (node (lf 3691405331) (lf 1004423672310235144) (lf 3691405331) (lf 3691405331)) (node (lf 12618104422856248573974) (lf 882780298319101960) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 2056439) (lf 103366441533496) (lf 2056439) (lf 2056439))) (node (node (lf 85772108734610) (lf 8264961083723387158552) (lf 85772108734610) (lf 85772108734610)) (node (lf 94905178124558541550665754) (lf 1062972117538930708) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1990887) (lf 9002857861673805905932) (lf 1990887) (lf 1990887)) (node (lf 3162407) (lf 134153975529546) (lf 3162407) (lf 3162407))) (node (node (lf 85837127663781805736280084) (lf 9150404811357684154414) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 12027736550504384708614) (lf 129757338239024) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 16980517101) (lf 115458653700116) (lf 16980517101) (lf 16980517101)) (lf 3391835)) (node (node (lf 352291) (lf 8265123235300205346880) (lf 352291) (lf 352291)) (node (lf 43435743043599) (lf 1062958376529264710) (lf 43435743043599) (lf 43435743043599)) (node (lf 13872496543863466164280) (lf 846777889042399280) (lf 13872496543863466164280) (lf 13872496543863466164280)) (lf 981891931351760920)))) (node (node (node (node (lf 1409392645) (lf 1008913531129298998) (lf 1409392645) (lf 1409392645)) (node (lf 1908921) (lf 1117024662808625230) (lf 1908921) (lf 1908921)) (node (lf 184723389923344) (lf 1099000918584492112) (lf 184723389923344) (lf 184723389923344)) (node (lf 16980599019) (lf 990902974870536240) (lf 16980599019) (lf 16980599019))) (node (node (lf 13892722831) (lf 8043564121643404345360) (lf 13892722831) (lf 13892722831)) (node (lf 7852236857) (lf 1004410478438940684) (lf 7852236857) (lf 7852236857)) (node (lf 53332555816989) (lf 8707773004689676255240) (lf 53332555816989) (lf 53332555816989)) (node (lf 17249050849) (lf 107764756545596) (lf 17249050849) (lf 17249050849))) (node (node (lf 31337759285257) (lf 1080981568514342936) (lf 31337759285257) (lf 31337759285257)) (node (lf 106115557187741) (lf 1062954526560845862) (lf 106115557187741) (lf 106115557187741)) (node (lf 16040911047) (lf 765693303735009300) (lf 16040911047) (lf 16040911047)) (node (lf 3424565) (lf 8707908153360427843666) (lf 3424565) (lf 3424565))) (node (node (lf 778273) (lf 9150593962542034059310) (lf 778273) (lf 778273)) (node (lf 127556637982856) (lf 891817741928415288) (lf 127556637982856) (lf 127556637982856)) (node (lf 1153054011597586640) (lf 101166210285606) (lf 1153054011597586640) (lf 1153054011597586640)) (lf 3178861))) (node (node (node (lf 13355901063) (lf 1116998268757737507) (lf 13355901063) (lf 13355901063)) (node (lf 1400973) (lf 1135039062526099552) (lf 1400973) (lf 1400973)) (node (lf 63228026216531) (lf 15839518828) (lf 63228026216531) (lf 63228026216531)) (node (lf 114852675792889672121417788) (lf 1044956066809086000) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 82209907429036952849072140) (lf 8265006115321614434320) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 9076653869361651925142) (lf 860278798225293332) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 139103322218653) (lf 7674512144379207122956) (lf 139103322218653) (lf 139103322218653)) (node (lf 3350935) (lf 120958896275516) (lf 3350935) (lf 3350935))) (node (node (lf 828746454143238280) (lf 9297978754052024352796) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 1564855) (lf 936853737262678058) (lf 1564855) (lf 1564855)) (node (lf 1908967) (lf 6936777493816350752788) (lf 1908967) (lf 1908967)) (lf 3506497)) (node (node (lf 1564823) (lf 9298140897932261146678) (lf 1564823) (lf 1564823)) (node (lf 14027415749) (lf 1004423675799896124) (lf 14027415749) (lf 14027415749)) (node (lf 8121131123) (lf 909820588183650346) (lf 8121131123) (lf 8121131123)) (lf 3416479))) (node (node (node (lf 1138699) (lf 1008926176385433690) (lf 1138699) (lf 1138699)) (node (lf 131403384971407) (lf 882810539452432392) (lf 131403384971407) (lf 131403384971407)) (node (lf 5570600981) (lf 9002641686692668473352) (lf 5570600981) (lf 5570600981)) (node (lf 9445872510601273245884) (lf 8117477217419641045042) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 12013723795) (lf 9298275985030361579536) (lf 12013723795) (lf 12013723795)) (node (lf 136902151184567) (lf 1004411578487455764) (lf 136902151184567) (lf 136902151184567)) (node (lf 106390194929471084095471648) (lf 990868890009862156) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 3424537) (lf 134153572876356) (lf 3424537) (lf 3424537))) (node (node (lf 14698373275) (lf 8265105201110486532124) (lf 14698373275) (lf 14698373275)) (node (lf 614467) (lf 108864469516336) (lf 614467) (lf 614467)) (node (lf 15772246187) (lf 8117414150532183326740) (lf 15772246187) (lf 15772246187)) (lf 3457359)) (node (node (lf 10805813401) (lf 1117024661466447930) (lf 10805813401) (lf 10805813401)) (node (lf 14832672909) (lf 1044942878508122180) (lf 14832672909) (lf 14832672909)) (node (lf 16712130775) (lf 129753781469226) (lf 16712130775) (lf 16712130775)) (lf 927848735286345744))) (node (node (node (lf 15944059559947) (lf 1080947483116503056) (lf 15944059559947) (lf 15944059559947)) (node (lf 102816619585683) (lf 1062924286098661384) (lf 102816619585683) (lf 102816619585683)) (node (lf 1108007568553951382) (lf 1044909887320358920) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 2023663) (lf 107764488110136) (lf 2023663) (lf 2023663))) (node (node (lf 10470228117) (lf 1080966175351324696) (lf 10470228117) (lf 10470228117)) (node (lf 9224227824150620029098) (lf 105014500917286) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1990851) (lf 8117504218126684389388) (lf 1990851) (lf 1990851)) (node (lf 3326247) (lf 8117513262709334491216) (lf 3326247) (lf 3326247))) (node (node (lf 86322065875085) (lf 8264979110216524578862) (lf 86322065875085) (lf 86322065875085)) (node (lf 15503909063) (lf 1004406082942500914) (lf 15503909063) (lf 15503909063)) (node (lf 7449731119) (lf 127553281785876) (lf 7449731119) (lf 7449731119)) (lf 3408225)) (node (node (lf 10847144912193109418018) (lf 9298167925027583557696) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 131405666967751) (lf 1004417079669555274) (lf 131405666967751) (lf 131405666967751)) (node (lf 136905775554745) (lf 882808885621522480) (lf 136905775554745) (lf 136905775554745)) (lf 1135014318682636312))))) (node (node (node (node (node (lf 548869) (lf 981891931620196380) (lf 548869) (lf 548869)) (node (lf 15503581351) (lf 8265105228598277226574) (lf 15503581351) (lf 15503581351)) (node (lf 131405532717199) (lf 1004423676739420234) (lf 131405532717199) (lf 131405532717199)) (node (lf 9445854497302812360888) (lf 990895278289027120) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 10537246859) (lf 7084252365015470014480) (lf 10537246859) (lf 10537246859)) (node (lf 133053390700723) (lf 860278797688422412) (lf 133053390700723) (lf 133053390700723)) (node (lf 104576584825608357357961242) (lf 9002812823478508863496) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 1827007) (lf 8707800052675719594040) (lf 1827007) (lf 1827007))) (node (node (lf 10268893331) (lf 8265006119719660945432) (lf 10268893331) (lf 10268893331)) (node (lf 4362575931) (lf 860290894061338662) (lf 4362575931) (lf 4362575931)) (node (lf 7852630117) (lf 8707809035685718540300) (lf 7852630117) (lf 7852630117)) (node (lf 3326251) (lf 127557308317776) (lf 3326251) (lf 3326251))) (node (node (lf 103914386137229) (lf 1080969475362652206) (lf 103914386137229) (lf 103914386137229)) (node (lf 13356277897) (lf 14966734898) (lf 13356277897) (lf 13356277897)) (node (lf 16040943823) (lf 8707908119275567382548) (lf 16040943823) (lf 16040943823)) (lf 3539297))) (node (node (node (lf 4764803079) (lf 927848738104918074) (lf 4764803079) (lf 4764803079)) (node (lf 10994736881380318601250) (lf 9298140915524447191126) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 1843409) (lf 1062972121699680338) (lf 1843409) (lf 1843409)) (node (lf 16846250203) (lf 1044949469739221040) (lf 16846250203) (lf 16846250203))) (node (node (lf 13892968591) (lf 7084369458605781860368) (lf 13892968591) (lf 13892968591)) (node (lf 11363716799950966112276) (lf 945860934504169484) (lf 11363716799950966112276) (lf 11363716799950966112276)) (node (lf 6510321693) (lf 9002947931467330224136) (lf 6510321693) (lf 6510321693)) (node (lf 17248952545) (lf 8117459208518689669180) (lf 17248952545) (lf 17248952545))) (node (node (lf 10330428900450345598984) (lf 1080987066072563736) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 12953559197) (lf 122606955397162) (lf 12953559197) (lf 12953559197)) (node (lf 9076870068535266164902) (lf 846758097833033748) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3506487) (lf 129757942218856) (lf 3506487) (lf 3506487))) (node (node (lf 86441664369572614215221262) (lf 7084387493895012302902) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 12175256455500754599946) (lf 14966784056) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 16577896691) (lf 9002857875967457067046) (lf 16577896691) (lf 16577896691)) (lf 3482023))) (node (node (node (lf 1188959098322862084) (lf 981897981551394894) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 1941693) (lf 1004384089891045384) (lf 1941693) (lf 1941693)) (node (lf 133605092909203) (lf 1099000919389798492) (lf 133605092909203) (lf 133605092909203)) (node (lf 141304224719069) (lf 1099008059235991600) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 936836693155233932) (lf 1080977169930895376) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 3825655833) (lf 1004400583371014164) (lf 3825655833) (lf 3825655833)) (node (lf 778331) (lf 6936723446222775697420) (lf 778331) (lf 778331)) (node (lf 3326217) (lf 8707854098070271393852) (lf 3326217) (lf 3326217))) (node (node (lf 3959660571) (lf 9297996768450533867548) (lf 3959660571) (lf 3959660571)) (node (lf 96718788228421268288241696) (lf 1044940128319766570) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 8255283307) (lf 97866467393556) (lf 8255283307) (lf 8255283307)) (lf 3227973)) (node (node (lf 1318945) (lf 1080969476167958586) (lf 1318945) (lf 1318945)) (node (lf 15906463941) (lf 1004411581708681284) (lf 15906463941) (lf 15906463941)) (node (lf 139104933028083) (lf 1098971775351783466) (lf 139104933028083) (lf 139104933028083)) (lf 3383707))) (node (node (node (lf 5033517067) (lf 1135030264486920288) (lf 5033517067) (lf 5033517067)) (node (lf 35737416622097) (lf 1004413776705437704) (lf 35737416622097) (lf 35737416622097)) (node (lf 7852302357) (lf 8707529810309797806088) (lf 7852302357) (lf 7852302357)) (node (lf 974943) (lf 9002947954557074407474) (lf 974943) (lf 974943))) (node (node (lf 1946329107) (lf 1080949682676662296) (lf 1946329107) (lf 1946329107)) (node (lf 16711688377) (lf 1004418175557320724) (lf 16711688377) (lf 16711688377)) (node (lf 9445746397716005126304) (lf 7674674273965792755724) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 3490077) (lf 127556637229126) (lf 3490077) (lf 3490077))) (node (node (lf 33537319477261) (lf 9298167905236374257692) (lf 33537319477261) (lf 33537319477261)) (node (lf 1728707) (lf 122609505796144) (lf 1728707) (lf 1728707)) (node (lf 200118431989860) (lf 8117450179329202356244) (lf 200118431989860) (lf 200118431989860)) (lf 3391829)) (node (node (lf 12953329817) (lf 8265069192104676802624) (lf 12953329817) (lf 12953329817)) (node (lf 1062963874826322060) (lf 909835989198389318) (lf 1062963874826322060) (lf 1062963874826322060)) (node (lf 16577781943) (lf 846774590507466800) (lf 16577781943) (lf 16577781943)) (lf 1135014318145765392)))) (node (node (node (node (lf 1204359) (lf 1135014318951071772) (lf 1204359) (lf 1204359)) (node (lf 1515687) (lf 8265123242996786741326) (lf 1515687) (lf 1515687)) (node (lf 8781650092566125297806) (lf 1004418179583852624) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 1153058410180968632) (lf 13153894448) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 10537279629) (lf 1080949682139791376) (lf 10537279629) (lf 10537279629)) (node (lf 4094107699) (lf 105012756086796) (lf 4094107699) (lf 4094107699)) (node (lf 8191345281055680184474) (lf 7674692286165279014920) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 8658067553) (lf 127555697705016) (lf 8658067553) (lf 8658067553))) (node (node (lf 12282159251) (lf 7896134288639582126104) (lf 12282159251) (lf 12282159251)) (node (lf 8389107771) (lf 909832139229970470) (lf 8389107771) (lf 8389107771)) (node (lf 7047274567) (lf 8707854071681992327180) (lf 7047274567) (lf 7047274567)) (node (lf 3211569) (lf 9003002014245277368400) (lf 3211569) (lf 3211569))) (node (node (lf 8117288054694580748428) (lf 9150512897748741242926) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 15638077637) (lf 1062972119552196658) (lf 15638077637) (lf 15638077637)) (node (lf 16040714415) (lf 909818389160394790) (lf 16040714415) (lf 16040714415)) (lf 3309923))) (node (node (node (lf 9597689991) (lf 131954483085370) (lf 9597689991) (lf 9597689991)) (node (lf 11745452171) (lf 1117024663345496150) (lf 11745452171) (lf 11745452171)) (node (lf 15101206673) (lf 14764728412) (lf 15101206673) (lf 15101206673)) (node (lf 70926889492541) (lf 990907372917112880) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 44533509398543) (lf 7084387473004291375120) (lf 44533509398543) (lf 44533509398543)) (node (lf 31339772796967) (lf 14966423564) (lf 31339772796967) (lf 31339772796967)) (node (lf 139103322218715) (lf 129751499767816) (lf 139103322218715) (lf 139103322218715)) (node (lf 3162371) (lf 114361826410556) (lf 3162371) (lf 3162371))) (node (node (lf 88520954912905) (lf 6862972507520915324956) (lf 88520954912905) (lf 88520954912905)) (node (lf 1135012671898730652) (lf 860290894329774122) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 197919140266084) (lf 945837291111579668) (lf 197919140266084) (lf 197919140266084)) (lf 3440955)) (node (node (lf 1564833) (lf 1080969475899523126) (lf 1564833) (lf 1564833)) (node (lf 15772278987) (lf 882810542942093372) (lf 15772278987) (lf 15772278987)) (node (lf 16577880275) (lf 8707800042780114944038) (lf 16577880275) (lf 16577880275)) (lf 3449251))) (node (node (node (lf 10268778631) (lf 1117005970372755534) (lf 10268778631) (lf 10268778631)) (node (lf 26941189349415) (lf 122604673695752) (lf 26941189349415) (lf 26941189349415)) (node (lf 1089988771729391762) (lf 5460866824533992112136) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 139104664395965) (lf 9002839868166017318962) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 3422724115) (lf 1080983767000760336) (lf 3422724115) (lf 3422724115)) (node (lf 66524279136281) (lf 860290892853379092) (lf 66524279136281) (lf 66524279136281)) (node (lf 1827035) (lf 8707628891700623392780) (lf 1827035) (lf 1827035)) (node (lf 3293453) (lf 114362363281476) (lf 3293453) (lf 3293453))) (node (node (lf 10537361547) (lf 9150449837458353291292) (lf 10537361547) (lf 10537361547)) (node (lf 869299194305118368) (lf 122607492284464) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 16040960235) (lf 101165002326036) (lf 16040960235) (lf 16040960235)) (lf 3227975)) (node (node (lf 6509830173) (lf 1080977172749467706) (lf 6509830173) (lf 6509830173)) (node (lf 14832771269) (lf 945863686705791044) (lf 14832771269) (lf 14832771269)) (node (lf 16913441010) (lf 9002839863767970807850) (lf 16913441010) (lf 16913441010)) (lf 3539327))) (node (node (node (lf 13624254603) (lf 5756068777307456864272) (lf 13624254603) (lf 13624254603)) (node (lf 167130062790672) (lf 12818907144) (lf 167130062790672) (lf 167130062790672)) (node (lf 1761367) (lf 801715503818473480) (lf 1761367) (lf 1761367)) (node (lf 2105583) (lf 9003056040948131495986) (lf 2105583) (lf 2105583))) (node (node (lf 1946329093) (lf 1080959578281459736) (lf 1946329093) (lf 1946329093)) (node (lf 1531963) (lf 1004423673115541524) (lf 1531963) (lf 1531963)) (node (lf 876647) (lf 103363488743436) (lf 876647) (lf 876647)) (node (lf 3440927) (lf 9002947967751213940810) (lf 3440927) (lf 3440927))) (node (node (lf 51131384569869) (lf 6863008546213539004462) (lf 51131384569869) (lf 51131384569869)) (node (lf 12027736550504854511682) (lf 122610311200816) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 16980484331) (lf 114359142055956) (lf 16980484331) (lf 16980484331)) (lf 3424599)) (node (node (lf 15101075617) (lf 8265105220901695832128) (lf 15101075617) (lf 15101075617)) (node (lf 1695823) (lf 14966898758) (lf 1695823) (lf 1695823)) (node (lf 70926621024313) (lf 990889780730806320) (lf 70926621024313) (lf 70926621024313)) (lf 878307490654584856)))) (node (node (node (node (lf 872488965) (lf 927848737836482614) (lf 872488965) (lf 872488965)) (node (lf 15637880999) (lf 1080987069696442446) (lf 15637880999) (lf 15637880999)) (node (lf 53331750412305) (lf 1044949475577888848) (lf 53331750412305) (lf 53331750412305)) (node (lf 8389615675) (lf 1044943972181000240) (lf 8389615675) (lf 8389615675))) (node (node (lf 5301739535) (lf 6862972500923845558288) (lf 5301739535) (lf 5301739535)) (node (lf 7852236851) (lf 860290892316508172) (lf 7852236851) (lf 7852236851)) (node (lf 1810525) (lf 9002857859474782650376) (lf 1810525) (lf 1810525)) (node (lf 8657838145) (lf 9003002001051137835064) (lf 8657838145) (lf 8657838145))) (node (node (lf 14429905047) (lf 9150512885654113337368) (lf 14429905047) (lf 14429905047)) (node (lf 68723839311901) (lf 1004423674323501094) (lf 68723839311901) (lf 68723839311901)) (node (lf 16577798375) (lf 747678905225494548) (lf 16577798375) (lf 16577798375)) (node (lf 3162419) (lf 120960372670546) (lf 3162419) (lf 3162419))) (node (node (lf 8117414157133615890572) (lf 1080983769014026286) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 127557309087940) (lf 1004406083345154104) (lf 127557309087940) (lf 127557309087940)) (node (lf 1085498367919587536) (lf 1062940778772693030) (lf 1085498367919587536) (lf 1085498367919587536)) (lf 3228009))) (node (node (node (lf 11208351879) (lf 981891934036115520) (lf 11208351879) (lf 11208351879)) (node (lf 102816082649227) (lf 1117024663613931610) (lf 102816082649227) (lf 102816082649227)) (node (lf 5839151123) (lf 15571083368) (lf 5839151123) (lf 5839151123)) (node (lf 68726792364093) (lf 15570108464) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 44533509398537) (lf 9297996761853464100880) (lf 44533509398537) (lf 44533509398537)) (node (lf 93696104730989123407757334) (lf 1062972117002059788) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 139103053766813) (lf 8707908112678497615880) (lf 139103053766813) (lf 139103053766813)) (node (lf 3227907) (lf 9002947960054632546364) (lf 3227907) (lf 3227907))) (node (node (lf 6789122479188201341064) (lf 9297942725255005323292) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 516143) (lf 891817740988891178) (lf 516143) (lf 516143)) (node (lf 136905372803303) (lf 1062930883168043028) (lf 136905372803303) (lf 136905372803303)) (lf 3375425)) (node (node (lf 1564827) (lf 1080981570527608886) (lf 1564827) (lf 1564827)) (node (lf 129207314800843) (lf 1004418178241675324) (lf 129207314800843) (lf 129207314800843)) (node (lf 16309182643) (lf 134151559610406) (lf 16309182643) (lf 16309182643)) (lf 3219847))) (node (node (node (lf 10268844169) (lf 131955758227542) (lf 10268844169) (lf 10268844169)) (node (lf 91277957943850287122137102) (lf 1004403881100640264) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 7852499027) (lf 6936606350433440595976) (lf 7852499027) (lf 7852499027)) (node (lf 9445872513900345000124) (lf 9002857882564526833714) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 10403094675) (lf 9298167898639304491024) (lf 10403094675) (lf 10403094675)) (node (lf 66524816023577) (lf 882786897200971796) (lf 66524816023577) (lf 66524816023577)) (node (lf 12987084341976450695248) (lf 882782497342357516) (lf 12987084341976450695248) (lf 12987084341976450695248)) (node (lf 3457297) (lf 120959433146436) (lf 3457297) (lf 3457297))) (node (node (lf 14698111123) (lf 8265069172313467502620) (lf 14698111123) (lf 14698111123)) (node (lf 1153027620231119008) (lf 122608163455024) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 16040943787) (lf 7674692292762348781588) (lf 16040943787) (lf 16040943787)) (lf 3244363)) (node (node (lf 4362346513) (lf 1080983769819332666) (lf 4362346513) (lf 4362346513)) (node (lf 14832771213) (lf 14966882372) (lf 14832771213) (lf 14832771213)) (node (lf 7986667575) (lf 114360618450986) (lf 7986667575) (lf 7986667575)) (lf 878301992559493136))) (node (node (node (lf 13624500363) (lf 7895891089861657165840) (lf 13624500363) (lf 13624500363)) (node (lf 7717969971) (lf 1044940126038065160) (lf 7717969971) (lf 7717969971)) (node (lf 118211661586583) (lf 945830694041813000) (lf 118211661586583) (lf 118211661586583)) (node (lf 2056431) (lf 8117414170323392626744) (lf 2056431) (lf 2056431))) (node (node (lf 85772108734610) (lf 1080963976328036376) (lf 85772108734610) (lf 85772108734610)) (node (lf 94905178124558541550600218) (lf 1098983322371915796) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1892547) (lf 107761535320076) (lf 1892547) (lf 1892547)) (node (lf 3211559) (lf 8707854105766852788298) (lf 3211559) (lf 3211559))) (node (node (lf 85837127663781805736280076) (lf 9297978763947629002798) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 14430101703) (lf 134155384815664) (lf 14430101703) (lf 14430101703)) (node (lf 1974509) (lf 8117513229723985657876) (lf 1974509) (lf 1974509)) (lf 3490139)) (node (node (lf 417827) (lf 1080983770221985856) (lf 417827) (lf 417827)) (node (lf 100949364644900102929465358) (lf 1062972120894373958) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 13872528070710259417144) (lf 936849882931986480) (lf 13872528070710259417144) (lf 13872528070710259417144)) (lf 1008913529116033048)))) (node (node (node (node (lf 4630618117) (lf 131954483052598) (lf 4630618117) (lf 4630618117)) (node (lf 1908873) (lf 1135039061318139982) (lf 1908873) (lf 1908873)) (node (lf 184724396580880) (lf 14094426194) (lf 184724396580880) (lf 184724396580880)) (node (lf 16980599003) (lf 1044946171204288560) (lf 16980599003) (lf 16980599003))) (node (node (lf 11745222795) (lf 8264925050528321617936) (lf 11745222795) (lf 11745222795)) (node (lf 7852204053) (lf 891817738975625228) (lf 7852204053) (lf 7852204053)) (node (lf 8389369947) (lf 114358336749576) (lf 8389369947) (lf 8389369947)) (node (lf 17249050817) (lf 8117450201319434911804) (lf 17249050817) (lf 17249050817))) (node (node (lf 84626873552489231146975240) (lf 8265123213309972791320) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 139101174472891) (lf 1062972118746890278) (lf 139101174472891) (lf 139101174472891)) (node (lf 16040911015) (lf 93468420816916) (lf 16040911015) (lf 16040911015)) (node (lf 3506485) (lf 9003074072938827055186) (lf 3506485) (lf 3506485))) (node (node (lf 221207) (lf 9298167915131978907694) (lf 221207) (lf 221207)) (node (lf 127557309087880) (lf 1004413779926663224) (lf 127557309087880) (lf 127557309087880)) (node (lf 1990771) (lf 7231970444888118886438) (lf 1990771) (lf 1990771)) (lf 3195245))) (node (node (node (lf 13356032135) (lf 1116998268757762112) (lf 13356032135) (lf 13356032135)) (node (lf 1941675) (lf 1135043461646352504) (lf 1941675) (lf 1941675)) (node (lf 50033618214931) (lf 16376127604) (lf 50033618214931) (lf 50033618214931)) (node (lf 114852675792886373586534460) (lf 1062970465587003440) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 114908697043081) (lf 1080969473349386256) (lf 114908697043081) (lf 114908697043081)) (node (lf 9076653869361651826838) (lf 1004393986301149204) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 16980353181) (lf 81373255860236) (lf 16980353181) (lf 16980353181)) (node (lf 3178761) (lf 127555966140476) (lf 3178761) (lf 3178761))) (node (node (lf 828750302635278472) (lf 7084387479601361141788) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 1564847) (lf 1004418177033715754) (lf 1564847) (lf 1564847)) (node (lf 16712081641) (lf 7231925398996240449556) (lf 16712081641) (lf 16712081641)) (lf 3522881)) (node (node (lf 1826967) (lf 1080987068085829686) (lf 1826967) (lf 1826967)) (node (lf 14832771275) (lf 1044940129527726140) (lf 14832771275) (lf 14832771275)) (node (lf 8389599349) (lf 945849385739485226) (lf 8389599349) (lf 8389599349)) (lf 3441021))) (node (node (node (lf 1006739467) (lf 1117012567442522202) (lf 1006739467) (lf 1006739467)) (node (lf 855780147877691534) (lf 1004410478170505224) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 7852417045) (lf 666607514862911496) (lf 7852417045) (lf 7852417045)) (node (lf 1056887) (lf 9002920932959310135346) (lf 1056887) (lf 1056887))) (node (node (lf 12013756563) (lf 6420169582758764707864) (lf 12013756563) (lf 12013756563)) (node (lf 12416639129) (lf 909808494965243924) (lf 12416639129) (lf 12416639129)) (node (lf 12987084341976450596896) (lf 1044912086343614476) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 3490073) (lf 9003002007648207601732) (lf 3490073) (lf 3490073))) (node (node (lf 1286173) (lf 8265123215508996046876) (lf 1286173) (lf 1286173)) (node (lf 680003) (lf 122608834625584) (lf 680003) (lf 680003)) (node (lf 9224444023324234301610) (lf 8707709960891962720276) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3490127)) (node (node (lf 10805813393) (lf 1135039059975962682) (lf 10805813393) (lf 10805813393)) (node (lf 15906414733) (lf 1062957277017636932) (lf 15906414733) (lf 15906414733)) (node (lf 16712130743) (lf 134151828045866) (lf 16712130743) (lf 16712130743)) (lf 981891930814890000))) (node (node (node (lf 1206973497100812292) (lf 9150269686876188377104) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 133603213631667) (lf 1062972116733624328) (lf 133603213631667) (lf 133603213631667)) (node (lf 1108007568553853078) (lf 1062924286098276360) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 2023647) (lf 108863999754296) (lf 2023647) (lf 2023647))) (node (node (lf 1237015) (lf 9150422813661565763608) (lf 1237015) (lf 1237015)) (node (lf 9224227824150620029082) (lf 860285396503117862) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 133056612319426) (lf 8560226075896518934540) (lf 133056612319426) (lf 133056612319426)) (node (lf 3162411) (lf 8560235120479169036368) (lf 3162411) (lf 3162411))) (node (node (lf 103914386186389) (lf 1080966176827719726) (lf 103914386186389) (lf 103914386186389)) (node (lf 14430036103) (lf 882810542271004722) (lf 14430036103) (lf 14430036103)) (node (lf 16175194347) (lf 129752305074196) (lf 16175194347) (lf 16175194347)) (lf 3440993)) (node (node (lf 10847144907794593103878) (lf 1117024661869101120) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 114912858267791) (lf 1004418179181199434) (lf 114912858267791) (lf 114912858267791)) (node (lf 141303956283625) (lf 909830483788398640) (lf 141303956283625) (lf 141303956283625)) (lf 878301993364799516))))))
set_option maxRecDepth 524288 in
private def p29071 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x104215dc33d05750afe19e82be85830cf4160444b86ce112a181c33b06050bf619d82fc85f70cec17d444d86ce1132240c4d1090111fe268847e88fb134423e42b9867a0ae215ec33d057926c604f89b09e970cec7a5438186c60e02228c36708a111e6268847888f7134423d435186720d421a9c33906a50d3e19c834e89cb13342724495899e1252248c4cf0921123e267848e8927133c24944e3899a138a270c4cd09c1139e26684e6a0830d8c820503d85c640f280ac36720293f660f08fd89efb13447be4f85867a3e12829c12320a31dfc36ec7af0db9413e21580c4a09b10a47cd46ed8dda069a3b8c7850ee11c963d78724a09716142ca504982a20632823c1e106a941160f383548a47148c28d8606a08707a409f460f8066183a820c03f0a4a0e0281fc0a3013e005281ec33d0bbe042c15e503b898a1a5c26d50399a66381c0b48cdc9e73056479c5037a06e117c22d8d64a06f35d42338ed0889f0d9c2275035821a409a819c1cd0612051c0ba4ed388be3b4a3b9c6930992052c21a87730eea1f1c3de877b0eda136c0cd8472a0631a4c253902b039e1ba63c38175090f1d04374434983b60d220a5c14b0c3210d42434cc98c420bf226fc4c509bd160668c8da302d233222bfc5810afe13fa817c33d02160ae2816c77f0f5b1ebc3d6502b898a073c25384da9e3727c421a89f69dbf361476f845d1e35113e2db844ea053053c043818ca04f13442f2837d08fd409657c8c2b08ba2f9275dcd611d761174750502383d204ea227c0e1089d40861ce83a107f60e021a4c4c50d2e136c7d68348a03f0d942ae84fea03b13340f4869d09c90bfe19d82fea03706a40d98136a03307a427247078e6a1c1a80bc0db08a1405626784d10895147e291851f0d11404e11682fca023117464c500f83ba04da806c36701b6113a805c62105fd3e8e34d8fa2a0131a7c1a9500786ce113a802c50f004e14c402490038f321b163bc86c486030cec1805001867618841804fff82a2064a7fec68d0b8218ea046c1df011a031a132c33f04c93fee19c81e1069d3fe663884e89fef1414298422583ea018c1124ff584c23fce2c6858909fd13a60fa8063045510c621886a709d13fc61d08f4507390d5e355835699a7083c15e820c98e33d9c3644c5598aa31c40598cd298ab02d405b8c549fdf19d4335860c9fdb043423e4feb867616a42d683029fd306a40d981389fcf0cec2d485ad05f93f960fa806704553f8e0d481b3027d3f8632785d09fbf03c40ba4fdd8d3e19627edc6ab03de0d527ecc32b1faf1a7c1aa4fd58d220d1a7e9c1eb06a93f461ac850906d53f3e0318f969ec7141c7b14fcd9f6e1a643444fcb86c6134c268838082831aac0a0471780ce08a2065c7b50e2d031606581ad0189050626681ef09d104f609e81ab0281114e0708452856b0cd415a404580360dac0228fc98d821d127d4c3311f513f1e00d836a9f8b0d8c01c80a707013f0e00a8f5105020af2384c7c70e113f060d781c101853efe26284dd02e63ef63be8fbb8f7a1b8a7dcc10d027d3ede30e861b09fd3ed62aa85909f670ce41ab41a1834202f2244c1490911103e26980a7081d3ec625b832d0cb53ebe26281db1f5213747d6c73d0f071e143c14fab865219527d4c1db06953e9e08581e705b604fa7d2c61902960bd27d1c57f0d113e86267833b0c561a227cfc5b701c20a220cbc5a709fe176c2e64195832a06a40cb4f9389e23e4c2b54f9d8a2600b41ba46c18f6e1b027cdc5850b31183e01f839c8c17183c336860a9f3318c42b54f97802e02cc03f4f9589e23e4e3ce87b50f113e461e28e809f1f15242b34f8d8a96159a7c5c1dd02753e261508d4e9f0f0dac2b587470f431ea43d04f858bd2045c15e47538ea61ed43a14f83991602c46fc4f8187a633a2095c12f025607127bfc5b50c560a2a7bec5e9022e11f27bdc7530f6a1b227bcc5fb0bfe1a227bbc1030ba6049c2fb8f758dbe1e143d84f73835a06ac132867d057d3dc62c282649edf187c248456d899a13a22b4c56d09da15a22cecf5d038a04b407a45978b2e19bc2ce4f6d8a9215aa7b4c4ff0b2216a43444f5d81ae03540e246f58a6219767b486f4881f163c2074263867e098a32dc65b0cd61972670c00700063d7237ec4d3081d1af635e86fc8ea31de43a846ff99c21bfa3a5c7b50ea51ac6358874a9ed71d2c7b4c7b50f253d9e3da86fe9ecb1d343aa4f638c6615aa7b0c10d03893d7e00380010f2b143c1b946b58d6a1e523a6c6b50e993d762a483a89eb71aec3824ce18f6a1e7237bc7b70ded1d6666a824719c1097e19f825e8d771aec3ac4f598dee1edc3804f578f6a1bd2381c7a90e053d5606d80fa9ea71e0436bc7a70dad0456088811500293d46089810f00293d3e084810700290d5619c83549e9b187c0a984909e970c740f0835486930cc41a44f4981b20a224d8c6730cde08bc13148f991f226c416a82c911e526c647c89b1058e242a47cc2d3058a0b4447c4f479cfa11547454f4588420e027a1c0d91e8316b41444f3f835606cc0c94f3d83ba042c09f4e4b9e7a3cfc72582971d113cfe14e828f1ccd3cf67298e7305263ada79dc1ad036a064a79cc6730cd608cc1804f378ce619ac0a882fe9e6b20ec40882670fc53cce06c801509fa0a2a798c2d105a61fea797c1db068d) (ReplayFast.packedGroup 6 0x1a3c26289dd0666051c30b86e3082e287417b89a1012a122439a89c104e60bd43988f998dce3f7a39ac2db125203a40ba86e10d7203fc0818f99145d12264ee8617028e12a40e784c51f6619b424486e11fbd1226395848905ea09cc4e0448986661cac35c82f501fe09c415e42f7828e103c81083a3075a088c51b82f709121cd4398407d80fa25a2881c1b5092501f603e88d8a1f31ad43c5407d882a073c857877d1f761dfc36e868f09521b8c03e89ff13ba43de18d834f05860b9416c892921ee270285dc20304c2097c33e90baa1ef03a4080817b0162047a86dc20304ca42ee0dd82be80fb01f44b450ab8636436a03ec4150d1e12a4371807d21ed4086053902080fb01f446c41a180fe1b443a4407d839e12a420a90af0efa3eec34787810dae1dec38486e3034201f403d90f91c0e0f541df83cf1c12092c6ff8dfd0446152428489dd0ace42ac3ce89a10e96025485d83a8a2031d241b550f7a1ee0d544ff50f7a1ee27fa87fc00b0e0943f629890fb8d6a1d1287cc62d09aa1ab420a868f09521b8c87bc31b13b943d633d8658a1e70ddc20850f18c5208d4180403180620052877c377081543b67618d5b08ce3a72875cfc720a941c630f9070a1d30dec20650cd839e03ac866902aa1cf13e42e650d78466435a872c0eb02e5438e0ee8192a1c31dd43be50df8dce1cf283ac69d20e9437634d85751f35436e855822d06aa06a40d690a8a10319dc84050d9835a0d5286bc27d00293f4e3548fd2a1ab084412f50a7828e429a869c14d029e0052853c311214d43460a98192a19f137c866d0510251432e33686750cb143262b590c78da21e92862c69d0c421962861c5e10d1143062be83f68b6316c434450bf83c242f63548354a17715f412a50b983c23ffa82bd05707d542de3378264a16b1cf43c184dea16718a418050b18b4e1732857c4a90d1e1372856c69f208942ae116866b0cde0c040da9080a153420433b8300a14f185c17b50a5892a3e7c17f4f6189a23d82851c7a90e7142860798014a13f1a742139074a13b1aac844509b8976078c84cc6ab09c9425e0a99070a12b1ad43cf5093837604da848c34720b6049a847cf51057d423604c83f8a11718ac24a508983ce0b947d950878aee165a02ac05503ca0302842c10b0579420e312815505060c0a840c22d04c541fe37286dd02451bb67dd86eca0fb15dc2a085968f870eec1f34487890e1f0a83dc059018941e60d681bb027141de08582be9fab3f5426e41a1834205da83ac1e3097a139a839c4b909cd3efe0f18fbea0e30eb4249506f876201e2836c1e320d712ec2725069875a419e0ae862b092541960758174a0c710ac06350618136098a82fcfbd02ed41767d684dca0b71b7c39e50598b0a098a810c58f04c5404e2be82569feb06ec09f4fd58c7a3f1e3d4877c9f870ce41ab4f2f83d23cba7dfc4bb09cd1c1e38386f29f5f040c0914031805e00c40e24fa380161bc23c8c1a70f213e662f48f8786ee11fa7b9c4a920a93d162bb8f9a9e5f109c2b647cf8e661e1a3e6c0e10b6e0a2a3e5c00f01f51f261b290208f8f0cf47e147bd86b23e1a3b9c5d30ee51eee19f8ff48f6f073c7df404586b2011226dc69309b51ed62838f9886630cc47d7414b898e052a30ec61d1f451ebe19f90128f4f0cc47ea479586b23f1a38bc54d0e2d122626384888f0b06bc7b9477986b61e521a5c3310695095619b8254844f07d4113422b83ea08aa114c1f50451137626284dc86df0d6c1b7437586b60dd215bc335056d08060f9820083fb07cc0fe41ff83e607fa0fdc1f303f5095e19b825687530d741d44259866e096213dc1f704f51dde1988f2e868f0cc41a3434586620d123a0c3631e890dae1ac836a86e30d6c1b8437386b60dca1fbc4cb07ed1bbe3a086ee8e7f1d0439f47338e821cca394c7410e511c2e3a0870a834f1e140d3476b8f0a1daa373c7850dcd1d7e3c2875e8e6b1e143bb46df8f0a1b7a38ac7350e291b4639a86d08d8f1cd4363400b8ef2002a3b2c7790ec91b3e3bc86ce8ebb1e9c3ae47698f5e1da238ec7af0e391dbe3d7876e8f531ef43dd47758f7a1dd23b3c7bd0ecd1cb63de872c8e371ef438d478d8f8e1e3235cc7c70d711d6e3e3875a8e571f1c39547218f8e1c823abc7a90ead1c463d487108d9b1ea436647638f6e1d8a387c7b70e1d1e263da87888d5f1ed435746698f9e19a23e2c7c90cd11e463e686688f1f1f2c334478d8f8a19a2278c78d09e11e2e3c584f08f131e2427846f38f2213c2378c78f09e1069e37881a68ddf1bcc0d346eb8dde069a35cc6eb034d002e35c800a8d6f1adc00546b38d66002a357c6af00151b8e0e784c509ba1df43de86e3028e05d43dd86170c761dec3e3872b05320bd282bc3bb07f60fb2179c33305e50bd619982f485ef0ccc17b4473899211ca23ac4c908e90fe626583f8874f0d741d343ab86ba0eaa1d2c35d0749415626284da89af131426b44d9898a136281dc1db2075332619d8cc89edf133c7b74431899a10c2804c33920110d5e0f78356a033133480c4fed89a23fb2805c33b2015405e1b390169f531a5c7d44fe58a9a3f92229c5b708a53e961998fa49f3b0d6c7ce4f71867e3dc27a6c4b71e99098619f82608827134c209448d899e12321ddc36507751036269840c8817134c205441189a6)) (q (ReplayFast.packedGroup 6 0x2c0c306805b11f12af63da800306760cf4124823d048a2c7457d8b070a962c5455e913315fe0a3c1788b03045608747b38b190f3a46823dac7b5157a467c3da91a3048a0cb45438afd16422af434281c10ce606bc5878b030436087452480c10b2a02c4078888ea3471ed45908b1d157a0cec19c832f02be08ec1228afb150e152c58886d10f4a2c3c581821d163246862808566961f0cec19e8291053e2c3a8cfcb07162b0cec19e8b1496432af419d833d048e2c1c58ac2a1052a2c3e5908aff127b16b414347b586760cf48998aff127a2c8458a893d16420cf419d913315fe2c3c49e8b210a0e1ed419e833b22662bfc19c832f0c5a467c1228afb15fa2a1c2a580630ad61e8c367807f0162292410d829316051ed649e8b21067a0cec8998aff0f6a2c5658e8247161d1ed619e833b22662bfc49e919f15f6057c590854b234209140c58a87162a018c3da90c7010546865878b20a33f2c8411d8b0f852e2c1a49ec33b067e24f4587815f23422bec11e8a8701060174032919ea343057c5888093150d2c460318082961f06f40d780fd161e0bac09f82eb0ce61a0410f860c961f03ec00880fd161e24f419e833b22662bfc19f85d10b9a13e411c8afb1622016c5244b1196222a1c031807f01622bf2588c67b06761a14339824501222c1c32c8afd05e20f5c5888599016e22ca587c249150e08fc57d806315fa091c583893d0ce61a04041807f02de02c458a8a490c96086c10f860d0ba124f619e833b22662bfc0d781b706721b247b391a1160e24f458e823f04922bec54382f11fca2c3c1e58b15032605bc49f83150aee15e44b5493da3421b443d286c91ece2c1c19e833b22662bfc49e8a87047a2bec1788fe5161e468c8d28b150c6e15a28d2c33d067644cc57f8189234a03f28d1c5610cf619cc1e68658927b2c1c19e833b22662bfc49e8b1523522bec8d584bf067a0cec8998aff067e17442e784f9047200448d180f8a3570cec19f80fb002208e42b484f90c5a173a8d4c2f1234f152c27451a58ba2468e175828f160524f603d85610cf60cec33981af036e0cf424b816f0c6e064c32c893d04e6251a8d0c6d10f4a0cec19c8247163a4684197862d0ad1468619685d104762bec1238b1d0a961b443d285670a02150c58c519f961e157411c519d8b5617328cdc18901f54666287802706e9465e02d813ea32b036c07c51938726183280bc5ab202d464618a87a68f1b0ccc30b878ca26b06b40da9134a31f0c2c08285d704e60b1415a87a7231b1c8439b518b888e12028c4c6a92111461e350853f0b2916c62da85b08e6b005481f8734a30b098c1328231040e13fa8c1c1ad0df9430604c90c0a303043409c517f8cda19f42ca43f783b2025c1fb84dea2fb023c0ef8192a2f7079c1a7517982ba18ac24851298d1e44a28bbc6a322dd41ce0f4869d20e545d60a3861705e945ce1919000a2e312e48b8511383de444a8b8c69d0af20c8c32c516f83c613928b6c32706a945961739164a2d712a40bb51698e4a1cba8b3c72d0f893f1e7e3863ea2cb1a947d95163856e1ca43c3505f839e052424e905f20a90ade16781010baa0ada8b0c19b08e5457e08b84809fab0c447ea515d83aa049a8adc5d30be5275e30b861513ad45660e983150d220b441a35157867605440e2515582a20c028a9c15322a30ecc249514f811e031250eca3b11b2105c50e514d8b1e029c208506f829e0284837511d820a44728a5c1831eb943f687e836aa29312fc32c514782a2402a8a2c2c51159450e2d685cca28305242508fdea27f34cc0c38cdc815b04142eb81a70e4e0ad2055c1470666072c0568171015602c489ec6eb0dba047a056c6e50dc21b7435c80ad023d44ee0128200a23f163c88f507f81d207240ba4f7fa0fe05ea355c35702e901f603e86ab13fd1d7633a8f7f0579043e08782b887ef0fdc3ae8780a273024c89bc3211ffd1aae35588d8a26b024c0c6512b84e63e9264bc4a503aa44a2355c62d0ba21aac895831d069e0544049818d0266325a895cf4b063a3cdc0a88093031a449606c80f8992f17147058cf50162325a835c10522491aae89586ab20d544ce06c8284a26302c410d8c96a25f045c23f512b94761a3c895512d821a11fa895ca3b13ba076430b84a50b8a44a682a91279f8e18ea892c4c90666175c13982b50e5219a24c7c097012a263a7eac68f1fa9448e81f8264a2430d9c1b2848ea23f029c132511d8bae0ad203ec07d12d1446e213814080fb01f446c5119876a056c2495117801e03d2888c3ad222144562e280f11b09444e35584e6a22319ac3378493221f06d437e510d85b23ecc336866f21b5442e18d8fdaa213121c0bb43578dce1cc203ec1cb00fa27fc51d842706720d5c16186ab09ce125c2568a37029217140788fdf0dca441638e82aaa1ef1b74375407d92d201f446c47bf8a0a0daa17bc0250a223e8a03ec4a9039e0bdc03e89ff0f7e42bc3bf877d0dba3eec87b831b1c011efe20b8a1d0f7e184430a8a3702ba0eb424a910505b23e7c88547bf89521a3c88282c32212050c0a48a370c561714078863b0f7e1c74153827122170c6c17f51098952073c34785c51fbe441e243863aa20b0c6c1a742f780fa0bdc4ff46e389521b8a17bc2f712d11cd6117826285ef0bdc46c4489821a3e1a17bc4a9039e) (ReplayFast.packedGroup 6 0x13e419f8011047229842b08a55149600cc33d86850ce629945418ac91582091410e8655159e2b0c2ca8633049e268a532c467153609141508bae94c329545308a4b14ca29a42338af294d32af4124845b154d29965b28a9a94c32ae41248c4a94ab0cec19e893c949b09c48d44a4b86760cf48994a43849e09a23dac065090a0eaa1ecc08309463db2064c047200614ba019d1d10f6a295401980c91566084400b8a7681931ed41088a5500660f643da8b070192005c54f850f166e1e5c3d091a10a96152454540c98f6a29540198aa514862c1c530836907b215848e88685038219cc0d780c10b2a29345a887970f4246842a48a6880670f6452a91d10f6a29ec064801b0a1229dc019823d1496231e2a58b0e819329ec1ec91d10f6a2c1c0648a6507920f0c1cd40c9a3a207040d78bdd07a603244638b7094cb29ec1ec87b5160e07040d78b19156a2f141e980c914ca2d7258cc1c1035e2f241e980c914ca2d8255ac3d90a922ce2547c3f119c23d947af4a7b84221ed21ecca550f6a08441ec8a7b151e2a96552801b002e2a6a552ca5d003e290a547c7b50422474458386850ce60f441e38fc10b362a3c8ed8a42951f47443da8b07002e2a3a53dcab5002e29ea1ecc00323a21ed458383d907a60f241ef8c19181631245fa83f11ebe1d3c3ab83a90a9a08f45a443d98f6a08441ec801b049229ea1ecc7b5042247445838bdf07b20e6a52acb4714aa2a9458c8b2516cb09245ef4b258f6a08448e88685038219cc0d783d307be164c60c80c914f602dc5bc4b1996b20f7c5b94aa594aa2d1c8e887b5160e2a941088b7116ba2d6452683d30792009c5a88b6516c21e4c1f88b18954b29545a387b5038206bc1088a65154710ac0644a658d0a19cc8e885610b2a1ed410888c715462de42a5854923920f4c1e48bfb016e2992463d1d117ba231c1e48c0895471ed410886850ce647442b08595160e14045bc85670f3e1ad48e183d316a22fa405b8a60918f1a143da8b0703820e8c209867323a215842ca8bdd17e629dc1e98c1707e202dc4634a55968e47443da8685038219cc0d78aa5042203042ca8a5514ee2dc455980b116f12956342867323a21ed42ca81c1035e0844060820f175629542a58549151629a4592919f16c12a2e545919f154529a63da821116f202c405a8a5d14d20ef45324b79841e0cf419c88bf115646ac8e382c516f12eae342867323a216540e081af01821ed45838b7317ea29ec5d58ab50a1e009c05880470d8e1e6c19e83390a6622fc16688aa94ab29548d04b518a1e2cde280852e94ab14043da820f04222c1c19e83390f461e7c36286cf0d6a474c52a8b3716ba29345a8850f236a47142984b378a0247043da8b0714c22cdc058919f00fe01945f351d38a02470454f4a558f3e1ad43d186cf0f3a3d9c28087b5160e018c114807f23a614041078211067a0ce413380b1135e00cc52a82c90a592c5658a87a2973b431c7b64b3da3461e7a59cc5010a1e2c3e29790950acd2a965a38aa523a21ed45838685038219cc0d78211047e2c940608b3314962cdc54580b107a20f1c2088b3d0b362c3c59c4aa5968e47443da8b0704222a945ee8bf314ee2acc1e883c7163a018c60b8c09234a0fc42a686c90e960ea2552d1dd078e0f443da8211173a2a928eec7b50422474452e8b5923862a6c0588799162b1b3c8d24aa5838206bc06091d10f6a2c1c8ee8a43151f2a3c55280b71629477634291d10ce6166c3da8b0723b62c7402386c30d9a46925cec7b5042207040d780c1160e47741e391df07a22e728efca43004e2a7a8eeca5d004e2f125cec68523a219cc3da859b041e0844583833d0672476c0138b1d173a22fc16288aaa3b70704342841114c229345348a65016a2c3a8ecc59b018e02d44634ba99eca0ea25a3c7b504220da48e887b517522d1c53b803323af0dac8d18744a3a747045ae4b47968e1ed41b491d117521e543a286b50e921b1c8e987b5160e0cf419f83390a5e14d4286820d041e008c5ce91c500914756058807ea3a72d1c3da836923a22ea43ca87450d6a4706287852e968f1ed41b491d117521e543a387a10e921b1c5838bf316e247045a38027008e02c405b8ab3182e0f647c68c48a3a3084c3da51cf8b56401a8e6c5ab09fd472e031806523932ccc8cf8bc88e0f15343838fe4a38f0cec19e88b304e622aa8e2c11b0bd623e28d9c0172365470e5838bc50a1e2ea429751c1842229dc00d919f181208fc62491bf8a9246f61b587470f42159a5d4c20f237a2f742848c49175246ac5c5828f048e2efa8dec5010a0a140c5ef820f1732091c5d7828f235146ee39286eaa373040c8ad91b79eea048a8dac027009146ce0588046a36316ac80651af801e03e28d6c64d0b9d46ae19d833d067e0a1c14284f5001e08328d4c33b067a2f8c49e8b7ea34b018c03f51a38d6a14ba019cb07067a0cfc286850f041a00cc530519f86760cfc87cc55d00ee08e2590d0f90a612c7605880b316c92c663588778962b1a1433984150b3607042088a9f15462c3e1f888c6960f0cf419f8b038a4a00fc106436f8a1e0dba57fc0670a9a0eaa57ec06501052bee0c683dd03212af619d833d01c216dc1464a878f4215aa524c9ff059e26ba385c70b0cd11ed6339833d0d020ce43da8abd150e005c524821b043e))) (q (q (ReplayFast.packedGroup 6 0x6e435b8bcb17a62d6c5e3835d0b42091c5d8823f00f20c0459a81f50a9a1c1c27882f10e062e0438b80d91e660a14127820916151ade5bc845b184516f61f891e08a5719c434183d50b3511061c586830ce21104604859a888310ec061838b186e16f41ed844116ee1adc5ad44418716030c21d85bd07b601ec61b81c30362110406088550a56303435d8be48a5702c41ed849709a2192c29583d50d961adc5e686b50d821c3c3b18bc70a660134137841f1196236c16b91d090ab0f6c54086b714bd110661b844110aa1adc60648558d7611061ed8be5048e11045d8821b17020a3c5cd46bb80ca30dc28286b707aa30741b580b503411ade28291010a5516f65bc86710362309c626856317820d545ba807b038613440d884cf1e360d0c5d6821b14fe030435d443b81860e2c61b86830ce215842ca85bd16f229a421d854900ca14045b485670f461b3c56180830162057c536805b01f910ee2a480650a0219c426881b1099e10ec5bb856306aa2d5c78d85670f461b3c189808288771524032835d0a02133426785670f3a1e8c3d0874b0d9e0eac56180830162057c260862d0a02134421a843b0872215435b8f9300461434288850f1f96298c1088b0c94d32de403d81c30ce213440d884cf17fe2d8c606856306aa2ecc78d8343173e086c0608a670d7702c442545bd8d0619c42b085950716030c5bc85bd17fe1aec1e7845b17951aee5b1807b038613440d884cf17fa031c05a884a8b7b30dc2808b790a9229a453585bd0da21e942b345bd80ca1a0c33885610b2a2de461b8ac30106057c1e780fd00b616f405886bb16cd29ae2a4806506ba1a0c33885610b2a30dc28084d106d62f4c5e385a10ace1e743a58789075610d442a4a698a920194523c4cd099e1d243a386d10f42020c2b5815f22bd2826288802503fd212e467843511951aee03285011f1e431c7cb45bd8a0213342688a6714da29ac03285491f1e1e743d1874b0d9e0ea41d58ac3082e10d4514459397ee410458f45638316133426791668a571334267864b0982057c0418b1100ca08fc59d44418b5a29a221ec1db0d2e0d2c7d6903a81870e2c57080c3087a2b8c1f88ae300f61a0c0e186710362134c8ec8ac4887b10f456c801f186e14141b587470f420f547c78af4887b0f3c1ae8c3723ca1a0c33884d1099e134c57183f107b62bd42c985010a920ea44258a1114121d543a586bb0d6a1e74378852b0ac6167c21e85bd0bd618b480a85c91af1030e570838b186e2b7406191eb15b211041ed8af48883134c2689041157e0e1c5238025002e477c57381f300ca0d748f285010a9247a435784410f11030e56e80c315b247ae8f58c36a3db193c2e751eb803e14148f291d681870e1c523807b0d06070c33881b1099e0f3c1ed8ae30186164c05988ce87170e2c57651e589a2134c288850f157e410456e438b871630c45bc8c4308ae308a5e3c4d109a614442878b0b20822f1a612d0410739301e26884d3162641045f74bf189a2134c591904117f129d622d8c2487b3134426985110a1e2c5c8208bf0871701ec61b8b6507b2301c1ae806523ca30945ed8505003e0fac1f291ed06d61d0c3a58a75075610e421d87890d5e143c1c58bf094eb15348f5438b89a2134c8208b170716009453a51ed83ea47ae11f8b44a3cb301c032807b07d647ac8f291e788aa2f5a8f2cb6517a6141400f91e723c947ae0328b65090a12845e98505003e479604191018da24402603cb6517fe301c22a8bca87b330dc8f283d107220e0c6028c31187a29cc5f78501002e143c1ec87970a5d0f663ab86cd07b147a63c9852ea3cb01ec1f48c0518622d9461184cd099e134c2428c1323ca02cc539838717de0fc450784a5142a15cc50851e580f6070c0d891e500b2030a8f2c4cd099e479425388cca3cf133426784a7095615e451a51e5899a06c40dc84cf111623340c984a50c9a23421ecc7a107b1478e06c828a87b301942a483ab00ca0f628f0c02d0a260dca8efc4d1099e113480a800f09ea3f2a8eed02d0bed476e0c580fca3a7057c07e51d18206075434791c9a0a641528e2c3d507411ef628487bca38719c433f84cf09a603ec00883bb09f21734175860ca357133c269855d80ee15741dd51a981b2467e2d6828aa2cf193c260515f8c5a13027b2d0a30c713d7e26884cf08a5338616082ec989715e432c4c498b5a173a614cfb311f130660d881b9182f063c1228190981716ec32982470cad30261ea859497f712645134bf58d9a1b0a5f9c32d0cb12fa630c916722552f9e851863a9757093c0ff4b7989a2133c5b04b7181b203d25b2c5ab20292d8606d844c88a70d9c229463f8d1e18fa5aec62b02ba0c025a4c1e705d23eca5a3c4c5094a16fc26d8b25a05a17ca58cc2df057d2c3e01681fe960f1cb417a4af79f2a159a567c61f09192b2605980849587019403f4ac182a612521d4c0650a920ea255cc6210ca91bce288913a8d7b1af43794ab58a1e14c2559c6f70d652a9e2f4915e953f08cc0ac82fa951707fc13587118e221be253bc33b0672062c53b4a83849e2daa53dc7b30be51cde35c873694ef193c1974a698c96173a532c05d047129862a5856a8f671cfc3d94a4d957a292c52a8a61149a2bdc22e8c2894c3292c530829f1506091414e8ace94c30cec19e8285050e) (ReplayFast.packedGroup 6 0x110c25a8490967715541dd4b3580720712598c209057d2c5e58b8b1f963e02cc05b8cda963f316405a8c78962f388c64f80b119f52c4e07c818e961b14440ff4b0b8b620a2a57bc49d20a91fce3f984fe95eb07340eb81d310dd28ae26284c914552bbe07688e895cf129c6bd4ae381e203b44714ae183a2075446a42a784e60a9a56ec58709fd2b6625683ad2222139c0d481ad092619dc37e43318d2e0cc2562c1ef21312ade33786770ca52ac634c860495431a945a44a8f83c20d4a544c14915112a360a590e109b12a2e0e781749513073c0bb4a858d26456a53fc7870e7e3ea253ac5ad0b9529ae0c480fc92f714a4002885590aa25ec5eb8467188525ee4bd8a6996ca308a4bdc85508ba2f5a42ac85504222c4a42acc0706da14a44bd8b65073e0f3c42a8c3092f725ec6188c0706da14a4523c3cf073d25f60fb8fa292f71194621485588b2308a383c7070739212e06c80fa8f7f039400247898a1e1444603470787a60e7a35dcf570d7d10ee0fa824f0e2d030e2528a14800b30dc0618005087647941ee8ad90a0a0f8457a83cd15c21a1e59e8f8e8877030c002843b07ae0f740c480fd09a2134c02d839b208208822c9c2450ca910ee0618005031203f41ee83d702660e8221cc50f1f2500160028aae8187001461b86790ce213440dc84d3018610e421d862d0ca6196411d824522e62a3455b8a912352152c2808a930aca1e743cf8f570d6a164c54a8687151241048e08aa08d0f144412782af03f9164e2808245041e1adc544443b8872030c00286830cf2070c33884cd0372133c21d86870f12091411e859504c60c042c986bb2352083c3838c45163e2dd45e08b4b171e093c178897b093625f2383c1b90cf20c040e1868304c61c1c5b78b89177a2d1458b82f1049e25fa383c1c30d06098c26684cf0c6e2d5c584870716611e2634181c30ce213342678ab1156e18dc54c823b041e098c546859515222a24383c24f132e126c4cd46cd812603f235dcc4d188e18dc5e146878d0e1744338867f0c191a1e2c98abb189a311c31b82451785164e2c986310c6a2adc1228bc08b272ac46228633048a2ef221dc0c3000a1a0c33c8671036206e42ca859308762ac4122823d06aa2ef41808a01060e277a2c9c4cf147110ee266843a8acf0b44295c12309e3416c1a3443b893228f221ccaef01862bd40028a850d0619e40e186710362091411e809115a6196456282630b2a0d5431b83d99402268c13388da81870014061435984ce25fa061c249155d001661b84cf09a600148d580c30796154c1e083c70776017421c83d9168a2cd412387bf06b22cc221cc07b0d06070c33884cd036206e4267801f17b62f345ad80c70b36091c05a88cf11a6064c24e888e87b3133c2698553077601741e383c1079630dc1ec8c15179a091c3df8bb506b31d24368835887b3133c2698553077601741e383c1079630dc1ec87bf0e921b448d280b5048e020c5ab816f16dd0f6603d81b103722f6c1238bb1032605bc1ec80b516b50f6603d81c3036215dc063888e86b305bc04140c395da30dc21c80050ace030c5bc91ab06b213c421d83d9167d10ee8d585a108760f645a644f196f219e40dc8bd30b4216945f28b810ac60c048d4435996f214048d58359166a2f1c5e981f50a960d7c57b4359a3560f641ac443b80f610ea1ecc01f0a020dac2a58063003e291a1acc07b06b210ec5a6438ba1f63fda1accb7908b62cfa061c5672356030c5a28b3516f2115459f40c383ea159c61b850123562de435d859306b22f4c1af838b0f3a030a1accc370ace2de435d85930a9614041ac801f07b213c42cf852b08aa30aa295c52b0b9d164e8d58c370d0e1a0c0e181bf0cfe133c269850d0a22143c5f8852b0b9e13e42d683bb001a3f2c586826319a513c600f83590a9607d42788f930d9a12ac58843d983ea30dc26784d307b2311c29585cf0b3e13e427883bb0d9a164a35dc6bb08c229d235dc54b03ea14045e98bc717b60d7c31885a11f251ade288852e8acf1adc1e28b79186e14048d58707169a1aec2a585670a222cf2383c7070a9614042b3879f0d6a170c29a4707967e115c5a246bb969a2fc42a58b388d6f06fc0d884cf09a61ada21cc005186e06fc0d884cf09a62bd421c85050a062f8462686b7878a14ac2e785d109f20eec00880f905d6465a295c6790ce2196419691c301f910ee2b1824a887330dc21d800523562d2c21c8001003e005c5f08a7f077a306c1088b75163e02d4274c24f151510e661b800515ea2de461391ab169607d421d84cf09a614ac3c987990d9e10e42a284e88b270044588815f01f514ae21d852e89d32c441dd815f0883004407d443b89a2134c288850f0b2510e61af8f670f1213a42d285a105de2e3c8d48c4c8717152c7b38789234e16942d082ef170246a45f240c397c23e3459a4007826603f2002c38b018610ec00f80050a562de41ed8bd307aa2d6c03d81c303622f3406380b50881001661b86830ce2165400b801f16f230f40028bff17a629b41c383cf17d62a3c607400580f6070c0d88005180a0f3c06386b718250016280801f000e000c0028bcb178e15242b3879d0e961e2421c83aa8d6f005c5478441016a293c1c38b5e88831344267884a887710ec61e838b01860f6c61b84410a062de403d86790386)) (q (ReplayFast.packedGroup 6 0x15ca94cc0f111c94a5e00880f69fd73fac2e552958b863582949c5bb0bf147e616b91f8a4eb1854251814924e94a4638c82a4a0a717043499052a51f04042ea81d50b8245c405b8126a43b12a490e8c1aa51b1df40cf8fbb02e54a2e08185d305aa494a8dbd1b70bed4a2634681c901d64a1e2df9272a437040490d52858cde41b2941c6770cde19541f08656a2db04042ea916ca503416c8ac527f839a0c4c1a3527d83b2105c26f5233894a48ca93dc4a7240b0b4c9025167839a0c5c3d387b38f66459a914c541245149e627a84f90b2149de25684909f33074c189852b068e067c7cc873ca3f303ac0e9831709561e9c39d873d0dba1b9c8fc527582ea121e2438ffca4e704042ea922c8dd31a5c16886e8a4e306ac23e526f8202472634791c8a4db1a3c07484a924b529ee16b91590b8229ea374c3130dd149ae18680aaa4d306a41aa5235895648d22b9c5730b2d49963469264a4cf08341105265839e48e2931c147061a3f7a8e4c1d501da12948e45261875a123292fc1d5168d486e90d8122a4ab040492a525da05a17e291cc3192471496e0e490550efe1df436e8fbb23f347e4091523989521704829d23920a91aae5f58311028e1aaa374c1d501d2414c253902b033e1ba256ec58b15b94966168852aa4af07bc8b2452b83a614aa92ac5d524a703b42e1922ca4a34434553452b81d20c4c295524b85d6492a927c5bb0be549361b3836308f144361b385b709fd1e1616c910d04061e12925c66f0cfa49262a1860ca48f0b34042505383aa03ac829902aa48b045423f465f84e216e22fcc5f90cbe17d2921c10b210a04dc920c0d9176148ee2e08693247548fe0e78886a47b12cc249523b89ae48e63bf877d0f5a1ea42f986631ff9483e23f920f08f148de0ea8101244948d631d848702e9445616b9114a4670c54857523183aa2d1c2df8663182948be0a984b5092548b68db85f2a4571a4c26f5229885a165a913c77f0ed211a2218c1ef08613ef60cf81731f7a1362912d05309b147de25381d105aa1a4c3db80b121991ede07482d50d261edc87d4a8b822e0b02090c0e906322f34254877f0efa1b747dd8121033e2a2a875c31923ed18fe875863e9f8f1a4c2e08fc6a44704142394fc789522f3418c8fc6a44319bc33e8604987b075426f877d1f7603a487d8c3d033e02c40b84be9866a2fa290fc2dd0c0d48767de9054a4371b7c3d88084a4331a3c2529054a42f12b4270521585ae0b2c4e0521384e2402a908c4a9062e42ba907c11108a12c4e008814f16251ede0cf87b6a41b04045ad5007892612340ab9006a0bb1a5c82e877688eb174c23a4047808e4702905cf5d023148262ea82cf0bed43de87b812289e3074c074831309e20492903c0df03893a5e31b86331d2d372e1278dcaa40b0c4c8574f7582ba05542284f1d81a23c72093c693024e3dd42f94daf849e36ba901c117057d480636e81249ea73d9c5da40bb9ea602ea587c513161d47fe0d5847ea3fb1aec504442f839a0c5c3d341ed83da10bc063411f81d2047a0ccc4351e3105e60bc819902f504a624b8658824b04a40cd8124a3f7051c818c0f1206147e60cf8174a3ef12a45e68fbd02f547d62e080e91ac147ce50089fb129a271c8f8c68f0dc547be8208fc504bd47ae16488a6a1231a5484848ad915a0b541648870915b22b4163887ea3d327fc16489aea3cb479416a82c911ed47964e082c712511c4648482d513fd09b6388826ca123074c84851e18966194a8eec15d060547660128ff6a3a31c6c391406d813e01b232ec51114121974297512f8d2a074c89751c393d2105c4fd518d868e1ecc2fb49b7820604044db518b8baa2d1a03ec07d147d46160ea84d90efe1b7409180e912d245d649d917183aa1754080869309be1dfc8b6c6dd0e4a1eb45ad8123053217ca87ec71d21f945ae1398b5aa16b19dc33790b4a1fb03b487e51678d1a17042f9515f8d26075426f5105a20a1cea7cecf5903fd1d4637d87511f39454e0ed9002a25f0adc8c68346a22b074c8015101884a15b287ec5c3055501b6036825ea1f7414c26f50e1863e0a2a867c19f02e142d625c8652a15f40ec7d68776a0071a5c85a8776808f400c0234f2b8bda3caa84cc0ed02453dfe0e48f7ea12f477426f507184062c6280ac2e70ba102162ea85f68103021400180809fef006c0238fc99f921e527e5d02d09bd3e5e50085c113fd3e4e00d8f4d804a282435d804699a713bc8d04cb9803e475a64bc5eb0ba1316665c82a118cd311e28290fc988b3fcc8c240ad899202b261ec1d5219d1f1e27e87c6973f17845cf4a8d89322a32613c01f06d52d1e3468b469593005c56443f7882e0fda60dc1cf22d530563478c96981312ac88a46e3861e1b8a57bc1cf15ed2a2624e8a8897fb14047c744db898a136a598c6a91f65044e0898b309633042c58c4bf78bc2462a5f5c31122e92f86310917097b712d48a94bcd839e42ba5e5c4b320e12f1e25a90968e2f07d438b47778d2e1dda56cc42315b12f062678f4c963725ec58d4bbd8a0a1e525dac0630a9608a25d8c18b01f52e7e27e8115002a0dfc23f4b9b9eba03ea5c4c3b1014210325b7c5e9225d2d9e28a85170d112d7e0f0916c96b7175415a4b4b845a2d725a4c15309212d160f184e2967b188c59e4b3f836606ac0c74b3d82a6) (ReplayFast.packedGroup 6 0x24c2f84dcb8aea0ca42cb83d71fb917c628a85f094f7105484345f18be229ec03d866f015e0b0c04240af83aa135426292d90cee19bc6e5832906a20d5416c81a9212e287405b80af179626844b489c1146e2bbc19b8101029244f284bc96901d20ca463084971eef15e47ee4dcb89aa28fc4b483192559366e84a856498c3075426c928d24492ade4a78267126929ee035848714074b6446c45f180d64b6424389fe8a2b01ac24340bb81761372243c429210d11464d28267140505ee47388fd1256051c2548617090e306a094c0fd01da170c2e88d5080d70874035866f010b09141a8406b843a145429492d90cfa150479a89ff010a04a416482d505a64bb402d89af02262c640fc817b00d64bc20bdc9ff05a63cd416a92ed0cfa0b244d7810b25d62534842807b0af61a4c0ec898708a202540bd92f50ba6137c3bf877b0efa1eb43848fbb0be2096414f829d1f2e088c0b88143028e45cc4e3417b8cfa3fb409e8fe3221a1f34072855721d645cc50041298a82021496c89ff043a19bc094805b02f64944978417b812609242a0807b0cfa05ec244c2131631114633e841713d2114456e43898d26174c84b417b8a5229ec28a867d130e05ec896848907120dfc2c889e9041a155c20b8dcb1b3529ee13389330626484455b89a28bf3099c499831301d2352a094d2d9043a15044ff808502523cd433e8a7b022617e404381e3248a3d4400a8add057a02a490345f9a5da07444ff852901fa3ddc4a680e90bf24bcc5b7838d071231827bbc26712660c4c07482451a9529ee04992ed13fe29ec4a680e901fa353a2fcc1030bf129ee0e882670d2a49544b941298a824bb428a852925e23ddc97981290a9e164453d86932436024c8f5521b83a249544d751eb8af24c0a094c5410a524bb49788f7725e619f48f580930d260744094894d01d2486c4d7412984ce4c0c49983132535021696c854113fe021416988be810b4b642a089ff043a14a4337812900b60214928d043203204f4083919a810b0924978805b1e6a19f4042912d1fda04f41bf80db01160052042c05b1e6a19f497a80850226042c92892eb810e428480752518ba64baa042c093010904a609492d90a824bb410e867d24a227fc8b388bf03a64a2a53dca7b1f09494646591eb8426480a53dc58706ee4942094d2d90a824bb44ff85150cde04a4978930525b2150497688bf25b215044ff812925e214a445585d522ce29ec46d84bd25d504a62a091670a5222fc12481d50cee19bc45585d5260245b453d83050efe236c094905488a3022c3e3406b8cfa044c58c810b210a07a410c806b026e036485080fa81c303842285145a28a230416a8874a28b0b44169887e9a9b35348f588c09a9b0b4c8a24c619a9a02dc630530384ce075c4b989a3260624ca8ffd1ff0ad94c162a78591084a0f842705303862e4c062ea82cd23194bf61948fdca537463455b85d512e1204e18a831311251b7e420826710250d361a0830506520d3403e417b8d2619dc337808503b24bcc2e9817b0bee1ec43d587830e42415424b8659060a0c8c8c689af2536271a042c693010a4bf43d888870f0640aa2fcc1230dbe1ec42e185f8a2cf1a5445f45f584ce25ca0bdd2c50b8617d43d886e722ce099c500894d039603c4255817aa2cf261c499916713454bae44792eb117d4bfe33b866f1f554bf697d888f06262ada97dc8db2422223a97ccac507ae0502975c1cd25d54bde074852b033e4a9297ad2f311954bc697888d2a5e7264c13389f09eef1a4c0ea8f770ba602dc84b490b9216099c47852f193f6099c4cd49ff91b227fc13389a0a5df22fc93f888e9153076c91f40858bee02142e988a8a5db242443e826711dd4bae189918ca5d30dec02052e7992202c467752e5849619dc95b92e5215d4ace64f92b31d054b961418014a5c72364970c88f11b64a2445552df947628fc2548968a5bb05bc44948d591aa237425488909d133a246a682a11ce54b6e13986aaa5b3016406252d78af224aa96ac30d13914b4e0748d4ea5a3499450f52078d0a1a0c06e9206a077259451e9289137d2fce33b866f065a40ea25ec6770cde12f45f952af8cee19bc81dc5cd0ca93e6633b866f0cb2125c95f80431f3227ec957894d20aa03a4900877e9f33125c95f8f99092e010c81d877f0dba4b3e0768124a59b086c10882bea59701d495b412783aa049a964c695068d3e667cc8964a58f14741c052b1a1ae4ac495b40c588560312962d2a125754b0e04e840ca5834a8c4e3830d12994afe349869513f54ab651d892912d249b451f4aef81e22bba8c6c6952319476628491d88e231c4416992aca42b23dc16689089493485452452bd83b6073c0ea88e2a577280495cc31912994ade2ab8238a56b12844fa52b3823a35ba958c01105154abe4fd81d512114ab61688928a55700341048f5100814aa614a8e4e9c9339ec6a582991c91491608987c69e63493492247ef9e62210416a87ee928f0c1c1898315128d4a9e07486aa9b5714446d55293920e07244a540c581220312857c24b05fe08e255bd0af0eee125c39d8ab70f5a4a4a952c1cd062649fc86f8170925f0c4c183892ea5470c4c1838942a5430c4c18a896aa53f0c0c197406b8d0a1a0c035806903894a761ce83d1073d4a6e139911ca1d7073c87545738852)))) (q (q (q (ReplayFast.packedGroup 6 0x28fc07481ef04e617e696f86aa8243048443e412997d61cbc39687250f8a06945ad4121915a4b8a05dc0af060a4b644ff92ed0be20484094832303a2040416780bb129a03a409186d90e42483413989c682530bb496c92ed13fe17c4167812882434b6409092ec815f4b640578fdb13fe4bb42f882ed0cae3f6c97682cf01fa17e4969894c8caf4b647ed812190fe27fc2f882cf0baa04048b3925281771754167918d0a5204041679091225e010c0fc80ba815f19bc05782c306a223e2057c0af11fe4b6409092f1124e23644b2899b137e0cdc04a85d5020203a433783550352074481d865702464bfc36d86dd0b761c6c91682ab0cc2058c3754121815e23fc03592d90cde0484976835106aa086c10781a9035606b436f80b5016e105c62b8c510ff223bc4738915061a0c64127858715ba4ba447e892b18a608cc2bc92e48dbf1b7c2b0883e8dbf4bb40ec88e711ee175434984df24ca1dfc36f892a9217409c27f46df8f5a493c97f412191fe02bc035866f02420d4410d86df016a02dc07e80ed189d1b7e337835503521a4c33b86df047e0c048b8917513520c3461e46df83b248ac3bf86dd0cee45c48ba80e924ca049409189c301624bf424b8fbc824302bc47f806b25b217c41769171251e31541a685791f3102be47f92d90cee19bc4ff892915c228ec1a882c3015e1b7c05880b5147604844e092fd0202125c8c248ffa5b2234c50192d910fa19bc45688ff06aa071c3499255115523fe34992ed257a17c48b6873b25dd23664938579207520fe4738fc725ad1b7e96c892911b228ec05780b5016215e4090ca3b12d2048451f45f18be222aa28acd19049e347a077c30d061e254205dc2ed044102e604b8095131501ae28a890b01261b7c035807b25b219bc05d80ef11fe02e441f832906a23f6c1aa82c305b2249c0d48656907f03bc97c80ef00d620fc49348ff81de4b6403586df082a050446940ef8cde4b6403592f111fe4b64976806b25e202ec03d80ef069a4b140e885f5129a03a493a8592924719bc33b9073097215e42118653122f49e42e646df8dbe242e96c866f211201ac79792f08dbf024c035807b25b219bc05d86df12160ca41a88fdb06aa0b0c16c8927038e06a448b865792ca26fc07481010cae048c33086d924d61c844ec92132419245e1948fdb11a5195e08080e90cee19bc93981230b761b6432b8721092e483414b8f7e8beb0b5434a85f492174b6403592f10cde1b7c47fc4b91183109c270487f83a6072444346df80d61b7c43f92f9124d21fe36f92f9107f01ac96c80bb05aa259451e9289137e0b6409446dfa5b201ac05d92f125da03f421380ed0b8617446b9459393ee14ae25680fd0ba230221a6ca0104ce268a12cc0e925b503be96c806b017601ec8a292ed22ce22fc57a852a817727fc51d8fc3069a3f6a042c1db09bd01ae28a8093107e02ec96c866f010a422479a806b0cfa03bc20b808b0b2627a456e9245135e0b2436f40ef907e076405d866f010a4224035869309aa15ec33e84df0ef61c2407782d3059225344c385f1012a2c640fc825910fe088c1228a0123e64aec7cb84a9225218545ae89f681df20fc3378085211202ec03586df01de17c443fc67d210a450c228483f81264b643378085211201ac45f927b111d02ee3378085211201ac16182df017617c436fc0930baa19bc84486930b2625342e186de8b27099c93d893281df076407781448177021403592d9012619bc84482df1156175416186930cee22fc977888f01761cec90287ad092e302c2f9457382a20c8417f44518cee19bc1248592810b19bc228857301091b0616a869301d2417c91c92d124b628e424b92608ae719bc2288b5f00d60b0c16c857303b21b0447388f70baa1a4c91c892b06524a0c2dd86df964a40aa360c1d90cde2d7c03586930cee1b0405b84170dbe495449d46df83b21a4c07481250dba1dfc57b9055092e1b7c41ec3291eed1b7e0ec8693247203a426292d1138628e4080906924d6277a360d17123ee24ea2b9c45100d64b6443e82d9058619bc5af869303aa4b8444788ab06524a0c07485bb24e5114603592d925da15cc04984508d670c3c4e3445185aa0754349807b0bea253422881448ae7024c96c92ed03aa01ac349807b228a15ca228c451016e4332228c1d50d2619dc3378c3d08a21eda2fac26725ee24ca2f8c5f5135d15ce45f852ba5de223c39e80e90a560c4c37390ce88a3125c1828c4a828b1a4c4a69239140103be950900281774bec45f406b81264b6433785f1211227fc035857325b201ac2f8866f211227fc36f858300f619dc07782c3028a07644c78a7b156e1144875868f0952039437180bb0086406c122823d060227241338980828b0b0c33e88c1112223746a68697210a29ec37188b504fe15fa077d2d900d617c4337908913fe160c08d807b0af621fc0ec898f14f62adc22890eb179a1a3c18c84a901ce03bc3bd877d0f0e02ec3ad8fbb0e7e306c8c88145107a262441f89eb211a009c35986c1236921fe26a88c111ba23540ed869723221cf43c18a7b09b91b7e36f87e48be301ac03d92d90cee17c443f892911e2242c2c18a7b122e23fc6e5892c91ff19bc5af88e90cee1a3c18c86e3179a23fc3bd877d06361d6c7dd835106aa430454482d903520e8c85289228be3) (ReplayFast.packedGroup 6 0xd3420082f906b21c6c12581e922de13940c5821b027513960f4916f031604e21acd2d90cde01f484489ff0cee15ec086810b0dc64bd42f88359096244621acc4c90d1a14ac4eb866906b2271a200d2d90cde01f484489ff03de0d342e0814503d201ac25e8401065e092c38d810b0be20b242e886e4880319bc03e908903de12f496c89ff069a17040a2806b0cee0bbc32b85f105921744375824b0e4610046758e9b1b9e02c42a591a7191a3d9c10f879d23423a62200c21b03d21a14341866f0ada139409c8bb117360044007840101511c8e16480ff03660c0c1388b5b23a20a92375c66f00fa42240f792d913fe17c4164806b04761b9667a91311cf51b8e03e92d90cde422479a8f4e8b2706cc0dd80791e9d12f61a692a1257107be03e814503d219bc844806b25b21a14341857b0cfa164c45986e3097a236c187861703de0b7c085908502261c6c12592cd201e05fc8f18f33038a028493c41ef93fe459c6a685f104e619a40d281a303de2d6a371d2d90cde01f48448593028a07a40358923116627fc8b3857b11b60cbc30b824b0e36043408592f51a9a41ac2f84593a5b219bc03e9089028a07a479a806b0d0a19dc34182f90cae164c1918655049608cc9578f4f0b5a1b9417f821b036a2e6c09c465783d219f416f810b210a09f496680fb026d164e96c866f00fa42244ff806b1e6a0be48b381451a9a4bbc4ff88db0b82223c2c9916703d219bc39c87a909ca125c31d8615095a233a0a2d2d90cde01f484489ff0cae051437584f125b201f4337908913fe195c0a292f10e46253437189c68e47099c951897f23f624ca375c66f21124bc40ec834d0dd61b6e4e3830f0db51c6e34286830aae08e49658071038919a619985d5059209cc33487290e66067e5ad819f05e91bae0ec8267062a25fc36dc6170bf10516337807d21124b6479a806b05f20514191824b04661b6c95786e58cee19bc32a86850d0616b417f81a9036a05545cd8015009e406a36dc06b25b219bc03e90891e6a0be40a28323049608cc7a785570cee083c10d86db05fe06d40aa80150082147497485908db719bc33b91430ca90be633b86830cfa07740a8832122aa063417f823301e642847a786db22ad051696c866f00fa42244ff8657069a17049788f3500d619f4372894d09521bac0a28b190216421413f8113041609f438d824b05f229d4966801515ba3ed403c81ad248632d40588d108e3709fc958414580fa19bc84492d913fe4bc41a686e503b217c416481448dd701f4337908925b227fc9788657069a1b940ec82c302891b9613382d324ca24ca32bd2d90cde01f484492f10cae1b7c46d84f125b219bc03e9089116627fc44786e3828e0c3481846dfa5b219bc03e908911664bc44ff830f0c2e1b7c337908911661b8c34984c50af619f43c685d30baa232c2f890850f9a3df2371c617061e1a4c262866f211215ec16f85f10baa1e3436fc7b9094a3ff232bd2d90cde01f484492f11e6a01ac34286770d0619f432b88db0d8207740a8832122aa063417f823301e63d3c85081c50db700dc0528b1924f20a22360c9ff25e2223c45f86b38952481232bd2d90cde01f484489ff0d263cd403586770cfa0c8c32a8659049616ec24b8657115241543bf87ad0d661b04842811321ad1b064ff8d4d0d291ace16182df0d2b17cc2ea85f08caf19dc33783230caa451c2d68bf28bf316fc252912880fb02ec03e45f599ce02c464445939026121e18c88c282f700b410040bb8a82121a03ec07d09e201f494292d90cde01f45af92ed02f627fc978834d0e2202ec918852b862a1aca05dd2d90cde01f45af92ed02f64bc44ff834d0e224a3c2f88321017505ee03e817b09e30cb433b866f097e312a0bdc07d25b219bc5af914502f641b4978417b8cde2d7c46d9233117d02ee79a867702a20bfc13f827d22aa155c119867d002a3d4427f92cd0a3a4aac07c9134815f082c27f407da5b219dc337867d00fa02bc16c83511f663f0c182831b0652071c0d481ab057a09c43e680bb09e224a4493869302f602d447388fd0dc624aa278c4f112d225ac4a189650b82185c8948497093612444b044f189e203a429589d9147a1aac93a8497092228ca295c2d50d2630f405a84170d8113c607489dd0bf228fa05dc0bb125221bc4398881124e170430b84a9225102ee27880bb11b61b6446944f19122224c44682d520a6125c24d8491111502ee45a88dd11aa4a9a057c06b25b227fc97680bb0a560b54278894d01fa164c2bc90b517c212e44e385f5094202bc4fb45f581d207449318cc10dca02c4900459385aa4bc495f90cd016e47da278d2d925da27fc05d82d50d2a099c49984f1016217d2295d2d925da02ec0e889ff069a4b14295894d01d21b6493a859325e114ae13391f9126504a6255906482431a347b940bba5b24bb44ff9167228a4bbc45f888f0e760c4c87e40af95b2245a03ed2d90af602bc18280bb06360ca4090807d0a5623dc19a85d50592239c47e892b04e6185c34681288a57074432b893b138603a436c9275137e14ac4dd46d985aa49b232bc57b066a0b3c2ea865712d6250c34682730c2e483439187250e5a1e3c0d182f48caf0b3c32b928913bd195e0748101059e09cc0a3926b241a19940f7cb070e4501f649489c103a20d044b4807d13ba)) (q (ReplayFast.packedGroup 6 0x177450c85bf1e6a286a1dccc41006a106426584c51092132450384c3186a0e34708853908f611e40d981ab037a044420d8495077200c229ccc410832132c26280351e5e10541cb8e110992281c5b789b30886212479981b3021a04544898f770eaa124c1dc84ff0a72286416787529c23132c26288490c3e1e7c50d85391c213dde26284cb188200d47978415072e3cd450d85bf1ee7150c50c4f3589661062799cc41006a10647978415072e132426284cb140e212423f89f7083628642df8a1b0adf0ecc259856f07c53cbe1c98c349c2316fc50c4c3d95ba102c20883b7037630f427f4a25875a1bf23b0c1b5080a125220cc4cb098e13242628415144a10645108a0f1c2218f623d8479037619f42084419898e132420a8f2f083218f451344199e5e289401a8c41082a1d84799837708313cce46e85dd24e10d1e86f83469e5f10545704a25898e132420a8f2f1e6628945708a26944b105479784c9098e3ccc31ecc41015e1a8c2df8a24815f050426484c713da199433084e11f7e125c4ad8317015e1b9c3e0863d0ac248a451140af898e13242658a05015e24640d1819d02513cce20a8f2f006a310426584c70ec20ddc79985c514293cce20a8f2f15c31a7425c84e08ec3050426584c715c206ac0d681e903c611fc4fb867d08222794509891112aa03ac3b04ae191ba15b4336866f0d3a11fc57084189e5f105426284c70996283c70884c914420d9c5c4811517a330f47c3867d0bc2102c572c3af09fd2b5e56b8bd108ce2b9256bc45b15ad3a66205840d0cfa3a2e0dd84809b9f102c2068677036a12526bbc4151aed372e2e28a2c9aef12cc6884ad788be2b5a6b3c4b314593446205840d0cee440a61dc48d091e19dc8874bd982ba422a575cad91419106626584c708311e7e311862709fd1d8616b87528eab119c2328bd88ea7199c0ce81a50cc246da28bc5c51435106e28b85e109fd106650985bf142900d6620841b006a2f5426584c51aee10646018763078a1e7c617806f8c6215a201ac5031a2235dc3b087630d621d141b784671fa21e5422d801f155a300c1b2806f17da2bac5388c2101b600d400a441b9876106c6208d670ea60f2c3aa47538a061d4a6b3c3e10eab372c5ea475397aa2ab43a98c02883730ec1ef83c7155a300c6b387550e9a1d8c20d8a71070e373a20dc4cb098a106a717c6a309c1106e059841a8ea7007c6b3875306d5384626584c7099213145108377141d35de26584c51aee1064706c7630ea9373e1b78bec9b9711846174d678996131c6b34d778996131c2a483a486df132c264836e9acf01941d34d118996131420c4cf581b60052485c3611215254625f895099d71a7c1a84ce785e2093c11243ab8a920eaa660c21d02791ca61c28728996b1a8c80c4c8d83b64172629c5c715b9314619e85df0d1123662c288d8989f07a42714c3d8bca11fa605c5b1050d2fde2e285c310d92fce2d985af0d112f9e30185cc86af09cc1ab4be18b52169c3444bdb8d1e12942e28617224e135a5d3c09920252e965d38ba503891de639d873d0ede1e0c23a927d23823dac3bc4b5b8bb6176427f4b25847e42ea58cce8b1d26116c73e45f78ba617da583c2e320ed2b9e1bb8f8715c306ec2084ab795863dec1d44475820611d2558c5391f6d29ee16b8fa8947315a486380809467171c55849f78bba11fa026c4490929012e0268001009527ae23f8f3101123cfa2a9c553077514862908688939302cc67149bb859217c24c7ce3b052e37b24c5cfe9031d1c2e1b2836107d515f616f8f3c866f171424f8ec884af132c19b857d0e16095a375c6eb1c1d262625d81e31303109c271497b88c638324b0ce111c5e11746994951865a25262bc865a925b0c543488be722b1248e33b866b0b29245e04981948a6f14dc7db48ff92f630da472c1e911bb1a8c2b648d98a7e1a842cd42e985d21732023c0270a02011a46ac16b02de349a396c3630e590c2e185896a91971a3c50048c3894e12644a448b5894e12644b048a9845e097a43fc509184d1dce24c8772907f074443f47cf859e48323e2c57d21191ee62f492028f1f04445fb478d8c4e2f6a397c325228d13962728ff08e5b147427f4729878a4b0a1a2d05b06890ff628e83fd0b211c8e1278f9288ef11dc24a46eb9c76119c69846e58a9236f2371cf4f027d16de01380251b1903862db80e08db7152c03190c900fd0be617c86da8dbf0b3c93946dba57a4a4a360cd7708b6359a334cdf91c6e17b471d465781d62b9a272c36306c20e721a6c36306c20e6217cd2bd03a60734472427f81220f9a0f6c09103d9051606d85b880fb2f343e790a680d719bc03e8f2f00d502be0f4910080d705142bb81450cde01f4844806b25b219f405782f905be421413f857925e207644ff834d0b82016c53a84e505a61b6a17cc1450af24b64337807d211217c44ff827f0cd24bc213fd2d9015e051436f8656815f4b64337807d21123cd40a2854f0cfa0be416f8b19210a09fc05742f980fa4b64337908925e217c44ff82f9028a15e4334c2c903b2462c1a642f9a5b219bc03e90891e6a051403582f90d82195e2bc88da86af0c347d283572281139664680b119d510063498fcb15090d662a0822083df016c1104145817601f40a289230cde01f484481ef028a07a496c8f3500d6) (ReplayFast.packedGroup 6 0xe9c16182cb1366450c7c245af8b56169c23e45398996131404e84c7141e21242648a0706de0df43cf80350a72124425985d08a73132c262809d098e283c42484c9140e0dbc1be879f006a16ac27f9151006a16ac2e484c50996027426384b3141d056e0ad853886df131404e84cb0992281c01a836f0b56169c23c436f898a027426584430992281c01a836f021a27dc2e6436f899613142648a0716de26cc4ab85bb0cce06740d2866112260dbc1658a19074f03ac916436f898a132c2648a0716de26cc48982cb12ae131c50785dd13ee044407580f515b62b2c3018af106de3cc43a7805d076a1d5c1d38ade85970b0c16782cb0b5e28644f385dd0d4a18322d7c2cf1ee5160e19390bc8887027426584c7098a283c25a84428a2f043423bc1dd0271110e01a809d0996131c2628a0f0992281c23b84151092145c1db878d09fe17941be8f3113d60ed422183e88a2f1e341db8089022a242a23bc093006a027426584c7098a283c20a83ed076e15e42e74443876e46b2174d1090c75027620a809d06e2145c23b82e9013a19bc33580350b7619940d1819d0cc21324262841522220eb45e386470dfa110c4ae85c9145a06b40dd91b10d4a180409d89ef0772246a28bcad908ed11fe0f5834e88ef027426384c9098a105423b8371144111de264809d0d4e131c511809d082a0dc2174c09d08fe1a9c23b82e90a2d146631d90a32591145e26484c71445122e39f915885d3027401a85ab0cde19b420a82e888ff11dc01a85ab013a19bc33684c70992131420a8a2105d30ddc1744477806a16ac04e866f0cd610541d6844388161d8437e42e99d161042057c3ad06ee344204ec415013a0ba40579075088602bc17484b9082a027417484e703d2105488984c7034a19842648ad913da496448c40af806a325c0574443898e132456c895a876f16a42d58b4885d302bc2f580350ba2131c26284c9013a288401a84150966131c26284c91442187c1d690070b5630ea057c09d006a16ec33284c70986068c0ce8661099213140578a2110a628ac221895d01e20ba41829235145a187c62985c70c9e11fc80391b1076e290423b447f8c3e314c2e3864f1ede401c0db83b708ef065c344441b834619841618135254a02cc52242e9815e132404e84c508862574078841b123628ac01a82e915a211dc425903c88ef131c26284c9144226d47a18b7b04e627441a9c15d0c560bfa174c319062628b44f785c705d2079c1a94443813a02bc26284c90836246c01a84c71442077422185cf0b52131426480af013a131c5e38a208887054c5e084b72362305a20dc09d015e28ac26384c50992288401a841b12ba03b423b8a2d178246c4520844288ef18b426480af098a027401a8a2b083625742638a210b9e16a45e3441b8992131420d89ef067203ac0af811b0b7619940d1819d0cc203f422184191459110e26484c510a6131c51084c30c3e314c6288689136a17f41638aca883703ac0af811b0992131442984c71442199426181a3033a198420d8a2d0c3e314c07e82d114822b2c2fe8688815f027426384c9082a138456c80af0972289a20dc5bb08330c6409443b9862e04a204ec3b9013a06ec26384c5082a106442e837717a1106604e81ad082a15b21dcc3b9082a0eb487743b9813a06ec33e840908fd04a625591070251027601a8415013a0ee420c85ab06ee18f220cc67d06ee483a1dcc41521e50e961b28ae4813b10545128677082a02740d983ad08ee103204ec67d1f0d00d620a8419006a485c04e803508321054336866b249a0e9427181a90356124c2489027088614621d2c419095a00d21b8c66f0cda2b9a04ec0350832132c264809d06e21a8c56c8a0a86e3105401a92170831027601a84191882132c2648415013a16fc1b884e10ada12bc0d68a2514190dc662085bf006a106426584c90d3a2baa04ec035083210543379216806b1064620841506e20e942458517006a1bf41bb84c9098a160c5144035899213141b8851706ee0de420d83671882130c0e08409006a40342d785c30b8a28ac7e68a2c806b105420c837108360d9c04e83b90a2e00d41d28c35071a29c405b86ea8a2f10541b88c4108320e9424584c9098a102c206867d03763e1c6bb8dca8837310420c83a509160dc420a8dcf082a310420c83a509160dc461d849715ae039426484c506c60ddc1bc879f0ec22b044ae8d67099213140ce8bd90dfa274433e8add0cbe1aaa1d2c03508363cbc1d2441b88320dc41d68035082a30d41c2840b081a0284052837106c2106456e844900290ee626484c511920ddc2218c3c874b10641b883ad082a30ec1ee8aad06e200d426484c5082a30d453883850e5202cc31e88c886e31d5429e85170eaa0e1426584c5006a10642648a0710920ee420d84c70f3e1d4c22184ff0a8a2fb45388c03004e0dc43a7875707491d5601a8c348ea712540d9847b070a30d229cc1570029106e01a8c350996131442484c9140e106420d84430a7a14661d984fe8837106428b83850996131442484c9140e11e41d9841a8a2f1064620851709172f5422d84611842122c6174517899613146208517099213142658a07083214e442483b9082a0e641d08519088615bc27f4539899613146208419077210541d083990a32132450388490f3e123424a81b308fa))) (q (q (ReplayFast.packedGroup 6 0x2ee419d833902be0cbc0e08579187107060e081b71772057c6168227071a06f40d7824504762aac5a0816b0eda2ba42808c3301fa0e4c10e813e83830ce40db8bb90676057c197862d006619443278c39187e141c0e08aab0ea615943ce8f6704761d845a04767849e2ed23a9c33b067e152c2a48b4121f230020e0c753036f07040db8ae9052a29545c2467b928e03bc49f41c1836e1dd457441b786760cf48998b85036e0a5c61f41b7860a06f433d8673035e07040db80fd00b604fc1758c4b0ba106de0d781b70eaf024c0c941c1844e0e340de81c1035e06dc19c83db07ba0f3c61c8aab0eae1404619821f043a150c5378fc1174a04fc58e91448eaf089c1c683db18720f14600854906ba02ec19d83390eae12fc9604757806607cc2e785d10b3e17ac2a18c330a222c82113c75715d2089c61c824717721d9c5c28a550eeb0a8461f4767844e30e4123875715d20a545dc47578eae01ec1138c39047e2d04019833b035e06dc19f8339048e292c5dc8b8505e22dac1278979052e24bc18a8c3f0326192c4c14757844e30e41248aaa8eab16ac2e7422786760cf43aa8c3f044e24f45c24227806606f40e081af036e1d5c5a08767044e1c0437b824517720a3c5d2821d04362dac6198a6f0edf093c50442278ece1d5c5a087530a9600cc1788a83044d1d9e555801f0eae2d0428485610ece057c125876d80660cec19c832f0c5a29845b5879d049e3d4a3b3c03316221b247b3876195062ed23abc757177214240de81c1035e06dc11e8aab16d61d841478ba48ec300cc10d8a6f004a02c47fb4757867e0cec87c8755187e15841b482410eae1d8432783ea8eaf1d5461f833f067643e4120875715d2117460f85ab035e06dc8f6818e8ec30cec19c832e8eaf1d5461f867b036e29dc2498c2d202e115460f475588b6119c2308c1f15d230b455e80db170a0a5c5d88bb88ea709145dc474f86520d52394c4d12185031e05d892880fb429c0a3807d0e62105437380c700f6306a0f6c09b03d90bce0a382f28b0707842c146ab822e17a410182c08d0b1cbc17f86250b9d199e52489288ccb0cd408086ee8cc3415423687670ef9197e35483508c7f105c5e6463d865233aa30ec4f50b9d17de187819e85bb0b742e4c5df0c1916be0708aa68adf14ec27f4539a4160712285c5050a163ca2263c4bb1689130e2ef82bc895f016c09e44758afe1652222cab303fd0e36019833b067a0cfc5ac84af166611141c68a9b149a2dfc23a8245175e0bc44b782af043a2e6223ac38d149a2dfc5ac84af088a11d419d86850ce60cf419f859512fe09cc4b9438d895e2ccc23a8bdf16b211145da87010dee00cc5878bc5095e2ccc23a8bdf16b211145da8f670f3a152c8d08bdd071a12bc599847517be2d642228bb50e0a1b3c8e5807b14ba2a948ea44af96b208f454d84af0162297411d8baf0986131c5bf4519803a05a404144af867e0cec87c8bc908ea2f7c11e8a9b0a9208ec5d784c316fe146455284af15862f8c36887a51ec5146611d8baf098f086c1478b98895f0cfc19d90f9179211d45ef823d1536472c1ae803303e62974552802515861b243a586af0756034c0678483179e405c56a447588ea2d6411f8249166611142578b7f098729545258be305422b52257ca9b00660cec19e833f05e2339c4b78701055e1bdc5cc80330436087452e8a0917b911d61238bae888b00cc1278b3288873d745cd80f9030204aa20dc1d303ae21ea20cc73b0f5a1dbc36e82d70d2611d408185f7150a457428180270ef10ee646a8cbb02da33521d3d0c716210dbe16385f0808f02c402341a183421e52165c68f0c7d07960f28d4908b635120f2c46708ba39a20d2cf9d0451067e16482730c2e170494887210e56067a0d1c4a9039e44a20cec1ab1f6504a63ba876c813b0cfc2c68688806b10540948141013a00d42dd86650996131c0d1819d0cc213240d28a0513ca079424b836f142a0b2c46e8a130976255418b83b9246a146448880e505860434811436f897204a2165c1e91222078c1dc895483cb132c04e84c7082a04a427086a71421069620a8129074e07940a0809d006a199426581a3033a198426481a50596278c1b78952874f12c45a2436f941a16ec1dc890f11ca1742165c0350b4e16ac2d4812908fa06cc93b41a5882a04a40d281e58d3a12bc27041a5882a00d409485c90d46485a094c09d006a132c26484c5140e110c09481a5122604340f2847d0b4e17742e641e589921314265809d140e00d41b7837d02520e1442484c7141e10542d584ff03ca15bc2e441e58a8604a20d2c4cb098a255c2a181a48253132426284cb013a281c16585dd0886255c01a85bb0cca068c0ce8661025216ac5198fed1436106448941298996131404e84c9140e0b2c2ee836f06fa110c4ab8849098e283c01a85bb0cca130c0d1819d0cc213fc0f2891301d603f452081291436187450b412982520c1418889cd046a2d720f2c4cb098a02742648a07059617742638a0f08863fb422280fb06de07941c384c5099602742648a0706de0df442484ff098e283c01a84150ade173a0f2c4c9098a132c04e8a07021a110c4ab8139027a079c0f280f113ce106c46242cb89921314265809d140e00d429c81b30b5e17320d2c4cb098a28642648a070b76199c0ce81a50cc2) (ReplayFast.packedGroup 6 0x3fc08287f3090217740cf87fa87cb0cd485581cb08261bbc07f810507c9184633e82608aeb1ff4515885a87e72a8408280ff1fb60c141f98829033e21621f9c36306ce11ea1f2c7330aea0fcc1f28a130fd90f961b18367213a42241f288528aeb0d8c1b387fd10b60f9484443f387e61fc43f6841723e10fce1b1836723124224537866d090247c441443e58cda120215bc42d0cca10b431e82c3122642ac09084b90486125c20982b700f60f9453787f901d631821f2c1cb109220b43fb84cb012e0ccc0a383f30dda439215bc42d0c7a0b0c48990ab024212e412181cb092e104c1b08365096615e41f38415056e132c04b83e5105a1fdc199814701d643dc1f9c36306ce0404081881d154e214a1f2c01302be03dc3fc82c3039603ac26c8c610efe1b7409280b11a610ade1b18367104e212442387f1151a03ac4229237154e205a121c2430fc210c43f14243892e090c3e987e30d5242ac3ec82b707ca0fcc82585750fce18f419490bd035a085c7b845758d520f9485591f10fb10fce0e785610aea3f543f343e5882a3d1215bc36506ce184430b86190fce1f7c34f832924d21252121c78502ee1f943f186a91fb23d2c82383e50fcd05de0f09164824310b40bb87850fae048412187e50baa1f8c21887e10d26104c3ee84cb09fa004c1b183651fb221043e987df093a0adc18290e1063e1f641398be91cb60fcc72e42b788621f8434986a9217a41140d687d11ee207e48b18af682431f5c12187e50fc610c43f086a90fce1fd485f90bd208a1f4c0e381ad0fa204847b8877f03f21c9415b47f58fce090c3f290ab07cb0c143eb819f0fb1090e17387e30b0a2cc432f81ad20b2090c8c34177885a0f940bb47db90d21a4c43147b78bee1faa395cf3b04c90cae0f0832b20110f9600983270aca03e448b4177885a0f940bb8a548e170ca432d46658d5215dc8264177958a05da26ec8150fda20c4944883282ef1e140e590ab00f6104c538817709ba209c40a80970cca20cc420872b093a20aa332c4c5179a1df43c38fbb0e160c142b28a430fda20ac0a486648e17306c544870a8e57244c31e87ed05ce1edc41844dd882629c4855801309fa1e1414681cb23e20c343ed849d15121b847dd872b0efa44ac26e881f0d2616142bb918710411f6e262836506ce1f6c411883510c24224335848c8fb72104489863d10361fd416182e722e2217a0bbc785039642ac03d882d103a217443387db02ee1b843958a1384e62faa42ec01306ca0d9c4208913065203dc42e87f701d20c345094a7186c20d9420a83e30aee218c537c41710992976167917094ab0d841b28a5507c610a44054a558aee202a526c86b105e47c44314a4386ca0d9c890848d03522906335835490830d941b38ace8e1720ac0a1912087cb1e141b083652156210438583e50aee105440f880b105e21ac2fb91f110d2495c43148418af21c2a41ac273101e004c3fe80f5020203a4163926b1a45201e34f831f24d2402a3edd0ab0f0a1f6c40488010ffe126c2fb8807101a44840d491648fb7128c254885d105a207489085f703524594432442d885a161441d46a78d5e1afc024442d90760d841b2842d0aee10a41f1442d907615dc353883b230e12fc421842d10721f6c0ec84b5106e185442085f9060a20d41eb8a40906b0d841b2809307cd1a9e24b8413106a1f6c41d842d1072105c0ec88030d4e3e6c86e868b108613743be8fbb14851a9e214883a885b1a9c2168f44948b03c42e29234948712a41b0836506ce0f9c03d8177104a2f6441b831915112906187824b045a2092515c36306ce289e086847a9447109c57044138b1e0d8c1b280a70825286e78b8ed708b63c9250ccf37208d284e6aa8d5d090a3562508d19f0f9a037c7b74a0d83ba455a505c3212091281e7678f0b08ce35ba502c36306fa47343ba454f8a9e154434449ed86321b6246ec8dd06a90b2e2e282ca93d715c427f49e78cda3eca165c4a50595279607680f111cd278e2ef89d18d321832185c3090615273644782671265272e0d6866f04c526d62598f6e93671a8c7df49af802203e24c1c1110ee925e630686990b9d25d633e866f0c1925be2e384fe92bb0c9c7fd495b9e563c9a16ec6a505b92436486830f11f51d163a282c7058a24224a9ca3b137e28f42fb89d8927f0b1c4ba492fa06e3aea48dc3191395231634f8ab88e8b23dc16889ae8d6b341422d8d0c8a5f007c1b587450d6a14bc28888c51b692466127854b161a00241144913865242b21b7c36f25d924461c084f30775243e5ec84c08de313e437848dd835a0992223c36306fa044423e844709fd235600f88c98a0a14448eb459b8d36166a462c7450e8e1ad43d08cd30a5d1e3620b89148ef304343bac5dd08f91db604790628e9b17a4545438b87162ef2378c2310f7510de013850f06be005c28081f500c6152c3c586f10e9a002c21b919884d71c04387826a83fb14442808767049e1c0437b86b50e1e07f429682cd1485011e00b80468ec33b242338e9e8ea707a408582df232d1bfe2ef8b068ca304048dd87ce8acb0b948bd42278ad61bfc7f24177828e0c440bb41c189f2173a0dbc1b7177209145558227187208ec5a0803316d6093c5da8f670f3a1c14367875303822c448d080171866087c5374227836e091c5dc41c1836e)) (q (ReplayFast.packedGroup 6 0x1ae62f187c681df0c1c07746b5814a4ba2354d02123dd19961f684b5077518fe173834c8c33078486845d78cde43622c2c25f029719bc0d68fb2825304a40a54149894605220f5c4a303d5067615d82b90cda06722c1c2fb0352290417e45818a0a475a2bac5db0a4d14be25084ab094e28d21dcc3b92071142e6768eb102d6355a27ec1cf039a072c45e44fb823a31e227bc2e70c790d9e34b83668713175c1c444dd8a860882264cf591fc912761338ba688631a8c924442d8d1e4152209c6a506360d421fac49d2409096600d825887e71754167925e872f073c253902b0efa3eec9314389886a488a1b5cf6b15690d9e53f808486cb075487d436380d6102a1b0d05109b50b6e18a82d30eed0ade34f874e84ff1a8c46041ed81f605d617584ae829307340a4817483d71854348863a81ff1ad467b407d8bbe0aea009c1ed06c201f4009821f043608447078ed91cfa36a407f8edd053a07ac74e40ff80260d840f682111b52086c73e821f1db2383c03e80ff03d7091c76d823b03fa375207fc361002607b410d8e7d1c1e13f474e81eb06c5004e009836501fe3aac1238365002607b410f8ef30a0a0844297807c81ff004c0f684fd06ca0c1413f8ef504363a0470d82b7071203fa13fc01306ca07b410d829d1d01004e13f81ed06ce01f4032801f0026309c3a486d10106057c02d80f484ff0b6c11f81ed0422091c1b3807d003e09fc1b5806500f61d0c3a48f670da2020c28c85811a3e10ec698436783da0b6c27e8505043e086c2858e371d1e091c75f838906c70d0c07fc0ff19d6172a16dc1ed05b61424282821f1e4d0b6e16d807d003e46fa16dc07d03da087c108852f1e4d07ae1b083f280fb07b41b0821b042207ac67b8e0f1cfa36a41b08245047a3a7416d8dd50686093c03e881083d707b402d81eb06c60d9c0498cee86cf091419683f486c7004c1b380f504fe0914682845d197d09fe1b38eb908ba356a0f5c41303da087c1b08363072e016c10d84fd00260c1413f83890fde33ac7fd85cb01ea07aa13fc3671c5a336c1eb827e882707b410d8ce903da087c10d8e8f0a0a0d8c73f8249047a3a446e691c1212a3e321fac4fd06ce173c35a43f39d3a0e2470742db85860d8416d8e9c87cb1a3c90e4389860a0d0c07f834d8d4a0d4216dc65f068603fa15bce8106863aaa0f6c36306c20e742a085430a520d3420a8367084e10ac21087db10c621343f1886924fa07643bf87ad03da491c40f8aa710ae0b4c1c441ed86c60d841ce8541069a10ac3f18543084e1f6c210884d10c649f43bf87ad03b221a4294841506ce03fc0f685650ff2482440f8aa710ae0b541c4427f88aa38d212ccfc90091090e33a866b0c11090608582e3208507b6193832906362934405417b8a2605ea0f5c36106ce077e81b8edd1b02117478c419f8c0e048633a865481ff02ec41d409b828e0fca03ec0ff0242067c03e880306ce0d9404d8bd9106e0524421861503be20e43478319039e291204dc09b03bf07b407f409b81fe04840cf807d104a210c401836106ca20e48f88415107615dc13f407d8026077c07a82411fa6202c0f583550cde418411184fd0d4a172c7ed90ab013601f4433886523ea1fda04dc319061a20ca03ed0ab00fa20cc41886d90fd901f60f5809b00fa090c436424183d6459400981df01ea13f4855828b08260d8c120884f101a20c43fd8333028e07240748785104209cc16381011a82132c27e85cb06ca2fdc6b583f521ed0906182801303be03d485582430f0a0902121cbf709fa172c855836306ce090c41987ed0d1a03c416a81c9237213745538828848713f400990ab05161e1412187b70ff9090e0a381c901d2352413988230c2e1a3452242419002203c2fb87fe83bf026c844856500aa19bc1209060833f15e407f836106ca10ac13f412181fe077c04d876c81ff10b409080ff033e090c12c90ab1fb22d7c352886b10d217dc417428d863a286212cc80b0487090c20985850862160c4028809082e46243f48a5d101a23641ea9186833f03fc2168121033e1e147ec87fe833f42ac209849704861e143ff8823102a078484d8b5f064e160c187834f103a1a9453782c32476208207fc42d0242090c24b841306c60d9c0e582b72156067c12c828d0f0a205c40a84cb012e0c3c0748333028e185c0ba86e10dce1ae43e080ff02063ff440c88210bba1202146c785104509660cf90ab0486104c00984fd055a0a3408d815f04b2214441984cb106909660e5849704b2209c265809706320b1c16d8149105612b4936882c85b7040419a86ed20fd09660e5849704b1067e85582430826067c04b8851104e1fc455082db0bee213a0cfd0ab0486125c0cf82db0f0a1faa16dc1cb09fa004c550828b07ca0b6c4108823102a1a341f9c6170622291216dc1e705b6042c4f382bc87cb004c1b28367028605240a3882b102a125416d810b0eb9067e20983e521560d941b3819f028605240a3882b0fda1254335908887cb0d8c1b384c909961fc45138844833f42ac0e5841307ca1e1c27b8aa109f603fc08286190aea2a841f98311033e219431f884e8c330d8c1b3847b105113ee19a86b9034e1b84393873109f620cc18c8fde89f7284c43682c922d513de19a81cb0ffa1fb418884f7034e1cc450944f789fa13ec27b836306ce) (ReplayFast.packedGroup 6 0x9aa09bc0c3038606fc0d881b9026e0a5421f8ba4826f2eec06181c3037e06c40dc8137174909ae0e181bf036206e45d24137843604dc10e826b036206fc09b80e5027223fc5b28c3704ea2f5c22e8c2284eb070c34181f904ca06c412280c100aa30c45b2878903ee3f841ed80bb22ca08ec1578b6915222dd4593835f0a0209d452742af81da4bb2135c29904e22a041078b2316ee091455d80b10476091c5a6878b049e09aa09bc0c3026e0abc566843f843a0012157c1f701862de43df87f917420d7c069821f048e084c52b824504762eb45828a95165a2d4c012801700c6095e87f8766826f030c5cb821d0f7e2b4a061cb6d04ae084c0d88257043e030c0df82c3026e19c47d9867f057e1272061c67103620b0c7d9843f04ae087c02a8c310cf2070c0df84d1037219fc26782130ac60afc23c82ff01860a3c1a18a53055e030454980b1114e22bc45d812911710abe10f821300aa30c423c8a53099a133c1ee8249031208f45c08b8f09822cac00d854b0c5a1ef2061c21300aa30c423c81c30d060994161867f037e0afc2b1867103623ecc10f8b0916fa0abc238824901860f5c2cc85f088e3296c33881b105863ecc0e180c1153217c4058853f1a9910fe12b821f0586070c0df8671036219fc23881f9057e134c7d9843f05260a742a982450182194c5498b4f0ace294a329c055248230c22b3c0b10a8635322a9c67103620b0c7d9867f037e0afc10f8679038606e452d8b5716fa44cc180823d0182154c54c443f8ce206c4161825709a63ecc5bc867f037e11c40fc82bf043e19e40e181b9150230ac5bb843f17860a3c5ca9133060208f40608abb0aa702c43048d4c887f0d7c540802516ee07e40e1868304ca07cc26881b1099e091411d824701822aec5a68c4d002e02c40318767049e1c1444e889b087e002a269c1b1037e095c10f82c3026e19fc23881f9057e19c47d9849d8a8623e2238c25700aa30c4238829f05260a7424e821316024904584449d84262afa238c25704262c8a12bcc37000a2154161867f037e07e415f87bf0ce206c409d860d1851030e0e181b11545026616389ac811b224c445849b1119021629e84fe80ab021402a8099011a11640618257070a0e4c0df81b1099e134c5768bef01f603f4008813f071e180c60985cd07e213e41dd8c0484af023422c80048187479c046ca69010b030c24b86790ce2134426784d30ca602342a983c7002211340428c2b08aa2f92042c4570109030e02a84cd099e14bc0618499093e259a061c4cf099a14bc4b184a512bd023602a808d04ae030c04cc099094211c212bcc0d08ae095a238c4cd099e134c4aa84a7141d030e1f880c308ae310a12bcbff16f2095a061c0c304ae2de461140c39856477c5fc4099899a133c269895709322552046c0c3011a2de404c825788ca2bb204ccaf9183a118c04c40c388ae115460e809987a22f92046cc2b181e11841e88bd2810b11845e9405580aa125c60c40558eae0cb45bc8055093e02143fb8c2280ab02143ab8305092e070c0df84cd09a206c40dc867f099e134c5078a21012644e4193832d031e27544fa8a3516f2185c34885c5011a0b0c16882c5123e26e415e82bf20e201548d481f9132a23346158bf10132099c2388256811b133c2668a350b8a1a4404680e5099e13342688a21038606fc0d881b90186247c5d284cf099a27541719133137209cc5c340c383a6159a046c5d1188502163ab84cf094a1264042832d064e27e2042c757065a12642528757060a070c2678093011a454c04282c305a21dec492870900aa1fd406182c51379030e26984cf142a1a0c0df867f057e436c0fc849d133102360e18415011a030a3d9c1db0ba61eca3fcc21d0f7d1d5e24b81b103721d5a3fbc4cd09a2133c51684351469030e24c84cf09a61fd420b80c28feb1294468436582060d923c5cb8f0532313223dc025004e301a23cd14301b23d0c37f80f886d70dac8cc427988f2044423d42778c3e478213ac025002e018c2a582790de609d413b8fa284f31bec37b800b04f21e2a2b3c1030acd1fce351906c8fe3076405e417b8202040c0bd451f8eda04e201ec03d1669146e0fc851f0a3623fa3a8c0a5002917e60ec85f88a6b193c2d58f75201511e623c8b6f0bc20a22135c26b176914ce33e866f0c0d1486196819482f71d440bd44eb8a6a13ac299451d8a3a14823f7cf57161a1abc1268a648713174c24c843522c2136a094c12907111ece16987b32321004e009896e8fdb004c4f547eb8026448a378c0130de11fa60098cf48adf004c2b7479f80261e7a23ac01308e9056e009815a8fcf004c86947e580262ac229bc0130a6d1f8e0098b5a8fc3004c84747df8026314a371c0130dc5164e00985928fbb004c86b47db80262b7239ac0130e691f660098c448faf004c85047d380263fca018c013006115fe009857e8f77004c3dd47d180263f320cbc013032d1f1e0098fb68f83004c7b447b780263d423b6c0131e9d04560098114802b004c00a44ff802613fa3aec1e913011d3e19080f48c771714252863a808b142402246658cca0f9a1f2c1cf07c907ae18b81ea810b1a5c04247338c3e48f220dc1db083501360ab804c8e4f176451946ef8d2e232a01ac03518211bb6009903e8dc30b248b646d98bc64912056c3350159))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1f6c20849638fa609924abccd7003a34a23f0c5e30fc121064208de692ab3b0c6ad84651d7925067028e3b054234c238bc7171eb62bfa49fcb11010601946de49258356063231dc68f0c75247e0ea909891d71a34475491b85aa4b3a2b3c09f0acd188e349902a809b188c02648ff80a6005228dc1f90a3523d650289f68343006c0d048eb859e4a1a328c3350ca11a160a8868491bb0c3c5ed48d983ba262a1f8cddb1dca36c478283f11de1232e00a828382aa0a0a430c5ad10c123063db82bc91771f5c40b482788b2209c76a47239bbe32c47948edd1b6e1c8c71d48b984764a7a04cc09905a20b1447a428385060c02457c0df037d226e56190c71f1d21b6012851109d121ae4358313061a2712435c94b060e25023d3c2e7065d1a463488f650f4d0a0e11a828305fd03be077891a90d3045423e4867847a3f9c2e7407580ea08e2233cedf08ce3b4c2b148658bba2742394c7290385218e34d865890c316ac071485f8c66329a42ed02d09b5216e34985c324ba40aa42cc61f0385215e33b86588a3700cc28d46398d2218e4851915890ab140c0644853836601e43db4851889e077a1aac30102aa0d5417e427b81a609ea331c4ff0bcb1794331484f88923dba426c33b037d212600986548b7b12644b143f18a9a019c1f88ba90b79211e01380251b410ea61f883a91c1a1072422c12d038a06fc02080750029210e02087e69083382c14c8d269077074444648398bc60af23e1c5e3210912b625687c2906f178c1604835906a0b5449f4835906a23c23c7cb9f088e1e3a304c67d0cde1822419c6751065181e3f186048a47148c30385df041920d616488ea9067157c2f148318c564772417c3b10df9153e352854e905b0044054482ba00e112a414c69908e109e67cf8278904f118c2b144678ac6119c76f482581c6005204cc099120d15462a8862509fd1ca639485e509fd198e1be85268597075416545f983b217e43318b468d771aec02447f589321fd2411c1d510e90dae28185ed06d518a684183030c5213fa410c0fd03ce111240fc0b10095178e2f385e309fd124e3cf815b092515662ac81c2903b11e42e6481b8bfa18040e1434781c61bb208cc347030605fc08c481980e202a240bc1dd0319205652c8b2f0e462efa408c34f06a206b485b480f99da02d40588c8e823b04746ad480d8d321952405c1b5035a0642404c6750cd6181a08cc119037d20162888da0900703641aa4283850613fa400c7e305d11ffe34f88dc8ffb141465c40c9804a144406447fb8fce06fa3fcc0d900291fde31886371c151f4607680f110dd1f066d78e288f7f3fe48d247bd8eda3e2a3c5c15b09211e2603c80148eaf1e7c24646679492485433347198c6e18d478a45a183e6168237dc35b06be384a1aac35505111b062ac83ba844f152c11346899d0a39cc31b8e8687670ecc2af46838f3e124a2d0c54906ba141c2d08f951f1d05660ac867f82aa005233ccb15234119c600b91d48ca717142528f248b6306b4849459d867a042c0df4599a2be3eb453d459585c6177c2a189d08acf08dc0ac90a880770fec8204037807600dc0df411188fa3fb408880f88ac7158c2b38d7908c2358a2b3c45508ae35a22b1c6c11b09154e58182e11f09153e2ef921e8a7f185c18881a2823f0734168811e8a7307840a8831d03191476175813c807b17743064005800a00f228cc0050a39134e0028c0a89a300142a744cf800a2832266c0050a710276002809c88870014221449d800a2c2a23dc00517e511e60028be088e300146284445800a2e6a095c005025510fe0028b6686ab00142d84347800a452a184c00522ad00c6002803085d300143e842a5800a3de213ac0050f8109ae002859c838b00147ae41c3800a1a220dfc005038906e61968153096e438a0d8c1470c2e0ba209bc1cd06120d1c81940c3877e0e6a060c00f09c9015627a85cc800b09ac10e826b000a083c58d400596da09ac0028055004a091411d821d186e1e245578b43016213a202ac26b043629ca002c137087e00145b28f5f1729001613587f9026e015461886790ce206c40dc800517062df417f827501822e0457d83cf210e0d5496040c184d61fe409b845d158d001633c81b9000a0c0421f8055186203041ee83db0495030613587f9204a09ac2d68470800b030c13587f9038619c40d881b9047a063413a800504360d5406082a515222aa40df845d153906fe47f81f903861a0c1358265043600143fc8055186206fc0d883cf08890a9647f81f903861a0c13582650362086c11e80c103e600148d587f9037e00741528a6d14ce293c1af80d100ca146436486af005a298c22e8a5f070611168438139055d0a9647f8005235611ec22282a516c5111600281690d0619c4058823f0b2a223a152c06506ba00740f98b6901a21abc3648518818710fc13587f9176e2b4c5e1835f01a216b45f38479047a2a648d58bb300ca09ac3fc8ad3087e086c52d8019026e030c15287190e421a0c0e1867109a206c461b88ff0f1211ec0f984450016093437d913b223a08fc2ca8b5706aa030497a4479887e2f0c2d6826b0cf206e41808471850e114e1709142887f133c268826b0ff211c42298275087e0012238c13716fa0a84563443f8542117c5db4275843a09aa12bc06303ea009412b426b8186) (ReplayFast.packedGroup 6 0x6322b6c1ad0ad92a6e4ff85c107b12a663dd908313c11aa613089e10d5219f422345d784be175c1304a71901e29c2537cf3b1e7e010238dd0f90e35273e2e285c3147d00e601c80a88183087406048cb82da05bc65e4077a1f201dc465445b9962116c654437d94de0052060c247049203042b2837c92db105c4e74945852a31ba1bec0c105ce0df2391ca9b1d8615466c082951cd50df6060894505b225b42b8857906720e741d0837d0fda1784223823f041e1e3c4f083fd0aa217441428722952735c454c87d08aa33ce42a849e18dda097a4b6c5790ba20e741d08421208208fc42887228b6b16d46ab8eb70532394a4a2d1c501820ce407e81e11e7627aa46bc9e112da0c3c4a246e18dc21dfa466c8d7093e233246cca9311b11c8e4c7872315372a6c15082991ca92a6e6a382971ab52a667128cfd016232824c7c98f1c0917ce34985f28e47343465880b10e4520b63e58445105a03ea54bcfc504c9296652c8916952b03f425e82af252a27fa25ec4bd090d2a0e0f18a82952312ec0ca4a83897601d2506c0fd21d9181e351860680eb064c7ff8074873728341cd497b92c211644bd4a5981f2035c0c94611847e184250dc0090341030611f80c0810f021c0ee87d70a3d030612480c093b703dc5b880d705f524362ac85cc8d0740345b084f50d052406581839a902b083c4c545b58b6a350c1508e668b6b0a5414b8d728b1b03bc17e846688c311846a9438d9ac2118c75041af953e259a07acb7101ea035416040c18b1a091c0d78579102a18742e785d10eaa17642d486010182286c1c685b4818303e408880c0902b091c2bc88151436276a40ac1af01f2036c1d083d512050e364808033071a2d5452c88148b1b091c0d785790b1a243450dd1c5032924362c6890d0b9e1d542d6820f068f097c0da81bb068d2436123858d0c2218149108263036a0c044864817836a06b40c6461185da083c140c61105011636107826104be262c33e858d0376028c3aa847d09c90ffe1d083ff073906be2bc81af1fd2091c40b82eb0ba2276e87680ef05fa077a486c0ef21d916d648683a0835f15e4123820f05d617444c585b501e617441d083d5035e240a2dac5d101f6035c06c82fb01de0e841ea85b4931709843dd825f0cfa19dc37680d902891a0629785bd12c9043608886810219251e4d780f90f6e036416042818f76097c0dd82810dd924364c5839c92030ce419d80ee8cf724341838315120103be33d894701dd271624d888a8ea317942e08a1c814302843a8498b89a20ff40e14905999245cc0aa8f4091e704b40df4789830a06040df43fb951e3df208ac07902290f061bd83ff07f61e220d7c3a1084e0e841ce8f3b0af21ab40d7837f002a1f9c1e080788b6b23cc75e45b3a2663d242da9154835f06545b0900d02a613d42d981930d062f1c0d78fb51209259e3db82c08ac719dc2b1490588f64032481ca1b12061184541490393163b7247dc9c5062a0c1c4ed48f39d86118474e472983ba2a42086c10d08fa19b439442fd96ba038417e82fb0b663dd23b0c7611ab904a647988fb120a04a4481495f92ce127c4af47298cea19f43944a938326053c3eb4a8f951e0382548c1951ffe478a547cb5d0f992a360708b4b0f992a2e2259279149d2a2633a867d0d021ca2541c4571da112563cf84949087210c0c94a5994b22d540588a96950302c46f94a7f81622ada53bca77053e0a4c69e4a779ac20a4472b4a73800a06fc0388014901f203c05a80b718ad29c666a8e01016631ca537c76d008129b62f1907694d33e0c67448439e76210a533d0f90495299600780a901b92016287880494c73a5c74d86351d29297e7058e090c62381a409cc6b049e31b2243c813090e221a52dd11f0ab9168628885a090a706ec4294a57802e21522a8c37d0aa21ca252ac297054234ea43dc1cb10f5294e0ec81cf10dd293e23d844a949b3b0c74e845b1d71292605481c4948b0f447174a4382820f3c5624a41884e0e820dec1af037a04fa38bc1ad1fe916460e1843f0b2113ee6fc84fb1a61121624287168beb31542fa8df6947310fc27f4a358bc60afa519d0b309fd28b6307852509c928ae2f182ba9443419c07045fb8bfe17ec17484790b9d287e2d486410b9d28663528a8e93c30c3418c89e0942b1f6c20549fd85fa0bfc11b867e86970d2c95f8a3a8b7b14bc25285bc938b271418789fc9427163c9634a0f86a613021d2c379074924960d98924941b103c820415b82b612523c6c78d10f918a60aa8628940b1e7c24848338cfa20ca457c23d04bd127614592790939209e4ac83190bcb236c51e8417143d037606e88ae8ac717943e3446788ce158c23288268d3b1a8c34e85d08b931a8c2e449f98aba092a4f5c1c501f1213669484551a5d037e7a085ad01be0374426828693cf2bf46964811847620424eac5c11bf5216634f885892af173c2acd27908f115562aa85588c330c9c30c428185020b02360c6c1167611c2010c9570042007c65d414b881a052c205471b881a102c8a681ad03761c6a2adc55b0aae206a4deceb119fa05a46b849b9896e0652335c63702de28e2302c6750cd618124cccd0b02d23b02093c5d50202049a4cac4110cfa19dc2dc87da895b12b41f6498b88aa3c624c0ce3b1c1e118471a495992b2223c20b896492df)) (q (ReplayFast.packedGroup 6 0x17449258717047e098a0dec05b027a17442a184dd1fde3f8c11f8301235240f4581929c8227014422487550aee0f1c1e5854303be0d340898b25047e09241ed81c10b9e18740cb83d10b5a3f9c3ab8431037a03f479d897504c506f68108347032a06f410880ef0a160e644078959013221f437488be88930f2c2a181df0226014411f8571090203e400780d511ea11244ba8260889318742a18448890301440ef8113079608fc2e785ad0c3a1d548108543164a0d1c108820512ea28344c18aa887971744028411380a2044c0ef8577047e07042e885cf032e26bc1a68fe708621b642b0884f0e8a37e2089c0510aee077c0898755078e158411f824907b615c41e885d10b9e18740cb8e2f069a16b47f3875714a6213c0de411380a2173c2d685d10a8607040cb861d0aee077c11f8249079601f41fd81130893084427243cb8b9e3f9c2e885430382065c21885ad069a1d542b0884f0892249440b819507aa0f2c480814f00a62162224c0ef1bea349c1488de68733245c2fa428380220a0c11c41df80a215dc06085d105c20b9c17583db07a238bc1e3861d0eaa1d5c30181c107be0b0c11f821b041e0e7c3548a9d162e1fd471a41bd922e0ee407781df1c0d051615d88f880a315e42bb8050810b0bec54f867e80f303e48ca848080a323fc0a2856500b60cdc11f8249010a0f1c1ed83d10eba04f438b8fe300a201e43e580fb0ff2036c17d848f01de29c43fa8ebc810b092411f88ff028a159419b805b0ae204f438b8fe3037a257c1d08399010a084c29e86a908921d74329898088930f2c2c990430f121304462844901f5257e47f81450aca0cdc02d813d04920f5402880fb01b6240a47fc86705ce15dc19b450b8a16077c549484f953a2abc42783d888bf3b0c75c845f1ab514be29781de918b0f2c24a84c080a3077479f89bd00a204fa433c5430c1503de94b8a4901ed216647f87e701c5213e33d830f062a0b1c4d340a5814a43a2044c08920dd21260ab884e908b0c7485c48398672216218fc31f11891fbe0f987ee904f04cc42248218cda20723f6c24510cd095e00b82568c731a644244611862a18e22dec3391041160600d858089c7256460485e483bf16f44af414590720f1c1ef83d1028a077c11f80fd09c6290c55f8611043a086c10780fd162e1f4468c8c631a3e21b46be46118af208fc1a781b3035206ac0d68079156215c451a86d904161fb2271c839028a03f411f857907be0f440ef8611050a2a5456690210bea209c27190d4907320e40a28571047e030407e834f06a206ac3368acb23ca2ada565c3fb146a044c966821304161392506cc250441110e21084429073077c0a28579047e03f42c68a0c828b26240ef8249028a0ce40f08aa2828b077c1248195047e15c42bc8f3f1e76184456d83c701f2003c06c88391596194c0a287d895b7077c124819515af46544814acb8cce37e2551cf3b13d606524d5c58f08872a8c221440fa46e26aa1f0c21d04360e820efc3e107b60f541e585790ae2030411f81df12ba0d441a7866d0356103c0d9814115634794413440f95ae4b3456241df847e0f5420784c707b6077a413cab1104e1d4473d440f87b603042bc83d507962b2c56d840f159a3a0c3a88e9295b7291454d8e9295972b2c6fc4ad790a628d2551c37b1545272e1a889cb069d06ce1a8834f0cde460a08ac1b303760452114c063162231c41144ad581621fd24dec7e70325142e28589bc8beb17d43e884871a95120606a848095a7474c0414ad19ff603f20a2cf3b0b66053c13180150cfa19dc0a2490192020882529c8530579133e0ea8a528217478c7a4810b099d2b3659288f8951319b45444acb9c760a747024ac783b248fa558ce4b16e23a22142cab105092b1610983a094ef29dc724428985120a0c1434ac19bea37ec14b8de4956f3a4c7c48e7483bf03f40ef90ed05fa4b021fdc3fb1f092ac65588d390536382a558c29d053e349a522c9ff05aa4bb2142cdf51bf60a8469240dd81ba0a1251bca37086a28ba510c52b11b5162e1bc858b0815053e0a78078931f28843e64337848e0cda340cab708ca115c6b6433795620cdc5608a4501810cde4c78ac1122e03041ef83d10af20f1c55882c3041e08fc10d82e105d60cdc54e8abe866f1eec4f0804d066e1a045494ac187b6030255fcd311c76119471a4ab1848e03041078611131e0f6c48b857907be0f4402d875d047e2ac219bc7bb223e27842f28827009a302419b8a7111152ac683c825f0ca62ac2465c7db0df918462bc80c107b60f7c1e8898f048e086c3088917152a2ac2285c8cb0a152af60f481389577364471b86f318f12ae655b8efd08be35c255bcd731e0611647874ab39af63c9422f8f168d072d840a986828ca7194c1ec48d991b23cec020498f848e263a557c3d925da0b2c978498f81820f6c557898e95632c5c2438e04955f036407c80fb02620b7c89c8284931f263c2bc80c107be0f441ed8369047e20541ec8aaf189e194e32992f0955f0f642e280e501fa03e406b8193038e078c97886ef155b129433048cd840a1cd23fac7f511992aae2f0811095531cd410644e3835a138a4e4cc81139238aa552d2210ae911862328460954702842084a9da5e24bb41ec926f0be120be11789e088870054050882e8183086c060418d8886) (ReplayFast.packedGroup 6 0x62c01b821904a20bfc7a1860900e2110c01740718312062c0798151067607743768237031a1b8a017c18b04320774017830904661db2017c0570e2e01c40174251867619dc7f782430c4a1aa210cc1510b660bea01bc0f302a20cec0ee80570dfe3cf42ce80370dda028440c82191fde455211fc059209d08ae06c874f226508061eb839a83fb42043d74167937627fa004c85310660afa001c3d5049500060008247048a08ec7388ce51be637242a58003190e005c05891a50d921b447b387a50ece46846cc82131cdd000e00082471ce208ec6e4824519ca37cc23e8e4f043e39bc0fe82111b31000672b800119ca08f40018e6f042611f47278df31b923664127816700120d0c1ac898682cf0d348bd89cb033a20d2004c47d1c9e262c14d8d48800700240018e588013000467282490a52002403fc3d30b2d002623e8e4f0002339403f8e571be60d0c1248e7107ba39b432d86371401000e23e8e4f000233941248e7100fe1404294823d1b92152c72b80090b2e46848de879d0006024c7b3822b05de4b0203fc65f069e0d341a8917b035619b415e91e4801300046728e5706d211f4727829b1a92024c04583d70f961fa44814001800209bc64382111b3237cc05a8e67043e39bc28888d51cb20f441de8e711cbe1404343400184de321c10f8e6f1cae11f47278b9317220004108861b1be6366438687130e2a0d0c2888f570d9e1e6c3d281ff040209b4128825305620acc6e4823f1ce214048d080810a5a151c0b181668003395c00480010cce01fa0b3c1670bde1e42137c0170d8a08fc738826f1cb212dc73785810d8a08fc7388df304de396405891d884df37cc72b847d1c9e0d0c05880170cd609bc73687130d9e2b0c1e28e5e8d8b005c72b8dc915024694333c6cb0e1e186e23e8e4f1be60d0c137458184263662064c0b3019111f62c0847d190e09246f98ce501620874737820f25b2366411f8511004a3724136857706820cda2cdd2d900a1160610d8c871ce208747378501041e37cc6cc8511004a197459b824f0f323724362823d236633922b8c01b096d148628491bc896f14042c084ef237911f602c8050883b140446343fb8f9a1d321dbc3eb084215720cfc951033e15e4160832d076e024c25f8195236223ca1dbc0930a42219419684bf21963cfc8ce847c8657439c2e681970b5621a2174ca55255235420cfc32b0af2148419682e911f21a640cf857906560ba447c83fb065a0b041db86210c82024c53383ea876f0cac17483b711f10fee2e38699065a1f640498f3b04961904118809c876f1a642bc832d22910ba629089e301260ba47be82c10a4222f407c9125021e082c10891af09c90ba62bc919505d20edc225844d00221b621dbc4b71f620edc2e642e9865a0fec7c2823d13720382160c5790126042c45e41b98fa64ada085c4bf01260b041f4832d09e2042c0dc80f3088627e2085c951097e024c16083e9065a3cec0858f3f0ae2432c278919501f22a8c5e0847d029a07841748387049610442ae42e9935e46bc25f809307d20cb429084f10b363cfc865815f073e24441f783af074a186c393841d057a199c74882e919d11076107911f215d0ba6174841d195a324458f866a883b02cc56486cb0ec61072174cf0519f63c247578b170cd50b064a8832d012612fc79d810b1e7e15c486584f10a420ef41c88383108603e455180cd03c20b0415e89d111f217347488e8f1cfe3a04645859f1c9a33a4280854906b6143c0138065002e25f2160c20f0a4e0b0417482ec90873cfc0ee813f041e210a085c5ad0216449247fc40b0dfa0e1c83c452192a2024c19684bf1e7e3cec290857910ae432c12585430426087413282bf1e861cbc87388fe817b02f43f8850a824319b409048bd865a22f2482c6470c8211e451c4359843a0d62480c5db051123fe03a823903ba26ba47ac65b0cb201543e345919622431c5304419883229ea1b8c59106e119be08082c7123d15b62e886430be90dc6212837706e215b42084591884a0ddc337867d23fd0d860ea836102450aee15d85ad09fd15562aa8590805b144c01648f39e8e3a3242bc66f10ad1ffe19487fe918b07a437143598426087c1ac48bd897e0652017c02f0151216642c8dab1dcd023e04788bc9187011c75248bd80ae03f207ac2ed0cda03d2136cbab049e09b21efc3df07ba196a2e5c8c30b951a063408ab88fef18d43fb8e46915f38fc3198e4090f734247918f21195a011c77241a585fe19d43028ce0805b093c01681a490b3143c2898db2909f005c00e8c5e9047141c2808e448dcb152c372465582fe23ca062c66f0cee195202bc0570189208606d919a8eaf25e430546a98b9e190415241a18a12068233fc20f115d19ce2d48282875701941d546039a4e380c22e8dfc8b5f16bc7c245f59042070a2e5d2b5129515c633990f48a6724147f385ca88370b1416989c0809747f402543cb88360f2a285c41b0a16074445e4523839221ea14ccea11ca20a646a9450b88360f2c483427996de09e2240c203223d11268e188be8797076441143c795ea238a1ccc53322ca1a940d682630a45045608a89f680a3091c02841df816e02d462e40c18aee0302028c57900a1027600987e30139044e0898e04837b146c10641139a620a546f6405180a2077c089805b037a))) (q (q (ReplayFast.packedGroup 6 0x2360ca80cf011a02c406fce3308b238fa046c8931116185406f886f0c223c8c046888681cf3f6c44640df912615943b68139090e221c0e38690819f341c22c8d0e80ff033c0b6807e819f34dc66280b107e101fe0ca807f1d8e1194766407f854234547238f2d00fe02c4219848722f202367ed808c80ff345472380b1090e0b6414a80011f3e3c7a033c0290476086c64a8c6719661164655875518b100ae10d800b209d00a6005821b209e002c125832306420c6c182820f15320bbc10d82c3005203947aa807f00ce32cc6368c7f1026316c655802b019e02d464e83bd1949019e005824b005201fc191832106360c141078a99043a0b0c0338e38819f15347f28f5b0f69019e17780671b72332c6c48017016246943df86cb09da13bc8d1406781ca0bbc0338d13199e1dbc12786f900561c0c2708fe5077a33e2033cf5501ca02c4015824f1bc2019c05d888e80ff0c841078a99067603f41e783c50262212c07d882d0b1618a2033c49722f20f5425180bb119d00ae4418899114a10bc39d873d0e3a1b9c15182711062052444e40298016092c190820f15320bbc10d821d00ce00a46338d211a6e346c662824f0ede3d6411240298016092c19183210636083c54c82ef04360b0c03f8a7d14f231b463f8c6b1026316c288822500c6007438287010d9e1bdc0ff80290056033c05a8ca5079e020c0b58cb2819f220c44c88a502ca058439b842e80ff3774005820f15320bbc10e8e391b6a093c3b786f90e0608947f28cf9077a165c27088a080cf361c65b8e431b72378c6898019004a02c40f9824f00c6220c3ea822501ce43fa005c21b041e0874122823d1532024c22980cf1b0e32dc7658e431b72378c00c802503e602441e4807f1df2037c1ae806708760b642c187051f3e3c74005445380da015c4ed40cf843a083c10d8093047a091404883c900fe033c31f82d90b063f6c2998f9f063e022c1ee83d301a2138c2c580a5002a05648418a3281a3376477687c11e1a121478040cf95320bbc1e4807f08a631fc69b8dc51b2e388400c81f5004a0d740338fe50e0a002c06780d11be22a3c719445387920bbc26480df897a400466481a9036a0f7c22980de899332546e88da51d5a13243b7450b812201b2282c29519090a5e14b8d8089c302c405b8d0089a302cc44d44b7808e381a0b6c4b702da05a468744b799e605ac76344a18162226a23ec96d13b111de442888b112222343b98888876f0edc1f6442d9566119422c8f18881710844d543f1998a357c6c08d830cb6065431a92dc87ab224c25088d08287050c80043cb89fe1f1c268865883f73d640fd43c389f21e3a1cdca4b10050d662848f8e83a712940e943558a160d2e26a83ca868b073c29142f983b6135417c8057158d0cf6182858c8673077446c42b39f520d2a158c131104d0a4e19d835484f312d4049861884df12e44a441d383aa10b20e6c1dd137907260e481cb039a21d208fc1d306260d1408f426d98fa02cc713425980362322129c0b10a0a286c7fb4251a18e3e3211bc0b310a908664e288928417297c3fb88ae831b083c7fd406d848a01b42b286cc810b0944707406d812602ec0368085041504366c58c73004a08da036c10d0436083c10e823d0492091433f88150f76098403680a30b5613d40c683dd14d60864272418d90ae06342e8410d8126043405d820b847a0914425820b25823812128c4551c59089e2848226846f31cc7048dfd0a120962100cdf51bce0a4c705410d811608dc05d80850d9a08f41248245035a04bc12f82630fb2084c102867d0cee16244ba80150ff2036c08685b90ba2215c1ee83cd040108de366805b0dc5082e08482fa82e32b04147829d000104ee17680f5841e251a042c0850126212a042c23d04920914042809301ea05c411b82130416094409d919d11e50946522902f02cd082e1e48251148a082c0b3425187a60f2403581b7027620741c2869d07e2102c9788e83094e256211bc17101ea024c042823d0492091411b83c901fa082c0b3813b00b61f2c02a92668277196c09d83d8846f03d411e82490d9a016c11083a1073a0f0c581820b906642120b8c0f5012603f481e805b0a861374581870681eb024c042817125e203d465a80fc81eb083c21384e1189e03d20b8c2c30126021411e8249048a01ec07280fd05d627fc0b883d9097a1704155871f0e3a1b9c39d8777129a12a40bc417189aa332432d92c10b760aac38f871d0dce1cec3bb894d138e13f40a38170810b06dc0c483dd010a03f41eb805b041508663bc832a84170e842a1806b0ba2439c482408590420f340c4823d049209143e5808501fa0864175820a843327fc2e192c11d85082e30482430c16157c3f185b90add063617586cc806700cc19d833d067e0ce42f8818d049e2ca413989c704ce471a0c6c33d06720cfc2f88033031a09cc5288b8d1716140432e418d86760cfc4bf413b94c639ec73b86311cf104ae37a86f282130cec0d481b502a21112043c20b14d901c68d49125109600bc8a1406984f2113a01bcd3108c638d2017c1dd005e00dc09d81dd064240a43b64037843600bc23b810903ba021c505402f85d60cec0a88037025600bc0ee80f3006201a41908f3a806f00dc79e8321043100de0ee833b02a203cc119803180621b8a017c0f302a2) (ReplayFast.packedGroup 6 0x149c0db442d885a2acc6c084571ae90f2e0748d5a836f06dc1e54031836e00c2271c1b70aa913860db890c89bf06dc32a44d3836e2a2a06ec1b701b903de0db80f6899b06dc3c444c9836e20b2251c1b7149d12760db8a72890b06dc40e447b836e17ea23cc1b70ab511de0db8558856306dc1584119836e0462232c1b7103511560db8800800b06dc0024453836e1462222c1b709a5110e0db84cc887f06dc23d443b836e11e2206c1b70889101e0db8f6087e306dc21f42a5836e0a920e2c1b70389070e0db81c2837f06dc0df43d581e20f1e2e18d808737004487385cd10920eea1bdc1b7093a0044532433f861a356a19dc0f11ab50bfe0db91af015227aa14bc295052d0bee008827c85ef083c0b842ef836e07743fd42a3802220ba13ec8cd0fd509d616c863c84d7456482d891a846709f44604225836e255a085c1b7087e146c110408d8c9231cc0468c5f0d3217342d68944811b192463986450d3e1a6c112808d02164b02112c699233a191c63d8c7508aa31da0b0c16101dd08661d288ca840317dc4b44015846600520ffcb031efa41020b6c7dd041205b20fec84b0e5244920fdcf671eae24620e4c4ff0472189414141afa0f601420d2c42b00a105c61168a9882df1a74273416d846a08cc3f04167a266036407d912503ba44da0b0c22d05f606d40fe400387ae000a095c5110255055611685670602055400a80e7840a2782068c1710401033e032854905ed02260e4883f078d01fe2ea85f280cf07ec5da404b82ce015c47c402b86320202014c5ed1569002e10d820f043a00a403f84f509f216b42d480890582171c96c80bb019e002c07e80fb0262046c015823b00960a0a015c24b005619242b681c502922434025c24d1e4e32bc6da8e391a1602c4025400b80fe022405d92d90b8e00a42d492fd0b4e16b427c820f00160bb44b38837037622a4033400b819e01fc04480bb25b2171c16085ab0b5216b4014800b0436083c10e80d1047619241a3802b0bea01ac71f8e3308b234da068c5ab203a171c2d492fd0b760b0c42b824b01ce0344008822f088625640b040d189f21db411c87eb04ca06d443040cf80fe022405d92d90b8e00a42d492fd058216ac2d385ad041e091411e806d07920f4c045865910ae03444b3869d05da23fc4ac844901e20c4c6af4089a5b201fc2d585a90052086c06785d105d6022407e8b4922ee3c8c6578e3915aa342a0a4c421080e0fa2044c07f0ba202ec3009015019e16ac2d385ad09f213d4014800b0436083c10e814904761e9c1a3802b167e09d435a80890fce218400a4149832a0522067c245019e059631f85d0819f0914005809301de3b0203fc5cf25b200a403f92fd0582083c2e680bb05d6180407e86590476033a0b0ce3925e227fc17c869309be10043bf92f50f5a3df434a407fa5b219dc107821d0cea173c3e385270c3e190c16089230052002c2e6838305ce0bac03f80fd047a033e3dd806680ff092c1f4804194b643e2014ca1f25b202ec1e783dd0436087401491ed0b9e1734125839f05820b9c17580fd00820cfc5b982af15e501062e6855b02c100ce40f8bf50ce100a62d585ad25b202ec1ee820f0052092c7f082e705d6476c1a38066805700cc5b94029843608741e7839f0016083c11d802b036e00a2015d2d901760f3c1ee800b04360b9c2e38e39195e13845108ec08053169c2d684f525b20f742e882c10c8e12e425981c3005208bc88f83c307021f2c71c8d7f00561384282880e8057266423b402980d638e2005c21b043a0cec014823b046a08cc116802b0082002c1e783c501760e7c03f80cf02c2156432386010d3a1ab20b0c5cd0e5a206a067c6250c42173a03fc37b0b16005433984fe80eb0284206400b805208d403a8625045a08ec27a8283019e00ac1e780fb001501d610e821b005208d4116802b019e0cec96c83cf09fe0e7c1bc800b01fa04c4416400b843a165c96c80cf005208ec005821b041e01d46858caf1d8238e40b4807e819f0b04014823b019e04262e785ad0d09033e10e821b0676002c014823b0466054401583cf021202ec96c8235045a010410780cf215e19d40d7860505d904260ee88bb000a0e7a067d12500ea0abc70482a11c8d01d66c38c671a6e346c6628d810162295a033cd7f055e38e2020c00b05ca010429c9125051901060158029047618fc020831f1fb60b6403383c5121d019e7cf8a0e808317448a188068057002c033802b05ca211407e402b801600a4033822d046a042410e80cf22fe00a4033800b008200ac10e80fd05d601d20a4ce391a1632bc76080b1090d010600580290476019c119821b041e08740a88f3b1e7e033c2cb892305fe1fe41c18040821308ec541875d01f9033e014823b00ce002c107821d019e0bac07e81511e7e449434281a4819f00a411d8067011a08d435680cf0cea19f42f1839b01bf042417f40cf80ce00a4015800b043a01d6116823504760cec10d8109027604c403a826b105a10841f48405073d0236085884b0212402a033c02b005208ec005833b0436019c31088570cb6218c40d919d195e039c0ca8d7f01be033c03fc0b1111d019e00580290476039c015823304360b0c033807f0b761d548bc808c81cf05b46af8cc502de360a046c195011a357c69b8cc51b0602c410c80e7090d)) (q (ReplayFast.packedGroup 6 0x10841f341cd80b604b410b82ee801b087420f854108c60e3c2a1813b0ba2016c2be80f303ba3f8c0188fb9001a062c1da400d931204ec35681dd01263f8c00685d1039a12d4269831d1631107e02d80f303ba107a1dac903089a0ed4341446380b603cc0ee8463083f08747f1841f0061118e2a1805b0afa150410e813b0ba2262402b84630096006a231ce230a1e160a177c0f301421ad4177441f84260a8a20dc95b00350bd61758866813b1a6404e429b93660a6a167c05b05e9049e16781268787005c53f40298a0600a2174c01f05d10ea62f083c2874f024453a4233802208ca043c2df010d0e66173839881ef445c07b43399e7e0ce2159c341056508de00b8236823f0b4408f43758262137a1b9c2eb0ba10d6633a8197024102160428e34863b106c8f442f58a860e8214dc8e501f9090e47482d1129d08fe09d80fc835f090c0d78fee83fb03f409d81c083f313d42ed8756835f14ec23d41a58b5620aa0d1c73d0f0648620d0ca470739063630b8273061e0bd2060c3db018105a618e8f4b04e23cda05fc05900a201ba040c4bf03f901be1c383910726381475f8ec11d5e3a9428091c10f2e1e845fe8eab0f321d9436783c507923af467780bf0ad201bc05a85470102068c20f40eb92b203ac2c440cf92ea15d205fcea51d7e2ce476040b38b5a02442e7408f802e1a9c357811b0d922b4a030c0170a02033a02fc0db0b5614ca02ec63d0ba1011e2d6821f043631241458fef0b5a024448089d0808b0144047907a805b03f45718d4e80570be427e894a804f17442ac401f853a0a6c6c0401b803e009c747801b191637e402c80511d2214040168d9d00561adc11e879303f63732016c01b0422322a015c0271d1e36742888ce9005a1ff473e401f8036322c00f8ce9017e0f4c1eb806d1cfa3a342318d4e803f166c748801b1916007c1c88e7c803f142400f8fd10e921d1c36887a1008e373411d8df91cea0d6402285691d023a341df8e83016a00aa023c7470f423e32022c01f1fa214843a3854b0f4237342b4823b0c6e39d2016cdf919d23a0c05a80271d1e006c645859b070e3a4473f8b5107521e643cb8e810d9e1d943d083c50102107c2b484a91d19009e00d821f1915006e016801b04923a4200dc0271cfa006c2b3802c804f011c74783851cfe084c6ce8513004e37e401683d31d0602dc274855a805b00b474881af005a0694748402d808e3a3c0218a69005a39f48ec82131b3900b60238e8f0b1a010c534856119d200b46e6823b1cea148c02283cf1d060ea47c84045804e010c534856119d2005c5d18e7d0166142402287950a420174030806500be046c3a1874909de1514740823f0d621b441b98375077e02041f78103095a0d140b48034805b37e467480471d1e152c0318213005a3672059cce9034239f2023cdf90166166c0238e90816714a42cd8e910a02010c74183a1031a33a400b80b309a23a041e28e8d0cd639d411d8dcd074e12ac36d418d808614a40fc8d9d073e00fc292859b1d064b64122806d1bf2165c73a8d4f027a02dc43e829501d22adc726888f0b5a1f9c09d818d09fe43c45104047808e0e0c2b88e7c808f166c7488529008639fc1ce80471f0107e60fc852900860882064c0170a0203222c6c3851cfd08fe03d823e8b131e3449345838bca275450e458182fe060c0df44a3873e0ef41ce43c793fe0abc1e343f187e2114c1ce401d803a006462b443f894610fc331457985ca03f22b7d14d0e3515b63188eb08acf14842a5855b847a37321d3c3a71f19128600b84a0810f13cc043415183c205422acc5c51b0115562fe832d0b8e1f4a2a6cf0d0c663c3a004c3c500110b8e32086470385090647282e304820e542e4453598c6404465445338b9e04ec07d449189223dbc30e879e897f16b442584bf0b9d00de01b8e0e8a5b1bc43f0452394d233a47488e8d0cd639d228dc3931981139e2e387d3105110ae070853486f703a41898d5a851717342ef82e109e21d5a048c64f0c9a16b4191828b050e284400884e706f6173421580910a35139e2d68323051600443278a11050e19342e684e7048a0faa28dc4e707d10ebe1d78a1486f719242d68323050e190c1bd84710b990dee291851b0b5a0c8c143864902761f4c3ed837b0b9a0b742ca8a2303e1149e47482d311c5148e2d68323051600443278a11048a148c3ed8b3b071e193c1f445238c8619240cb451b8b5a15fc8c385cc8a1f2874169844889e3150c2e644e78c92190c23887df0d810036006800f006246ba01ac03521ed11e601a8650815700d405541a7806a069a196c6490c86070a0cbc2a50909063e79d850b101504ee0c7819f12a23f6427881b921ce065c09d41b9831e067c107818f09e225440cf89af0b8e15e419684e700e201b4397824b037211e423282390c821caa278c0931179063e2bc81dd05820cb425f8093122e13c489c824b07d603cc13e90f882731fe4460404f967e077409c818f036a013a230c97b109a25821c6c4610719132e2878d8c864b26243e541fda35216b442581fd224a0c9401785d0898b17fc2e78a1f07e2004a0c8c4b102a6078c0c74035806a132c26284270852108450b415182a20c740c8451983ba40a428f404f809e0bba282c4231f7d13b602d839e89cf0164215914e891b0f2424641b7a196) (ReplayFast.packedGroup 6 0x173c2cf85d10bd62c842888c69041e0a3c644402387b601bc0c3808f004606cc1c383851945023e04783851d4618cc771408f84563aca011c04307b601bc0c3862d07ba12fc1e28189073e33fc7318eeb03ee0d7403285cf00be13d45558eff01a6023c011838107de0f0c7114189808606220c3cf11070a3b82037c3db0c5a01bc7888393030e062478a41879d6a087414e8e8680df0db41ed8187036602cc0378393045718cc78941b38c5a00245238189843a06220c3c36d00860e7c316821d030e062610984dd0ba1061e75786331e1504e668181391ddd05c66768ea9027304e4711416f8e321532033cecf0012091c0338c9f04263c1c784823b048a375c58b8cfb0a96005c33c410f8c92121207ac79f0f15019e76780670012091411d8e231e0e36b464f8b1710da375a05fc00d1095019e10e8067001a150c1c9884b0e2e40bc2de81b30035019e711824519f60e4c1ba8efb06be36b464f8247047600947848dd7049e095c03380d3055a08ac73040b3994a217c64740599eb22ed2004c393043602cc305859b070e08442768009224a03e40878186801302fc1c3839309da41f4108821b0166182c2cd816f00b2091438891e5033a0024034842c817f086c00d4059870e0e4c276907d0422086c059860b0b3601640b780bf049603d404983c907be0624067801f1d12446c18c416f8166086c11d80bf08520e4c10d80b30c16016c108823b224a0af407c810f020723e400d40f5850a449406840cf81de05c425e40b380b6166c02c838704360e4c10880cf20fa03d405981030ba207044ba807d025a05ba081c0f5016641f406782110b3601641c3821b072618f4081897500fa05be130801b06de05ba081c21b0c7a040a07ac0cf0b36086c1c9824b07ba03d467590cb13a2040a07ac0930ba21fb431f80f4819f08ec2cd83930b2e084410d83630c7e033c624807d0e8a006a067c21b070e0e4c1b18211019e08ec31f8975017e166c2cb8455058208d496043638476086c2e88ceb02050b7653a82dd1279061e2cb818682df38dc71c8dc110b2107209cc5010941040e8739143043608441e5801a81eb0cbc1b140ab823603f407c9125135e04ec06a83d9015603d497a81030272472497886a303c6141417f41398586130c1b740f58156046c07c80d5232a1dd2055c11b01fa26bc05581c706aa0bfc25d80f48157046c07e813b07b227fc346912501da23ac94585f125ea3e14107874c811303b408d813907b204ec0fa808902de27fc0358a45078e170c6a7859b05da02ac0e683b525e2108c42d40ab823604ec04481f501da0c346ad832d0bd24bd4081928b0156459a211c59b25e24afc25390cd1b0615c4330416f82720f6409d81f50cae09fc978413981da009c13f80ed25e212946bd40f582760f6407680f5004e1a8c28240f58126046c09d83d90b8a078c52c8321039a26bc89291af084614140b7866d000209cc2f880f5027110e625285c5244e074a0e6c1cd138d08b6076855883ff08b441841b38a820c720b6c56515a205b44ae844c82db1e142b2843906a20d3c33681ab259a0afc0b68213085a291c1e783c5036607fa226c56501fa006c21c847f0c7e22b400f894112aa02fc1ee92e688732b4421c42bd92ba45ec07e416d857a2a3c0b687cc887343b4214c01f00350a6614c829700020a8469f441f874e33ac53a440b8b0a0982121c52705aa090a204c0ed25310df67f4837c82cf10840b3437d86fa1db40714401a5e227fc20092f487cf28744ac858901d20b546a7431992b2179418c8588879728ac47c43b78a6e0a921dac32321890d4e11d8352876303f44f28d4e87530cb41974375a32a00347aa436381de02fa1add09f203a03f2013c62d004d0c6618c83ca868b0d14267883a867303f43e88d4e866f0c8c805430f801a145a177c1e92301041e08380e2825b1a94096404f801a013a174c00d03ba40a43de4005800a10241c04035820200d2133c2d10b8a03b488291588433171430b830f1829085e006817483f717642dc41f5939a25320e6c97f04ce22ca0c9c7c70d3e3eaa0c4d14d06c5061e8f2801a82ff42ec117852c82fb0ea448540d981b203e400680fa82cf08644b7413f98ca02c4661413385d229da096c7e30c1903ce2a591a103f61e72060c13b0c39020e0c3818902fa45f4036407388b63262031c85d22b501461508d22808b0a5c42040418a3200360798051025a01040c0919b00c604cc00681dd0182092c24e81a080830144175813b0ba20114020806305ca04cc0ee8057066e024c107824b03260ce40a98383076d0116214804180c601440ee80452272024c0c983e9041e054c020824a80c701441ba817f026600340ee806300e61f5c00284a280c70144175813b0ba2083c0c582df030e059c123805701e60dd437682e502660034072898902360fa41f5823b01760e0c329815f00c604fc63c85b7010504fe1828759199a44fc66c8cd103ea152c31885a319be0d6c28184388107005c49f8bf50091018e6718c811b8e3864031801701062fd48da405180a2016c00681dd027e0e741cf8093077a0f3c2c9823b1e7d014602d81dd1f72016c006857d044203cc820840b16050036006803185ca2572006c05b01e6077402b800d039a3f8c01882ef00da014410b42ef871e0e145c442178762)))) (q (q (q (ReplayFast.packedGroup 6 0x3f4001859b0b8e1d5c2ef81f9027200dc1f5901f09ee27941088d4f0f760dba016c5c7030d000e2e383b7006a00b40018395043625d2001c5c7005a1904325864f0d32000c22586390e5a291c1f84003805a00d43278557000500b601a86410d32070c23282a50bba00b421083cf141900b609d802d0c9e016c04c4035805a193c09d8035013303f419c4035824e0b3a016c035249600b201ac4b9006901ee2a48166806b13dc1068235027607cc07685c7005a15fc3e987db0af6193c24b85bb049e0c4c224803509b21dfc36e87690cde11a44c3843309b21dec3ad80fd012a01ec0bf847513d20fe4860836d07462a9c5ec8f1a80f7025426c87810dae1dec38482550fe2088c03d84c4806b171c01687db0afe04ec24b857b0fa608d4106824f062611240f980ed0c9e02e422a886b130a00d405e86d30daa1c247dd825502e6088c0a140358276125c01685c70fb61f4c2bf8235041a093c189886b01da03f40b184b3085600d404c82891efa27ba144c4b313ea10d46ba40358fa61f6c05c81f3006a0a2c4d6424f892225940fa828f1299083611a85c7005a15fc3e987db092e04ec27b8289049e124410681f5051f0b44198428986260a7211ac5c7005a15fc09d88e70626171c016857f09ee2422016c64f0c821194016869906a100b6320869908ca11c4327813b005a0c1c189823512720b1400d402d8c821a640e185db08ca11c432785c702760a2401684af0c82119409d869908e2193c0e185db0b8e0a242ee802d024e0a943e5805b09c900b607e802d15c60a3c6a3423588e2070c14982350fc513ae2e383b78afe0edc0c344cf860e0c4c16888e080c71a4c03141ad835a12aa188c67d062104660068118888f2a2422341878aee061a21cc0ed087102be21080ae800b06d400244c58b36092a0c9c59b032511f610e801a81cf003c073400b8b36002a1a2c59b25fd07ce08d834480c307cc030439b873617421acc05b15890c46336835883630c440d84161860a05820e4c0110391112e26285cc8577178c15d43af89f20eba1edc00d02790ece161907d01a60c7402d813d071b00cc167402b88f600aa17cc47d07b500ae17c84cf00550ce64f28d5a850f118c19c425b871a1d82103c42305ae12da071c207050e13fc3ec825b036a06ec071844b0c4e0eca21bccbb1a3a34d462f8d2b1a6e10dc69744e993ca01ba26fc5fd043a166c39385550fa6092c10d846505c608bc118839d0c3e415a26ec13d00660e72269c1e705ca016c7dc44d187ba0874520425b84b61f62267c1d7041906de42b81b6899307341ec844d0bee11d2100c93b12d608044a144c38b6e01220bfd2d902fd03ae96c80ea80af4b6402b43e7a5b20f9a055d2d90155073696c81cc81134b640444401a5b21002067d2d9019d0c6696c831880734b6401c4345a5b20d1219cd2d9067112fe96c8a9a897b4b64287402ba5b200aa1e3d2d9078d07d696c81f4817b4b6405e436fa5b20dba1aad2d906a90d2e96c834a81ef4b6407b4449a5b2112225dd2d90fe90f6696c83d8896f4b642c444ada5b21d42255d2d90991128696c84bc890f4b64243449da5b21792248d2d912b111fe96c87d0855f4b64157447ba5b213f223ad2d90be1118e96c914488b74b649764455a5b24bc2226d2d913fd10a696c88ac88474b6450e40a9a5b202a20f8d2d903e1107696c887c87df4b6444b43dfa5b222ca1edd2d911610f2e96c88b687874b6443943b5a5b222721b1d2d911050d7696c8894867f4b644524335a5b22262199d2d9113d0bfe96c888085834b64469429da5b222fa14dd2d911450a6696c8876852f4b644384257a5b2229a127d2d9110d091e96c888e84574b64437420da5b22232101d2d91155079696c88da83674b6445041afa5b221d20d3d2d9119d062696c887881670ccc05941878d4211d20bfc1f5039a03c419f4035866a00d20b8ce431c8a18c471e416789d614046cd412f973a2b0a036c03301f9015e4d782fe806705bc0b8803303ba03ec00881270352015c1ba84910ef21f2c425813103ce06b465a806d0b360fa42a1924b09da06bc48881670b8e14bc45c80df01de3af2019c16f03ba05c407d884b02620e0c1c783d107a60ef47f781f90066037c11d8628806704c40fc8975024e06a41ba849103ba1f2c425903d025e079c0d68cb50236137410682630fb208ec2e3852f01de00cc6498ea71d8a12dc678417182de04c4433416f85d605bc09c813c82df05bc10b840c82df1c5c09cc3910011049e17585430c1625d41e78127001a0f1402d84ed0e2e1bf402f81f90f961de41c04127879e002409e40d3840605fa059c147034d023e52e80b7024d01c6497829703ca0a62037c32f01de356a032c0fd0812353a019cd0f19663bdc71f80650065008e011862d00ce3b3c2cd806f00e217440118e2f1d9e019c2cd806f1d5e01c431685cf0b5a16a431b85bb01be4b6431f80b280e305bc2b68eb680df3ad40b7807100163994147868880473b3c1ed8f091d9e019c04783c5097e16ec316802300de0f7424b85cf25b216a42e8829b0c7e037c0b880b38c5a039431780ef11f600341a58660811f008c03783dd078a05c4319813880df0f6c0378009016501be011852900de00241cf406f878a12fc01185010c5a0e1c6418c9b0a92326c1ae81f7191e) (ReplayFast.packedGroup 6 0x1b3c4f340bd8a920ef469640219c760a841828285043a34d41078d170042232469440a19c7238ec1dc802d0542083c65d8d17109e087469a85110192388c05083cf188e34a2050c5c31c75022e1e78e2280a302ec4ef404590820114028800080df1edc15c4037812602ec0378037047a0914285808b0142356c0798013017a17342d585ad01ce083c1a380e281cf02ec675817f13ca039c3b680ee81e702ec01b8c49048a142c0508d5b011601bc11e85cf0ba21fb42d5863f02fe2794073876d05d603be02d901b1049028601b8245014217443f6863f01dd028605d8245047a00dc05e801300de142c05080e380d605fc052c69f0909028605d8245006e08f405e80a1258101be122823d006e0294009862d049238e428585cd0b5616b403783dd020603dc1e6860305e20a5469482271a5901be2858037014a091400985cd0b5616a408585ad047a02f409d806f0492038c0798d5b1c0e116470140f3817621ac45a80f2821712cc2468460814b01bc01b823d048a0294085809309822d740b280ee8217091470240a5822a00dc624806f049238e4122850b0216024c1e98e050176388c07986370a5e12742c580a50925045601b850b07920f34085c75508c103de07b8dba820737a46f5845d1a4503de6df845d1a3903ce69982951bdd02f600980bc80df01bc13f803714461742075c0bb0e2101be122803700de3f6c075821d1bf21a7404f821309e2150c33e85ad028903ae122803707ba01bc5208fdb043608446fc821f0d3a027c4ba88f921ce015415d406f80b6142c268813c806f142c01b86eb0a160f7455f404d817613a201bc0bb047a09142858093009a03ac01b863f13ca03dc6ad806f01ce033c17b815904262024180403781d6091411e8093006e142c07983d307ae119c12d82fd151e026446b40f38a16281c1e483dd0d02263c2da40eb8a16092412280370cb60f741eb8a068143175c10789ca809b02ec17a8093047a0914124850b0aca013410e820f00e2098422880cf1d7e0284060c0bb139d02867668dd301e6369a038c0bb01d5013605d805b048a1594049823d0a16406c2d8804d02fe45cc07b404d812600dc11e82450a16098c33b8451060201bc077804d07a60f5c060404d9d6e0a7c7394037812602ec12280371fb6159431f823d0a160134035845120420c62026c0bb048a00dc7ed8565082a08f4124850b00e20c64026842d151e1c8a026c4c1079a28942c580a10f3e013403684fe80e3091401b82490a16196c0908ceb03260c7c34f83dd1072087410782d909e6111421f8070806f02ec12282490a16040c32d813b00260f7401b80eb83ea0f5422640378176091412480c50276105411e850b204203ac1308359006d040e11e82450a16024c04580f70206356c037801f05ee353a081c0bb20422794078805b0eda2af424840f78176128419d81f481d7091413740c18492091428580c104b5038e31f85d10d3e23d2060c2450cb608f42858917067902f67f385cc817302ec1aa86ef20aa1dfc36e80b9025212dc33d8c8c817302ec4db81228147125c25d81531409027e21d84850026173a04ec3fb1ef902662e1855081231444265404385da040a01dc2eb007500261288fce800f001c048809d082a0e841cf80f901fa26bc8d781fd01aa05f40608380800f010c04884b701ca002416180070276174424e82e7024a4a04224400981220264004809f014603dc31f81f081470244004809f013228642248091096e0b4400d409f81fa015e0c180568013027c0488099013a25d420a859b01260bec00481fd0cc9027e04880fc81330264048c415071a003404e841500b603ec06b84411096017c285849101ca166c21185d121ce0cdc4da83a1077602441f490ad092e112425e92bf240a04dc17c409d843a0274006801b043e150c38b85bd097902762a1821d0133006c25b82d5084502461f481271fc101b62c3855e807b000c305403586e200d201dc00310cd00d60ae805b03d226241778407035a027c05187f903fd00b664082a118bd004e001859b101a1f9430240038a8604ec01a806d00760c8c321859b09ee13ac00185c70d3205d4009808909ce155404e87d304fa1bc401e80e2802705d401d823b048a190c048859b144613dc016800302761a642f5862d0132004c2a280b91a6a059c69b40b989d604ec4f2409982ea166c229810b0586128c1cf8115082a069404c8ae306ce102204ccd231a5e169421b403b8b3613dc275800302761a6401d81750cb218844f292c11ab500de25b849106f6112201ac4f709d600b40018699006a00ec2cd88570cb23fbc107803709be08f4130403b800604ec34c80fd05d6166c7f78658806b00b42e3813b0d320244321803501fa1f2c17581ef207a06f438b87d8806b08ec12286430c9a13dc275802d0006171c01a832d0fa600de28e8036806b19f42ee87e30bfa157c11083ed00760e72016c0030b8e1a642cd802d0cfa19dc3ed87d30afe00d44ba919309c60e541f14035800600b42e3857f0fa604ec00382e7006a0bac01bc089006d00d62e387d3042a04ec003857f0fb6010c00183870722288c01a80891c4612dc07584910892345c695817b023d0226044845a806b04d40b7402d806a086c01640358d321f940cb402d8006166c2e3875721960914016813b00b6)) (q (ReplayFast.packedGroup 6 0xeb45e5827709662b3c0ab80af239d014e1ba848e804b282401286ba808f00dc12540438436006c03e80470bd6450c0214047806e010c10d859b00fa016c029821f033a011c53a806f11f20e9c0cf824b04861f7470284cf25a9011e0238042833b18f420f841305b901f610d805b04220674075807d0389056645c8159065d067610f821100b6010c10d863d033a061c096c1c1025904e6408840a80df065c06988f88087016c100806f0272086c4338043044a1baa100c0370b360954125806f02720c9c02d82110436219c100819d0f72214212ac2550476086c0b64255847601bc02d821b10ce094614282250087034c021406f80b601bc01b81390b36092c8ed8ad680df084406c81390476086c8ca89af10ce0af403788f9163108f60c3801a840f081c0ff4111a32a04420b8c0931521030e07680a6804f08546c080270b86018204fc1710141015602a83cd0966191c327864b013e100c4fc4055800601541e684b3077e1904327864b0186173412580530b5a15742b789fd00ed08060c3823c81870f1406140bb81760802044c0bb0111093e05d84c882ff02ec0bf42078176081a124c0bb07cd02ae05d80aa839b02ec0e6424781761002067c0bb019d08f605d83b0847302ec25f42358176254a114c0bb0979089e05d831c844b02ec1e34215817627920fac0bb03e9012e05d804a841b02ec1b74203817613820ffc0bb089107f605d83d883f302ec25b41f3817612b20f8c0bb093907a605d847683cb02ec15741c981760c2a0e2c0bb0e89070e05d86ee837b02ec1fe41b7817614aa0d9c0bb08b506b605d8454834f02ec96041a581764afa0cbc0bb0899064e05d89b6830f02ec8f241858176275a0c1c0bb0d59060605d841c82fb02ec1ef417b817623f20b9c0bb13b905be05d898682d702ec4774165817627a20b1c0bb1229052605d898c828b02ec49341438176264a09bc0bb13a504d605d82c0825f02ec14e41298176091a093c0bb1239049605d88f6824702ec47341218176268208fc0bb1405046605d8202822b02ec0f2410b817606ca084c0bb1351040e05d897e81ef02ec51740f38176266a077c0bb1265039e05d892081c702ec4b940d5817628ea066c0bb138102e605d8908814f02ec49540a381762802046c0bb1461021605d89c2810302ec4d14061817628fa00bc0bb132d002e174819e800b142c00240078176069c12383df06ae080a002c0070b36020400180050c9e191c07e80fb00aa439c125809f0262071412e81c8800b020400185cd043a001410d839d0102005c182800701f6166c10e820f000a02141ad802b019a017c27a87cb01ea2aac2cf8003043603942dd82c306d2002c251808d0df6028c2e5806118f5028e05d91050565023605d802b0b760b0c04685cb05561c7c38e876b0e7611ac9648a36811b08742cd887a802f001c04080fb01fa04c40e285ad01ae0cdc066805f09ea1f2c07a811b06b611042d484f90b3608741078005010a000c10d824b215e196412680a707360e74005801710f602ec04692c11d7e230c648408d8176172c9518cee802f18b437d808d0146005c66d40a38b6e130c35f86c31eae1e840518e17161e3652051c5010fde3db46c7406199ba387471e80611b250216194883d0d3e16a40db4005800a02061b9800701f9001600180070b3603f422080d901f60cac02a90e702620b9406b81c521621f1c19b8fc5000a0ea48574007827617443f9813b0ba205dc09d85d10bfa001c02f8110800f02ec051800d03fa04ec2e891af135e020c2cd82c305c202040c581850302110c0718085000e029c11c824a810b062c24b800d0276039470280bb11f619ec377833106ca103a040c0bb027617441708f432362166c0518e390c0200348d7808302be0b0c04285cf087602e4711842107220ef4112824d0102381408c825d0dca336c63c8dc1002e08a2040c0bb06d200341aa80e50b760c1404088fb0cf61bbc1b28aad06ce27ca05cc0bb0276173c2d4800d01f203548d787e703fa26bc003858f0292160485740a3817604ec2e885fd001a46bc072817705c2465408880a3060a062c08c9177064202e400380a70156116a05cc0bb06aa174417082c301721bbc8a989f106ca242205cc0bb145228f44ec89bf231e27ea051c0bb001a03e406a9195027617442fe811105c205dc30081fd0c3a46bc04180e5043a16ec2cd82c301c6083c12581c90436027c88f825d14260714266839d038e078c07a8369000e028c05d867b11f61bbc05c8aad06ca2fea051cebd25ce028a071c13b021102060408684817b116471a40a1806e166c71c88231c8a337c63e8017014234d405e8e3d02d616446e1823b05423afa05ecc7d006e337c05e83cf04d902f601b8cdf002e166c71c88230179028663e803719be005c2cd8e39104602841e7826d017b0f140978e1e81430dd47188e4508ae38f203ac075075e45342c581c8805b39143198ebe805302ec09c80291c46182c3348a03005a142c58f402d817604f427d8928805338dc1e88e3910460f4c1e78383077a19a400d8cdb1c7204e463c80171c7638d470a8e1b06d600a4802854908de1e4c27d874b07561ed42418b611c59008671c83051c760a1428386330542083c65d821d1a2e34d40108139005a028442780c91c4602f42b587a3077a) (ReplayFast.packedGroup 6 0x3ca017c03501c6177c16f862d048203cc03a8233005e07b201ac2ad00b6025c09082cd0c5a02bc079898901de10bc39c87a90e761c9415685c100f207ac00b862b02ba00d40a1911d04e20d4c181402f805e262403a80f2812f150c17584dd1606055a03ac081011e040c04b810b02de072407791f1028e01d405a83e4812f02bc0818217043205aa047c08f02d62a840478097015e040c047816b21121a2c84e8031012e267c19989310396026a04bca23122623b427b80a8811f040c04780b70202049c4d2899f067e074484d89371f86051c16c897704e611e404b8141084a2642093c08f016e04040818a230b36267413a832912e204ec02382731262088c3e7830d22d20bca080d11b09ee267a05bc08f023602a427b80808153024c03780a8811f040c88d80f3011e1a3c173895d072e03ba054c08f134901be0378121012605ba037c06f027624d437488f080df04ec03780a90d2e457c16b878702761cfc93f80ee80df042c0938121012601bc0b7801702760fd407740af811e0202049c08f01020ca4856813b012602a60cf88de812704ec19490ad04ea20d408581d901de03a407186930b36040436f83610b76125c385408f811e0a6c05483350126068c16d40a981261a3c09980a906c602bc0c0807d01360fba057c68f026602a44f683628153024c018895d03020b641ae86e109b5024e0e781db024a0d8c0188334811f04840478093015205ac0b782d70832166421e8143024e125c24d80af002d02a6049814902de1ecc02d830f0285024e0a48031029205ac4ae82d907e6038a047c149012600c44ae816b05b2170404780e281270524316816f0296024c06a82d322a5024e05b80b50126016c11c80a8829705bc0d9814b016e09aa0a5c16f062a44520a4c0ef0292052c03a816e829712a40ec812113da17040b584d300b6050c03182c91f4e038a0a4c4a903b21a3c0a4812113da17040b585650636040c8f880b5036105260b786b3032d04ce254849b06c609e41da4127882e0522092c1d903aa060207ac5d10dd501d62548317069101a6375800b801608741c7839306d201a44ae807501ea019c9598181048a2c5a07ac393071e0e1410e854300d2257403a814101ea052c1e4801b162e060416a811e81eb03f412440758e2e12bc0f3840c80d3087400d8393071e087403484af00ea002c1b480670e2e150c1c28229044e104433e848880eb0f6c22088c480d3150c075847c8017150c0058037043a0e3c1c980690c7a01d428d8b17050d01d6034859b001614f43e3821d0c7a011c1c780fd01f601d427c82830766006a03ac393043a166c109800b00d203f438b831108820364460863d0b9a258c068804b003501a60058213043a0e141c783930ba201a415e837501b203f42208e4b01a2231438b902f019e265411381f31cf501a610e82130ba2002c1c2851b02660a14034807506a20d3c33681ab057e08f203ac0cf08bd002e2cd80370426011c10e8385071e0e4c00583db12ba131c29e85d101ea0f1403a825101b2392c103801a81eb3cec48b8a6f07d20dd406c80f5132a157208bc5e312cd02f671680bd1a61039e0e1866081c317042c840d581020c540b740c386ea0f140ad402386d2008c7578051060e028a05cc0d501ee0d9406340ab815606ca054c5d118b902660f8822d03f101fe08f91fb02f901e60908081020617dc071406f8966166c210911100dd00e656c8b3d0126054c0f18117037e12c40c88b13064a478c35580a8800301fc09385c300fe026403c84330bd600e42278001017207642e98b470276029a05cc0b905310006148813b0ba2000205cc5d30be61ec43b884730276066c5a382fe80f3026434980c300f2076405c9055178212640734079813217ac070813b00f1038603f8299018602642f5803901ca1a4c2e180e122b61ec43b88389031204ec2e884b508590386161895c81871dfc3d680990bd601fc2e18127150a0b0c4ae80ea80ff080403f4099833e048a03fc19f024601fc04c80e10f9a00e407280c3096a0542061c0c30bd6170c26a807f030202e43bf87ad033a049404c80e10f9a18ac2f481831f4215ec349922f07460fdc0b140c386ee05a40b640998b8606042f585d10072039400080990522030a0b6c5c3030202e43bf87ad033a049403f85eb0ba200e407280e10b5e026416180c38bf2030a0b4c4b5015d01fe01c80e5033e1a4c26a85c31efa0494164807f0f621e0c05c82ff045612942fb918b09ae0f0c1aa841503f2054429c8377079a3a6205cc1d92432029a01cc201014e00e4108834b09b61e1c39f82db017101e617f81af08c648ca01cc5c30bd608042e88d8101fa05b401c829904f206245b08198807308040b682ff0422170c2f585d11b0203f43498039052e10a42fb85d500fe462c1e187ab03361c840b482b4807303f40f089af022e01e426b88dd0efe0f0c3b4830908d210cc55390ab06ee00e203cc5e909aa07e41bb807882db170c10881d909b61dfc3d6819d024a08043b48469086617ac2e88d8101fa3c940c58f7d03b208442f582010ba2170c0938063058605b2108c201094a029a100c19f0276048a0cfc6230b861dfc3d6819d024a17ac2e1815f01fa03c46c085d1094e481413a80b8833b0b2403f41578086088200ac015008d01f618d856480df))) (q (q (ReplayFast.packedGroup 6 0x37b408b8e371b222aec1af85a503ee151428886bc8083010c2e880370b3638e441180251c760084015804100160654064808a8083057c02182ad0476370466d8e3718f2364442780e1025500b610a8d308057174401340258036083c16f8043006e010401281dd001a04ec505851f0292048a012c041008600dc012802b07c2013c0168a23017e03ec06b900b00ed00b6027800501ca083c16f8043006e033c7578a71025201bc0168126809f0da400280e5008600dc182823b00ce041409080b5009e00b605a810902961a34155871d0e7649fc0ef812e80570094020820f005600b402980cf024a048418681450c42036406f4053800a03ec06d8a4c805b166c0158047004a0014020820f07060f3c158865b036a033c32d83bd00a6109c29780c11d9100ae012800501ca010402183050476041409080b500560e741b6802d009f288c19180bb23f60512016c0b5082a04240a5868d05561c7c38e87830ebe1cec5e687c524fe02ec212816480571054072838306ea289c0168a2300560542016c121082a04240a582ab0e3e1e0c5e6842701750096020820f0086166c83c8fe9004a00b4027807100f6450c19b814680f7288c01b8043024e01de0d38a7100fd013e1078043006e033c6ad8a7101e204a2016c0431fd241e4020820f0059009602190790082083c01b859b082a013c1ce807b008e109c01580a10b761744012806b028640d41bf856300ee0fac053d0b105c50096020804f0086083c03d80370236049c0d3801999223afc6ad8019004a331c1298d9e8143166c87680cf00e3031403880a880f7010c7f49079005b08ec053806b00e2043c016404f882a010c83c8041041e046c1c1804f084e00ac03d85bb00c2289c0a180ad024616b41be407b8b36012406781a10cb501266488ebf1ab6211c00c880500921b1c3cd8b371d81013e1c1841500863fa483c8041041e08ec05380710b7601840168a27144600ac0a14041808600dc03d81dd001a013c020851f20f208ec0a783bf078a0f8203dc59b1c72083c16f8043006e01ec0028131020e0f8471184ed01f6036406b80a1001603240868337034d043658b84868193324466a8d8b046e382a050c0d7081a03641ba859b006e388c0028e39008608ec0828139080a0de437284950c520cbc3168a230142059c01580c91392001a083c59b00f604c410780430236041c08e810d084204e4092c127034d0476021820f00f6001408381310476041420683ff0271041e09880050b360e0c1e78107008e196c15881b50842109c1de805301b204e429781251c0d041e002813104760414210813880f7083c0219079020e13b403d85d1023a450c089411d806e166c11d8fe10c92029c242811d08060fa203dc59b006e041c71183e11c72083c0218e3b0042032455f85c5078a02840b386e500f608ec6ff40c98b82336c6c880a1019231e2083c0431fd241e4107811b02aa0e7437585cd228616ac08381130ba200dc2cd83050476192409a83c1023904d6021813482ab054c05ec061079e02f20a9c3cf157d04d6053823b021901fe094807f0269054605a85c3028500c612680308273093425540ab849a02aa044c24d0111005e09c801680e309340384057849a015a0a5c24d04710526126824e828f09340bf40d381a6005a0a2c24d0399050e126824682830934112413782aa005a099c27d002d049e17b8016824b058400b41238546005a090c24d03e9012e126804a823f0934106411d849a080a08cc481002d04561a3801682172a5c00b4077849a01da084c24d03f9041640a801682072a3400b41018502005a07bc24d03d103ce4b1801681df09342a940e3849a079206ac6f1002d033688f8016819709340de406b849a01aa063c24d036502ee12681ac816f093485740b5849a065a059c785002d02be39a8016815b1f6400b40a984ca005a053c25f002d027e13080168137081400b40978462005a04ac22f002d024e1318016811f0474648408d8a020022040c3e916920e94488407d862a0c1c1e5402d9fd60cba005c00b005a028203cc00b013d01d66318a091a31018e8a18013189101868ce80030ea90146855801680771ffc00b40398236079c844803113621b8a018d11b002e00e40f38aa100fa016c15b8fa7046a016c7d381e7056e134c03e8aa1006200ec0e7806f012a018c0308051011a02140a38273059202b2031c1cf00c605cc07b80cd028e063408280b30e61018e25481cf0b8201d409b81090592018a03ac5c10a7d01be08f8119022a17dc0be403b80b63e9c05d40398072446c0a280a70d1e049401a863f02ee0c6c091809b02f500e688d84f7006b051400080c6802f005c01c910b011d00be2e28439059619bc31d846d0c2600ea00bc01702de00bc01a403b90fe1d0c15480cb04f500d601a8039802e05ba01ac63f01e6024c090402f8636023a00bc0170102288c079802f02d600d4077927b0076048201ac01702760202017c0170102288c079811b0dd201bc0dc80ee802f042c0eb802f02d600d4077807500f20c1419081030c2e0b448ac873b0dba1c7407685c51f5e0a9c496814301c6127c01c801680f318b41a08079024216fc2e880d51d8501e603a80350fe603ba03ac02f02d603cc0e9848b0f0d00d618b802f04ce05aa017c03501c618b401780af0ea6) (ReplayFast.packedGroup 6 0x20c0018327001a078452c813b02ee0b645af866d0222426c06c828d0012105424b868b05860004002800d01ca00d40c980b906c208d2004cb1700dd00160218001000a000c003c03901f90016000857900050006001800512ba010c002815700020014001863d025a0014000805d000500060028003007218f4000834d004d000600280030c7a000401880070a9e03b41168d4f058e0212003c003000a00e431e80268003001411d800300723f0c059809b0732061c6a7806501da000457740058006001409d8177064e07842e882d9006e14e440b80dd0e450016001859b000a001c173806b0012002c05285d080170b9c03582d900161a7c18f84450e45002e17382e5004d001e00182e505ce002c01b800700c6044a003c59b1c7600840278d5a800b166c001834100a200140218037001618fc17282d9041e003c34f8fd711ea00ec0e381a9068a01543998269042a001c386813f1eae01d2007c00300160b9431f802a8017000c004c32905ca0b9c0154005800601442cd82d900120ca4002893d02250026001859b05ca0b9c1078037008638e42e88e3b0042013c65d8d5b18be34d468b823b1412016468e40058d3e0ca418f8345088a0112001c02500520024001800502ae00f4305860f232a03e430e898300861392002c003001200a4012859b000a1814170919501f246bc07e89af01b2260c06b80830086083c1f0839d001610843a0805709e602da005c415008603f4002860501b215cc04180f9232a260c11f92210586039408280d50152042c11d8607031e143424b800b01fe01cc52680b10cf623ec03e923704ad002e2f58c791c1e0e2c71b4003804a0044001800b0052003c0ab859b0026038c04480c70212353c24b811f0412177c2e480bb03a608643bf877d028a1b7438e87691f761ea41198015060a0c8401781790241004e021800f02ae009404d8011000618740e0800912ea0e742728447015d0046012800f0c15002e00780250016002400181c1189218740218157073a25d430784e5088e03bc099400f801200a4012800f008600dc10780110c02000c62481c10b9e0f841ce85ab0876032c09381150476004c29a80ed1afa359412c8d1880230094007820f00520042009c67b0031004601b9221008e08ec009804b0081003e00480250086002c3008003189207042e7839d074216ac21d80cb041e045411d811280171bac004c0250012002c305802901f200f400780110b9e1ae40e2801a801700241ba8029004a166c0028605001608fc07c91af01fa26bc06c80ab1306020c0fd8573003a26cc021820f020a0e7c06680810476125c061802303e207e40ff85c5030a24b200ec009000a00941ba860501b207ec01480fd001602ac10783cf020a03cc11d818e8017002401280050c0a0b0c1ba80290b3638e401b823f01f246bc07e89af01b2260c0fd8573003a388c4d98043041e0e7c04084970316002c06488fb036e10f4051401d8012001401283750c0a03640fd802901fa166c71c88230bd60e441c1820f148e2a94210807909fe02442a280d50a62015c3cb820b150d0026014800902ae009401e860b1fde0184016801d1892173c2ec8043006e10c402483c5148e0f3c01f801b0066056c1a184c101461a140db40498112245c09b804c805b0094004860b0b7625d47f7803d0052055c1b4801d1892173c2ec843b08621a2c1aa802d01c6042455680ba805b08ec04d80af012605640a681bb10c1007601280090052010c01b84fb030200b405e860a8013083c01b804306d200a401280090026012400e85bb189201040ca81710d0a125c1e78355006619ec47d80ed01cd00ce6ad8a710065010610a80cf1ab5007602480250012004c1078037008600a4910801d0082012e40b80a9018e08b4084401d80920024107803700860e0c1e781950039012601280090026250462481128083033c6ad8a7108fd007601280130b36033c6ad8ebf1922012400e80e91b4604849738f4c8013083c014802504760024023800300c231240208114808f488404f804181c61452004c23b041e00dc02180250b3638e400486010006018462485cf022a03dc2108e231c6e336c6e0808d18f100262cd8e39047600dc02180291046054c004802d006703b40c0402d963e388a004ce231c72347462f8009197500a60128029006600b4305804300be13740f78779145900b61758024805305d4012c02501d60104072802d004a0b0c2cd800d00b600a402580b502421d4c0d2847b017603643e185c3094e439c6588f290cc215c420d4029804a0b0c02d8041001a166c06c87cb044e021c3e18f85210a439c33a802901a228343e4823b00d9010601280eb004a0b0c257402d804a0b0c0698226804b006c016802505da083c020800501b226bc0558117012e0412020c025005a0104044806b0282029c2e840418b36009401682ed041e01040238037024e025c08c8095013a045c8a1810300a60654428813b131202641e783c51b5a3bec7838f0b1e1216847744053842a069c6ad4041847604040448fe1028100b600d802500820bb4021820f005a46548d7894707c20e747be85e70e8100b60128053027600b2029c04101e9013e2e18aee80830094020813b01fa00b2020c59b1c72009417685d1055a208c021820f0082465406c89af1c5a)) (q (ReplayFast.packedGroup 2 0xc2a1805d001100160028009000625740034005801200040018005003e084c01c801700620b540478003001200042a18213002e01a44ae823b15de1452004c0430002150c00480eb0009002600080030a8600141098009205e089a004c00301b204f2002c01b00070874000c043000600144ae8001000a) (ReplayFast.packedGroup 0 0x2180050002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29071 : (runProg 6 (evenMask 217) (s29071,get4 s29071 0) p29071).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H3_R1_H2_R1.H1 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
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
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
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
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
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
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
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
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1261 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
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
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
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
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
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
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2532 := (m.upC 48 1 [50, 32] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [52, 32] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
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
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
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
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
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
  have Z3177 := (m.sepC 61 (by decide))
  have Z3192 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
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
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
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
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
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
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3991 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4545 := (m.poolC true [31, 59] [16] 0 0 (by decide))
  have Z4547 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4637 := (m.poolC true [38, 55] [16] 0 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4681 := (m.poolC true [42, 55] [16] 0 0 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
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
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [9] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6021 := (m.poolC false [3, 53] [30] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 39] [30] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6127 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6296 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6352 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6356 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6360 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6376 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6382 := (m.poolC false [23, 43] [30] 1 0 (by decide))
  have Z6384 := (m.poolC false [23, 43] [46] 0 1 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6396 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6407 := (m.poolC false [24, 29] [46] 0 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6445 := (m.poolC false [24, 57] [30] 0 0 (by decide))
  have Z6447 := (m.poolC false [24, 57] [46] 0 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6473 := (m.poolC false [27, 43] [30] 0 0 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6508 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 39] [30] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6646 := (m.poolC false [39, 53] [30] 1 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [20, 23, 40] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [23, 24, 40] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [23, 24, 43] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [23, 29, 40] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [23, 34, 40] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [23, 40, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [23, 40, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [24, 36, 45] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  intro h26 h42 h44 h56 h82 h84 h86 h88 h90 h100 h102 h106 h108
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u18 := (R u82 Z864 82)
  have u66 := (R u86 (R u84 (R u82 Z902 82) 84) 86)
  have u114 := (R u86 (R u84 (R u82 Z903 82) 84) 86)
  have u20 := (R u84 Z970 84)
  have u22 := (R u86 Z1076 86)
  have u36 := (R u100 Z1818 100)
  have u38 := (R u102 Z1924 102)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u81 := (R u113 (R u82 (R u65 Z847 65) 82) 113)
  have good : Claims4 f s29071 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4144,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z941 u20 20),(R Z5751 u56 56),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z2013,(R (R Z6610 u44 44) u108 108),Z2013,Z2013⟩,⟨Z3110,(R Z7515 u88 88),Z3110,Z3110⟩⟩,⟨⟨(R (R Z271 u22 22) u38 38),Z4750,(R (R Z271 u22 22) u38 38),(R (R Z271 u22 22) u38 38)⟩,⟨Z1277,Z6028,Z1277,Z1277⟩,⟨Z2241,(R Z6805 u88 88),Z2241,Z2241⟩,⟨(R u127 Z3259 127),(R (R Z7662 u44 44) u108 108),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u15 Z518 15),Z5001,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1497,Z6244,Z1497,Z1497⟩,⟨(R u49 Z2542 49),Z7020,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3519,Z7821,Z3519,Z3519⟩⟩,⟨⟨Z704,Z5452,Z704,Z704⟩,⟨Z1817,Z6412,Z1817,Z1817⟩,⟨(R u127 Z2837 127),(R (R Z7166 u44 44) u108 108),(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3761⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4464,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R u84 Z1021 84) u88 88),Z5853,(R (R u84 Z1021 84) u88 88),(R (R u84 Z1021 84) u88 88)⟩,⟨(R u102 (R u100 Z2057 100) 102),(R (R Z6655 u44 44) u108 108),(R u102 (R u100 Z2057 100) 102),(R u102 (R u100 Z2057 100) 102)⟩,⟨(R u127 Z3154 127),(R Z7544 u88 88),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u79 Z341 79),(R Z4810 u56 56),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R u26 Z1307 26),Z6068,(R u26 Z1307 26),(R u26 Z1307 26)⟩,⟨(R u42 Z2355 42),Z6865,(R u42 Z2355 42),(R u42 Z2355 42)⟩,⟨(R u127 Z3295 127),Z7696,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R Z587 u44 44),(R Z5048 u56 56),(R Z587 u44 44),(R Z587 u44 44)⟩,⟨(R u86 Z1534 86),Z6290,(R u86 Z1534 86),(R u86 Z1534 86)⟩,⟨(R u113 Z2634 113),Z7080,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3572,(R (R Z7843 u44 44) u108 108),Z3572,Z3572⟩⟩,⟨⟨(R u15 Z732 15),(R Z5506 u56 56),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R (R u100 Z1870 100) u108 108),Z6472,(R (R u100 Z1870 100) u108 108),(R (R u100 Z1870 100) u108 108)⟩,⟨(R u49 Z2920 49),Z7344,(R u49 Z2920 49),(R u49 Z2920 49)⟩,Z3813⟩⟩,⟨⟨⟨Z139,Z4548,Z139,Z139⟩,⟨(R u86 Z1110 86),Z5883,(R u86 Z1110 86),(R u86 Z1110 86)⟩,⟨Z2102,(R (R Z6687 u44 44) u108 108),Z2102,Z2102⟩,⟨Z3209,(R Z7563 u88 88),Z3209,Z3209⟩⟩,⟨⟨(R Z400 u88 88),Z4857,(R Z400 u88 88),(R Z400 u88 88)⟩,⟨Z1393,Z6110,Z1393,Z1393⟩,⟨(R Z2397 u106 106),Z6897,(R Z2397 u106 106),(R Z2397 u106 106)⟩,⟨Z3352,(R (R Z7725 u44 44) u108 108),Z3352,Z3352⟩⟩,⟨⟨(R Z617 u108 108),Z5134,(R Z617 u108 108),(R Z617 u108 108)⟩,⟨Z1606,(R (R Z6330 u44 44) u108 108),Z1606,Z1606⟩,⟨(R u100 (R u84 Z2692 84) 100),Z7098,(R u100 (R u84 Z2692 84) 100),(R u100 (R u84 Z2692 84) 100)⟩,Z3620⟩,⟨⟨(R u79 Z754 79),(R Z5650 u56 56),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u102 Z1953 102),Z6528,(R u102 Z1953 102),(R u102 Z1953 102)⟩,⟨(R u26 Z2978 26),(R (R (R Z7406 u44 44) u88 88) u108 108),(R u26 Z2978 26),(R u26 Z2978 26)⟩,Z3878⟩⟩,⟨⟨⟨(R u1 Z199 1),Z4708,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R Z1177 u88 88),Z5994,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R u42 Z2153 42),Z6736,(R u42 Z2153 42),(R u42 Z2153 42)⟩,⟨(R u63 Z3235 63),(R (R Z7613 u44 44) u108 108),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u65 Z452 65),Z4909,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u84 Z1429 84),Z6140,(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R Z2501 u108 108),(R Z6957 u88 88),(R Z2501 u108 108),(R Z2501 u108 108)⟩,⟨Z3451,Z7780,Z3451,Z3451⟩⟩,⟨⟨Z676,(R Z5184 u56 56),Z676,Z676⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z6370 u88 88),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2753,Z7127,Z2753,Z2753⟩,Z3689⟩,⟨⟨(R u79 Z787 79),Z5707,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R u102 Z1970 102),Z6564,(R u102 Z1970 102),(R u102 Z1970 102)⟩,⟨(R u127 Z3056 127),Z7484,(R u127 Z3056 127),(R u127 Z3056 127)⟩,Z4036⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z4176,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u84 Z951 84),(R Z5825 u56 56),(R u84 Z951 84),(R u84 Z951 84)⟩,⟨Z2022,Z6618,Z2022,Z2022⟩,⟨(R Z3120 u108 108),(R Z7520 u88 88),(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨(R u102 Z282 102),Z4762,(R u102 Z282 102),(R u102 Z282 102)⟩,⟨(R (R Z1285 u81 81) u90 90),Z6040,(R (R Z1285 u81 81) u90 90),(R (R Z1285 u81 81) u90 90)⟩,⟨Z2319,Z6822,Z2319,Z2319⟩,⟨(R u127 Z3263 127),Z7672,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u79 Z543 79),(R Z5009 u56 56),(R u79 Z543 79),(R u79 Z543 79)⟩,⟨Z1503,Z6252,Z1503,Z1503⟩,⟨(R u49 Z2547 49),(R (R Z7027 u44 44) u108 108),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3536,(R (R Z7825 u44 44) u108 108),Z3536,Z3536⟩⟩,⟨⟨Z715,Z5462,Z715,Z715⟩,⟨(R u100 Z1850 100),Z6436,(R u100 Z1850 100),(R u100 Z1850 100)⟩,⟨(R u127 Z2847 127),Z7305,(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3765⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4492,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R Z1046 u22 22),(R Z5857 u56 56),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨(R u102 (R u100 Z2068 100) 102),Z6670,(R u102 (R u100 Z2068 100) 102),(R u102 (R u100 Z2068 100) 102)⟩,⟨(R u127 Z3165 127),(R Z7550 u88 88),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z349,Z4832,Z349,Z349⟩,⟨(R u26 (R Z1313 u18 18) 26),Z6080,(R u26 (R Z1313 u18 18) 26),(R u26 (R Z1313 u18 18) 26)⟩,⟨Z2364,(R (R Z6869 u44 44) u108 108),Z2364,Z2364⟩,⟨(R u127 Z3299 127),Z7705,(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨(R Z591 u44 44),(R Z5054 u56 56),(R Z591 u44 44),(R Z591 u44 44)⟩,⟨(R u86 Z1541 86),Z6298,(R u86 Z1541 86),(R u86 Z1541 86)⟩,⟨Z2647,(R Z7085 u88 88),Z2647,Z2647⟩,⟨Z3579,(R (R Z7847 u44 44) u108 108),Z3579,Z3579⟩⟩,⟨⟨(R u79 Z742 79),(R Z5595 u56 56),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R Z1894 u38 38),Z6482,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u113 Z2943 113),(R (R Z7357 u44 44) u108 108),(R u113 Z2943 113),(R u113 Z2943 113)⟩,Z3854⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),Z4636,(R (R Z165 u20 20) u36 36),(R (R Z165 u20 20) u36 36)⟩,⟨(R u86 (R u82 Z1121 82) 86),Z5966,(R u86 (R u82 Z1121 82) 86),(R u86 (R u82 Z1121 82) 86)⟩,⟨Z2128,Z6702,Z2128,Z2128⟩,⟨Z3216,Z7567,Z3216,Z3216⟩⟩,⟨⟨(R Z404 u88 88),Z4890,(R Z404 u88 88),(R Z404 u88 88)⟩,⟨(R u26 Z1398 26),Z6122,(R u26 Z1398 26),(R u26 Z1398 26)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R (R Z6927 u44 44) u108 108),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3372,Z7729,Z3372,Z3372⟩⟩,⟨⟨(R u15 Z622 15),Z5143,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1630,Z6342,Z1630,Z1630⟩,⟨(R u49 Z2706 49),Z7106,(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3641⟩,⟨⟨(R u15 Z759 15),Z5661,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u102 Z1957 102),Z6538,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R (R Z3012 u106 106) u114 114),Z7422,(R (R Z3012 u106 106) u114 114),(R (R Z3012 u106 106) u114 114)⟩,Z3882⟩⟩,⟨⟨⟨(R u65 Z221 65),(R Z4724 u56 56),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R (R (R Z1204 u20 20) u22 22) u56 56),Z6002,(R (R (R Z1204 u20 20) u22 22) u56 56),(R (R (R Z1204 u20 20) u22 22) u56 56)⟩,⟨(R (R u42 Z2159 42) u44 44),Z6772,(R (R u42 Z2159 42) u44 44),(R (R u42 Z2159 42) u44 44)⟩,⟨(R u63 Z3247 63),Z7622,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u26 Z471 26),Z4919,(R u26 Z471 26),(R u26 Z471 26)⟩,⟨Z1439,(R (R Z6150 u44 44) u108 108),Z1439,Z1439⟩,⟨(R Z2505 u108 108),(R (R Z6977 u44 44) u108 108),(R Z2505 u108 108),(R Z2505 u108 108)⟩,⟨Z3458,(R (R Z7798 u44 44) u108 108),Z3458,Z3458⟩⟩,⟨⟨Z688,(R Z5190 u56 56),Z688,Z688⟩,⟨Z1712,(R Z6380 u88 88),Z1712,Z1712⟩,⟨(R (R (R Z2777 u22 22) u38 38) u56 56),Z7136,(R (R (R Z2777 u22 22) u38 38) u56 56),(R (R (R Z2777 u22 22) u38 38) u56 56)⟩,Z3710⟩,⟨⟨(R u79 Z791 79),(R Z5729 u56 56),(R u79 Z791 79),(R u79 Z791 79)⟩,⟨(R u102 Z1974 102),Z6574,(R u102 Z1974 102),(R u102 Z1974 102)⟩,⟨(R u127 Z3063 127),(R Z7491 u88 88),(R u127 Z3063 127),(R u127 Z3063 127)⟩,Z4052⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4360 u56 56),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u84 (R u82 Z999 82) 84),(R Z5829 u56 56),(R u84 (R u82 Z999 82) 84),(R u84 (R u82 Z999 82) 84)⟩,⟨Z2028,(R (R Z6635 u44 44) u108 108),Z2028,Z2028⟩,⟨Z3124,(R Z7527 u88 88),Z3124,Z3124⟩⟩,⟨⟨(R u102 (R u86 Z289 86) 102),Z4766,(R u102 (R u86 Z289 86) 102),(R u102 (R u86 Z289 86) 102)⟩,⟨(R u26 Z1291 26),(R Z6048 u88 88),(R u26 Z1291 26),(R u26 Z1291 26)⟩,⟨Z2344,(R (R Z6834 u44 44) u108 108),Z2344,Z2344⟩,⟨(R u63 Z3268 63),(R (R Z7680 u44 44) u108 108),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u79 Z551 79),Z5031,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1510,Z6266,Z1510,Z1510⟩,⟨(R u49 Z2598 49),Z7033,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3547,Z7830,Z3547,Z3547⟩⟩,⟨⟨Z720,Z5487,Z720,Z720⟩,⟨(R u100 Z1857 100),Z6445,(R u100 Z1857 100),(R u100 Z1857 100)⟩,⟨Z2855,(R (R (R Z7315 u44 44) u88 88) u108 108),Z2855,Z2855⟩,Z3774⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4508,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u86 Z1053 86),(R Z5861 u56 56),(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨(R u100 Z2073 100),(R (R Z6676 u44 44) u108 108),(R u100 Z2073 100),(R u100 Z2073 100)⟩,⟨Z3194,(R Z7554 u88 88),Z3194,Z3194⟩⟩,⟨⟨Z365,Z4845,Z365,Z365⟩,⟨Z1349,Z6088,Z1349,Z1349⟩,⟨Z2378,(R (R Z6877 u44 44) u108 108),Z2378,Z2378⟩,⟨Z3318,Z7714,Z3318,Z3318⟩⟩,⟨⟨Z603,Z5098,Z603,Z603⟩,⟨(R u63 (R u15 Z1563 15) 63),Z6308,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R (R Z2671 u20 20) u36 36),(R (R (R Z7090 u44 44) u88 88) u108 108),(R (R Z2671 u20 20) u36 36),(R (R Z2671 u20 20) u36 36)⟩,Z3595⟩,⟨⟨(R u79 Z746 79),Z5606,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u102 Z1901 102),Z6496,(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨(R u113 Z2953 113),(R (R Z7388 u44 44) u108 108),(R u113 Z2953 113),(R u113 Z2953 113)⟩,Z3863⟩⟩,⟨⟨⟨(R u100 Z176 100),Z4648,(R u100 Z176 100),(R u100 Z176 100)⟩,⟨Z1135,Z5978,Z1135,Z1135⟩,⟨(R Z2134 u106 106),Z6715,(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨Z3223,Z7578,Z3223,Z3223⟩⟩,⟨⟨(R u1 Z415 1),Z4897,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u26 Z1406 26),Z6127,(R u26 Z1406 26),(R u26 Z1406 26)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6946 u88 88),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3380,(R (R Z7754 u44 44) u108 108),Z3380,Z3380⟩⟩,⟨⟨(R u79 Z647 79),Z5147,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R Z1654 u88 88),(R Z6354 u88 88),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u113 Z2731 113),Z7117,(R u113 Z2731 113),(R u113 Z2731 113)⟩,Z3649⟩,⟨⟨(R u15 Z763 15),Z5694,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u102 Z1962 102),Z6547,(R u102 Z1962 102),(R u102 Z1962 102)⟩,⟨(R (R (R Z3017 u90 90) u106 106) u114 114),Z7442,(R (R (R Z3017 u90 90) u106 106) u114 114),(R (R (R Z3017 u90 90) u106 106) u114 114)⟩,Z3976⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4738,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1235,(R (R Z6011 u44 44) u108 108),Z1235,Z1235⟩,⟨Z2203,(R Z6794 u88 88),Z2203,Z2203⟩,⟨(R u127 Z3251 127),Z7632,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u42 (R u26 Z478 26) 42),Z4964,(R u42 (R u26 Z478 26) 42),(R u42 (R u26 Z478 26) 42)⟩,⟨Z1452,Z6159,Z1452,Z1452⟩,⟨(R u49 Z2524 49),Z6988,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3465,(R (R Z7808 u44 44) u108 108),Z3465,Z3465⟩⟩,⟨⟨Z692,Z5439,Z692,Z692⟩,⟨(R Z1787 u36 36),(R Z6390 u88 88),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u102 (R u86 Z2789 86) 102),Z7154,(R u102 (R u86 Z2789 86) 102),(R u102 (R u86 Z2789 86) 102)⟩,Z3722⟩,⟨⟨Z810,(R Z5740 u56 56),Z810,Z810⟩,⟨Z1978,Z6588,Z1978,Z1978⟩,⟨(R Z3092 u44 44),(R Z7499 u88 88),(R Z3092 u44 44),(R Z3092 u44 44)⟩,Z4092⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4448,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u84 Z1006 84),Z5833,(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨(R (R (R Z2051 u36 36) u38 38) u56 56),Z6646,(R (R (R Z2051 u36 36) u38 38) u56 56),(R (R (R Z2051 u36 36) u38 38) u56 56)⟩,⟨(R u63 Z3140 63),(R Z7538 u88 88),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u15 Z320 15),Z4802,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R u26 Z1298 26),Z6060,(R u26 Z1298 26),(R u26 Z1298 26)⟩,⟨(R u42 Z2349 42),(R (R Z6843 u44 44) u108 108),(R u42 Z2349 42),(R u42 Z2349 42)⟩,⟨(R u127 Z3291 127),Z7686,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨Z562,Z5042,Z562,Z562⟩,⟨(R u26 Z1519 26),Z6282,(R u26 Z1519 26),(R u26 Z1519 26)⟩,⟨(R u113 Z2623 113),(R (R Z7063 u44 44) u108 108),(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3563,(R (R Z7836 u44 44) u108 108),Z3563,Z3563⟩⟩,⟨⟨(R u15 Z726 15),Z5502,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R (R u100 Z1866 100) u108 108),Z6454,(R (R u100 Z1866 100) u108 108),(R (R u100 Z1866 100) u108 108)⟩,⟨(R Z2909 u88 88),Z7331,(R Z2909 u88 88),(R Z2909 u88 88)⟩,Z3799⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4540,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1075 u81 81),(R Z5867 u56 56),(R Z1075 u81 81),(R Z1075 u81 81)⟩,⟨(R u42 Z2089 42),(R (R Z6682 u44 44) u108 108),(R u42 Z2089 42),(R u42 Z2089 42)⟩,⟨Z3199,(R (R (R Z7559 u44 44) u88 88) u108 108),Z3199,Z3199⟩⟩,⟨⟨Z373,Z4853,Z373,Z373⟩,⟨Z1388,Z6098,Z1388,Z1388⟩,⟨(R u102 Z2388 102),Z6883,(R u102 Z2388 102),(R u102 Z2388 102)⟩,⟨Z3325,(R (R Z7718 u44 44) u108 108),Z3325,Z3325⟩⟩,⟨⟨(R Z613 u108 108),Z5115,(R Z613 u108 108),(R Z613 u108 108)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z6318,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u100 Z2681 100),(R Z7094 u88 88),(R u100 Z2681 100),(R u100 Z2681 100)⟩,Z3615⟩,⟨⟨(R u79 Z750 79),Z5643,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1917,(R (R Z6514 u44 44) u108 108),Z1917,Z1917⟩,⟨Z2961,Z7395,Z2961,Z2961⟩,Z3873⟩⟩,⟨⟨⟨(R u100 (R u84 Z186 84) 100),Z4688,(R u100 (R u84 Z186 84) 100),(R u100 (R u84 Z186 84) 100)⟩,⟨Z1155,Z5986,Z1155,Z1155⟩,⟨(R u42 Z2143 42),(R (R Z6726 u44 44) u108 108),(R u42 Z2143 42),(R u42 Z2143 42)⟩,⟨Z3227,Z7596,Z3227,Z3227⟩⟩,⟨⟨(R u65 Z440 65),(R Z4901 u56 56),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u84 Z1425 84),Z6132,(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R Z2476 u44 44),(R Z6950 u88 88),(R Z2476 u44 44),(R Z2476 u44 44)⟩,⟨Z3432,(R (R Z7760 u44 44) u108 108),Z3432,Z3432⟩⟩,⟨⟨(R u79 Z658 79),(R Z5169 u56 56),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z6362 u88 88),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2743 113),Z7122,(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3668⟩,⟨⟨(R u15 Z767 15),(R Z5702 u56 56),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u102 Z1966 102),Z6555,(R u102 Z1966 102),(R u102 Z1966 102)⟩,⟨(R u127 Z3045 127),Z7472,(R u127 Z3045 127),(R u127 Z3045 127)⟩,Z4004⟩⟩,⟨⟨⟨Z244,Z4746,Z244,Z244⟩,⟨(R u26 Z1245 26),Z6021,(R u26 Z1245 26),(R u26 Z1245 26)⟩,⟨(R Z2236 u108 108),(R (R (R Z6801 u44 44) u88 88) u108 108),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u127 Z3255 127),Z7641,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R (R (R Z509 u66 66) u90 90) u106 106),Z4989,(R (R (R Z509 u66 66) u90 90) u106 106),(R (R (R Z509 u66 66) u90 90) u106 106)⟩,⟨Z1479,Z6168,Z1479,Z1479⟩,⟨(R u113 Z2534 113),Z7014,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3501,Z7815,Z3501,Z3501⟩⟩,⟨⟨Z696,Z5443,Z696,Z696⟩,⟨(R u100 Z1797 100),Z6402,(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R u102 (R u86 Z2799 86) 102),Z7162,(R u102 (R u86 Z2799 86) 102),(R u102 (R u86 Z2799 86) 102)⟩,Z3756⟩,⟨⟨Z917,Z5746,Z917,Z917⟩,⟨Z2002,Z6600,Z2002,Z2002⟩,⟨(R Z3097 u44 44),(R (R (R Z7507 u44 44) u88 88) u108 108),(R Z3097 u44 44),(R Z3097 u44 44)⟩,(R Z4112 u56 56)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4148,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u84 Z948 84),Z5752,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z2015,(R (R Z6611 u44 44) u108 108),Z2015,Z2015⟩,⟨Z3112,(R Z7516 u88 88),Z3112,Z3112⟩⟩,⟨⟨(R (R Z272 u22 22) u38 38),Z4753,(R (R Z272 u22 22) u38 38),(R (R Z272 u22 22) u38 38)⟩,⟨Z1280,Z6030,Z1280,Z1280⟩,⟨Z2295,Z6811,Z2295,Z2295⟩,⟨(R u127 Z3260 127),(R (R Z7668 u44 44) u108 108),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u15 Z519 15),Z5006,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1499,Z6246,Z1499,Z1499⟩,⟨(R u49 Z2543 49),Z7021,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3521,Z7822,Z3521,Z3521⟩⟩,⟨⟨Z709,Z5453,Z709,Z709⟩,⟨(R u100 Z1845 100),Z6428,(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨(R u127 Z2840 127),Z7168,(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z3762⟩⟩,⟨⟨⟨Z88,Z4468,Z88,Z88⟩,⟨Z1023,(R Z5854 u56 56),Z1023,Z1023⟩,⟨(R u102 Z2058 102),(R (R Z6656 u44 44) u108 108),(R u102 Z2058 102),(R u102 Z2058 102)⟩,⟨(R u127 Z3162 127),(R (R (R Z7547 u44 44) u88 88) u108 108),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u79 Z343 79),Z4811,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R u26 (R Z1309 u18 18) 26),Z6070,(R u26 (R Z1309 u18 18) 26),(R u26 (R Z1309 u18 18) 26)⟩,⟨Z2358,Z6866,Z2358,Z2358⟩,⟨(R u127 Z3296 127),Z7698,(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨(R Z588 u44 44),Z5049,(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R u86 Z1535 86),Z6292,(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨(R u113 Z2635 113),(R Z7082 u88 88),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3574,(R (R Z7844 u44 44) u108 108),Z3574,Z3574⟩⟩,⟨⟨(R u15 Z734 15),(R Z5507 u56 56),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨Z1871,(R (R Z6473 u44 44) u108 108),Z1871,Z1871⟩,⟨(R u49 Z2921 49),(R (R Z7348 u44 44) u108 108),(R u49 Z2921 49),(R u49 Z2921 49)⟩,Z3816⟩⟩,⟨⟨⟨Z141,Z4552,Z141,Z141⟩,⟨(R u86 Z1111 86),Z5954,(R u86 Z1111 86),(R u86 Z1111 86)⟩,⟨Z2121,(R (R Z6688 u44 44) u108 108),Z2121,Z2121⟩,⟨Z3210,(R Z7564 u88 88),Z3210,Z3210⟩⟩,⟨⟨Z401,Z4858,Z401,Z401⟩,⟨Z1394,(R Z6114 u88 88),Z1394,Z1394⟩,⟨Z2401,Z6898,Z2401,Z2401⟩,⟨Z3353,(R (R Z7726 u44 44) u108 108),Z3353,Z3353⟩⟩,⟨⟨Z618,(R Z5135 u56 56),Z618,Z618⟩,⟨Z1617,(R (R Z6332 u44 44) u108 108),Z1617,Z1617⟩,⟨(R u100 (R u84 Z2693 84) 100),Z7100,(R u100 (R u84 Z2693 84) 100),(R u100 (R u84 Z2693 84) 100)⟩,Z3632⟩,⟨⟨(R u79 Z755 79),(R Z5651 u56 56),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u102 Z1954 102),Z6532,(R u102 Z1954 102),(R u102 Z1954 102)⟩,⟨(R u42 (R u26 Z2981 26) 42),(R Z7408 u88 88),(R u42 (R u26 Z2981 26) 42),(R u42 (R u26 Z2981 26) 42)⟩,Z3879⟩⟩,⟨⟨⟨(R u1 Z200 1),(R Z4712 u56 56),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R Z1179 u88 88),Z5996,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R u42 Z2154 42),(R (R Z6743 u44 44) u108 108),(R u42 Z2154 42),(R u42 Z2154 42)⟩,⟨(R u63 Z3237 63),Z7615,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z455,Z4910,Z455,Z455⟩,⟨Z1430,Z6144,Z1430,Z1430⟩,⟨(R Z2502 u108 108),(R Z6958 u88 88),(R Z2502 u108 108),(R Z2502 u108 108)⟩,⟨Z3452,Z7781,Z3452,Z3452⟩⟩,⟨⟨Z679,Z5186,Z679,Z679⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z6372 u88 88),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R (R Z2774 u38 38) u56 56),Z7131,(R (R Z2774 u38 38) u56 56),(R (R Z2774 u38 38) u56 56)⟩,Z3690⟩,⟨⟨(R u79 Z788 79),Z5726,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R u102 Z1971 102),Z6566,(R u102 Z1971 102),(R u102 Z1971 102)⟩,⟨(R u127 Z3057 127),Z7486,(R u127 Z3057 127),(R u127 Z3057 127)⟩,(R Z4040 u56 56)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4180 u56 56),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u84 Z952 84),Z5826,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z2024,Z6622,Z2024,Z2024⟩,⟨(R Z3121 u108 108),(R Z7521 u88 88),(R Z3121 u108 108),(R Z3121 u108 108)⟩⟩,⟨⟨(R u102 (R u86 Z283 86) 102),Z4763,(R u102 (R u86 Z283 86) 102),(R u102 (R u86 Z283 86) 102)⟩,⟨(R (R Z1286 u81 81) u90 90),Z6042,(R (R Z1286 u81 81) u90 90),(R (R Z1286 u81 81) u90 90)⟩,⟨Z2326,(R (R Z6824 u44 44) u108 108),Z2326,Z2326⟩,⟨Z3264,(R (R Z7673 u44 44) u108 108),Z3264,Z3264⟩⟩,⟨⟨(R u79 Z544 79),Z5010,(R u79 Z544 79),(R u79 Z544 79)⟩,⟨Z1504,Z6256,Z1504,Z1504⟩,⟨(R u49 Z2549 49),(R (R Z7029 u44 44) u108 108),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3543,(R (R Z7826 u44 44) u108 108),Z3543,Z3543⟩⟩,⟨⟨Z716,Z5484,Z716,Z716⟩,⟨(R u100 Z1851 100),Z6438,(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨(R u127 Z2849 127),(R Z7309 u88 88),(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3767⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4496,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R Z1048 u22 22),Z5858,(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨(R u102 (R u100 Z2069 100) 102),Z6672,(R u102 (R u100 Z2069 100) 102),(R u102 (R u100 Z2069 100) 102)⟩,⟨(R u127 Z3166 127),(R Z7551 u88 88),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z356,(R Z4835 u56 56),Z356,Z356⟩,⟨(R u26 (R Z1314 u18 18) 26),(R (R Z6082 u44 44) u108 108),(R u26 (R Z1314 u18 18) 26),(R u26 (R Z1314 u18 18) 26)⟩,⟨(R u42 Z2367 42),Z6872,(R u42 Z2367 42),(R u42 Z2367 42)⟩,⟨(R u127 Z3300 127),(R (R Z7707 u44 44) u108 108),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨Z593,(R Z5055 u56 56),Z593,Z593⟩,⟨Z1542,Z6300,Z1542,Z1542⟩,⟨(R (R Z2668 u36 36) u56 56),(R Z7086 u88 88),(R (R Z2668 u36 36) u56 56),(R (R Z2668 u36 36) u56 56)⟩,⟨Z3589,(R (R Z7848 u44 44) u108 108),Z3589,Z3589⟩⟩,⟨⟨(R u79 Z743 79),Z5602,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R Z1896 u38 38),Z6486,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u113 Z2946 113),(R (R Z7365 u44 44) u108 108),(R u113 Z2946 113),(R u113 Z2946 113)⟩,Z3858⟩⟩,⟨⟨⟨(R (R Z166 u20 20) u36 36),(R Z4637 u56 56),(R (R Z166 u20 20) u36 36),(R (R Z166 u20 20) u36 36)⟩,⟨(R (R u86 Z1126 86) u88 88),Z5970,(R (R u86 Z1126 86) u88 88),(R (R u86 Z1126 86) u88 88)⟩,⟨(R Z2130 u106 106),Z6710,(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨Z3220,Z7571,Z3220,Z3220⟩⟩,⟨⟨(R Z405 u88 88),(R Z4891 u56 56),(R Z405 u88 88),(R Z405 u88 88)⟩,⟨Z1400,Z6123,Z1400,Z1400⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6930,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3373,Z7730,Z3373,Z3373⟩⟩,⟨⟨(R u15 Z634 15),Z5144,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1631,Z6344,Z1631,Z1631⟩,⟨(R u49 Z2707 49),Z7107,(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3642⟩,⟨⟨(R u15 Z760 15),Z5662,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u102 Z1958 102),Z6540,(R u102 Z1958 102),(R u102 Z1958 102)⟩,⟨(R (R Z3013 u90 90) u114 114),Z7427,(R (R Z3013 u90 90) u114 114),(R (R Z3013 u90 90) u114 114)⟩,Z3883⟩⟩,⟨⟨⟨(R u65 Z225 65),(R Z4728 u56 56),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R (R (R Z1205 u20 20) u22 22) u56 56),Z6004,(R (R (R Z1205 u20 20) u22 22) u56 56),(R (R (R Z1205 u20 20) u22 22) u56 56)⟩,⟨(R (R u42 Z2160 42) u44 44),Z6777,(R (R u42 Z2160 42) u44 44),(R (R u42 Z2160 42) u44 44)⟩,⟨(R u127 Z3248 127),(R (R Z7626 u44 44) u108 108),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u42 Z472 42),Z4953,(R u42 Z472 42),(R u42 Z472 42)⟩,⟨(R u84 Z1440 84),(R (R Z6151 u44 44) u108 108),(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨(R u49 Z2509 49),Z6981,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3460,Z7800,Z3460,Z3460⟩⟩,⟨⟨Z689,(R Z5191 u56 56),Z689,Z689⟩,⟨(R (R Z1735 u36 36) u38 38),(R (R (R Z6382 u44 44) u88 88) u108 108),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R (R Z2778 u22 22) u38 38),Z7151,(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩,Z3713⟩,⟨⟨(R u79 Z792 79),Z5730,(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R u102 Z1975 102),Z6580,(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨Z3071,(R Z7495 u88 88),Z3071,Z3071⟩,Z4072⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4364,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u84 (R u82 Z1000 82) 84),Z5830,(R u84 (R u82 Z1000 82) 84),(R u84 (R u82 Z1000 82) 84)⟩,⟨Z2029,(R (R Z6636 u44 44) u108 108),Z2029,Z2029⟩,⟨(R u63 Z3125 63),(R Z7533 u88 88),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u102 (R u86 Z293 86) 102),Z4767,(R u102 (R u86 Z293 86) 102),(R u102 (R u86 Z293 86) 102)⟩,⟨(R u26 Z1292 26),Z6052,(R u26 Z1292 26),(R u26 Z1292 26)⟩,⟨Z2345,Z6835,Z2345,Z2345⟩,⟨(R u63 Z3270 63),(R (R Z7681 u44 44) u108 108),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u79 Z555 79),Z5032,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u26 Z1512 26),(R (R Z6276 u44 44) u108 108),(R u26 Z1512 26),(R u26 Z1512 26)⟩,⟨(R u49 Z2610 49),Z7034,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3550,Z7831,Z3550,Z3550⟩⟩,⟨⟨Z721,(R Z5496 u56 56),Z721,Z721⟩,⟨(R u100 Z1860 100),Z6447,(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨Z2906,(R Z7316 u88 88),Z2906,Z2906⟩,Z3793⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4512,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u86 Z1057 86),(R Z5863 u56 56),(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨Z2083,(R (R Z6678 u44 44) u108 108),Z2083,Z2083⟩,⟨Z3195,(R Z7555 u88 88),Z3195,Z3195⟩⟩,⟨⟨Z366,(R Z4846 u56 56),Z366,Z366⟩,⟨Z1350,Z6090,Z1350,Z1350⟩,⟨(R u102 Z2382 102),Z6879,(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨Z3319,Z7715,Z3319,Z3319⟩⟩,⟨⟨Z605,(R Z5099 u56 56),Z605,Z605⟩,⟨(R u63 (R u15 Z1569 15) 63),Z6310,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R (R (R Z2672 u20 20) u36 36) u56 56),(R Z7091 u88 88),(R (R (R Z2672 u20 20) u36 36) u56 56),(R (R (R Z2672 u20 20) u36 36) u56 56)⟩,Z3596⟩,⟨⟨(R u79 Z747 79),Z5628,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u102 Z1905 102),Z6504,(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u113 Z2955 113),(R (R Z7389 u44 44) u108 108),(R u113 Z2955 113),(R u113 Z2955 113)⟩,Z3864⟩⟩,⟨⟨⟨(R u100 (R u84 Z177 84) 100),Z4680,(R u100 (R u84 Z177 84) 100),(R u100 (R u84 Z177 84) 100)⟩,⟨Z1136,Z5980,Z1136,Z1136⟩,⟨Z2135,Z6716,Z2135,Z2135⟩,⟨Z3224,Z7581,Z3224,Z3224⟩⟩,⟨⟨(R u1 Z426 1),(R Z4898 u56 56),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u26 Z1407 26),Z6128,(R u26 Z1407 26),(R u26 Z1407 26)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6947 u88 88),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3392,Z7755,Z3392,Z3392⟩⟩,⟨⟨(R u79 Z648 79),Z5166,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1655,(R Z6356 u88 88),Z1655,Z1655⟩,⟨(R u113 Z2732 113),Z7118,(R u113 Z2732 113),(R u113 Z2732 113)⟩,Z3661⟩,⟨⟨(R u15 Z764 15),(R Z5695 u56 56),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R u102 Z1963 102),Z6548,(R u102 Z1963 102),(R u102 Z1963 102)⟩,⟨(R u63 Z3024 63),Z7443,(R u63 Z3024 63),(R u63 Z3024 63)⟩,Z3980⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4739,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u26 Z1236 26),(R (R Z6012 u44 44) u108 108),(R u26 Z1236 26),(R u26 Z1236 26)⟩,⟨(R Z2212 u44 44),(R Z6795 u88 88),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u127 Z3252 127),Z7636,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z486,Z4980,Z486,Z486⟩,⟨Z1468,Z6162,Z1468,Z1468⟩,⟨(R u113 Z2530 113),Z6990,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3467,(R (R Z7809 u44 44) u108 108),Z3467,Z3467⟩⟩,⟨⟨Z693,(R Z5440 u56 56),Z693,Z693⟩,⟨(R Z1788 u36 36),(R Z6394 u88 88),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u102 Z2793 102),Z7157,(R u102 Z2793 102),(R u102 Z2793 102)⟩,Z3733⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z5742,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1989,Z6590,Z1989,Z1989⟩,⟨(R Z3094 u44 44),(R Z7500 u88 88),(R Z3094 u44 44),(R Z3094 u44 44)⟩,Z4100⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4452,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u84 (R u82 Z1010 82) 84),Z5834,(R u84 (R u82 Z1010 82) 84),(R u84 (R u82 Z1010 82) 84)⟩,⟨(R (R Z2052 u36 36) u38 38),Z6648,(R (R Z2052 u36 36) u38 38),(R (R Z2052 u36 36) u38 38)⟩,⟨(R u127 Z3151 127),(R (R (R Z7541 u44 44) u88 88) u108 108),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u79 Z334 79),Z4807,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R u26 Z1300 26),Z6062,(R u26 Z1300 26),(R u26 Z1300 26)⟩,⟨Z2351,Z6856,Z2351,Z2351⟩,⟨(R u127 Z3292 127),Z7687,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨Z565,Z5043,Z565,Z565⟩,⟨(R u86 Z1528 86),Z6284,(R u86 Z1528 86),(R u86 Z1528 86)⟩,⟨(R u113 Z2624 113),Z7066,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3564,Z7839,Z3564,Z3564⟩⟩,⟨⟨(R u15 Z727 15),(R Z5503 u56 56),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u100 Z1867 100),Z6456,(R u100 Z1867 100),(R u100 Z1867 100)⟩,⟨(R Z2910 u88 88),Z7336,(R Z2910 u88 88),(R Z2910 u88 88)⟩,Z3800⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4544 u56 56),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u86 (R u82 Z1107 82) 86),(R Z5869 u56 56),(R u86 (R u82 Z1107 82) 86),(R u86 (R u82 Z1107 82) 86)⟩,⟨(R u42 Z2090 42),(R (R Z6683 u44 44) u108 108),(R u42 Z2090 42),(R u42 Z2090 42)⟩,⟨Z3200,(R (R (R Z7560 u44 44) u88 88) u108 108),Z3200,Z3200⟩⟩,⟨⟨Z375,Z4854,Z375,Z375⟩,⟨Z1389,Z6100,Z1389,Z1389⟩,⟨(R u102 Z2389 102),(R Z6887 u88 88),(R u102 Z2389 102),(R u102 Z2389 102)⟩,⟨Z3326,Z7722,Z3326,Z3326⟩⟩,⟨⟨(R Z614 u108 108),(R Z5124 u56 56),(R Z614 u108 108),(R Z614 u108 108)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z6320,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u84 Z2682 84),Z7095,(R u84 Z2682 84),(R u84 Z2682 84)⟩,Z3616⟩,⟨⟨(R u79 Z751 79),(R Z5644 u56 56),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1923,(R (R Z6516 u44 44) u108 108),Z1923,Z1923⟩,⟨Z2965,(R Z7401 u88 88),Z2965,Z2965⟩,Z3874⟩⟩,⟨⟨⟨(R u100 (R u84 Z187 84) 100),Z4692,(R u100 (R u84 Z187 84) 100),(R u100 (R u84 Z187 84) 100)⟩,⟨Z1167,Z5988,Z1167,Z1167⟩,⟨(R u42 Z2144 42),Z6729,(R u42 Z2144 42),(R u42 Z2144 42)⟩,⟨Z3228,Z7601,Z3228,Z3228⟩⟩,⟨⟨(R u65 Z441 65),(R Z4902 u56 56),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1426,Z6135,Z1426,Z1426⟩,⟨(R Z2477 u44 44),(R (R (R Z6954 u44 44) u88 88) u108 108),(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨Z3433,(R (R Z7761 u44 44) u108 108),Z3433,Z3433⟩⟩,⟨⟨(R u79 Z659 79),Z5178,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z6364 u88 88),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2744 113),(R (R Z7123 u44 44) u108 108),(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3680⟩,⟨⟨(R u15 Z768 15),Z5704,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R u102 Z1967 102),Z6556,(R u102 Z1967 102),(R u102 Z1967 102)⟩,⟨(R u127 Z3049 127),(R (R Z7479 u44 44) u108 108),(R u127 Z3049 127),(R u127 Z3049 127)⟩,Z4008⟩⟩,⟨⟨⟨Z247,Z4747,Z247,Z247⟩,⟨Z1261,Z6022,Z1261,Z1261⟩,⟨(R Z2237 u108 108),(R Z6802 u88 88),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u127 Z3256 127),Z7642,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R (R (R Z510 u66 66) u90 90) u106 106),Z4991,(R (R (R Z510 u66 66) u90 90) u106 106),(R (R (R Z510 u66 66) u90 90) u106 106)⟩,⟨Z1494,Z6234,Z1494,Z1494⟩,⟨(R u113 Z2535 113),(R (R Z7017 u44 44) u108 108),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3505,(R (R Z7818 u44 44) u108 108),Z3505,Z3505⟩⟩,⟨⟨Z697,Z5449,Z697,Z697⟩,⟨(R u100 Z1798 100),Z6407,(R u100 Z1798 100),(R u100 Z1798 100)⟩,⟨Z2806,(R (R Z7163 u44 44) u108 108),Z2806,Z2806⟩,Z3758⟩,⟨⟨(R Z938 u20 20),(R Z5747 u56 56),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z2004,Z6602,Z2004,Z2004⟩,⟨Z3099,(R Z7511 u88 88),Z3099,Z3099⟩,Z4116⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4160,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u84 Z949 84),Z5823,(R u84 Z949 84),(R u84 Z949 84)⟩,⟨Z2016,(R (R Z6612 u44 44) u108 108),Z2016,Z2016⟩,⟨(R Z3118 u108 108),(R (R (R Z7517 u44 44) u88 88) u108 108),(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨(R (R Z273 u22 22) u38 38),Z4756,(R (R Z273 u22 22) u38 38),(R (R Z273 u22 22) u38 38)⟩,⟨(R (R Z1282 u81 81) u90 90),Z6032,(R (R Z1282 u81 81) u90 90),(R (R Z1282 u81 81) u90 90)⟩,⟨Z2300,Z6816,Z2300,Z2300⟩,⟨(R u127 Z3261 127),Z7669,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u15 Z531 15),Z5007,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1500,Z6248,Z1500,Z1500⟩,⟨(R u49 Z2544 49),(R (R Z7022 u44 44) u108 108),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3524,(R (R Z7823 u44 44) u108 108),Z3524,Z3524⟩⟩,⟨⟨Z710,Z5460,Z710,Z710⟩,⟨(R u100 Z1847 100),(R (R Z6430 u44 44) u108 108),(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨(R u127 Z2841 127),Z7169,(R u127 Z2841 127),(R u127 Z2841 127)⟩,Z3763⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4472,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z1044 u22 22),Z5855,(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨(R u100 Z2061 100),Z6660,(R u100 Z2061 100),(R u100 Z2061 100)⟩,⟨(R u127 Z3163 127),(R Z7548 u88 88),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u79 Z344 79),Z4812,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R u26 (R Z1310 u18 18) 26),Z6074,(R u26 (R Z1310 u18 18) 26),(R u26 (R Z1310 u18 18) 26)⟩,⟨(R u42 Z2360 42),Z6867,(R u42 Z2360 42),(R u42 Z2360 42)⟩,⟨(R u127 Z3297 127),(R (R Z7700 u44 44) u108 108),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨(R Z589 u44 44),Z5050,(R Z589 u44 44),(R Z589 u44 44)⟩,⟨Z1536,(R Z6294 u88 88),Z1536,Z1536⟩,⟨(R u113 Z2636 113),(R Z7083 u88 88),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3575,(R (R Z7845 u44 44) u108 108),Z3575,Z3575⟩⟩,⟨⟨(R u15 Z737 15),Z5508,(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R Z1892 u38 38),(R (R Z6474 u44 44) u108 108),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u49 Z2932 49),Z7351,(R u49 Z2932 49),(R u49 Z2932 49)⟩,Z3817⟩⟩,⟨⟨⟨(R Z163 u36 36),Z4628,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨(R u86 (R u82 Z1119 82) 86),Z5959,(R u86 (R u82 Z1119 82) 86),(R u86 (R u82 Z1119 82) 86)⟩,⟨Z2122,Z6696,Z2122,Z2122⟩,⟨Z3214,(R Z7565 u88 88),Z3214,Z3214⟩⟩,⟨⟨(R Z402 u88 88),Z4879,(R Z402 u88 88),(R Z402 u88 88)⟩,⟨(R u26 Z1395 26),(R Z6116 u88 88),(R u26 Z1395 26),(R u26 Z1395 26)⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6899,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3357,Z7727,Z3357,Z3357⟩⟩,⟨⟨(R u15 Z620 15),Z5136,(R u15 Z620 15),(R u15 Z620 15)⟩,⟨Z1627,Z6336,Z1627,Z1627⟩,⟨Z2700,Z7101,Z2700,Z2700⟩,Z3633⟩,⟨⟨(R u79 Z757 79),Z5659,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u102 Z1955 102),Z6534,(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨(R u42 (R u26 Z2984 26) 42),(R Z7409 u88 88),(R u42 (R u26 Z2984 26) 42),(R u42 (R u26 Z2984 26) 42)⟩,Z3880⟩⟩,⟨⟨⟨(R u1 Z201 1),Z4716,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R Z1180 u88 88),Z5998,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R u42 Z2155 42),Z6745,(R u42 Z2155 42),(R u42 Z2155 42)⟩,⟨(R u63 Z3239 63),Z7616,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨Z459,Z4917,Z459,Z459⟩,⟨(R u84 Z1437 84),Z6147,(R u84 Z1437 84),(R u84 Z1437 84)⟩,⟨(R Z2503 u108 108),Z6970,(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨Z3454,(R (R Z7787 u44 44) u108 108),Z3454,Z3454⟩⟩,⟨⟨Z682,(R Z5187 u56 56),Z682,Z682⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z6374 u88 88),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R (R Z2775 u22 22) u56 56),(R (R Z7132 u44 44) u108 108),(R (R Z2775 u22 22) u56 56),(R (R Z2775 u22 22) u56 56)⟩,Z3694⟩,⟨⟨(R u79 Z789 79),Z5727,(R u79 Z789 79),(R u79 Z789 79)⟩,⟨(R u102 Z1972 102),Z6568,(R u102 Z1972 102),(R u102 Z1972 102)⟩,⟨(R u127 Z3061 127),(R Z7489 u88 88),(R u127 Z3061 127),(R u127 Z3061 127)⟩,Z4044⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4184,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z969 u81 81),Z5827,(R Z969 u81 81),(R Z969 u81 81)⟩,⟨Z2025,Z6628,Z2025,Z2025⟩,⟨(R Z3122 u108 108),(R Z7525 u88 88),(R Z3122 u108 108),(R Z3122 u108 108)⟩⟩,⟨⟨(R u86 Z287 86),Z4764,(R u86 Z287 86),(R u86 Z287 86)⟩,⟨(R Z1287 u81 81),Z6044,(R Z1287 u81 81),(R Z1287 u81 81)⟩,⟨Z2342,Z6828,Z2342,Z2342⟩,⟨(R u63 Z3265 63),(R (R Z7678 u44 44) u108 108),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u79 Z545 79),Z5011,(R u79 Z545 79),(R u79 Z545 79)⟩,⟨(R u26 Z1506 26),Z6260,(R u26 Z1506 26),(R u26 Z1506 26)⟩,⟨Z2594,(R (R Z7030 u44 44) u108 108),Z2594,Z2594⟩,⟨Z3545,Z7828,Z3545,Z3545⟩⟩,⟨⟨Z718,(R Z5485 u56 56),Z718,Z718⟩,⟨(R u100 Z1854 100),Z6442,(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨(R u127 Z2850 127),(R Z7311 u88 88),(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3769⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4500,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u86 Z1051 86),Z5859,(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨(R u102 Z2070 102),(R (R Z6674 u44 44) u108 108),(R u102 Z2070 102),(R u102 Z2070 102)⟩,⟨Z3177,(R (R (R Z7552 u44 44) u88 88) u108 108),Z3177,Z3177⟩⟩,⟨⟨Z359,Z4836,Z359,Z359⟩,⟨Z1341,(R (R Z6083 u44 44) u108 108),Z1341,Z1341⟩,⟨(R u102 Z2376 102),(R (R Z6874 u44 44) u108 108),(R u102 Z2376 102),(R u102 Z2376 102)⟩,⟨Z3316,Z7710,Z3316,Z3316⟩⟩,⟨⟨Z594,Z5056,Z594,Z594⟩,⟨(R u86 Z1546 86),Z6304,(R u86 Z1546 86),(R u86 Z1546 86)⟩,⟨(R (R Z2669 u20 20) u56 56),(R Z7087 u88 88),(R (R Z2669 u20 20) u56 56),(R (R Z2669 u20 20) u56 56)⟩,⟨Z3591,Z7851,Z3591,Z3591⟩⟩,⟨⟨(R u79 Z744 79),Z5604,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u102 Z1899 102),Z6488,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u113 Z2947 113),(R (R Z7378 u44 44) u108 108),(R u113 Z2947 113),(R u113 Z2947 113)⟩,Z3860⟩⟩,⟨⟨⟨(R (R Z167 u20 20) u36 36),(R Z4640 u56 56),(R (R Z167 u20 20) u36 36),(R (R Z167 u20 20) u36 36)⟩,⟨Z1129,(R Z5974 u88 88),Z1129,Z1129⟩,⟨(R Z2131 u106 106),Z6712,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨Z3221,(R (R Z7573 u44 44) u108 108),Z3221,Z3221⟩⟩,⟨⟨Z406,Z4894,Z406,Z406⟩,⟨Z1401,Z6124,Z1401,Z1401⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z6932 u88 88),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3375,Z7732,Z3375,Z3375⟩⟩,⟨⟨(R u79 Z645 79),(R Z5145 u56 56),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1644,Z6348,Z1644,Z1644⟩,⟨(R u49 Z2719 49),Z7111,(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3644⟩,⟨⟨(R u15 Z761 15),Z5683,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u102 Z1959 102),Z6544,(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨(R (R (R Z3015 u90 90) u106 106) u114 114),(R (R Z7429 u44 44) u108 108),(R (R (R Z3015 u90 90) u106 106) u114 114),(R (R (R Z3015 u90 90) u106 106) u114 114)⟩,Z3885⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4732,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R (R Z1207 u20 20) u56 56),Z6008,(R (R Z1207 u20 20) u56 56),(R (R Z1207 u20 20) u56 56)⟩,⟨(R (R u42 Z2162 42) u44 44),Z6791,(R (R u42 Z2162 42) u44 44),(R (R u42 Z2162 42) u44 44)⟩,⟨(R u127 Z3249 127),Z7629,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u42 (R u26 Z475 26) 42),Z4962,(R u42 (R u26 Z475 26) 42),(R u42 (R u26 Z475 26) 42)⟩,⟨(R Z1443 u90 90),(R (R Z6152 u44 44) u108 108),(R Z1443 u90 90),(R Z1443 u90 90)⟩,⟨(R u49 Z2510 49),Z6985,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3462,Z7801,Z3462,Z3462⟩⟩,⟨⟨Z690,Z5192,Z690,Z690⟩,⟨Z1765,(R (R (R Z6384 u44 44) u88 88) u108 108),Z1765,Z1765⟩,⟨(R (R (R Z2779 u22 22) u38 38) u56 56),Z7152,(R (R (R Z2779 u22 22) u38 38) u56 56),(R (R (R Z2779 u22 22) u38 38) u56 56)⟩,Z3718⟩,⟨⟨(R u79 Z793 79),Z5738,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R u102 Z1976 102),(R (R Z6583 u44 44) u108 108),(R u102 Z1976 102),(R u102 Z1976 102)⟩,⟨Z3086,(R (R (R Z7496 u44 44) u88 88) u108 108),Z3086,Z3086⟩,Z4076⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u81 81),Z4424,(R (R (R u65 Z34 65) u66 66) u81 81),(R (R (R u65 Z34 65) u66 66) u81 81)⟩,⟨(R u84 Z1004 84),Z5831,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z2030,Z6640,Z2030,Z2030⟩,⟨(R u63 Z3127 63),(R (R (R Z7534 u44 44) u88 88) u108 108),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u15 Z308 15),Z4800,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R u26 Z1294 26),Z6056,(R u26 Z1294 26),(R u26 Z1294 26)⟩,⟨Z2347,Z6837,Z2347,Z2347⟩,⟨(R u63 Z3271 63),Z7683,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u79 Z556 79),(R Z5033 u56 56),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u26 Z1513 26),Z6278,(R u26 Z1513 26),(R u26 Z1513 26)⟩,⟨(R u113 Z2621 113),Z7036,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3551,Z7832,Z3551,Z3551⟩⟩,⟨⟨Z722,Z5499,Z722,Z722⟩,⟨(R u100 Z1863 100),Z6448,(R u100 Z1863 100),(R u100 Z1863 100)⟩,⟨(R Z2907 u88 88),(R Z7317 u88 88),(R Z2907 u88 88),(R Z2907 u88 88)⟩,Z3794⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4524,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u86 Z1058 86),Z5865,(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨(R u42 Z2084 42),(R (R Z6679 u44 44) u108 108),(R u42 Z2084 42),(R u42 Z2084 42)⟩,⟨Z3196,(R (R (R Z7557 u44 44) u88 88) u108 108),Z3196,Z3196⟩⟩,⟨⟨Z369,Z4847,Z369,Z369⟩,⟨Z1364,Z6094,Z1364,Z1364⟩,⟨(R u102 Z2383 102),Z6880,(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨Z3320,Z7716,Z3320,Z3320⟩⟩,⟨⟨Z608,Z5100,Z608,Z608⟩,⟨(R u63 (R u15 Z1572 15) 63),Z6312,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R (R (R Z2673 u20 20) u36 36) u56 56),(R Z7092 u88 88),(R (R (R Z2673 u20 20) u36 36) u56 56),(R (R (R Z2673 u20 20) u36 36) u56 56)⟩,Z3613⟩,⟨⟨(R u79 Z748 79),Z5639,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u102 Z1906 102),Z6508,(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R u113 Z2956 113),(R (R Z7390 u44 44) u108 108),(R u113 Z2956 113),(R u113 Z2956 113)⟩,Z3866⟩⟩,⟨⟨⟨(R u84 Z184 84),(R Z4681 u56 56),(R u84 Z184 84),(R u84 Z184 84)⟩,⟨Z1153,Z5982,Z1153,Z1153⟩,⟨(R u42 Z2141 42),Z6719,(R u42 Z2141 42),(R u42 Z2141 42)⟩,⟨Z3225,(R (R Z7583 u44 44) u108 108),Z3225,Z3225⟩⟩,⟨⟨(R u65 Z434 65),Z4899,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u26 Z1410 26),Z6130,(R u26 Z1410 26),(R u26 Z1410 26)⟩,⟨Z2454,(R Z6948 u88 88),Z2454,Z2454⟩,⟨Z3393,Z7758,Z3393,Z3393⟩⟩,⟨⟨(R u79 Z656 79),Z5167,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R Z1656 u88 88),(R Z6358 u88 88),(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R u113 Z2738 113),Z7120,(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3663⟩,⟨⟨(R u15 Z765 15),Z5698,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u102 Z1964 102),(R (R Z6551 u44 44) u108 108),(R u102 Z1964 102),(R u102 Z1964 102)⟩,⟨(R u63 Z3025 63),(R (R Z7448 u44 44) u108 108),(R u63 Z3025 63),(R u63 Z3025 63)⟩,Z3991⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4740,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u26 Z1238 26),Z6016,(R u26 Z1238 26),(R u26 Z1238 26)⟩,⟨(R Z2214 u44 44),(R Z6796 u88 88),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u127 Z3253 127),(R (R Z7638 u44 44) u108 108),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R (R Z506 u66 66) u90 90),Z4987,(R (R Z506 u66 66) u90 90),(R (R Z506 u66 66) u90 90)⟩,⟨Z1470,Z6164,Z1470,Z1470⟩,⟨(R u113 Z2531 113),Z6991,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3498,(R (R Z7811 u44 44) u108 108),Z3498,Z3498⟩⟩,⟨⟨Z694,Z5441,Z694,Z694⟩,⟨(R Z1789 u36 36),(R Z6396 u88 88),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u86 Z2794 86),(R (R Z7158 u44 44) u108 108),(R u86 Z2794 86),(R u86 Z2794 86)⟩,Z3735⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z5743,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1990,Z6594,Z1990,Z1990⟩,⟨(R Z3095 u44 44),(R Z7501 u88 88),(R Z3095 u44 44),(R Z3095 u44 44)⟩,Z4104⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z4456,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u84 (R u82 Z1011 82) 84),(R Z5835 u56 56),(R u84 (R u82 Z1011 82) 84),(R u84 (R u82 Z1011 82) 84)⟩,⟨(R (R (R Z2053 u36 36) u38 38) u56 56),Z6652,(R (R (R Z2053 u36 36) u38 38) u56 56),(R (R (R Z2053 u36 36) u38 38) u56 56)⟩,⟨(R u127 Z3152 127),(R Z7542 u88 88),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u79 Z335 79),Z4808,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R u26 Z1301 26),Z6064,(R u26 Z1301 26),(R u26 Z1301 26)⟩,⟨Z2352,Z6861,Z2352,Z2352⟩,⟨(R u127 Z3293 127),(R (R Z7692 u44 44) u108 108),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨Z579,(R Z5044 u56 56),Z579,Z579⟩,⟨Z1529,Z6286,Z1529,Z1529⟩,⟨(R u113 Z2632 113),(R Z7068 u88 88),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3566,Z7840,Z3566,Z3566⟩⟩,⟨⟨(R u15 Z730 15),Z5504,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R (R u100 Z1868 100) u108 108),Z6458,(R (R u100 Z1868 100) u108 108),(R (R u100 Z1868 100) u108 108)⟩,⟨(R Z2911 u88 88),(R (R Z7338 u44 44) u108 108),(R Z2911 u88 88),(R Z2911 u88 88)⟩,Z3810⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4545,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u86 (R u82 Z1108 82) 86),(R Z5870 u56 56),(R u86 (R u82 Z1108 82) 86),(R u86 (R u82 Z1108 82) 86)⟩,⟨Z2095,(R (R Z6684 u44 44) u108 108),Z2095,Z2095⟩,⟨Z3201,(R Z7561 u88 88),Z3201,Z3201⟩⟩,⟨⟨Z377,Z4855,Z377,Z377⟩,⟨Z1390,Z6106,Z1390,Z1390⟩,⟨Z2390,Z6894,Z2390,Z2390⟩,⟨Z3328,(R (R Z7723 u44 44) u108 108),Z3328,Z3328⟩⟩,⟨⟨(R Z615 u108 108),Z5126,(R Z615 u108 108),(R Z615 u108 108)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z6322,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u100 (R u84 Z2683 84) 100),Z7096,(R u100 (R u84 Z2683 84) 100),(R u100 (R u84 Z2683 84) 100)⟩,Z3618⟩,⟨⟨(R u79 Z752 79),Z5646,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u102 Z1951 102),Z6520,(R u102 Z1951 102),(R u102 Z1951 102)⟩,⟨(R u42 Z2968 42),(R Z7403 u88 88),(R u42 Z2968 42),(R u42 Z2968 42)⟩,Z3875⟩⟩,⟨⟨⟨Z194,Z4696,Z194,Z194⟩,⟨Z1171,Z5990,Z1171,Z1171⟩,⟨(R u42 Z2145 42),Z6730,(R u42 Z2145 42),(R u42 Z2145 42)⟩,⟨Z3229,Z7608,Z3229,Z3229⟩⟩,⟨⟨(R u65 Z446 65),Z4903,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1427,Z6136,Z1427,Z1427⟩,⟨Z2478,(R Z6955 u88 88),Z2478,Z2478⟩,⟨Z3434,(R (R Z7762 u44 44) u108 108),Z3434,Z3434⟩⟩,⟨⟨(R u79 Z660 79),Z5179,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z6366 u88 88),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2745 113),Z7124,(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3684⟩,⟨⟨(R u79 Z785 79),(R Z5705 u56 56),(R u79 Z785 79),(R u79 Z785 79)⟩,⟨(R u102 Z1968 102),Z6558,(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨(R u127 Z3050 127),(R (R Z7481 u44 44) u108 108),(R u127 Z3050 127),(R u127 Z3050 127)⟩,Z4020⟩⟩,⟨⟨⟨Z249,(R Z4748 u56 56),Z249,Z249⟩,⟨Z1273,Z6023,Z1273,Z1273⟩,⟨(R Z2238 u108 108),(R Z6803 u88 88),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u127 Z3257 127),(R (R Z7647 u44 44) u108 108),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R (R (R Z511 u66 66) u90 90) u106 106),(R Z4999 u56 56),(R (R (R Z511 u66 66) u90 90) u106 106),(R (R (R Z511 u66 66) u90 90) u106 106)⟩,⟨Z1495,(R Z6238 u88 88),Z1495,Z1495⟩,⟨(R u113 Z2537 113),Z7018,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3506,Z7819,Z3506,Z3506⟩⟩,⟨⟨Z702,Z5450,Z702,Z702⟩,⟨(R u100 Z1799 100),Z6408,(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R u63 Z2826 63),(R (R Z7164 u44 44) u108 108),(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3759⟩,⟨⟨(R Z939 u20 20),Z5749,(R Z939 u20 20),(R Z939 u20 20)⟩,⟨Z2009,Z6604,Z2009,Z2009⟩,⟨Z3101,(R Z7512 u88 88),Z3101,Z3101⟩,Z4120⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4172,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u84 Z950 84),Z5824,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z2019,Z6616,Z2019,Z2019⟩,⟨Z3119,(R Z7518 u88 88),Z3119,Z3119⟩⟩,⟨⟨(R u86 Z281 86),Z4757,(R u86 Z281 86),(R u86 Z281 86)⟩,⟨(R (R Z1283 u81 81) u90 90),Z6038,(R (R Z1283 u81 81) u90 90),(R (R Z1283 u81 81) u90 90)⟩,⟨Z2318,Z6817,Z2318,Z2318⟩,⟨(R u127 Z3262 127),Z7671,(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩,⟨⟨(R u79 Z539 79),Z5008,(R u79 Z539 79),(R u79 Z539 79)⟩,⟨(R u26 Z1501 26),Z6250,(R u26 Z1501 26),(R u26 Z1501 26)⟩,⟨(R u49 Z2546 49),Z7025,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3525,(R (R Z7824 u44 44) u108 108),Z3525,Z3525⟩⟩,⟨⟨Z714,(R Z5461 u56 56),Z714,Z714⟩,⟨(R u100 Z1848 100),(R (R Z6432 u44 44) u108 108),(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R u127 Z2846 127),Z7170,(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3764⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4484,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z1045 u22 22),Z5856,(R Z1045 u22 22),(R Z1045 u22 22)⟩,⟨(R u102 (R u100 Z2067 100) 102),Z6668,(R u102 (R u100 Z2067 100) 102),(R u102 (R u100 Z2067 100) 102)⟩,⟨(R u127 Z3164 127),(R Z7549 u88 88),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u79 Z346 79),Z4827,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R u26 Z1311 26),Z6078,(R u26 Z1311 26),(R u26 Z1311 26)⟩,⟨(R u42 Z2361 42),Z6868,(R u42 Z2361 42),(R u42 Z2361 42)⟩,⟨(R u127 Z3298 127),Z7701,(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨(R Z590 u44 44),(R Z5051 u56 56),(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R u86 Z1540 86),(R Z6296 u88 88),(R u86 Z1540 86),(R u86 Z1540 86)⟩,⟨Z2645,(R Z7084 u88 88),Z2645,Z2645⟩,⟨Z3578,(R (R Z7846 u44 44) u108 108),Z3578,Z3578⟩⟩,⟨⟨(R u15 Z741 15),Z5587,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R Z1893 u38 38),(R (R Z6476 u44 44) u108 108),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u113 Z2940 113),Z7352,(R u113 Z2940 113),(R u113 Z2940 113)⟩,Z3830⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z4632,(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨(R u86 (R u82 Z1120 82) 86),Z5960,(R u86 (R u82 Z1120 82) 86),(R u86 (R u82 Z1120 82) 86)⟩,⟨Z2125,Z6700,Z2125,Z2125⟩,⟨Z3215,(R Z7566 u88 88),Z3215,Z3215⟩⟩,⟨⟨(R Z403 u88 88),(R Z4880 u56 56),(R Z403 u88 88),(R Z403 u88 88)⟩,⟨(R u26 Z1397 26),Z6120,(R u26 Z1397 26),(R u26 Z1397 26)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6921,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3359,Z7728,Z3359,Z3359⟩⟩,⟨⟨(R u15 Z621 15),Z5137,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1629,Z6338,Z1629,Z1629⟩,⟨(R u49 Z2705 49),(R (R Z7102 u44 44) u108 108),(R u49 Z2705 49),(R u49 Z2705 49)⟩,Z3635⟩,⟨⟨Z758,(R Z5660 u56 56),Z758,Z758⟩,⟨(R u102 Z1956 102),Z6536,(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨Z2992,(R Z7410 u88 88),Z2992,Z2992⟩,Z3881⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4720,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1190,Z6000,Z1190,Z1190⟩,⟨(R u42 Z2156 42),Z6746,(R u42 Z2156 42),(R u42 Z2156 42)⟩,⟨(R u63 Z3242 63),Z7617,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R u26 Z465 26),(R Z4918 u56 56),(R u26 Z465 26),(R u26 Z465 26)⟩,⟨(R u84 Z1438 84),Z6148,(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨Z2504,Z6975,Z2504,Z2504⟩,⟨Z3456,(R (R Z7788 u44 44) u108 108),Z3456,Z3456⟩⟩,⟨⟨Z685,Z5189,Z685,Z685⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z6376 u88 88),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R (R (R Z2776 u22 22) u38 38) u56 56),Z7133,(R (R (R Z2776 u22 22) u38 38) u56 56),(R (R (R Z2776 u22 22) u38 38) u56 56)⟩,Z3708⟩,⟨⟨(R u79 Z790 79),Z5728,(R u79 Z790 79),(R u79 Z790 79)⟩,⟨(R u102 Z1973 102),Z6570,(R u102 Z1973 102),(R u102 Z1973 102)⟩,⟨(R u127 Z3062 127),(R Z7490 u88 88),(R u127 Z3062 127),(R u127 Z3062 127)⟩,Z4048⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4188,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u84 (R u82 Z998 82) 84),Z5828,(R u84 (R u82 Z998 82) 84),(R u84 (R u82 Z998 82) 84)⟩,⟨Z2027,Z6632,Z2027,Z2027⟩,⟨(R Z3123 u108 108),(R (R (R Z7526 u44 44) u88 88) u108 108),(R Z3123 u108 108),(R Z3123 u108 108)⟩⟩,⟨⟨(R u102 Z288 102),(R Z4765 u56 56),(R u102 Z288 102),(R u102 Z288 102)⟩,⟨(R u26 Z1289 26),(R Z6046 u88 88),(R u26 Z1289 26),(R u26 Z1289 26)⟩,⟨Z2343,Z6832,Z2343,Z2343⟩,⟨(R u63 Z3267 63),(R (R Z7679 u44 44) u108 108),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u79 Z550 79),Z5030,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u26 Z1507 26),Z6262,(R u26 Z1507 26),(R u26 Z1507 26)⟩,⟨(R u49 Z2597 49),Z7032,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3546,Z7829,Z3546,Z3546⟩⟩,⟨⟨Z719,Z5486,Z719,Z719⟩,⟨(R u100 Z1856 100),Z6444,(R u100 Z1856 100),(R u100 Z1856 100)⟩,⟨(R u127 Z2852 127),(R Z7312 u88 88),(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z3773⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4504 u56 56),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u86 Z1052 86),(R Z5860 u56 56),(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨(R u102 Z2071 102),(R (R Z6675 u44 44) u108 108),(R u102 Z2071 102),(R u102 Z2071 102)⟩,⟨Z3192,(R Z7553 u88 88),Z3192,Z3192⟩⟩,⟨⟨Z363,Z4838,Z363,Z363⟩,⟨Z1343,(R (R Z6084 u44 44) u108 108),Z1343,Z1343⟩,⟨Z2377,(R (R Z6876 u44 44) u108 108),Z2377,Z2377⟩,⟨Z3317,(R (R Z7713 u44 44) u108 108),Z3317,Z3317⟩⟩,⟨⟨Z602,Z5090,Z602,Z602⟩,⟨(R Z1549 u90 90),Z6306,(R Z1549 u90 90),(R Z1549 u90 90)⟩,⟨(R (R (R Z2670 u20 20) u36 36) u56 56),(R Z7089 u88 88),(R (R (R Z2670 u20 20) u36 36) u56 56),(R (R (R Z2670 u20 20) u36 36) u56 56)⟩,Z3593⟩,⟨⟨(R u79 Z745 79),(R Z5605 u56 56),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u102 Z1900 102),Z6494,(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R u113 Z2952 113),Z7381,(R u113 Z2952 113),(R u113 Z2952 113)⟩,Z3861⟩⟩,⟨⟨⟨(R u84 Z175 84),Z4644,(R u84 Z175 84),(R u84 Z175 84)⟩,⟨Z1130,(R Z5976 u88 88),Z1130,Z1130⟩,⟨(R Z2133 u106 106),Z6713,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨Z3222,Z7577,Z3222,Z3222⟩⟩,⟨⟨(R u1 Z414 1),(R Z4895 u56 56),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1404,Z6126,Z1404,Z1404⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6944,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3378,(R (R Z7749 u44 44) u108 108),Z3378,Z3378⟩⟩,⟨⟨(R u79 Z646 79),Z5146,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R Z1653 u88 88),(R Z6352 u88 88),(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨(R u113 Z2727 113),(R (R Z7113 u44 44) u108 108),(R u113 Z2727 113),(R u113 Z2727 113)⟩,Z3645⟩,⟨⟨(R u15 Z762 15),(R Z5684 u56 56),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u102 Z1961 102),Z6546,(R u102 Z1961 102),(R u102 Z1961 102)⟩,⟨(R (R (R Z3016 u90 90) u106 106) u114 114),Z7433,(R (R (R Z3016 u90 90) u106 106) u114 114),(R (R (R Z3016 u90 90) u106 106) u114 114)⟩,Z3886⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4733,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R (R (R Z1208 u20 20) u22 22) u56 56),(R (R Z6010 u44 44) u108 108),(R (R (R Z1208 u20 20) u22 22) u56 56),(R (R (R Z1208 u20 20) u22 22) u56 56)⟩,⟨Z2189,(R Z6793 u88 88),Z2189,Z2189⟩,⟨(R u127 Z3250 127),Z7631,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u26 Z476 26),(R Z4963 u56 56),(R u26 Z476 26),(R u26 Z476 26)⟩,⟨Z1447,Z6156,Z1447,Z1447⟩,⟨(R u49 Z2514 49),(R (R Z6987 u44 44) u108 108),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3463,Z7802,Z3463,Z3463⟩⟩,⟨⟨Z691,Z5431,Z691,Z691⟩,⟨(R Z1786 u36 36),(R Z6388 u88 88),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u102 Z2787 102),(R (R Z7153 u44 44) u108 108),(R u102 Z2787 102),(R u102 Z2787 102)⟩,Z3719⟩,⟨⟨(R u79 Z794 79),Z5739,(R u79 Z794 79),(R u79 Z794 79)⟩,⟨Z1977,(R (R Z6584 u44 44) u108 108),Z1977,Z1977⟩,⟨Z3089,(R Z7497 u88 88),Z3089,Z3089⟩,Z4080⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z4440,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u84 Z1005 84),(R Z5832 u56 56),(R u84 Z1005 84),(R u84 Z1005 84)⟩,⟨Z2039,Z6642,Z2039,Z2039⟩,⟨(R u63 Z3128 63),(R Z7536 u88 88),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u15 Z309 15),Z4801,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R u26 Z1295 26),Z6058,(R u26 Z1295 26),(R u26 Z1295 26)⟩,⟨Z2348,Z6838,Z2348,Z2348⟩,⟨(R u63 Z3274 63),Z7684,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u79 Z557 79),Z5034,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1516,Z6280,Z1516,Z1516⟩,⟨(R u113 Z2622 113),(R Z7054 u88 88),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3553,(R (R Z7833 u44 44) u108 108),Z3553,Z3553⟩⟩,⟨⟨Z723,(R Z5500 u56 56),Z723,Z723⟩,⟨(R (R u100 Z1865 100) u108 108),Z6452,(R (R u100 Z1865 100) u108 108),(R (R u100 Z1865 100) u108 108)⟩,⟨(R Z2908 u88 88),(R Z7318 u88 88),(R Z2908 u88 88),(R Z2908 u88 88)⟩,Z3795⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4536,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1063,(R Z5866 u56 56),Z1063,Z1063⟩,⟨(R u42 Z2087 42),(R (R Z6680 u44 44) u108 108),(R u42 Z2087 42),(R u42 Z2087 42)⟩,⟨Z3197,(R (R (R Z7558 u44 44) u88 88) u108 108),Z3197,Z3197⟩⟩,⟨⟨Z372,Z4848,Z372,Z372⟩,⟨Z1366,Z6096,Z1366,Z1366⟩,⟨Z2384,Z6881,Z2384,Z2384⟩,⟨Z3321,Z7717,Z3321,Z3321⟩⟩,⟨⟨Z612,Z5101,Z612,Z612⟩,⟨(R u63 (R u15 Z1573 15) 63),Z6314,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2678,(R Z7093 u88 88),Z2678,Z2678⟩,Z3614⟩,⟨⟨(R u79 Z749 79),(R Z5640 u56 56),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1911,Z6512,Z1911,Z1911⟩,⟨(R u113 Z2958 113),(R (R Z7391 u44 44) u108 108),(R u113 Z2958 113),(R u113 Z2958 113)⟩,Z3868⟩⟩,⟨⟨⟨(R u100 Z185 100),(R Z4684 u56 56),(R u100 Z185 100),(R u100 Z185 100)⟩,⟨Z1154,Z5984,Z1154,Z1154⟩,⟨(R u42 Z2142 42),Z6720,(R u42 Z2142 42),(R u42 Z2142 42)⟩,⟨Z3226,Z7587,Z3226,Z3226⟩⟩,⟨⟨(R u65 Z437 65),Z4900,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1413,Z6131,Z1413,Z1413⟩,⟨(R Z2475 u44 44),(R Z6949 u88 88),(R Z2475 u44 44),(R Z2475 u44 44)⟩,⟨Z3395,(R (R Z7759 u44 44) u108 108),Z3395,Z3395⟩⟩,⟨⟨(R u79 Z657 79),Z5168,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R Z1657 u88 88),(R Z6360 u88 88),(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R u113 Z2739 113),Z7121,(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3665⟩,⟨⟨(R u15 Z766 15),(R Z5699 u56 56),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u102 Z1965 102),(R (R Z6552 u44 44) u108 108),(R u102 Z1965 102),(R u102 Z1965 102)⟩,⟨(R u63 Z3037 63),(R (R Z7469 u44 44) u108 108),(R u63 Z3037 63),(R u63 Z3037 63)⟩,Z4000⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4745,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u26 Z1239 26),Z6018,(R u26 Z1239 26),(R u26 Z1239 26)⟩,⟨Z2230,(R Z6800 u88 88),Z2230,Z2230⟩,⟨(R u127 Z3254 127),Z7639,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R (R Z507 u66 66) u106 106),(R Z4988 u56 56),(R (R Z507 u66 66) u106 106),(R (R Z507 u66 66) u106 106)⟩,⟨Z1471,Z6166,Z1471,Z1471⟩,⟨(R u113 Z2532 113),(R (R Z6996 u44 44) u108 108),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3500,Z7813,Z3500,Z3500⟩⟩,⟨⟨Z695,Z5442,Z695,Z695⟩,⟨(R u100 Z1796 100),(R Z6400 u88 88),(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R u102 (R u86 Z2795 86) 102),Z7159,(R u102 (R u86 Z2795 86) 102),(R u102 (R u86 Z2795 86) 102)⟩,Z3739⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z5744 u56 56),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z2001,Z6596,Z2001,Z2001⟩,⟨(R Z3096 u44 44),(R Z7505 u88 88),(R Z3096 u44 44),(R Z3096 u44 44)⟩,Z4108⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),(R Z4460 u56 56),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u84 (R u82 Z1012 82) 84),(R Z5836 u56 56),(R u84 (R u82 Z1012 82) 84),(R u84 (R u82 Z1012 82) 84)⟩,⟨(R (R (R Z2056 u36 36) u38 38) u56 56),(R (R Z6654 u44 44) u108 108),(R (R (R Z2056 u36 36) u38 38) u56 56),(R (R (R Z2056 u36 36) u38 38) u56 56)⟩,⟨(R u127 Z3153 127),(R Z7543 u88 88),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u79 Z340 79),Z4809,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R u26 Z1304 26),Z6066,(R u26 Z1304 26),(R u26 Z1304 26)⟩,⟨(R u42 Z2354 42),(R (R Z6864 u44 44) u108 108),(R u42 Z2354 42),(R u42 Z2354 42)⟩,⟨(R u127 Z3294 127),Z7693,(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨Z586,Z5047,Z586,Z586⟩,⟨Z1530,Z6288,Z1530,Z1530⟩,⟨(R u113 Z2633 113),(R (R Z7077 u44 44) u108 108),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3569,Z7842,Z3569,Z3569⟩⟩,⟨⟨(R u15 Z731 15),Z5505,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R (R u100 Z1869 100) u108 108),Z6464,(R (R u100 Z1869 100) u108 108),(R (R u100 Z1869 100) u108 108)⟩,⟨Z2912,Z7343,Z2912,Z2912⟩,Z3811⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4547,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u86 (R u82 Z1109 82) 86),(R Z5872 u56 56),(R u86 (R u82 Z1109 82) 86),(R u86 (R u82 Z1109 82) 86)⟩,⟨Z2096,(R (R Z6686 u44 44) u108 108),Z2096,Z2096⟩,⟨Z3203,(R Z7562 u88 88),Z3203,Z3203⟩⟩,⟨⟨Z392,(R Z4856 u56 56),Z392,Z392⟩,⟨Z1392,Z6108,Z1392,Z1392⟩,⟨(R u102 Z2394 102),(R (R Z6896 u44 44) u108 108),(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨Z3351,(R (R Z7724 u44 44) u108 108),Z3351,Z3351⟩⟩,⟨⟨(R Z616 u108 108),Z5127,(R Z616 u108 108),(R Z616 u108 108)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z6328,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u84 Z2691 84),Z7097,(R u84 Z2691 84),(R u84 Z2691 84)⟩,Z3619⟩,⟨⟨(R u79 Z753 79),(R Z5647 u56 56),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u102 Z1952 102),Z6522,(R u102 Z1952 102),(R u102 Z1952 102)⟩,⟨(R u42 Z2977 42),(R Z7405 u88 88),(R u42 Z2977 42),(R u42 Z2977 42)⟩,Z3876⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4704,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R Z1176 u88 88),Z5992,(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨(R u42 Z2146 42),(R Z6734 u88 88),(R u42 Z2146 42),(R u42 Z2146 42)⟩,⟨(R u63 Z3233 63),Z7611,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u65 Z449 65),Z4906,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u84 Z1428 84),Z6139,(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨(R Z2479 u44 44),(R Z6956 u88 88),(R Z2479 u44 44),(R Z2479 u44 44)⟩,⟨Z3437,Z7765,Z3437,Z3437⟩⟩,⟨⟨Z671,Z5183,Z671,Z671⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z6368 u88 88),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2750,Z7126,Z2750,Z2750⟩,Z3686⟩,⟨⟨(R u79 Z786 79),(R Z5706 u56 56),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u102 Z1969 102),Z6562,(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R u127 Z3051 127),(R (R Z7482 u44 44) u108 108),(R u127 Z3051 127),(R u127 Z3051 127)⟩,Z4032⟩⟩,⟨⟨⟨(R (R Z270 u22 22) u38 38),Z4749,(R (R Z270 u22 22) u38 38),(R (R Z270 u22 22) u38 38)⟩,⟨Z1274,Z6024,Z1274,Z1274⟩,⟨(R Z2240 u108 108),(R Z6804 u88 88),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u127 Z3258 127),(R (R Z7655 u44 44) u108 108),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨Z512,Z5000,Z512,Z512⟩,⟨Z1496,Z6242,Z1496,Z1496⟩,⟨(R (R u113 (R Z2540 u81 81) 113) u114 114),Z7019,(R (R u113 (R Z2540 u81 81) 113) u114 114),(R (R u113 (R Z2540 u81 81) 113) u114 114)⟩,⟨Z3517,Z7820,Z3517,Z3517⟩⟩,⟨⟨Z703,(R Z5451 u56 56),Z703,Z703⟩,⟨(R u100 Z1800 100),Z6410,(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨(R u127 Z2834 127),(R (R Z7165 u44 44) u108 108),(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3760⟩,⟨⟨(R Z940 u20 20),(R Z5750 u56 56),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z2010,Z6608,Z2010,Z2010⟩,⟨Z3108,(R Z7514 u88 88),Z3108,Z3108⟩,Z4140⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29071 ok29071)
