import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1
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
private def s31343 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3293529) (lf 8117450195821876772914) (lf 57349)) (node (lf 15100813469) (lf 6715317483540607893520) (lf 15100813469) (lf 15100813469)) (node (lf 15906463941) (lf 138550143057966) (lf 15906463941) (lf 15906463941)) (node (lf 7718199347) (lf 8707529810309797806088) (lf 7718199347) (lf 7718199347))) (node (node (lf 756683911430455428) (lf 89619861536784) (lf 990900775847329862) (lf 756683911430455428)) (node (lf 62125695688721) (lf 9298140877041540218896) (lf 62125695688721) (lf 62125695688721)) (node (lf 8191327264458147414166) (lf 9150593972437638709312) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 8255135803) (lf 76971183046668) (lf 8255135803) (lf 8255135803))) (node (node (lf 79724123619464) (lf 95668787241006) (lf 79724123619464) (lf 79724123619464)) (node (lf 11511308769138242404376) (lf 981902372551442456) (lf 11511308769138242404376) (lf 11511308769138242404376)) (node (lf 106389051217826615441096736) (lf 105013292957716) (lf 106389051217826615441096736) (lf 106389051217826615441096736)) (node (lf 8658034785) (lf 7969840197942238478356) (lf 8658034785) (lf 8658034785))) (node (node (lf 14698373275) (lf 1116998271643877440) (lf 14698373275) (lf 14698373275)) (node (lf 106115557171361) (lf 864791195288076342) (lf 106115557171361) (lf 106115557171361)) (node (lf 16712081577) (lf 882810542942093372) (lf 16712081577) (lf 16712081577)) (node (lf 3195179) (lf 882803388063301680) (lf 3195179) (lf 3195179)))) (node (node (node (lf 1335435) (lf 3514795) (lf 8707709980683172020280) (lf 1335435)) (node (lf 100616656707719) (lf 11275468816) (lf 100616656707719) (lf 100616656707719)) (node (lf 44535523139655) (lf 113261912113206) (lf 44535523139655) (lf 44535523139655)) (node (lf 139104933028083) (lf 6789203534629336137736) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 15944059559947) (lf 1134996725959720976) (lf 15944059559947) (lf 15944059559947)) (node (lf 466995) (lf 95668786282520) (lf 466995) (lf 466995)) (node (lf 1794139) (lf 123159664394326) (lf 1794139) (lf 1794139)) (node (lf 68726792364093) (lf 882782498147827724) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 7748434236364146507923) (lf 136352529449080) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 94902964506261946789871642) (lf 1134999475544096796) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 1990885) (lf 1099000914557960212) (lf 1990885) (lf 1990885)) (node (lf 3162371) (lf 8117540251321749930004) (lf 3162371) (lf 3162371))) (node (node (lf 121506572230797) (lf 14631329882) (lf 121506572230797) (lf 121506572230797)) (node (lf 1613893) (lf 963875884648546368) (lf 1613893) (lf 1613893)) (node (lf 9224444023324234301610) (lf 1004423676336767044) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3391803) (lf 1062950674377408560) (lf 3391803) (lf 3391803)))) (node (node (node (lf 9463472261) (lf 3457393) (lf 1098979471933440056) (lf 9463472261)) (node (lf 1342130966965346314) (lf 7896026197850478526480) (lf 1342130966965346314) (lf 1342130966965346314)) (node (lf 1513271053890756686) (lf 8855301948771138011194) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 16712130775) (lf 7231970428395444469768) (lf 16712130775) (lf 16712130775))) (node (node (lf 1187981) (lf 119859854393368) (lf 1187981) (lf 1187981)) (node (lf 958485) (lf 963865983540641816) (lf 958485) (lf 958485)) (node (lf 9224371956382669815962) (lf 9150593984532266614870) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 9445872513900345131196) (lf 828743699055116308) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 5838675991) (lf 963870386754863158) (lf 5838675991) (lf 5838675991)) (node (lf 4094124061) (lf 105563585773596) (lf 4094124061) (lf 4094124061)) (node (lf 893029) (lf 122607894986800) (lf 893029) (lf 893029)) (node (lf 3326221) (lf 9002857875967457067046) (lf 3326221) (lf 3326221))) (node (node (lf 221207) (lf 1008926176385433690) (lf 221207) (lf 221207)) (node (lf 15503909063) (lf 16912810108) (lf 15503909063) (lf 15503909063)) (node (lf 1974509) (lf 115455096930384) (lf 1974509) (lf 1974509)) (node (lf 3293509) (lf 972886377069330480) (lf 3293509) (lf 3293509)))) (node (node (node (lf 13355835527) (lf 3416479) (lf 8707836083671761879100) (lf 13355835527)) (node (lf 1433647) (lf 9298023783451228373008) (lf 1433647) (lf 1433647)) (node (lf 1089990970752647314) (lf 8265069192104676802624) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 16712130745) (lf 1098953083654373384) (lf 16712130745) (lf 16712130745))) (node (node (lf 13892968591) (lf 927831143905607708) (lf 13892968591) (lf 13892968591)) (node (lf 7010591510958326464662) (lf 12885426200) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 139103322218653) (lf 972882532000006152) (lf 139103322218653) (lf 139103322218653)) (node (lf 2056439) (lf 8707664924895688933396) (lf 2056439) (lf 2056439))) (node (node (lf 84628054252200188107210760) (lf 981891933633462330) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 16980091037) (lf 8855401011470265925660) (lf 16980091037) (lf 16980091037)) (node (lf 1892519) (lf 1004418177570586674) (lf 1892519) (lf 1892519)) (node (lf 3359007) (lf 7231925411090868355114) (lf 3359007) (lf 3359007))) (node (node (lf 1564815) (lf 1135043458626453624) (lf 1564815) (lf 1564815)) (node (lf 1663051) (lf 7084387489496965791790) (lf 1663051) (lf 1663051)) (node (lf 16040714415) (lf 1099008066416705644) (lf 16040714415) (lf 16040714415)) (node (lf 3539279) (lf 1062968266563715120) (lf 3539279) (lf 3539279))))) (node (node (node (node (lf 155659) (lf 3539291) (lf 9002920932959310135346) (lf 155659)) (node (lf 1008911880453062800) (lf 85771570872336) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 15906463885) (lf 8265123225404600696878) (lf 15906463885) (lf 15906463885)) (node (lf 16443662515) (lf 765686706665242632) (lf 16443662515) (lf 16443662515))) (node (node (lf 5033517067) (lf 819744752043212816) (lf 9002983996548232970314) (lf 5033517067)) (node (lf 3959873587) (lf 9150666003643397701648) (lf 3959873587) (lf 3959873587)) (node (lf 1777753) (lf 117661569302606) (lf 1777753) (lf 1777753)) (node (lf 16980598971) (lf 1098955282677366796) (lf 16980598971) (lf 16980598971))) (node (node (lf 1812111379) (lf 105564391891008) (lf 1812111379) (lf 1812111379)) (node (lf 136902151184553) (lf 1080987063388209176) (lf 136902151184553) (lf 136902151184553)) (node (lf 1153045214564942040) (lf 1004403881905946644) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 8657838145) (lf 882786896194338836) (lf 8657838145) (lf 8657838145))) (node (node (lf 33537050976269) (lf 13826023502) (lf 33537050976269) (lf 33537050976269)) (node (lf 1153027620231151800) (lf 1008906383364194358) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 7315742795) (lf 103360469008444) (lf 7315742795) (lf 7315742795)) (node (lf 3457327) (lf 945853783786012720) (lf 3457327) (lf 3457327)))) (node (node (node (lf 7158066364012550996100) (lf 3260771) (lf 7969876246530466807864) (lf 7158066364012550996100)) (node (lf 8486285992611741450374) (lf 1116985076229275664) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 100949364644900102929432590) (lf 123157516910646) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 138555110105330) (lf 8707664918298619166728) (lf 138555110105330) (lf 138555110105330))) (node (node (lf 1206980094170578948) (lf 13087604760) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 4094058517) (lf 113260972589080) (lf 4094058517) (lf 4094058517)) (node (lf 51133398212635) (lf 123159932829786) (lf 51133398212635) (lf 51133398212635)) (node (lf 114852675792886373586534460) (lf 990868890010124300) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 1677893637) (lf 11678277678) (lf 1677893637) (lf 1677893637)) (node (lf 103916399648939) (lf 8043564128240474112028) (lf 103916399648939) (lf 103916399648939)) (node (lf 1990887) (lf 91265841102886) (lf 1990887) (lf 1990887)) (node (lf 3260675) (lf 801731996492890150) (lf 3260675) (lf 3260675))) (node (node (lf 121506840682637) (lf 16107044931) (lf 121506840682637) (lf 121506840682637)) (node (lf 1459221259480481796) (lf 1135012670488936512) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 1639371844329750628) (lf 1098986069003329604) (lf 1639371844329750628) (lf 1639371844329750628)) (node (lf 3350935) (lf 909830483788398640) (lf 3350935) (lf 3350935)))) (node (node (node (lf 13221666949) (lf 3277173) (lf 8707854095871248138296) (lf 13221666949)) (node (lf 12550758539) (lf 9297978747454954586128) (lf 12550758539) (lf 12550758539)) (node (lf 1728595) (lf 119859250413626) (lf 1728595) (lf 1728595)) (node (lf 16577781975) (lf 7969840191345168711688) (lf 16577781975) (lf 16577781975))) (node (node (lf 1171471) (lf 131954482479128) (lf 1171471) (lf 1171471)) (node (lf 65424633258023) (lf 1135002771930857496) (lf 65424633258023) (lf 65424633258023)) (node (lf 68725718605853) (lf 9150593986731289870426) (lf 68725718605853) (lf 68725718605853)) (node (lf 1056887) (lf 909808493555744788) (lf 1056887) (lf 1056887))) (node (node (lf 14429642899) (lf 1008913531129298998) (lf 14429642899) (lf 14429642899)) (node (lf 8389140541) (lf 9298023790048298139676) (lf 8389140541) (lf 8389140541)) (node (lf 1941733) (lf 118760074313776) (lf 1941733) (lf 1941733)) (node (lf 3490065) (lf 8707755006783841157158) (lf 3490065) (lf 3490065))) (node (node (lf 1319067) (lf 1135026965952036954) (lf 1319067) (lf 1319067)) (node (lf 8486466157489704943750) (lf 1117015864165466208) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1957999) (lf 120952655151184) (lf 1957999) (lf 1957999)) (node (lf 3227975) (lf 972888576092618800) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1122313) (lf 3359103) (lf 8117459212916736180292) (lf 1122313)) (node (lf 91277957943850287122137102) (lf 117657408552976) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 65426915254343) (lf 117660629778496) (lf 65426915254343) (lf 65426915254343)) (node (lf 141303956283577) (lf 6124985642184786214924) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 44531361898509) (lf 963859940924637212) (lf 44531361898509) (lf 44531361898509)) (node (lf 9076653868811560468630) (lf 1116998268757737496) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 794719) (lf 1099000913752653832) (lf 794719) (lf 794719)) (node (lf 2023663) (lf 7305739396888977145876) (lf 2023663) (lf 2023663))) (node (node (lf 3959660571) (lf 1080971125435793466) (lf 3959660571) (lf 3959660571)) (node (lf 516151) (lf 9150666010240467468316) (lf 516151) (lf 516151)) (node (lf 16712081639) (lf 846777891391242296) (lf 16712081639) (lf 16712081639)) (node (lf 3490079) (lf 7969840210036866383914) (lf 3490079) (lf 3490079))) (node (node (lf 2214830105) (lf 819734300642705424) (lf 2214830105) (lf 2214830105)) (node (lf 12175256455500754599946) (lf 9297996778346138517550) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 62129722499121) (lf 6936606350433440595976) (lf 62129722499121) (lf 62129722499121)) (node (lf 3293521) (lf 6936804531906789441586) (lf 3293521) (lf 3293521))))) (node (node (node (node (lf 1204357) (lf 3293533) (lf 1098976173398556722) (lf 1204357)) (node (lf 19596607492) (lf 8855139796094808195088) (lf 19596607492) (lf 19596607492)) (node (lf 15906611341) (lf 9150666020136072118318) (lf 15906611341) (lf 15906611341)) (node (lf 16846315699) (lf 828737101985349640) (lf 16846315699) (lf 16846315699))) (node (node (lf 13624254603) (lf 927831143100301328) (lf 1062970465587003472) (lf 13624254603)) (node (lf 133603213631667) (lf 783712100156669976) (lf 133603213631667) (lf 133603213631667)) (node (lf 66526963769369) (lf 136353267253326) (lf 66526963769369) (lf 66526963769369)) (node (lf 16846250171) (lf 9002812825677532119052) (lf 16846250171) (lf 16846250171))) (node (node (lf 10403094675) (lf 1597608) (lf 10403094675) (lf 10403094675)) (node (lf 136351858475176) (lf 1135039055815114776) (lf 136351858475176) (lf 136351858475176)) (node (lf 1153045214564909216) (lf 1004410478975811604) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 17249050817) (lf 7969885233938512265236) (lf 17249050817) (lf 17249050817))) (node (node (lf 85835946946058649289785356) (lf 1080977171206242382) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 565315) (lf 864793394311331898) (lf 565315) (lf 565315)) (node (lf 16846266603) (lf 1004421476776607804) (lf 16846266603) (lf 16846266603)) (node (lf 3391797) (lf 846777889042399280) (lf 3391797) (lf 3391797)))) (node (node (node (lf 73733) (lf 3195245) (lf 7969885253729721565240) (lf 73733)) (node (lf 11342766217) (lf 95667175669776) (lf 11342766217) (lf 11342766217)) (node (lf 999912930287337614) (lf 8855401025763917086774) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 2023543) (lf 7305739390291907379208) (lf 2023543) (lf 2023543))) (node (node (lf 9731940491) (lf 107214866432024) (lf 9731940491) (lf 9731940491)) (node (lf 7852154901) (lf 123156577386520) (lf 7852154901) (lf 7852154901)) (node (lf 121510733439179) (lf 131956428636256) (lf 121510733439179) (lf 121510733439179)) (node (lf 141304224719085) (lf 6936723450620822208532) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 10470203538) (lf 1116999921649516590) (lf 10470203538) (lf 10470203538)) (node (lf 9224227824150620029098) (lf 9297942725255005323292) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1925315) (lf 882810541734133802) (lf 1925315) (lf 1925315)) (node (lf 3211529) (lf 972868784883105830) (lf 3211529) (lf 3211529))) (node (node (lf 6936696433977169445004) (lf 16644595832) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 12027736550504854511682) (lf 1080977171541786702) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 139104396091627) (lf 972886383981690950) (lf 139104396091627) (lf 139104396091627)) (node (lf 3473729) (lf 1062952873400696880) (lf 3473729) (lf 3473729)))) (node (node (node (lf 4764803079) (lf 3424633) (lf 7969876248729490063420) (lf 4764803079)) (node (lf 15906349227) (lf 8855274904083629555728) (lf 15906349227) (lf 15906349227)) (node (lf 12470512453668770955282) (lf 138550948364346) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 66528305946681) (lf 882780299124572168) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 9731956875) (lf 138551552344088) (lf 9731956875) (lf 9731956875)) (node (lf 93696104730989123407757334) (lf 1008906378532012056) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1567320846287716380) (lf 9298276037806919712880) (lf 1567320846287716380) (lf 1567320846287716380)) (node (lf 1007711) (lf 1062930883168043028) (lf 1007711) (lf 1007711))) (node (node (lf 31337759285257) (lf 1135007172595253302) (lf 31337759285257) (lf 31337759285257)) (node (lf 106115557187741) (lf 8855364982673246896156) (lf 106115557187741) (lf 106115557187741)) (node (lf 15906676933) (lf 860288695843356722) (lf 15906676933) (lf 15906676933)) (node (lf 3424537) (lf 801734195516145706) (lf 3424537) (lf 3424537))) (node (node (lf 1826977) (lf 1117015865977405536) (lf 1826977) (lf 1826977)) (node (lf 1777863) (lf 1135043456814514296) (lf 1777863) (lf 1777863)) (node (lf 16175194347) (lf 134155384815696) (lf 16175194347) (lf 16175194347)) (node (lf 3162443) (lf 118753162035248) (lf 3162443) (lf 3162443)))) (node (node (node (lf 1188959098322862084) (lf 3473791) (lf 9002920942854914785348) (lf 1188959098322862084)) (node (lf 131403384938639) (lf 136349106503696) (lf 131403384938639) (lf 131403384938639)) (node (lf 65426780905495) (lf 136352327729216) (lf 65426780905495) (lf 65426780905495)) (node (lf 17249018041) (lf 666609716033650700) (lf 17249018041) (lf 17249018041))) (node (node (lf 44533509398541) (lf 1008895937198424092) (lf 44533509398541) (lf 44533509398541)) (node (lf 8120639543) (lf 1080977167783411736) (lf 8120639543) (lf 8120639543)) (node (lf 1843423) (lf 882810539720867852) (lf 1843423) (lf 1843423)) (node (lf 1958079) (lf 7969822183543728963604) (lf 1958079) (lf 1958079))) (node (node (lf 10537361555) (lf 1135014320964337722) (lf 10537361555) (lf 10537361555)) (node (lf 1564855) (lf 837765199477293102) (lf 1564855) (lf 1564855)) (node (lf 1892521) (lf 1004413779926663224) (lf 1892521) (lf 1892521)) (node (lf 3227941) (lf 7969876238833885413418) (lf 3227941) (lf 3227941))) (node (node (lf 2214797329) (lf 9663873040) (lf 2214797329) (lf 2214797329)) (node (lf 14698537163) (lf 9150449847353957941294) (lf 14698537163) (lf 14698537163)) (node (lf 13577380161132323012656) (lf 9002641686692668473352) (lf 13577380161132323012656) (lf 13577380161132323012656)) (node (lf 3277139) (lf 8117396152626348228658) (lf 3277139) (lf 3277139))))) (node (node (node (node (lf 1204359) (lf 3408225) (lf 7231970454783723536440) (lf 1204359)) (node (lf 1324114368627269638) (lf 819747500822282256) (lf 1324114368627269638) (lf 1324114368627269638)) (node (lf 129757137682572) (lf 7600923349557583544374) (lf 129757137682572) (lf 129757137682572)) (node (lf 8389566579) (lf 972852292208689160) (lf 8389566579) (lf 8389566579))) (node (node (lf 13624369291) (lf 1008895936393117712) (lf 9003002018643323879512) (lf 13624369291)) (node (lf 1089973376620322978) (lf 981870486713761816) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 15101272279) (lf 9298167932724164952142) (lf 15101272279) (lf 15101272279)) (node (lf 68727732019293) (lf 7969822179145682452492) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 14161207443) (lf 119859855032410) (lf 14161207443) (lf 14161207443)) (node (lf 33539064487979) (lf 963862689703706652) (lf 33539064487979) (lf 33539064487979)) (node (lf 942183) (lf 1004418175557320724) (lf 942183) (lf 942183)) (node (lf 17248952545) (lf 972858889278717972) (lf 17248952545) (lf 17248952545))) (node (node (lf 85837127663781805736230924) (lf 1135020368882270286) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 1614019) (lf 1080966176425508922) (lf 1614019) (lf 1614019)) (node (lf 16040943787) (lf 909834883244310596) (lf 16040943787) (lf 16040943787)) (node (lf 3424567) (lf 101160438923312) (lf 3424567) (lf 3424567)))) (node (node (node (lf 4630618117) (lf 3342701) (lf 9002920936257845018680) (lf 4630618117)) (node (lf 32438747488267) (lf 9150368766067990708240) (lf 32438747488267) (lf 32438747488267)) (node (lf 62128917192783) (lf 9150666024534118629430) (lf 62128917192783) (lf 62128917192783)) (node (lf 7986667575) (lf 7969822176946659196936) (lf 7986667575) (lf 7986667575))) (node (node (lf 9731940485) (lf 1335320) (lf 9731940485) (lf 9731940485)) (node (lf 7852204053) (lf 819750793317302296) (lf 7852204053) (lf 7852204053)) (node (lf 9224371956933029675210) (lf 138554572243056) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 139104664527037) (lf 6567806583544469602324) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 1237015) (lf 927841589735833654) (lf 1237015) (lf 1237015)) (node (lf 1548349) (lf 8855274910680699322396) (lf 1548349) (lf 1548349)) (node (lf 8929278100447367282850) (lf 1004423674591936554) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3178765) (lf 9002812839971183280166) (lf 3178765) (lf 3178765))) (node (node (lf 8117414155484147122316) (lf 1008923975214694486) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 98531217821735768159698950) (lf 14631108698) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1941739) (lf 111057050402890) (lf 1941739) (lf 1941739)) (node (lf 3178821) (lf 990899676335603760) (lf 3178821) (lf 3178821)))) (node (node (node (lf 9597689991) (lf 3187075) (lf 972880879511273532) (lf 9597689991)) (node (lf 15839232170) (lf 7896071233846752313360) (lf 15839232170) (lf 15839232170)) (node (lf 133605361344659) (lf 9150666026733141884986) (lf 133605361344659) (lf 133605361344659)) (node (lf 13872528070710259286072) (lf 9002893888271801679880) (lf 13872528070710259286072) (lf 13872528070710259286072))) (node (node (lf 11745222795) (lf 878301993364799516) (lf 11745222795) (lf 11745222795)) (node (lf 101717107859607) (lf 12482723864) (lf 101717107859607) (lf 101717107859607)) (node (lf 16980353243) (lf 1004403881100640264) (lf 16980353243) (lf 16980353243)) (node (lf 2105591) (lf 7231925398996240449556) (lf 2105591) (lf 2105591))) (node (node (lf 84626873552489231146975240) (lf 927848738104918074) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 139100906021021) (lf 131951865233436) (lf 139100906021021) (lf 139100906021021)) (node (lf 6912794663) (lf 882803389875388466) (lf 6912794663) (lf 6912794663)) (node (lf 3391773) (lf 93463857463338) (lf 3391773) (lf 3391773))) (node (node (lf 1826971) (lf 1117024662070427760) (lf 1826971) (lf 1826971)) (node (lf 14564237449) (lf 8264961095818015064110) (lf 14564237449) (lf 14564237449)) (node (lf 16040943823) (lf 1062968272133914712) (lf 16040943823) (lf 16040943823)) (node (lf 3342667) (lf 972892974139195440) (lf 3342667) (lf 3342667)))) (node (node (node (lf 9731907719) (lf 105564055560256) (lf 8707836088069808390212) (lf 9731907719)) (node (lf 1071961176664227982) (lf 9150548910053085855760) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 119311441748167) (lf 8855401031261475225664) (lf 119311441748167) (lf 119311441748167)) (node (lf 2056315) (lf 828739301008605196) (lf 2056315) (lf 2056315))) (node (node (lf 79724190736521) (lf 1116982328255512604) (lf 79724190736521) (lf 79724190736521)) (node (lf 4362543129) (lf 15033171992) (lf 4362543129) (lf 4362543129)) (node (lf 1843297) (lf 1004423672578670604) (lf 1843297) (lf 1843297)) (node (lf 8658067569) (lf 7231970434992514236436) (lf 8658067569) (lf 8658067569))) (node (node (lf 12550627475) (lf 981890282822516800) (lf 12550627475) (lf 12550627475)) (node (lf 96718788228421268288241712) (lf 1008901985317683246) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 2040037) (lf 972882535221231672) (lf 2040037) (lf 2040037)) (node (lf 3162407) (lf 8707836073776157229098) (lf 3162407) (lf 3162407))) (node (node (lf 6509830161) (lf 1116971880478343184) (lf 6509830161) (lf 6509830161)) (node (lf 15772246155) (lf 119858445107246) (lf 15772246155) (lf 15772246155)) (node (lf 1990771) (lf 6936642379230459625480) (lf 1990771) (lf 1990771)) (node (lf 3490135) (lf 7969840214434912895026) (lf 3490135) (lf 3490135)))))) (node (node (node (node (node (lf 90117) (lf 3359067) (lf 8707746006181656166450) (lf 90117)) (node (lf 12953329809) (lf 6862891436130552741904) (lf 12953329809) (lf 12953329809)) (node (lf 13624713357) (lf 8265105211006091182126) (lf 13624713357) (lf 13624713357)) (node (lf 16577896691) (lf 9002677715489687502856) (lf 16577896691) (lf 16577896691))) (node (node (lf 2885787659) (lf 734172510832263184) (lf 9003074066341757288518) (lf 2885787659)) (node (lf 62126769446929) (lf 8855446040869469945872) (lf 62126769446929) (lf 62126769446929)) (node (lf 9076798002144061571222) (lf 9150666030031676768320) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16980599027) (lf 972854491231944716) (lf 16980599027) (lf 16980599027))) (node (node (lf 87970662170764) (lf 100066833752118) (lf 87970662170764) (lf 87970662170764)) (node (lf 106115288719529) (lf 1080981565829988376) (lf 106115288719529) (lf 106115288719529)) (node (lf 106390194929471084095537184) (lf 860285395295158292) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 8658034753) (lf 8117414150532183326740) (lf 8658034753) (lf 8658034753))) (node (node (lf 8043618171440365453450) (lf 1116999922857476160) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 141300197728441) (lf 927841590071377974) (lf 141300197728441) (lf 141300197728441)) (node (lf 1974441) (lf 882808887433527356) (lf 1974441) (lf 1974441)) (node (lf 3309867) (lf 891810587452260400) (lf 3309867) (lf 3309867)))) (node (node (node (lf 1597579) (lf 3539297) (lf 9002857885863061717048) (lf 1597579)) (node (lf 100617059360903) (lf 963862688898400272) (lf 100617059360903) (lf 100617059360903)) (node (lf 61028331806791) (lf 9150512902146787754038) (lf 61028331806791) (lf 61028331806791)) (node (lf 139104933028069) (lf 6936777487219280986120) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 15944059559941) (lf 89620666875928) (lf 15944059559941) (lf 15944059559941)) (node (lf 3825623061) (lf 100066832859160) (lf 3825623061) (lf 3825623061)) (node (lf 51133398278219) (lf 131955757547606) (lf 51133398278219) (lf 51133398278219)) (node (lf 114852675792889672658419772) (lf 7969876222341210996748) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 1220629) (lf 138549740724348) (lf 1220629) (lf 1220629)) (node (lf 94905178124558541550665770) (lf 7084333436405832597532) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1876163) (lf 860285396503117862) (lf 1876163) (lf 1876163)) (node (lf 3187075) (lf 8707836061681529323540) (lf 3187075) (lf 3187075))) (node (node (lf 88521223348365) (lf 15033720928) (lf 88521223348365) (lf 88521223348365)) (node (lf 178127595151426) (lf 1008911880922333248) (lf 178127595151426) (lf 178127595151426)) (node (lf 1941613) (lf 1062957277017636932) (lf 1941613) (lf 1941613)) (node (lf 3440955) (lf 1098979471933243440) (lf 3440955) (lf 3440955)))) (node (node (node (lf 10000343173) (lf 3482023) (lf 8707809059874974351416) (lf 10000343173)) (node (lf 12550791339) (lf 8264961079325340647440) (lf 12550791339) (lf 12550791339)) (node (lf 1513262256791076880) (lf 9150449853951027707962) (lf 1513262256791076880) (lf 1513262256791076880)) (node (lf 16712130743) (lf 7453331357280361742344) (lf 16712130743) (lf 16712130743))) (node (node (lf 10537246853) (lf 123156241842200) (lf 10537246853) (lf 10537246853)) (node (lf 11363716799950966112276) (lf 1008901980485435416) (lf 11363716799950966112276) (lf 11363716799950966112276)) (node (lf 1810525) (lf 9150666042126304673878) (lf 1810525) (lf 1810525)) (node (lf 9445872513899808129212) (lf 846758097833033748) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 3691175943) (lf 963877534855512118) (lf 3691175943) (lf 3691175943)) (node (lf 8389107771) (lf 8265006121918684200988) (lf 8389107771) (lf 8389107771)) (node (lf 7852564549) (lf 107764957872176) (lf 7852564549) (lf 7852564549)) (node (lf 3375377) (lf 882796791798988838) (lf 3375377) (lf 3375377))) (node (node (lf 778267) (lf 1080983768276009050) (lf 778267) (lf 778267)) (node (lf 14430036103) (lf 1008923975550238806) (lf 14430036103) (lf 14430036103)) (node (lf 16980484325) (lf 122609640030288) (lf 16980484325) (lf 16980484325)) (node (lf 3342661) (lf 1062958370958917680) (lf 3342661) (lf 3342661)))) (node (node (node (lf 11208417415) (lf 3441021) (lf 9002983988851651575868) (lf 11208417415)) (node (lf 26941189349415) (lf 113259361976336) (lf 26941189349415) (lf 26941189349415)) (node (lf 8929206034056095482002) (lf 8855365002464456196160) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 136905775325369) (lf 8117540244724680163336) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 7600842263877932630150) (lf 927848736091652124) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 9076653869361651925158) (lf 963875879145439256) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 16980353181) (lf 1004421473286946824) (lf 16980353181) (lf 16980353181)) (node (lf 2056431) (lf 9002812830075578630164) (lf 2056431) (lf 2056431))) (node (node (lf 84628054252200188107194376) (lf 1008908582051905594) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 1135012671898730652) (lf 8265123215508996046876) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 16040911015) (lf 972882534818578482) (lf 16040911015) (lf 16040911015)) (node (lf 3408159) (lf 801734197529428010) (lf 3408159) (lf 3408159))) (node (node (lf 1826959) (lf 702640708586242064) (lf 1826959) (lf 1826959)) (node (lf 58829979639883) (lf 102266258800686) (lf 58829979639883) (lf 58829979639883)) (node (lf 8855513644349823500462) (lf 5460866824533992112136) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 3178833) (lf 1098997064119550000) (lf 3178833) (lf 3178833))))) (node (node (node (node (lf 9518817189505810874372) (lf 3178845) (lf 972875381953134642) (lf 9518817189505810874372)) (node (lf 1368227) (lf 7895909104260166680592) (lf 1368227) (lf 1368227)) (node (lf 15906611397) (lf 8855446057362144362542) (lf 15906611397) (lf 15906611397)) (node (lf 16577880275) (lf 6789167505832317108232) (lf 16577880275) (lf 16577880275))) (node (node (lf 9597722763) (lf 837759150552727568) (lf 990910671452045392) (lf 9597722763)) (node (lf 3959840787) (lf 9298239956233342550032) (lf 3959840787) (lf 3959840787)) (node (lf 66526963769431) (lf 119860592590926) (lf 66526963769431) (lf 66526963769431)) (node (lf 16846315739) (lf 6789203536828359393292) (lf 16846315739) (lf 16846315739))) (node (node (lf 5570207763) (lf 113260973285454) (lf 5570207763) (lf 5570207763)) (node (lf 105565532897448) (lf 1117015860944044056) (lf 105565532897448) (lf 105565532897448)) (node (lf 1013431976714764448) (lf 1004406080929234964) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 17249050873) (lf 7969876226739257507860) (lf 17249050873) (lf 17249050873))) (node (node (lf 51129237020685) (lf 981897979403911246) (lf 51129237020685) (lf 51129237020685)) (node (lf 9445602264933595545760) (lf 1080963977402253366) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 7315742763) (lf 122608163618876) (lf 7315742763) (lf 7315742763)) (node (lf 3506479) (lf 972875381952888880) (lf 3506479) (lf 3506479)))) (node (node (node (lf 1089541) (lf 3309923) (lf 8707746009480191049784) (lf 1089541)) (node (lf 8486322021408760414342) (lf 1134999474738790416) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 113813078204559) (lf 131953610063926) (lf 113813078204559) (lf 113813078204559)) (node (lf 136355885498596) (lf 9002812823478508863496) (lf 136355885498596) (lf 136355885498596))) (node (node (lf 1206980094371930116) (lf 100066497314840) (lf 1206980094371930116) (lf 1206980094371930116)) (node (lf 7852236851) (lf 1376280) (lf 7852236851) (lf 7852236851)) (node (lf 104576584825608357357961242) (lf 131956025983066) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 139105067245805) (lf 1062926485121794060) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 1946329093) (lf 13087653934) (lf 1946329093) (lf 1946329093)) (node (lf 103916399648923) (lf 8264925057125391384604) (lf 103916399648923) (lf 103916399648923)) (node (lf 1892547) (lf 1004423674323501094) (lf 1892547) (lf 1892547)) (node (lf 3285391) (lf 828753594659766310) (lf 3285391) (lf 3285391))) (node (node (lf 103914386137229) (lf 16107724912) (lf 103914386137229) (lf 103914386137229)) (node (lf 1876165) (lf 13825802318) (lf 1876165) (lf 1876165)) (node (lf 1639378441600868458) (lf 1099000917779185732) (lf 1639378441600868458) (lf 1639378441600868458)) (node (lf 3375425) (lf 103359462211632) (lf 3375425) (lf 3375425)))) (node (node (node (lf 882786900221427845) (lf 3252619) (lf 9003002001051137835064) (lf 882786900221427845)) (node (lf 15772115115) (lf 7084387473004291375120) (lf 15772115115) (lf 15772115115)) (node (lf 12470512453668972421186) (lf 123157785346106) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 16577781943) (lf 8117414143935113560072) (lf 16577781943) (lf 16577781943))) (node (node (lf 3154255887) (lf 136350381572120) (lf 3154255887) (lf 3154255887)) (node (lf 65424633159703) (lf 864791188308672536) (lf 65424633159703) (lf 65424633159703)) (node (lf 68725987057693) (lf 9298239996915272777818) (lf 68725987057693) (lf 68725987057693)) (node (lf 1056863) (lf 81369229557780) (lf 1056863) (lf 1056863))) (node (node (lf 12282159239) (lf 1080963977066709046) (lf 12282159239) (lf 12282159239)) (node (lf 68723839311901) (lf 113260167282716) (lf 68723839311901) (lf 68723839311901)) (node (lf 2007269) (lf 122610311200816) (lf 2007269) (lf 2007269)) (node (lf 3522833) (lf 972868784883367974) (lf 3522833) (lf 3522833))) (node (node (lf 1319063) (lf 1080987066810892384) (lf 1319063) (lf 1319063)) (node (lf 14564253893) (lf 1135030262674980960) (lf 14564253893) (lf 14564253893)) (node (lf 7584211023) (lf 122610311200848) (lf 7584211023) (lf 7584211023)) (node (lf 3260743) (lf 1062960569982206000) (lf 3260743) (lf 3260743)))) (node (node (node (lf 13745036271623) (lf 3383707) (lf 8707755023276515573828) (lf 13745036271623)) (node (lf 96218744414351) (lf 119856431841296) (lf 96218744414351) (lf 96218744414351)) (node (lf 48934106488855) (lf 119859653066816) (lf 48934106488855) (lf 48934106488855)) (node (lf 16712114393) (lf 666609713886167052) (lf 16712114393) (lf 16712114393))) (node (node (lf 26939175854089) (lf 963877533110681628) (lf 26939175854089) (lf 26939175854089)) (node (lf 1515577) (lf 1135012667535654936) (lf 1515577) (lf 1515577)) (node (lf 778331) (lf 105012756086796) (lf 778331) (lf 778331)) (node (lf 2023647) (lf 7453313349478921994260) (lf 2023647) (lf 2023647))) (node (node (lf 6107144219) (lf 1116994973108994106) (lf 6107144219) (lf 6107144219)) (node (lf 516143) (lf 9298239962830412316700) (lf 516143) (lf 516143)) (node (lf 1974503) (lf 1004406083345154104) (lf 1974503) (lf 1974503)) (node (lf 3522847) (lf 9002857878166480322602) (lf 3522847) (lf 3522847))) (node (node (lf 2214830097) (lf 837748699420622864) (lf 2214830097) (lf 2214830097)) (node (lf 12175328513094792527882) (lf 105564793733166) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 13577380161132323242064) (lf 7231754255613330292744) (lf 13577380161132323242064) (lf 13577380161132323242064)) (node (lf 3342673) (lf 7231952437086679138354) (lf 3342673) (lf 3342673))))) (node (node (node (node (lf 1335429) (lf 3342685) (lf 9002983983354093436978) (lf 1335429)) (node (lf 1368103) (lf 9150287701274697891856) (lf 1368103) (lf 1368103)) (node (lf 129757137682628) (lf 9298239972726016966702) (lf 129757137682628) (lf 129757137682628)) (node (lf 16309182643) (lf 846751500763267080) (lf 16309182643) (lf 16309182643))) (node (node (lf 11476787339) (lf 10939924496) (lf 1098999263142838352) (lf 11476787339)) (node (lf 133602945163411) (lf 837755296490422296) (lf 133602945163411) (lf 133602945163411)) (node (lf 1549291054346977304) (lf 138552290541646) (lf 1549291054346977304) (lf 1549291054346977304)) (node (lf 16846119099) (lf 7231952416195958210572) (lf 16846119099) (lf 16846119099))) (node (node (lf 12013707411) (lf 117659019796566) (lf 12013707411) (lf 12013707411)) (node (lf 1116998273120780456) (lf 783718704608559132) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 843877) (lf 1004411578487455764) (lf 843877) (lf 843877)) (node (lf 17249018097) (lf 9002902902068126203924) (lf 17249018097) (lf 17249018097))) (node (node (lf 85837127537679366701088780) (lf 1080977173353726030) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 581699) (lf 12483625018) (lf 581699) (lf 581699)) (node (lf 15906726091) (lf 1099000917242314812) (lf 15906726091) (lf 15906726091)) (node (lf 3424565) (lf 882806686598234160) (lf 3424565) (lf 3424565)))) (node (node (node (lf 4630585349) (lf 3244397) (lf 8707755016679445807160) (lf 4630585349)) (node (lf 12416524425) (lf 7895990169053459496976) (lf 12416524425) (lf 12416524425)) (node (lf 1071978770998050958) (lf 8265123229802647207990) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 8121147479) (lf 7453313342881852227592) (lf 8121147479) (lf 8121147479))) (node (node (lf 10537246859) (lf 105564055535640) (lf 10537246859) (lf 10537246859)) (node (lf 499769) (lf 131952670539800) (lf 499769) (lf 499769)) (node (lf 121510733439131) (lf 136354475212896) (lf 121510733439131) (lf 121510733439131)) (node (lf 141304224719069) (lf 7231871355800711905300) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 10000416900) (lf 878304194132918326) (lf 10000416900) (lf 10000416900)) (node (lf 9224227824150620029082) (lf 100066027552796) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1925283) (lf 882798991828877354) (lf 1925283) (lf 1925283)) (node (lf 3227913) (lf 1098969576328527910) (lf 3227913) (lf 3227913))) (node (node (lf 8117288054694580748428) (lf 16912769148) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 12027664488512300269574) (lf 1117005968560816206) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 16175177963) (lf 1004423676470984774) (lf 16175177963) (lf 16175177963)) (node (lf 3506497) (lf 1098981670956531760) (lf 3506497) (lf 3506497)))) (node (node (node (lf 2617434119) (lf 3449251) (lf 9002893916859104002108) (lf 2617434119)) (node (lf 15906201741) (lf 9150422809263519252496) (lf 15906201741) (lf 15906201741)) (node (lf 133605361377491) (lf 8855401027962940342330) (lf 133605361377491) (lf 133605361377491)) (node (lf 13872528070710259515448) (lf 7969876220142187741192) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 9731956871) (lf 92369916755996) (lf 9731956871) (lf 9731956871)) (node (lf 101717107957927) (lf 1080963973643681816) (lf 101717107957927) (lf 101717107957927)) (node (lf 15101305051) (lf 860264503768612872) (lf 15101305051) (lf 15101305051)) (node (lf 974943) (lf 1098959680723877908) (lf 974943) (lf 974943))) (node (node (lf 48929945329673) (lf 1135014320695902262) (lf 48929945329673) (lf 48929945329673)) (node (lf 139101174472891) (lf 117658213859356) (lf 139101174472891) (lf 139101174472891)) (node (lf 16443547845) (lf 1004403883919212594) (lf 16443547845) (lf 16443547845)) (node (lf 3490073) (lf 828755793683021866) (lf 3490073) (lf 3490073))) (node (node (lf 1269911) (lf 1135030262339436640) (lf 1269911) (lf 1269911)) (node (lf 14564253833) (lf 7084369475098456277038) (lf 14564253833) (lf 14564253833)) (node (lf 16175194343) (lf 972892981051457618) (lf 16175194343) (lf 16175194343)) (node (lf 3195211) (lf 120952453726256) (lf 3195211) (lf 3195211)))) (node (node (node (lf 1188963496369373188) (lf 3506559) (lf 972885277557784644) (lf 1188963496369373188)) (node (lf 855780147877691534) (lf 138548129792016) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 103366625961301253300994070) (lf 138551351017536) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 141303956054201) (lf 7969660049559096819724) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 44533509398537) (lf 1008913529384468508) (lf 44533509398537) (lf 44533509398537)) (node (lf 35737953558553) (lf 1117005965339246616) (lf 35737953558553) (lf 35737953558553)) (node (lf 1827035) (lf 882782499154460684) (lf 1827035) (lf 1827035)) (node (lf 9445859000902036996286) (lf 8117396136133673811988) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 10537361547) (lf 927847087293972544) (lf 10537361547) (lf 10537361547)) (node (lf 1564847) (lf 864786797241565230) (lf 1564847) (lf 1564847)) (node (lf 16712081637) (lf 122607895183416) (lf 16712081637) (lf 16712081637)) (node (lf 3260709) (lf 909820588586516522) (lf 3260709) (lf 3260709))) (node (node (lf 4362346521) (lf 963849490866044944) (lf 4362346521) (lf 4362346521)) (node (lf 15772278987) (lf 9298023799943902789678) (lf 15772278987) (lf 15772278987)) (node (lf 16175194349) (lf 666607514862911496) (lf 16175194349) (lf 16175194349)) (node (lf 3293523) (lf 9002839868166017318962) (lf 3293523) (lf 3293523))))) (node (node (node (node (lf 1335431) (lf 3440993) (lf 846777890384609336) (lf 1335431)) (node (lf 1324114369164140550) (lf 837761899331797008) (lf 1324114369164140550) (lf 1324114369164140550)) (node (lf 1062970471896088716) (lf 8265006136212335362102) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 8389599349) (lf 990866690986606600) (lf 8389599349) (lf 8389599349))) (node (node (lf 13624500363) (lf 1080953530431176720) (lf 9003074076237361938520) (lf 13624500363)) (node (lf 1089971177395601554) (lf 1008892084880637976) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 16711885015) (lf 9150666037728258162766) (lf 16711885015) (lf 16711885015)) (node (lf 68727329366109) (lf 9002839847275296391180) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 12013756563) (lf 123156577935456) (lf 12013756563) (lf 12013756563)) (node (lf 32439015923739) (lf 1008898685977493532) (lf 32439015923739) (lf 32439015923739)) (node (lf 13060808272824844976194) (lf 972882532805312532) (lf 13060808272824844976194) (lf 13060808272824844976194)) (node (lf 17248952513) (lf 990873288056635412) (lf 17248952513) (lf 17248952513))) (node (node (lf 86322065875085) (lf 14362632278) (lf 86322065875085) (lf 86322065875085)) (node (lf 1630403) (lf 1135009371954053178) (lf 1630403) (lf 1630403)) (node (lf 16846250187) (lf 107758515519556) (lf 16846250187) (lf 16846250187)) (node (lf 3522871) (lf 945857082320945200) (lf 3522871) (lf 3522871)))) (node (node (node (lf 172037) (lf 3285391) (lf 972878680488017976) (lf 172037)) (node (lf 58827831894059) (lf 9297942718657935556624) (lf 58827831894059) (lf 58827831894059)) (node (lf 53331750412305) (lf 9298239977124063477814) (lf 53331750412305) (lf 53331750412305)) (node (lf 113038991888536552793096246) (lf 8117396129536604045320) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 9731940485) (lf 1597464) (lf 9731940485) (lf 9731940485)) (node (lf 499733) (lf 837765192095219736) (lf 499733) (lf 499733)) (node (lf 8191345281055680184474) (lf 8265123247394833252438) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 139104664395965) (lf 6936741465019331723284) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 1677910035) (lf 927848737836482614) (lf 1677910035) (lf 1677910035)) (node (lf 4362575931) (lf 9150422815860589019164) (lf 4362575931) (lf 4362575931)) (node (lf 1876069) (lf 1099000916034355242) (lf 1876069) (lf 1876069)) (node (lf 3195149) (lf 7231952430489609371686) (lf 3195149) (lf 3195149))) (node (node (lf 8117414157133615890572) (lf 1080981569252753494) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 14430101703) (lf 15033761888) (lf 14430101703) (lf 14430101703)) (node (lf 16175177957) (lf 972888583004946506) (lf 16175177957) (lf 16175177957)) (node (lf 3195205) (lf 1062957271447273520) (lf 3195205) (lf 3195205)))) (node (node (node (lf 10134560903) (lf 3219847) (lf 990895278289190972) (lf 10134560903)) (node (lf 15839084684) (lf 8265006115321614434320) (lf 15839084684) (lf 15839084684)) (node (lf 1089990970954113218) (lf 9298239979323086733370) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 13872528070710125068344) (lf 972852292208951304) (lf 13872528070710125068344) (lf 13872528070710125068344))) (node (node (lf 13892706443) (lf 837759151358033948) (lf 13892706443) (lf 13892706443)) (node (lf 135802102669479) (lf 1080966172666970136) (lf 135802102669479) (lf 135802102669479)) (node (lf 14832853149) (lf 1004406080123928584) (lf 14832853149) (lf 14832853149)) (node (lf 2105583) (lf 7305712375291212873748) (lf 2105583) (lf 2105583))) (node (node (lf 84628054144109948558278664) (lf 12483584058) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 12953559197) (lf 136349911810076) (lf 12953559197) (lf 12953559197)) (node (lf 1958119) (lf 1004410480989077554) (lf 1958119) (lf 1958119)) (node (lf 3440925) (lf 972870983906361386) (lf 3440925) (lf 3440925))) (node (node (lf 1237135) (lf 1135039058432458864) (lf 1237135) (lf 1237135)) (node (lf 1613961) (lf 8855256906177794457646) (lf 1613961) (lf 1613961)) (node (lf 16040943791) (lf 1098997069152944216) (lf 16040943791) (lf 16040943791)) (node (lf 3359055) (lf 1062964968028782640) (lf 3359055) (lf 3359055)))) (node (node (node (lf 9731907717) (lf 113260637044803) (lf 9002983993249698086980) (lf 9731907717)) (node (lf 8781505959233624260750) (lf 9298122862643030704144) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 119311441748119) (lf 9150548936441364922432) (lf 119311441748119) (lf 119311441748119)) (node (lf 8389615731) (lf 846753699786522636) (lf 8389615731) (lf 8389615731))) (node (node (lf 88520417976457) (lf 1116999920441557020) (lf 88520417976457) (lf 88520417976457)) (node (lf 8120705081) (lf 16107044888) (lf 8120705081) (lf 8120705081)) (node (lf 53332555800657) (lf 1099000914021089292) (lf 53332555800657) (lf 53332555800657)) (node (lf 8658067553) (lf 7453331363877431509012) (lf 8658067553) (lf 8658067553))) (node (node (lf 14698111123) (lf 1008911880586788928) (lf 14698111123) (lf 14698111123)) (node (lf 96718788228421268288241696) (lf 1080959579355742254) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 16711983273) (lf 1004421476508172344) (lf 16711983273) (lf 16711983273)) (node (lf 3211559) (lf 9002983978956046925866) (lf 3211559) (lf 3211559))) (node (node (lf 6510092321) (lf 1134986279256260624) (lf 6510092321) (lf 6510092321)) (node (lf 129207314800843) (lf 123156980039726) (lf 129207314800843) (lf 129207314800843)) (node (lf 7852679251) (lf 7231790284410349322248) (lf 7852679251) (lf 7852679251)) (node (lf 3178841) (lf 9002857882564526833714) (lf 3178841) (lf 3178841)))))) (node (node (node (node (node (lf 155653) (lf 3391835) (lf 9002893911361545863218) (lf 155653)) (node (lf 15100813457) (lf 7084252365015470014480) (lf 15100813457) (lf 15100813457)) (node (lf 15906611403) (lf 8855401021365870575662) (lf 15906611403) (lf 15906611403)) (node (lf 16846332147) (lf 6789149491433807593480) (lf 16846332147) (lf 16846332147))) (node (node (lf 5033271307) (lf 92369916657680) (lf 1062960569982255178) (lf 5033271307)) (node (lf 1369129474381430800) (lf 9150593946049359642640) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 9076798002144061472918) (lf 9298239982621621616704) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 16980599019) (lf 990868890009862156) (lf 16980599019) (lf 16980599019))) (node (node (lf 87970662170760) (lf 102265857007674) (lf 87970662170760) (lf 87970662170760)) (node (lf 136902151184567) (lf 1008926169741606936) (lf 136902151184567) (lf 136902151184567)) (node (lf 106390194929471084095471648) (lf 1004400583371014164) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 8657969249) (lf 8707709960891962720276) (lf 8657969249) (lf 8657969249))) (node (node (lf 1286173) (lf 1135012670153392192) (lf 1286173) (lf 1286173)) (node (lf 141300197695649) (lf 12215189558) (lf 141300197695649) (lf 141300197695649)) (node (lf 2039977) (lf 1004410481660166204) (lf 2039977) (lf 2039977)) (node (lf 3326251) (lf 909824986230177840) (lf 3326251) (lf 3326251)))) (node (node (node (lf 1335443) (lf 3162467) (lf 7305793459875714990136) (lf 1335443)) (node (lf 6715398561535624495238) (lf 1008898685172187152) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 43435743043599) (lf 117659958689846) (lf 43435743043599) (lf 43435743043599)) (node (lf 1135043461982863588) (lf 7231925392399170682888) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 1206973497100812292) (lf 107212852920344) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 7852204083) (lf 102265856147480) (lf 7852204083) (lf 7852204083)) (node (lf 67626206978131) (lf 136353804124246) (lf 67626206978131) (lf 67626206978131)) (node (lf 114852675792889672658288700) (lf 9002893890470824935436) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 1946329107) (lf 138551552704636) (lf 1946329107) (lf 1946329107)) (node (lf 94905178124558541550665754) (lf 95667980976156) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1876131) (lf 860288695038050342) (lf 1876131) (lf 1876131)) (node (lf 3219847) (lf 9002983966861419020308) (lf 3219847) (lf 3219847))) (node (node (lf 103914654638229) (lf 15033983072) (lf 103914654638229) (lf 103914654638229)) (node (lf 178125514752004) (lf 1080969474960392256) (lf 178125514752004) (lf 178125514752004)) (node (lf 68727060930667) (lf 1062957271447494724) (lf 68727060930667) (lf 68727060930667)) (node (lf 3506491) (lf 882808885621522480) (lf 3506491) (lf 3506491)))) (node (node (node (lf 10000375941) (lf 3506545) (lf 8707836081472738623544) (lf 10000375941)) (node (lf 11745452171) (lf 8855256889685120040976) (lf 11745452171) (lf 11745452171)) (node (lf 1513271052884099088) (lf 8265069188806141919290) (lf 1513271052884099088) (lf 1513271052884099088)) (node (lf 16577880279) (lf 846751502105542664) (lf 16577880279) (lf 16577880279))) (node (node (lf 1155205) (lf 123158389325848) (lf 1155205) (lf 1155205)) (node (lf 1499191) (lf 1080959575597105176) (lf 1499191) (lf 1499191)) (node (lf 68725987057755) (lf 9298239994716249522262) (lf 68725987057755) (lf 68725987057755)) (node (lf 9335178535360133824700) (lf 882786895388868628) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 5838921751) (lf 981891933365026870) (lf 5838921751) (lf 5838921751)) (node (lf 68723570860061) (lf 8855301932278463594524) (lf 68723570860061) (lf 68723570860061)) (node (lf 958565) (lf 107758515421232) (lf 958565) (lf 958565)) (node (lf 3408145) (lf 7969876236634862157862) (lf 3408145) (lf 3408145))) (node (node (lf 778263) (lf 1117012567442522202) (lf 778263) (lf 778263)) (node (lf 127008023109831) (lf 1135024765116842070) (lf 127008023109831) (lf 127008023109831)) (node (lf 1941733) (lf 118760074313808) (lf 1941733) (lf 1941733)) (node (lf 3162439) (lf 1098987168514752560) (lf 3162439) (lf 3162439)))) (node (node (node (lf 13356032135) (lf 3506557) (lf 891820483728162884) (lf 13356032135)) (node (lf 26941189316623) (lf 9150512881256066826256) (lf 26941189316623) (lf 26941189316623)) (node (lf 1761367) (lf 9150512907644345892928) (lf 1761367) (lf 1761367)) (node (lf 17249018101) (lf 8707836055084459556872) (lf 17249018101) (lf 17249018101))) (node (node (lf 1187857) (lf 10940022812) (lf 1187857) (lf 1187857)) (node (lf 9076653869361651925142) (lf 1008911876090232856) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1135030266232520860) (lf 1004423672310235144) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 2056415) (lf 6936804515414115024916) (lf 2056415) (lf 2056415))) (node (node (lf 1269787) (lf 1008913531397734458) (lf 1269787) (lf 1269787)) (node (lf 532543) (lf 8855419025868775440412) (lf 532543) (lf 532543)) (node (lf 16577781927) (lf 1004421476105519154) (lf 16577781927) (lf 16577781927)) (node (lf 3440927) (lf 7231952432688632627242) (lf 3440927) (lf 3440927))) (node (node (lf 8191210140627507527822) (lf 92368640606224) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 50033081278475) (lf 8264979110216524578862) (lf 50033081278475) (lf 50033081278475)) (node (lf 1974385) (lf 6567671468958578475016) (lf 1974385) (lf 1974385)) (node (lf 3211601) (lf 1062970465587003440) (lf 3211601) (lf 3211601))))) (node (node (node (node (lf 1106053) (lf 3244381) (lf 990889780731052082) (lf 1106053)) (node (lf 1400995) (lf 8043483056850111528976) (lf 1400995) (lf 1400995)) (node (lf 14832672909) (lf 9150593962542034059310) (lf 14832672909) (lf 14832672909)) (node (lf 16577880243) (lf 7969759126551875895304) (lf 16577880243) (lf 16577880243))) (node (node (lf 10403029131) (lf 864780748316999696) (lf 1062968266563715152) (lf 10403029131)) (node (lf 7718002739) (lf 9298275985030361579536) (lf 7718002739) (lf 7718002739)) (node (lf 53332287348761) (lf 123159127523406) (lf 53332287348761) (lf 53332287348761)) (node (lf 16846315707) (lf 7231925394598193938444) (lf 16846315707) (lf 16846315707))) (node (node (lf 5570453523) (lf 113262785265742) (lf 5570453523) (lf 5570453523)) (node (lf 1116998273120780456) (lf 1135030259721961496) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 9445746397716005191840) (lf 882810540257738772) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 17249050865) (lf 8707745989688981749780) (lf 17249050865) (lf 17249050865))) (node (node (lf 51131384569877) (lf 1008919577168183374) (lf 51131384569877) (lf 51131384569877)) (node (lf 1153027620231151776) (lf 1116992774421282870) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 7181262891) (lf 1004418178241675324) (lf 7181262891) (lf 7181262891)) (node (lf 3244337) (lf 1062947375842476080) (lf 3244337) (lf 3244337)))) (node (node (node (lf 872488965) (lf 3342691) (lf 9002893914660080746552) (lf 872488965)) (node (lf 8486322024707295297670) (lf 6715398548333900709904) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 131405532717199) (lf 136351656640566) (lf 131405532717199) (lf 131405532717199)) (node (lf 138554908754148) (lf 6936804508817045258248) (lf 138554908754148) (lf 138554908754148))) (node (node (lf 86321394720907) (lf 107214597963800) (lf 86321394720907) (lf 86321394720907)) (node (lf 417813) (lf 117659019165720) (lf 417813) (lf 417813)) (node (lf 104576584825608357357895706) (lf 136354072559706) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 139105067245789) (lf 1098955282677628940) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 85771907383428) (lf 1008913530592428078) (lf 85771907383428) (lf 85771907383428)) (node (lf 138001394393267) (lf 8855220867485170778140) (lf 138001394393267) (lf 138001394393267)) (node (lf 1892515) (lf 1098983323579875366) (lf 1892515) (lf 1892515)) (node (lf 3293443) (lf 846767993437683750) (lf 3293443) (lf 3293443))) (node (node (lf 121506572181645) (lf 16644333688) (lf 121506572181645) (lf 121506572181645)) (node (lf 1613957) (lf 981897979739455566) (lf 1613957) (lf 1613957)) (node (lf 1639378441399517284) (lf 108858027147334) (lf 1639378441399517284) (lf 1639378441399517284)) (node (lf 3408193) (lf 972880879511109680) (lf 3408193) (lf 3408193)))) (node (node (node (lf 1105927) (lf 3277175) (lf 9003074058645175894072) (lf 1105927)) (node (lf 8633913991695749628042) (lf 102264245534736) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 12470404365078690807826) (lf 131953878499386) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 16577650871) (lf 8707709954294892953608) (lf 16577650871) (lf 16577650871))) (node (node (lf 5301739535) (lf 136352529055768) (lf 5301739535) (lf 5301739535)) (node (lf 93694038668630720082395158) (lf 927841584031383576) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1567320846489067610) (lf 9150666047623862812768) (lf 1567320846489067610) (lf 1567320846489067610)) (node (lf 1056831) (lf 972858889278455828) (lf 1056831) (lf 1056831))) (node (node (lf 14429642887) (lf 1080971125167358006) (lf 14429642887) (lf 14429642887)) (node (lf 8389107741) (lf 7896134290838605381660) (lf 8389107741) (lf 8389107741)) (node (lf 1876165) (lf 134153237332016) (lf 1876165) (lf 1876165)) (node (lf 3375385) (lf 1062940778772955174) (lf 3375385) (lf 3375385))) (node (node (lf 1319055) (lf 1080987068958376032) (lf 1319055) (lf 1319055)) (node (lf 1630405) (lf 1117024660258488432) (lf 1630405) (lf 1630405)) (node (lf 7584210991) (lf 129749620613200) (lf 7584210991) (lf 7584210991)) (node (lf 3293511) (lf 1098989367538040880) (lf 3293511) (lf 3293511)))) (node (node (node (lf 13745036271621) (lf 3408255) (lf 9002902928456405270596) (lf 13745036271621)) (node (lf 131403384971431) (lf 123154966773776) (lf 131403384971431) (lf 131403384971431)) (node (lf 65426781003847) (lf 123158187999296) (lf 65426781003847) (lf 65426781003847)) (node (lf 16712114361) (lf 6789068428839538032652) (lf 16712114361) (lf 16712114361))) (node (node (lf 26939175837705) (lf 981874339434151964) (lf 26939175837705) (lf 26939175837705)) (node (lf 4362543159) (lf 13825064984) (lf 4362543159) (lf 4362543159)) (node (lf 778327) (lf 1004403881369075724) (lf 778327) (lf 778327)) (node (lf 2023615) (lf 828743700665794580) (lf 2023615) (lf 2023615))) (node (node (lf 6107389979) (lf 1116999922454822970) (lf 6107389979) (lf 6107389979)) (node (lf 1581247) (lf 9298275991627431346204) (lf 1581247) (lf 1581247)) (node (lf 2040039) (lf 882810542673657912) (lf 2040039) (lf 2040039)) (node (lf 3178789) (lf 7453367404769078444074) (lf 3178789) (lf 3178789))) (node (node (lf 4362346525) (lf 864770297587499024) (lf 4362346525) (lf 4362346525)) (node (lf 12175328519691862294538) (lf 7896071250339426730030) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 13577380161132323242032) (lf 7969624018563054534664) (lf 13577380161132323242032) (lf 13577380161132323242032)) (node (lf 3162451) (lf 828760193340211250) (lf 3162451) (lf 3162451))))) (node (node (node (node (lf 1597573) (lf 3318163) (lf 9003001997752602951730) (lf 1597573)) (node (lf 56628003266567) (lf 9297861653864642740240) (lf 56628003266567) (lf 56628003266567)) (node (lf 120959836651660) (lf 9298276001523035996206) (lf 120959836651660) (lf 120959836651660)) (node (lf 9224480056519836713138) (lf 882780298319101960) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 13624270987) (lf 13087408144) (lf 1099008059235991632) (lf 13624270987)) (node (lf 133603213598867) (lf 864776894657298456) (lf 133603213598867) (lf 133603213598867)) (node (lf 1549304248486510616) (lf 8265123242996786741326) (lf 1549304248486510616) (lf 1549304248486510616)) (node (lf 9298289549712696230074) (lf 7305739392490930634764) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 14161191059) (lf 117660831776854) (lf 14161191059) (lf 14161191059)) (node (lf 136352328261800) (lf 864783497901375516) (lf 136352328261800) (lf 136352328261800)) (node (lf 876645) (lf 81370236452884) (lf 876645) (lf 876645)) (node (lf 17249018081) (lf 909808493958610964) (lf 17249018081) (lf 17249018081))) (node (node (lf 85837127663781805736280084) (lf 1117005970372755534) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 614467) (lf 963872586113663034) (lf 614467) (lf 614467)) (node (lf 15906726059) (lf 891820491177246788) (lf 15906726059) (lf 15906726059)) (node (lf 3359031) (lf 891813885987192880) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1409392645) (lf 3260781) (lf 9002902921859335503928) (lf 1409392645)) (node (lf 101166412513416) (lf 8264925050528321617936) (lf 101166412513416) (lf 101166412513416)) (node (lf 1071978770998018190) (lf 8855446061760190873654) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 8121147447) (lf 828737103596027912) (lf 8121147447) (lf 8121147447))) (node (node (lf 10537246859) (lf 107215269134360) (lf 10537246859) (lf 10537246859)) (node (lf 466965) (lf 136350717116440) (lf 466965) (lf 466965)) (node (lf 121510733373595) (lf 138553498501216) (lf 121510733373595) (lf 121510733373595)) (node (lf 141304224719037) (lf 7969741118750436147220) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 85771907383428) (lf 864791194952532022) (lf 85771907383428) (lf 85771907383428)) (node (lf 9224227824150619963546) (lf 7084387479601361141788) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1990851) (lf 93464864358442) (lf 1990851) (lf 1990851)) (node (lf 3293449) (lf 6936777503711955402790) (lf 3293449) (lf 3293449))) (node (node (lf 8117414157133615939732) (lf 16913031292) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 12027736546106338197510) (lf 1135020367070330958) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 16175177963) (lf 1098987168514957382) (lf 16175177963) (lf 16175177963)) (node (lf 3522881) (lf 107757508788272) (lf 3522881) (lf 3522881)))) (node (node (node (lf 4764917767) (lf 3506553) (lf 891816085681651772) (lf 4764917767)) (node (lf 15906349197) (lf 7600923328666862616592) (lf 15906349197) (lf 15906349197)) (node (lf 120410953375891) (lf 9150566947541339553850) (lf 120410953375891) (lf 120410953375891)) (node (lf 113643749955258445950812216) (lf 8117450172732132589576) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 11745239183) (lf 107213659275292) (lf 11745239183) (lf 11745239183)) (node (lf 101717107957911) (lf 1116992771199516696) (lf 101717107957911) (lf 101717107957911)) (node (lf 139103322218715) (lf 1004384089891045384) (lf 139103322218715) (lf 139103322218715)) (node (lf 115457138689183988937637950) (lf 6789203541226405904404) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 48932092846101) (lf 864793393975787578) (lf 48932092846101) (lf 48932092846101)) (node (lf 12685107357) (lf 119857237147676) (lf 12685107357) (lf 12685107357)) (node (lf 7986798663) (lf 1004406082942500914) (lf 7986798663) (lf 7986798663)) (node (lf 3244315) (lf 846770192460939306) (lf 3244315) (lf 3244315))) (node (node (lf 1269903) (lf 1135030264486920288) (lf 1269903) (lf 1269903)) (node (lf 1630345) (lf 100067235512366) (lf 1630345) (lf 1630345)) (node (lf 16175194319) (lf 1099000918718709842) (lf 16175194319) (lf 16175194319)) (node (lf 3244363) (lf 129749620490288) (lf 3244363) (lf 3244363)))) (node (node (node (lf 1188963496839159814) (lf 3539327) (lf 1062957271447371844) (lf 1188963496839159814)) (node (lf 1071961176664260774) (lf 8265105194513416765456) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 103367511432038939215151126) (lf 8043744292016778559552) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16711884985) (lf 747674507178983436) (lf 16711884985) (lf 16711884985))) (node (node (lf 82209907429036952849072140) (lf 1080953531236483100) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 66524816023607) (lf 14362001432) (lf 66524816023607) (lf 66524816023607)) (node (lf 1827031) (lf 76972189941772) (lf 1827031) (lf 1827031)) (node (lf 2105473) (lf 8707691946493453205524) (lf 2105473) (lf 2105473))) (node (node (lf 12550643867) (lf 12886237248) (lf 12550643867) (lf 12550643867)) (node (lf 1581121) (lf 11678318638) (lf 1581121) (lf 1581121)) (node (lf 1974501) (lf 1004418177973239864) (lf 1974501) (lf 1974501)) (node (lf 3309861) (lf 972870983906623530) (lf 3309861) (lf 3309861))) (node (node (lf 6509830169) (lf 1008885487810838544) (lf 6509830169) (lf 6509830169)) (node (lf 13893197963) (lf 113261375242286) (lf 13893197963) (lf 13893197963)) (node (lf 17248952557) (lf 6567707497755597504520) (lf 17248952557) (lf 17248952557)) (node (lf 3342675) (lf 7231970451485188653106) (lf 3342675) (lf 3342675))))) (node (node (node (node (lf 1597575) (lf 3473761) (lf 7969840217733447778360) (lf 1597575)) (node (lf 100617059377319) (lf 864783497096069136) (lf 100617059377319) (lf 100617059377319)) (node (lf 129757137633420) (lf 8855301946572114755638) (lf 129757137633420) (lf 129757137633420)) (node (lf 8121131109) (lf 1062924286098276360) (lf 8121131109) (lf 8121131109))) (node (node (lf 7453250302387237781643) (lf 1080971122617221136) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1089973376418857106) (lf 1080949679992307736) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 16711950553) (lf 9298239990318203011150) (lf 16711950553) (lf 16711950553)) (node (lf 68727329366077) (lf 846753701128798220) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 14161240211) (lf 123158389915744) (lf 14161240211) (lf 14161240211)) (node (lf 67623924949035) (lf 1080956280015552540) (lf 67623924949035) (lf 67623924949035)) (node (lf 1892581) (lf 1004421474092253204) (lf 1892581) (lf 1892581)) (node (lf 17248821441) (lf 1062930883168305172) (lf 17248821441) (lf 17248821441))) (node (node (lf 103914386186389) (lf 14362894422) (lf 103914386186389) (lf 103914386186389)) (node (lf 1663171) (lf 927847087629516864) (lf 1663171) (lf 1663171)) (node (lf 16846250155) (lf 1004421477313478724) (lf 16846250155) (lf 16846250155)) (node (lf 3277113) (lf 972878680487821360) (lf 3277113) (lf 3277113)))) (node (node (node (lf 4630683653) (lf 3375473) (lf 990893079265935416) (lf 4630683653)) (node (lf 1342130966965370923) (lf 7084369458605781860368) (lf 1342130966965370923) (lf 1342130966965370923)) (node (lf 62127843434513) (lf 7600923351756606799930) (lf 62127843434513) (lf 62127843434513)) (node (lf 16712130803) (lf 8707691939896383438856) (lf 16712130803) (lf 16712130803))) (node (node (lf 10537279629) (lf 117658683621400) (lf 10537279629) (lf 10537279629)) (node (lf 958525) (lf 864786790262095896) (lf 958525) (lf 958525)) (node (lf 9224371956933029675162) (lf 9150566962934502342742) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 139104127525053) (lf 9002776801278559600660) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 1677910023) (lf 12215148598) (lf 1677910023) (lf 1677910023)) (node (lf 35738222026781) (lf 9297996768450533867548) (lf 35738222026781) (lf 35738222026781)) (node (lf 7852630117) (lf 105015306240048) (lf 7852630117) (lf 7852630117)) (node (lf 3244301) (lf 7969822193439333613606) (lf 3244301) (lf 3244301))) (node (node (lf 270359) (lf 1135024766928781398) (lf 270359) (lf 270359)) (node (lf 15503843527) (lf 16107503728) (lf 15503843527) (lf 15503843527)) (node (lf 16980517101) (lf 1004423676739420234) (lf 16980517101) (lf 16980517101)) (node (lf 3227973) (lf 1098986069003108400) (lf 3227973) (lf 3227973)))) (node (node (node (lf 11208302727) (lf 3375485) (lf 1062952873400860732) (lf 11208302727)) (node (lf 129754989936780) (lf 8855301925681393827856) (lf 129754989936780) (lf 129754989936780)) (node (lf 981902380672499858) (lf 9298276008120105762874) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 16712130805) (lf 990866690986868744) (lf 16712130805) (lf 16712130805))) (node (node (lf 11745222791) (lf 878304192388087836) (lf 11745222791) (lf 11745222791)) (node (lf 100617327796375) (lf 1135009369000722456) (lf 100617327796375) (lf 100617327796375)) (node (lf 16980386013) (lf 882810539452432392) (lf 16980386013) (lf 16980386013)) (node (lf 2105567) (lf 801722102901522452) (lf 2105567) (lf 2105567))) (node (node (lf 84628054252200188107210772) (lf 13087752250) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 16980123837) (lf 138548935098396) (lf 16980123837) (lf 16980123837)) (node (lf 2023655) (lf 1004411580500721714) (lf 2023655) (lf 2023655)) (node (lf 3490077) (lf 1098971775351783466) (lf 3490077) (lf 3490077))) (node (node (lf 1564823) (lf 1135039060579942512) (lf 1564823) (lf 1564823)) (node (lf 1777801) (lf 9150404811357684154414) (lf 1777801) (lf 1777801)) (node (lf 16040911055) (lf 1099000919121363032) (lf 16040911055) (lf 16040911055)) (node (lf 3408207) (lf 1098993765584617520) (lf 3408207) (lf 3408207)))) (node (node (node (lf 11342520453) (lf 123156241842243) (lf 9003002007648207601732) (lf 11342520453)) (node (lf 35737416622097) (lf 8265123208911926280208) (lf 35737416622097) (lf 35737416622097)) (node (lf 135804116164807) (lf 8265123235300205346880) (lf 135804116164807) (lf 135804116164807)) (node (lf 8389615707) (lf 882782497342357516) (lf 8389615707) (lf 8389615707))) (node (node (lf 720655664502898824) (lf 1134996726765027356) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 8120639513) (lf 16643981336) (lf 8120639513) (lf 8120639513)) (node (lf 53332287299617) (lf 860278798225293332) (lf 53332287299617) (lf 53332287299617)) (node (lf 8658067521) (lf 846758099175309332) (lf 8658067521) (lf 8658067521))) (node (node (lf 12550627467) (lf 1080969474624847936) (lf 12550627467) (lf 12550627467)) (node (lf 96718788228421268288176160) (lf 1116988376374771758) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 1876137) (lf 1062972119954849848) (lf 1876137) (lf 1876137)) (node (lf 3309863) (lf 828760191729549360) (lf 3309863) (lf 3309863))) (node (node (lf 10805813393) (lf 756690508969115664) (lf 10805813393) (lf 10805813393)) (node (lf 8634058124478159274122) (lf 131953073193006) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 7986896979) (lf 666607517010395144) (lf 7986896979) (lf 7986896979)) (node (lf 3211609) (lf 882803388868755506) (lf 3211609) (lf 3211609)))))) (node (node (node (node (node (lf 90119) (lf 3490139) (lf 9002902918560800620594) (lf 90119)) (node (lf 15101075617) (lf 7600761199080276983824) (lf 15101075617) (lf 15101075617)) (node (lf 14832722061) (lf 9150548926545760272430) (lf 14832722061) (lf 14832722061)) (node (lf 16443662547) (lf 7969741112153366380552) (lf 16443662547) (lf 16443662547))) (node (node (lf 5033385995) (lf 878297594512916496) (lf 1098989367538090058) (lf 5033385995)) (node (lf 1466419) (lf 9298167898639304491024) (lf 1466419) (lf 1466419)) (node (lf 9076798001593970114710) (lf 9298276011418640646208) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16980599003) (lf 1062926485121531916) (lf 16980599003) (lf 16980599003))) (node (node (lf 87970662154376) (lf 107214867333178) (lf 87970662154376) (lf 87970662154376)) (node (lf 136901614297257) (lf 1135026961187029016) (lf 136901614297257) (lf 136901614297257)) (node (lf 106390194929471083827036192) (lf 860288693830090772) (lf 106390194929471083827036192) (lf 106390194929471083827036192)) (node (lf 8657969217) (lf 9002857866071852417044) (lf 8657969217) (lf 8657969217))) (node (node (lf 51129237069837) (lf 13825761358) (lf 51129237069837) (lf 51129237069837)) (node (lf 869299194305118368) (lf 963870387090407478) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 1117024664420122792) (lf 1004411581171810364) (lf 1117024664420122792) (lf 1117024664420122792)) (node (lf 3359023) (lf 97861903990832) (lf 3359023) (lf 3359023)))) (node (node (node (lf 1597587) (lf 3228003) (lf 882806687403638840) (lf 1597587)) (node (lf 8486322024707362447522) (lf 1080956279210246160) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 100949364644900102929465358) (lf 119858981978166) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1135043461982863588) (lf 801715505831755784) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 1206980094371930122) (lf 11275624472) (lf 1206980094371930122) (lf 1206980094371930122)) (node (lf 499763) (lf 105564391079960) (lf 499763) (lf 499763)) (node (lf 67626206978123) (lf 138552827412566) (lf 67626206978123) (lf 67626206978123)) (node (lf 114852675792889672121417788) (lf 972854491232206860) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 1946361877) (lf 878307492130979886) (lf 1946361877) (lf 1946361877)) (node (lf 94905178124558541550600218) (lf 7895990175650529263644) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1925351) (lf 1004403883113906214) (lf 1925351) (lf 1925351)) (node (lf 3227907) (lf 9003074038853966594068) (lf 3227907) (lf 3227907))) (node (node (lf 121506840682645) (lf 16107462768) (lf 121506840682645) (lf 121506840682645)) (node (lf 1459221259480481796) (lf 1116998271979421760) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 68727060930661) (lf 1098986074036666436) (lf 68727060930661) (lf 68727060930661)) (node (lf 3522875) (lf 891816085010481200) (lf 3522875) (lf 3522875)))) (node (node (node (lf 13221601413) (lf 3539313) (lf 9002983986652628320312) (lf 13221601413)) (node (lf 15772016811) (lf 9150404794865009737744) (lf 15772016811) (lf 15772016811)) (node (lf 1513271053890756624) (lf 9298086856935755857978) (lf 1513271053890756624) (lf 1513271053890756624)) (node (lf 16577880247) (lf 7748479262460251439112) (lf 16577880247) (lf 16577880247))) (node (node (lf 1286285) (lf 131952334995480) (lf 1286285) (lf 1286285)) (node (lf 30239992635415) (lf 1116988373152940056) (lf 30239992635415) (lf 30239992635415)) (node (lf 53332555816989) (lf 8855446081551400173658) (lf 53332555816989) (lf 53332555816989)) (node (lf 9445872510601273245884) (lf 891794094777827348) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 12282159251) (lf 1008906383028650038) (lf 12282159251) (lf 12282159251)) (node (lf 4362575901) (lf 9150449837458353291292) (lf 4362575901) (lf 4362575901)) (node (lf 827461) (lf 12818448432) (lf 827461) (lf 827461)) (node (lf 3457297) (lf 9002893904764476096550) (lf 3457297) (lf 3457297))) (node (node (lf 86441664369572614215221262) (lf 1135026963804553306) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 118211393151111) (lf 1080987067146436704) (lf 118211393151111) (lf 118211393151111)) (node (lf 2072813) (lf 118753631862864) (lf 2072813) (lf 2072813)) (node (lf 3211591) (lf 111056043720752) (lf 3211591) (lf 3211591)))) (node (node (node (lf 7305658333200028598407) (lf 3539325) (lf 7969885260326791331908) (lf 7305658333200028598407)) (node (lf 91277957943850287122169870) (lf 9298086833846011674640) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 48934106587207) (lf 9298086860234290741312) (lf 48934106587207) (lf 48934106587207)) (node (lf 141303956283609) (lf 9003074032256896827400) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 26939175854093) (lf 13087506460) (lf 26939175854093) (lf 26939175854093)) (node (lf 9076653869361651826838) (lf 1080969471201902616) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1826911) (lf 1098953083654496264) (lf 1826911) (lf 1826911)) (node (lf 2056383) (lf 7231952420594004721684) (lf 2056383) (lf 2056383))) (node (node (lf 1946378259) (lf 1080966176089964602) (lf 1946378259) (lf 1946378259)) (node (lf 516155) (lf 8855446047466539712540) (lf 516155) (lf 516155)) (node (lf 15503777959) (lf 1099000916571226162) (lf 15503777959) (lf 15503777959)) (node (lf 3473695) (lf 7969822195638356869162) (lf 3473695) (lf 3473695))) (node (node (lf 1318945) (lf 783705503086870544) (lf 1318945) (lf 1318945)) (node (lf 12175328519692063694914) (lf 9150422825756193669166) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 70926084186161) (lf 6789032397843495747592) (lf 70926084186161) (lf 70926084186161)) (node (lf 3244369) (lf 1099008059235991600) (lf 3244369) (lf 3244369))))) (node (node (node (node (lf 1138821) (lf 3277149) (lf 1062947375842721842) (lf 1138821)) (node (lf 1466531) (lf 8264843985735028801552) (lf 1466531) (lf 1466531)) (node (lf 15906414733) (lf 9298167915131978907694) (lf 15906414733) (lf 15906414733)) (node (lf 16846315731) (lf 801715503818473480) (lf 16846315731) (lf 16846315731))) (node (node (lf 11476770955) (lf 878307490117713936) (lf 1098997064119550032) (lf 11476770955)) (node (lf 102816619585683) (lf 92369445945368) (lf 102816619585683) (lf 102816619585683)) (node (lf 66526426882073) (lf 131955220676686) (lf 66526426882073) (lf 66526426882073)) (node (lf 16846250203) (lf 801717704855011340) (lf 16846250203) (lf 16846250203))) (node (node (lf 10134659219) (lf 1376419) (lf 10134659219) (lf 10134659219)) (node (lf 136352328261814) (lf 1117024657037197336) (lf 136352328261814) (lf 136352328261814)) (node (lf 1153045214564941984) (lf 882786897200971796) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 17249050849) (lf 9002893894868871446548) (lf 17249050849) (lf 17249050849))) (node (node (lf 51131384569869) (lf 1008919579315667022) (lf 51131384569869) (lf 51131384569869)) (node (lf 1153027620231119008) (lf 1135007172930797622) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 16040960235) (lf 972882535489667132) (lf 16040960235) (lf 16040960235)) (node (lf 3375413) (lf 1098976173398310960) (lf 3375413) (lf 3375413)))) (node (node (node (lf 1409359877) (lf 3178861) (lf 891813886658396216) (lf 1409359877)) (node (lf 12416524455) (lf 7084333429808762830864) (lf 12416524455) (lf 12416524455)) (node (lf 1071978770998051014) (lf 138550679928886) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 138555110105316) (lf 7231952413996934955016) (lf 138555110105316) (lf 138555110105316))) (node (node (lf 9731940491) (lf 102265520603160) (lf 9731940491) (lf 9731940491)) (node (lf 958515) (lf 119858042454040) (lf 958515) (lf 958515)) (node (lf 104576584825607806998102042) (lf 138553095848026) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 139105067245757) (lf 747678905225494548) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 85771907383428) (lf 1080971124630487086) (lf 85771907383428) (lf 85771907383428)) (node (lf 7010609527555859234970) (lf 9150368772665060474908) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1990891) (lf 1099000915765919782) (lf 1990891) (lf 1990891)) (node (lf 3178761) (lf 91264834207782) (lf 3178761) (lf 3178761))) (node (node (lf 121508719730837) (lf 16643981379) (lf 121508719730837) (lf 121508719730837)) (node (lf 1630279) (lf 1008919577503727694) (lf 1630279) (lf 1630279)) (node (lf 1639378441600868452) (lf 122608834707526) (lf 1639378441600868452) (lf 1639378441600868452)) (node (lf 3440961) (lf 990895278289027120) (lf 3440961) (lf 3440961)))) (node (node (node (lf 2617319431) (lf 3375481) (lf 882808886426894396) (lf 2617319431)) (node (lf 12684976269) (lf 8264979093723850162192) (lf 12684976269) (lf 12684976269)) (node (lf 12470512451469747699730) (lf 136351925076026) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 2039929) (lf 9002857859474782650376) (lf 2039929) (lf 2039929))) (node (node (lf 5301985295) (lf 138549404860440) (lf 5301985295) (lf 5301985295)) (node (lf 93696104730989123407855638) (lf 12214255640) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1567305453124927516) (lf 9298240000213807661152) (lf 1567305453124927516) (lf 1567305453124927516)) (node (lf 1007735) (lf 990873288056373268) (lf 1007735) (lf 1007735))) (node (node (lf 14429905047) (lf 1116999922186387510) (lf 14429905047) (lf 14429905047)) (node (lf 12953559227) (lf 8265069172313467502620) (lf 12953559227) (lf 12953559227)) (node (lf 16443613413) (lf 134148203995184) (lf 16443613413) (lf 16443613413)) (node (lf 3408153) (lf 8707836071577133973542) (lf 3408153) (lf 3408153))) (node (node (lf 1564833) (lf 1117015863829921888) (lf 1564833) (lf 1564833)) (node (lf 13356277897) (lf 1135039058768003184) (lf 13356277897) (lf 13356277897)) (node (lf 7449731119) (lf 134148203995216) (lf 7449731119) (lf 7449731119)) (node (lf 3342663) (lf 115454224498736) (lf 3342663) (lf 3342663)))) (node (node (node (lf 9739988966106397196292) (lf 3441023) (lf 7969903274725300846660) (lf 9739988966106397196292)) (node (lf 131403384971407) (lf 131951059927056) (lf 131403384971407) (lf 131403384971407)) (node (lf 65426781003799) (lf 131954281152576) (lf 65426781003799) (lf 65426781003799)) (node (lf 136905641107641) (lf 6936642381429482881036) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 44531361882121) (lf 981891931620196380) (lf 44531361882121) (lf 44531361882121)) (node (lf 3825655833) (lf 1008919572671741976) (lf 3825655833) (lf 3825655833)) (node (lf 778319) (lf 1004406080392364044) (lf 778319) (lf 778319)) (node (lf 1958111) (lf 7748461254658811691028) (lf 1958111) (lf 1958111))) (node (node (lf 85232590957988797898440714) (lf 1135009371618508858) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 1564859) (lf 819750800967778350) (lf 1564859) (lf 1564859)) (node (lf 16711999657) (lf 1004411580903374904) (lf 16711999657) (lf 16711999657)) (node (lf 3195173) (lf 882798990822244394) (lf 3195173) (lf 3195173))) (node (node (lf 6509830173) (lf 927820693310210064) (lf 6509830173) (lf 6509830173)) (node (lf 99740291233317385788735498) (lf 8265006131814288850990) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 111225898279995991998988336) (lf 8117197971152999383048) (lf 111225898279995991998988336) (lf 111225898279995991998988336)) (node (lf 3227987) (lf 7969822200036403380274) (lf 3227987) (lf 3227987))))) (node (node (node (node (lf 1138823) (lf 3375457) (lf 9003074055346641010738) (lf 1138823)) (node (lf 1324087980348203014) (lf 783718703803252752) (lf 1324087980348203014) (lf 1324087980348203014)) (node (lf 129755929673868) (lf 102266795671606) (lf 129755929673868) (lf 129755929673868)) (node (lf 2007157) (lf 74772159791112) (lf 2007157) (lf 2007157))) (node (node (lf 11476885643) (lf 981874338628845584) (lf 9003074072938827055186) (lf 11476885643)) (node (lf 837769598262853778) (lf 10469212184) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 1549304248956297240) (lf 9150593980134220103758) (lf 1549304248956297240) (lf 1549304248956297240)) (node (lf 2072701) (lf 828739302619283468) (lf 2072701) (lf 2072701))) (node (node (lf 12013723795) (lf 119858043052122) (lf 12013723795) (lf 12013723795)) (node (lf 1531963) (lf 11275567132) (lf 1531963) (lf 1531963)) (node (lf 876647) (lf 122605479264276) (lf 876647) (lf 876647)) (node (lf 17249018049) (lf 9002920916466635718676) (lf 17249018049) (lf 17249018049))) (node (node (lf 85837127663781805736280076) (lf 1135020366734786638) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 680003) (lf 1008908582387449914) (lf 680003) (lf 680003)) (node (lf 16040943819) (lf 909834889686761540) (lf 16040943819) (lf 16040943819)) (node (lf 3408183) (lf 909828284765110320) (lf 3408183) (lf 3408183)))) (node (node (node (lf 106501) (lf 3309933) (lf 7969903268128231079992) (lf 106501)) (node (lf 1400875) (lf 8855220860888101011472) (lf 1400875) (lf 1400875)) (node (lf 8781650092016033906830) (lf 9150593966940080570422) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 7986798647) (lf 7748461248061741924360) (lf 7986798647) (lf 7986798647))) (node (node (lf 1155211) (lf 113262784528408) (lf 1155211) (lf 1155211)) (node (lf 958521) (lf 138549740404760) (lf 958521) (lf 958521)) (node (lf 120410684874907) (lf 136355548954736) (lf 120410684874907) (lf 120410684874907)) (node (lf 139104664527069) (lf 9002758786880050085908) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 10470203524) (lf 878307492667850806) (lf 10470203524) (lf 10470203524)) (node (lf 9224227823600260169882) (lf 102265050841116) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1990819) (lf 972882534281707562) (lf 1990819) (lf 1990819)) (node (lf 3326217) (lf 7231925408891845099558) (lf 3326217) (lf 3326217))) (node (node (lf 8117414157133615939724) (lf 981902379597906006) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 12027736550504384708614) (lf 14362673238) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 16980484331) (lf 1099000917913403462) (lf 16980484331) (lf 16980484331)) (node (lf 3547567) (lf 972885277557686320) (lf 3547567) (lf 3547567)))) (node (node (node (lf 4765048839) (lf 3539321) (lf 7969903270327254335548) (lf 4765048839)) (node (lf 12617859212) (lf 105562780467216) (lf 12617859212) (lf 12617859212)) (node (lf 133605092909203) (lf 8855446063959214129210) (lf 133605092909203) (lf 133605092909203)) (node (lf 13872496543863466033208) (lf 8707745983091911983112) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 13892722831) (lf 819744752848519196) (lf 13892722831) (lf 13892722831)) (node (lf 135802102669491) (lf 864793387331960856) (lf 135802102669491) (lf 135802102669491)) (node (lf 123709890977949) (lf 105012487651336) (lf 123709890977949) (lf 123709890977949)) (node (lf 2105595) (lf 6936777493816350752788) (lf 2105595) (lf 2105595))) (node (node (lf 48932092846089) (lf 927843788759089210) (lf 48932092846089) (lf 48932092846089)) (node (lf 16980091067) (lf 123155772080156) (lf 16980091067) (lf 16980091067)) (node (lf 7986798631) (lf 882810542271004722) (lf 7986798631) (lf 7986798631)) (node (lf 3375389) (lf 882798990016774186) (lf 3375389) (lf 3375389))) (node (node (lf 1564827) (lf 1117024659922944112) (lf 1564827) (lf 1564827)) (node (lf 1777861) (lf 7896026214343152943150) (lf 1777861) (lf 1777861)) (node (lf 16175194287) (lf 990910678095855704) (lf 16175194287) (lf 16175194287)) (node (lf 3260747) (lf 134148203872304) (lf 3260747) (lf 3260747)))) (node (node (node (lf 1188963496839159812) (lf 89620667195420) (lf 1098986069003206724) (lf 1188963496839159812)) (node (lf 1071961176664260750) (lf 8855401004873196158992) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 103367511432038939215052822) (lf 8265105220901695832128) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 9445854497302812229816) (lf 801717702841729036) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 82209907429036952849072136) (lf 1080971123422527516) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 66524279136281) (lf 14630469656) (lf 66524279136281) (lf 66524279136281)) (node (lf 1827023) (lf 972882532268441612) (lf 1827023) (lf 1827023)) (node (lf 8658067577) (lf 9002839851673342902292) (lf 8658067577) (lf 8658067577))) (node (node (lf 14698127515) (lf 13087801408) (lf 14698127515) (lf 14698127515)) (node (lf 96716463925156082222497824) (lf 963865989043896366) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 16175112361) (lf 972878680487878712) (lf 16175112361) (lf 16175112361)) (node (lf 3326245) (lf 1062942977796210730) (lf 3326245) (lf 3326245))) (node (node (lf 4362346513) (lf 1080943082922508304) (lf 4362346513) (lf 4362346513)) (node (lf 15772377291) (lf 117659421818926) (lf 15772377291) (lf 15772377291)) (node (lf 140753663541484) (lf 6789068426640514777096) (lf 140753663541484) (lf 140753663541484)) (node (lf 3359063) (lf 846774591849726002) (lf 3359063) (lf 3359063))))) (node (node (node (node (lf 1204363) (lf 3490145) (lf 8117414170323392626744) (lf 1204363)) (node (lf 96218610196615) (lf 927833891879370768) (lf 96218610196615) (lf 96218610196615)) (node (lf 1695823) (lf 9150449851752004452406) (lf 1695823) (lf 1695823)) (node (lf 13724936103172250681444) (lf 1098953083654111240) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 1155085) (lf 1116982327450206224) (lf 1155085) (lf 1155085)) (node (lf 8929061901273685835922) (lf 1134992876326060056) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 136354476007638) (lf 119861129461846) (lf 136354476007638) (lf 136354476007638)) (node (lf 68727329235005) (lf 9002857861673805905932) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 14161436819) (lf 131952670957680) (lf 14161436819) (lf 14161436819)) (node (lf 67623924883483) (lf 1116985077034582044) (lf 67623924883483) (lf 67623924883483)) (node (lf 1925349) (lf 1098959680724262932) (lf 1925349) (lf 1925349)) (node (lf 9482761497348356702400) (lf 1098959680724140052) (lf 9482761497348356702400) (lf 9482761497348356702400))) (node (node (lf 121506572230805) (lf 14631067738) (lf 121506572230805) (lf 121506572230805)) (node (lf 1728707) (lf 12886278208) (lf 1728707) (lf 1728707)) (node (lf 15772246187) (lf 990899676537126980) (lf 15772246187) (lf 15772246187)) (node (lf 3359035) (lf 990893079265738800) (lf 3359035) (lf 3359035)))) (node (node (node (lf 565253) (lf 3408241) (lf 1062950674377605176) (lf 565253)) (node (lf 1342130966160039946) (lf 100065222246416) (lf 1342130966160039946) (lf 1342130966160039946)) (node (lf 62128917192721) (lf 105565599039546) (lf 62128917192721) (lf 62128917192721)) (node (lf 16712130791) (lf 9002839845076273135624) (lf 16712130791) (lf 16712130791))) (node (node (lf 10537279629) (lf 117660831105048) (lf 10537279629) (lf 10537279629)) (node (lf 7852236821) (lf 11677319192) (lf 7852236821) (lf 7852236821)) (node (lf 9224371956933029609626) (lf 8855446079352376918102) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 9445872513900345131228) (lf 801722100888240148) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 3691192343) (lf 13087719478) (lf 3691192343) (lf 3691192343)) (node (lf 68723839311931) (lf 7600923335263932383260) (lf 68723839311931) (lf 68723839311931)) (node (lf 7315693637) (lf 105015708942384) (lf 7315693637) (lf 7315693637)) (node (lf 3293453) (lf 7969840207837843128358) (lf 3293453) (lf 3293453))) (node (node (lf 778273) (lf 1008926174237950042) (lf 778273) (lf 778273)) (node (lf 13893165191) (lf 16644374648) (lf 13893165191) (lf 13893165191)) (node (lf 16980517101) (lf 1099000918181838922) (lf 16980517101) (lf 16980517101)) (node (lf 3260741) (lf 108857020432432) (lf 3260741) (lf 3260741)))) (node (node (node (lf 11208351879) (lf 3391869) (lf 1098981670956695612) (lf 11208351879)) (node (lf 15839232140) (lf 9150449830861283524624) (lf 15839232140) (lf 15839232140)) (node (lf 1089988771729391762) (lf 113262583201856) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 136905775554745) (lf 1062924286098538504) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 13892706439) (lf 864780749122306076) (lf 13892706439) (lf 13892706439)) (node (lf 135801968418983) (lf 927847081589604376) (lf 135801968418983) (lf 135801968418983)) (node (lf 15101304989) (lf 74773166686216) (lf 15101304989) (lf 15101304989)) (node (lf 2105535) (lf 7969795161945964691476) (lf 2105535) (lf 2105535))) (node (node (lf 84628054252196339615170568) (lf 981886984287633466) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 139101174472861) (lf 8265105201110486532124) (lf 139101174472861) (lf 139101174472861)) (node (lf 1892551) (lf 97862910869554) (lf 1892551) (lf 1892551)) (node (lf 3522845) (lf 6936777505910978658346) (lf 3522845) (lf 3522845))) (node (node (lf 1826967) (lf 1135043456478969976) (lf 1826967) (lf 1826967)) (node (lf 118760544960648) (lf 9297978763947629002798) (lf 118760544960648) (lf 118760544960648)) (node (lf 16040911023) (lf 1062972122370768988) (lf 16040911023) (lf 16040911023)) (node (lf 3490127) (lf 990910671452045360) (lf 3490127) (lf 3490127)))) (node (node (node (lf 11342585993) (lf 138549404860483) (lf 9003074065242245660740) (lf 11342585993)) (node (lf 62126769446959) (lf 9150566924451595370512) (lf 62126769446959) (lf 62126769446959)) (node (lf 9076798002144061571270) (lf 8855446067257749012544) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 8389615675) (lf 891789696731316236) (lf 8389615675) (lf 8389615675))) (node (node (lf 720655664502898824) (lf 1135014318951071772) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 66524816023577) (lf 16912449560) (lf 66524816023577) (lf 66524816023577)) (node (lf 106390194929471084095537232) (lf 1004393986301149204) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (node (lf 8658034801) (lf 7748479269057321205780) (lf 8658034801) (lf 8658034801))) (node (node (lf 14698111115) (lf 1080971125838446656) (lf 14698111115) (lf 14698111115)) (node (lf 96718788228421268019740704) (lf 1135002774884286510) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 2040049) (lf 1099000916973879352) (lf 2040049) (lf 2040049)) (node (lf 3162411) (lf 846774590507466800) (lf 3162411) (lf 3162411))) (node (node (lf 12953329821) (lf 6420169578360718196752) (lf 12953329821) (lf 12953329821)) (node (lf 14832722117) (lf 136351119769646) (lf 14832722117) (lf 14832722117)) (node (lf 8255332435) (lf 7969660047360073564168) (lf 8255332435) (lf 8255332435)) (node (lf 3277145) (lf 7969876243231931924530) (lf 3277145) (lf 3277145)))))))
set_option maxRecDepth 524288 in
private def p31343 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x82c1164297841e0a5a14dc20f053511761cf845c844b082c112448789ea121a242c4f50909120e27a848285c30dc417042e586e20b9260fc36f183d0a7e107829e8533083c14c429d841e0a72126c20d04990f261cd83c888c30e7c230447f89ea11fa240c4f509010e261b6838887170db41c5438786da0e1a286c4f10a19130627984c0897b13cc25e44bb89e612ea25fc4f3097d142e278850a8a1313c4284450f89e2143a8ddc39b237546561cf919486bf07fc1af50eb89ea43aa889c20f222543be1b890ee85b3082c16c51c98a96189a8e3c15d238b206c3a8c8530ea1470e13980dd01aa02023b1c763038d47062a58587237f14a431347f990421fe23ccc8530f3146f60ff838c84e31bcc13881e4a37701942b383c8a373037406c802887530e441d451b789d21c2428151b59d9e3ebc0c48e84925f05f4497445f873e117a8d9c37301aa43628d8c1ef104606543afc7b70ebd46be34483308a0f13a428345d38ba6174429c51ad903621464298850a35715842c351a98db21b8435f445f8c26117a8d3c173016606c28d2c70d0b7e1b028d1c4f50c920f04242445f823e117a8d0c39d0b3e14e2199c36f06651e163d48784a33f0454230519d802a0074040519b803202028ccc4f509e2127a8cbc05d0455465627984f508b5464e2b285630de546461218330a31f0a045f8518d873e045422f518b8d120cca88bc70d222d46261cf845e8e6b205439a51879f8a3f342108fd6a0e341b4838842120ed431e1058561044d1e1e8638786a30b032c134433586de0cd28c1c36f0d120cd28c0c175036d45fe37b861b0d4945f60fe80bd020509e61b98278a2f70db40ff8386a2f309d42edc5df0bb614e2120c0830481144638c8510871f1c741c75177a2ee38440778e78a2ef03c40798de6a2eb3b0470881531f3945ce37c86a4a2e30dbc3028609066d45be04482408f8320543e0516d8a9e1ae4313516b8d7618a234ac5270a521a52858c567216145a638e850ea2cf1c443615165887e1c142e69163903a458642188410be1457e38e8207071945762e6836b0502032c133483f90be218441f515b81aa040a1afc35f22b31c441c651578dfa0dea8aac4e90e0a10fc282515384060e321d3c3910a7e0e9a3f8c53d0fe14546341870b0de5452e38e914aa29f055c0a98ee6a29b198433886f2820f022411f4101820e0734080514b89e2081c28851498a8a150483f5147a28e41d42a19094a28f14f429f907688c7047c23142cf86d20b3a8a2c7310f7544761b2911ca28700cc1d351418736018407083c8a27f0b4c858513d891a2bfa89dc029216e0a4c17251398f5644de4358786a26b13a4282819322672064898c8610eb1435e24890d68d071a143418538a25f0354082512d8b2e178a114c20b045142c610590b0a2570db438b8305071d44a61b6838ea24f152c3368586a24b080c083512382d612b2219c4f701c210ca890c7b3103f208440f511f86ba1b0288ec1fb06fd446e340816d064944661b78691222f1744379511589e60dbc34986f2a227184c08f829a8377180c29c863f0c5506e60dc81c9037543ee28d90fb0b5944462ac8057076d443e1088071221b1dbc398c85b0e61442e2eb85f6a213044c883c045035604b2882c70d0d7d440e4198770a2031a6c2d650ff805a03bc05250fd8e461ee287dc82f10b2209287cc5890b5143de2c585a8a1eb0af482350f38f7a20ce4258832a1e30abc82350ef8c9a053c17247d18fa221643dc50ed8a8e08421d1c391074543ae326814f090543a60f781c70a061d844358816a1cf02a4872c7d110b21ce2871c65d0cca1bca870c1410c66058432c90df8ea6208442a50dd8baa17da86dc1cd039609e437482e6a1b3175c13c50d786d204fc31a82d10cb243563ca886b109d04de34384bc826304dc00881308b5f13c428842d98ac208bc16c8063045516ae2d785150b55434e866812ca1a316242d650cf8a72178c30286f2a19b044408781e488671784219427786e609da363c4f70bc210da362c6c50dae1b1a856c20f2159432e27b84328f9b20543e650c98daa17c443490c790d620f23e2c8590fa11c8e39187c48eff21643bf50c58e4a1f4a860c58b2181430e0018f6d8b1608fa3f8c69d0b591f1e2c585891ed91cae39587f08e4b1c943e350c1905e16b285fc5ad0fa2216441747818df217c23bdc77b043109ce1b982728ef71dec42d87808ef321643bc50bd822a04d285dc81d0e8f210c3a350b98292053401450b78296051c014438d86da0e3285ac0cb04fa03da859c5490bed42c6032822a983f0d440ff838c8c5f1e7c435885c86fb0d941be46298c5e14843144ad595aa0bec1768b8c95ab2e9c1788b8095972b5460f82fd05e22b2a60fcad5183e0bbc5744ad585f60bb417c8ad4a15b044c304829aa157072c0e981b6a15307340ea81b692ff0b4c1874927924e25fc85450a7a14e0acc1508ff692ff0adc1508ffa925f1b7c36b82490669249e15990ac913b0acc855488f8dbe1b5c0ba8332910f221c4bf888f0502249a443c887125e09f444e50af855e3dfa854d0a9215b0af41538ff2a1570af47d150a99fd20abc81150a79fda0a9c80d488784fe0a0c44350a580be018c0f250a384fe0a0c51c50a1808a04d21d2c3910749427e018803b006e378a84ec1fb06f5) (ReplayFast.packedGroup 6 0xa2949c043252345a4040528fa30a140a946c54b0c554836343920ca51716fc2fb5289877e10c226bc17709ae06da8f3c1fb23cd4a1e28f852f0c554a160ba8237066947c68f8911ca5071d743d95281819a03d23a5c5cb019a1d2a93fc71921d149f638685bf2215493e9288243071a07240e6924ea4f7088c1478028a4f31c6c8a9524d82d249320b8c17102e600a293bc5a304bd49361a2924c8ecb1d1c3b247dd900a1f7293ac83d0bdd471628391c502c549ce2a9862aa4e31d0441c526f8c8a1bca936c5cf084d49ae30686f2a4d31c6c1c642678b9e099a933c1ff2301499636d8278a4c71ecc40f8506a4c31674126525f8b9a205c40e9137108245742f782370b46097292ec68709aa1b0a92dc0cb0b9a1d2a92cc6030c55495e0b4833d032d49561a586fd06f9494e26586fb0a09494612186d70db60cd40ea9226a2cb0a048b2524fa44e1b8c19a524d8cfe0c9a31dc63b0a35492e38c9202a4931bf4923c37d0d4e491641d87aca42b1c3c90a524389be080442c51d9a3b217ba920c507238a05828c8c7052322455291fc3e1084d48f638784dd23c1482626e870f241148ee3bb87c2a47344dc3a1523786f647740b05235a16e0b9a919c0cf085148c634984c082cf059c0ca45bb8b7614e205cc0b9015e00a2917c43f0506479a8f1c5cb23c548b613e80cb24570df48f880f4a4531a340bc8295066d489e12182768ec744c43b1522587fa105a433c6a70ebf1d7c433522380fe0402910c24d04b5487e11b825aa43b03548be521b80ba08a290cd1910a09485e2b08228a42b0804270850ea4271374287521182ee12fa907c5cb084d48361f884bea417440c2d651eb83de47aa904c2070a1d481e1fa809ca40b0fc4219520384021e12900c8450be147fe1f891fd83021a4c25f51fb877610c28fcc3bb086a1ba424251f783de14128fac70706f947ce06b8102a3e31d243d951ef81aa09da8f6c70906f947ae8aa91e9a266065a8f3c70906fa47968908504a3c7033421348478f6a211a8f0c2050a1d477e898874ea3b3476428351dd8ea61eca8edc50523b3207c42251d781aa090c8eac5d704ed474e2f08276a3a3173c13451cf8e561efa8e6c67d095546463539185907620621c7c36d071d1e1626f850e8ed31e143b45179904e205a8b4c05900b607923b3c00b0ecd455e2a48586a287071c415474b81ea17bc3a58846a277175421a5135802e0202891c5492355445e1dd8484a21f033407b51018df6132c28145df84f243642ef8586a1d3170488550e18bae09d286dc79f0649435e08f8613053942d6006801902694276352853d0d4d09c61b9827090eb0dc489d487389d243a2438c37322f121be0f7913490db00c4887486b891e4382434c53d2201218617b90d68d0b1a1488b485f86d6461242dc37323212166278916890a70d948ab484b8722450a083c58d020d210e38d85f6904313ac8914815839e436a1bfc36506fd099e1b5826687df0e541f7480783ee42d2282c4e90a090ec61c983b0876f0e4c1db42d186d20b42134c36b04d10fae1ca83ea859b0da4166432386ce0c8a3dbc36521390dee1b2837a86f30d941bc437786ca0dda227c397089d0ece1c983b2876b0e4c1da43b987260ee2225c397089511361cb844c895b13ac256442789de109a3b0c7b70ec11ed63db87b48f4f1edc3d3479b8f6e1e6a3a5c7b70e95071e41081c68ebb20843ae47df90421f7a3d4c821100d1d2641087488ea720843a947778f521dda3a0c7a90e811cde3d48736801720540054811902a2042400c81510011fa640a87e88e7f205439f47f3902a1fca420c84310811e2642187888f27214c3c9483b90c2217a402c86110091e8643087a08f2321843c8482790d6209a396c86b0e59200e43588028fef21ac3fb47db90d61f6a3cfc86b0f3d1e5643587948c7720ec31d484990762122407c83b101d1ffe41d87fe8f3b20ec3ce416f909605ba406c84b10191f9e42587e68fab212c3ea478d90961e3239ec84b0e791ff642d87fc8fcb216c3f2476b90b21daa390c8590e411fb642c87ec8dab21c436a484d90ea1b52416c86d0da920ae43986d4905321bc36a482790d21b5231dc84d0c75146e414851a904b209c28d476b904a146a3b4c82d0a351d9e415851a838f1da40e347658ece071a3b0c76b038d1d563b281c68e5b1d840e3416f8eaa05ba005c72d00151ca6394800a8e4f1c9c00547218e42002a3acc1ef09d2141440c88610eb205a40ca885f0cfe1a9440b886b0f3e0ac4192432186ce0c82192c36706490c9e1b38326895f13ac25744ab89d612aa23ac4ed08e911ce276847288ef13b423b442989de10a21f4c39507d10fb61ca83ec87cf0e541f34451872e1142281c4e90a0513fe27484fe8a0313a428051b783f646da8d7c36f235d04de27981368a2313c4288438f840e0e3a8cbc20b232d468610691a0a3170dbc8c5519f873e467a89fc567227d45560fc9154a23b1c2488e516f8b1a45ba8e5c20322b5118e3098462a2370d9c88d51118726444286cc37321b109d61b9827484f70dcc13d443789ee10da25cc4f309710ff61ce83fc886313dc218442f89ee10ba21ac4f708690b8e1b882e285cf0dc417342e986e20ba222dc39f08b50cde1b7833686630dbc198432f86de0cba115c20b0455089e1058226845b)) (q (ReplayFast.packedGroup 6 0x4a943c3885ea65f0a0c996c28117d5116e258845aa6570144039532981da01c2993c22d264b003400c8132a6470dbc1b8837305320a5c29480190459369e1b783711b4e34946ab5321811e093298fc083014948ee018923aa63b0dbc1b9931b8b3e026c12653198b1a0faa98bc72b0f954c56247849114e929e653c89f9091a2a12886d10d04214c4e27780cf038d4c464f482f513d94c3e1b88373261b159c032822ca617055c0395309811216341f65307810a02a2981c6070c49487e04f921e9a5b4c140524d258c120a62691c083015133f667e8d2305420abc6928d2d0cda4c0a982c73d0ee14c0e67e8d2305423494980c37106da0c3a97fc1ad21414bf630386b70c59113e300810d089d4bee08a8132a33f181c8cf4cfd86de0dc414c8c2d0c1233f41608d2ca5f3017411252a58b9a4a9223ac48f08e94bde1a48852a5eb0d9c33f8826a5e70cfc0a2863905120bb4167885325e31e543d5522b8e0e07dc141922aa5df00fc976c3a3247748ec10852eb841a082c13a52e988ae121a935c61124d54b9e33f86a6a5cb3bb41609040947300a48dc8a38a3c31c648f052e38db21212970c6db0b5d49b6067926ca30b131433e86fb03de494c1a69184812b02540458416a5bf060434984bca3bf1bec8ef52dd8e2a19da069c0d101a600a2909c70f24254b6e0b4867f0649460e1ab9182a5af137496b52d9840e216296bc70f0b8e0d5c36152d58df6131428252d3840a16ba968c35b07194a060fc843b25014b3e18492c4a59b132c0cb4475828218cc23a52cb8f321e8a964c7a110594b1e2658bc0a58b1c5c8944867868a219a8f4c1ef02d6131c8f48502823b0bdc08e42d185ee04fc31a82d0a587123c65052c1829e121a920c4c5153d315633e8c54993707d40b04c978c66195208ec13f192d046608e811903c9325e38081f509224902404c71b2215200e0f983490dfa0be41bd44ad82ee0fdc25f42a58cfa1c240b684ad1012200c3da87a710ba1edc88d82a50d4911ce0ea83af085611cc22484ba94cb29946668a890876326a532ca65087e10f464b4a65950a10e453252078bc2038421a417382e6036c9034327828a0c9a95fc1a5219947b60fd91eca57b0d842e380c704bd4aee0ba918aa5730bb452352738c1249ca95bc6090c554ad60fb915d0e0e44dc3d5837ea4eb209c93a50bba17603d23b2c24306691d2e38281f90e95056606e822304f103ae3b280f481cf05a41b381eb01d6064407380ed0eaa1d440ac40eb8eb61d5c3a8872d01d6056294fd29f02f60a5a959c54f0c4d4ac6027821a8ecf17843b352af84e64ab60ed82e8a53f444c94f8298a55706540e08158a553049c0f48194a54f19f435352a5850217ba950c281165d12ae25581948c770abc70f4143828618ec638529f8c2212f292fc14705c148660638355230118ee31d8a70a13b0a2488d4c1f85120c9231dc63b196e307c37a835122be031c8b991810986427274fcfb31d3e03b4727509d99662ffc21f9155189f0a0492f4785828a427231dc63b0e3a1e1231dd219196e0d6c94f863b196530b608982968c77031c6278c2d051218ec26184c5036e05dc656463b8c76455426d8817195a1e7c88d529f86062efa93bc14f090948661ad8386a3bf140c8c2d1850d49427627683670c720a24167879b1099315637d9218935f0e7c1ce84ba8fc30a247bf476781c209e231dc0c7230206dc0bb855724ee4642193c639059d050e5ad8a71064e32dc0a18c7084770fc411d4637a3be064230cc7610fc111be0a286392285050e0a184c310b232ca11dc6d70db612fc0ea90ca828711bc0a192a525424a7a0a1c46f19661c7428784d30aae08ec0988cad028618ec76541438502313c5ff89af19222efc0a183e51859155e33f867d18a908ee0f585570476313a2abc281189e155c5ff43e5860644a41f1c6d90db64a6a0a1c5cb019a13bc33f816906ce1be40f5828922361e943cf87a10f521d740e3885d105a12b40b381970286186484e863707c60f94051876688df11bc65992a5869e457a951c75f032d4a861409173181911be21e846f19661c7428784d3189e19fc64881eb047705a42ab823b032a18ee0938afc84772ffc4d78cad09d608ea2abd2a3195912ae3ae87a488df4a84627423b8b9a032c33f83670df21d5c3ae91370f3e200c396882710ca457442f832509560b1c2ab8619213a08ec237863aa54705a433d8433046e0f8495152a18df207ac07885e910cf05a433f8867032d493e3a88754864f0c9c9278b4716d2284c21f9173165e0a0494f524f94e20c9c65b8c710996455440c81ef2262206c3a8843f249e4a7e1a78faa8eb3132c3ac4327864e2d6a51cc24504ed0c9e37d81ef09964a7c5448a5306ce05a433f8759087229941938a390b9a4a840f784e913f2049c0ca87572262209c40c86310a0612242468a79029e445a950ca4705120c943d2875d032a049c4fc4327886619ec1f083f1046e29fc19392a109594a7e94f8cb6a5470c9c41092a18f521e9294fc4cb0df610fc3ac8c4ea53b075425f51d3843a09d413986e923a5493e140834f070e493c1758b7d06062b1c5ee8127027e06640768158a537087413c91d383b60b9a8b9c34f249d19ee07091d28c33186433d9172a53302943a087c282cf04940b352978b46096a94ac04322d2) (ReplayFast.packedGroup 6 0x1da2998c48f266128e69758a38a38b07d48e242a586920a9293dc20f24f5496e140925a90eb14d443a54578c8a515a9bec02d26f931562628c548f0f17343c3474b887a1d2a966c1ef259948b60fb922c8eb30d0c3ac54418ab6510245fc1ef117d42ee0fc90baa833131ca0c5463806e0842a30c0390751434629f90d0a6270dac98952b585064ad2917c1f9245d21863808860a8bf1c6c8944221829608829b4c03f26d14ba632292e8a5b70d1496d52d78d124b5a256c4db095949560f6925489af080426b525383de494a906c4d92419216610188588f6f1c243db545d83920754081545ba8b651744b7833d11f9517619f834b11b5516e4aa8985068a237a7b6c0831ed951660d78134a8af14dc29a90b900520f0c242545587ea036c21852778c9a49daa29c55b0aba1bca8c8c4cb23214b460ff92d0a8a318d4167544f84864d1aa26c08f011609daa25c40f020151260bb84bca88f080428554458d1605dc22984db0979510e2cb83fca883163c2a48538a87f136c230422184420b9aa1ed43d1bdb37b407780f31d0537b66f680f11c3150f67e8943b9cb603b4753543985760a9c76f5437a86e0ab41609010a86f3c7c1578edc9db73b6c15782ad1e253b6e76d82c1200d50d6935829ca86713dc06b81e4a86307cc0ae48bf898e140a45ec8bd117e14e2a17c1ed03ee07cc4f1541189165042406c80d0fdd330627484ed198150b65a0812715c150ae14482c2a8533c6c1609092a84f176429c542589a60fc411d850f0392073425f86e3219542ee14080cb087e42ec8aa5423819a10f42e58428a843081c38e850ca83f1b6c37186bea83b0814081541b8b964e62a0cc16b2829505e0f78194a82b07bc0cb525783da495aa09c2f505e62c2aa08c701192d447641187b52239503e233844ea81b010c099540b855a3592a04c6090c4d501e27884f7280b2eac5dd843917794e369c68b56a8071fdc42754018e0247a29ffcc8f196210ec53753fd835a04c29fdc00107514fe61568d66a7ef006414d4d6f82264fca693c4f509ee35bc8dd8d26a7eb1de439753f3808a04ca9f8c66f23314fbe9f782a1056635529f7cd6b054e354a3e7c7370f9d4fb627984f701220ff29f5c4fb088d4fa60638130a7cf0be48eec15d23ba0dea9f2c4c9099632a29f1c01f02694f8600f800f02654f7e027886ca7bb0b0c3c987a2a71f13c4279938ea7b7044c09653d988424f225f0cc4105022f829ebc043233604ca9d6c1af09e213cc9d653d583f61c241bf9121236d4f4e35d862ca79f0abc6824cad995a32cc2638b5a8c3318642134729872a4f3c0868728995b13cc65653d18952129c8a14d2f89ea13dc69791bb1b6d34ae69591bb1b654f3e2518600a79b044c14e53cb8c124dd2961c49125854e0e0779382a793015c2ac83b48e531cac39453c78faa4dca9e2c1f50e02140c9e1d1ad0cb14f060d78130a77f061409853bd828207d424686fb238e140a9ddc5890fde1cac3ea87bf07da000c1d350e7a1ce0fb29dcc4f109e62d7465784c719694ede18b8362a76b13cc27b93b38136167c1fe53b182264ebe304829ca75b1aec27253ab95f22bb421c8afaa753214432c516185064582922d2450d454e8627884f327414e9e2e386bea74b0ba418753a3809204ca586c11302652c1e1c6830e95332a645868b0509962c1a586c4c709922c329d0caf715f2131c54b539f8c1218b29ced1291595099e06782668ffb0b9c14c47bb8ffa1eea9cdc3610d85458638385cb03ee10f48b0837ea7331c1421f916322a90de63838378a2c345843d85397a21a01da9cac2c5062108661318218a72713d42799390a32b181c8ca5391822a1172231c39f08c54e3e35e81af09c91aa637d86a8a71b2d749c5c4c516a94d1e349818106692b5e1a5834515ad491e37e867d248d49062c4853f268d2a6654c924115354c5698a8a78a713015c10c53878ac24dba9c2c7a1064937d615782c11be94e0e2108a62a7031a1c25c537f8a5208aa9bec0ef01554dee34b85aaa6f30214052537782ee13029bac32905394dce042858907d54dc62c58240a6df0b4c115536d8d121b029b5c2d305354b0632692c0a17f02142c490bf07d54da601b80311bd54d9e124817d065d4d761b7836d035e4d729b2d34d0ca934366d3935f1aae0ab468653638a96181c335862a8c03043430053618a8e00fc108535f8a8e4bba9aec6bb06c518063008450a6b74c4c41553598a9e18b29abcda7054e355a9aac15300e54d4e2a383a2a6a3162c2d652fd8a9e4bf29a7c66f0c514d363da8856a69706ac0985349822a428299fc7790431369e143933f0a8e15146d3533fa5de4cfa9a3c3a921e616a29a2c36f06e234929a1c01f052d4d061b7837118594cfe143836f06e230b46d382c11a1921a62c58868a67b440c2d4533b8b524c9e41c8777042148ee91d884aa64700c41084cd399a600cc0168cf099a7337401c8cd28e771cec39880709aa31ce43e283ea9a0f43141f54d0385020a0c55e4cfda64e33f41b88373218e08bc9918d031a0e0ab46a84d03856a340a993c37119fa0dcc2b09326a673181c29c4d0385424c8c681531d81060214698931d1b2d4cde01983a9228a01c299ac25f04ae165412647698b1a1da48b7532980a24ca2999c7990ea94cc60a08c97254b437c0ae47878502))) (q (q (ReplayFast.packedGroup 6 0x130c3d7941f10a25582abcc53f266d4a0e0f683472aba4a0c0c855778a6a0a6aab7c6f10dc61bbc36d956eaaeb3334640827f181931de65f827f18ed022e046808b03c955ce08d832b052d55c61448326aadf464c116419983de0662ab6cc852a8e2d1257ac48b15e955ae2458ac0aad3053c40a82e8aacf0a44187556583aa0cdaab1c49118d9558630b8656aaa3072caa8462f8c5e4b9aa3cc5bd28f1545e09381e90dee186ca8b547189d251c445f55578cfa13240b595568d9f186c38086ceaabf131c0b58872aa071244aa94bd78996540c9664791a6622f5a3c2cb2517f653f45ea474f82de557c3a781f114a22a2c53b867f0dee1e123a7c15d2a2e1d3c37b87912856316aaafca45187630c40f886f726612cce0938b32a54b07a49525523941207a409f812702ba29343a682892a45522e22887ed0e5d24de09f8635291522d645a82f7126d4abe106820b041e4abaaaec1ed068e0deaa85c4530c291e3e09f942b0512542c3c7555b8a5214bc2f1555989a612f2aabc1950ebf1d7c8bf4eb784c63adaa8bc13f0c6a545aaaac627124d052e17282e3029608a2aa9c6fb024e132ca5a524f8282493a952c127254955460ed8102aa871b8c37482912a860ba2aa7c3f122594d9617f88030c364d92aa6c34101cd46b68d6950eaa9707241c655478dee551aaa4c22d0469551e0f7953aaa8b1274969554383a60cdaaa0c3f1097154fe248953aa9fb12440fa813f0dfe049ca7e815caa7b082c10782e2aa770d34a9d54b583d2140c40d88190ea244c4a5a815caa77132c30d86cf8d9e140aa9cd2f50cfe0d1442e86a4900b201441655378ab6161a255d2db068a05a425554278bba509aa99c14f2a664b02a9ac207259d47760f991dcaa67184c1745531843e019aa3ec13f03ea0bbca3e552f902a4b028eec127068e4772a96c39f073611fa40ac20f073e184c29c43e586060f9410e8814aa571fdc4278658aa5308341059468aa4f42e424246c98c0e18aa32dc49d2295195e32d86c90cad549607181e4aa3b186c380951caa471e54a2855218c362f02a8fc85d22fd547627f86cf90362064428883b0caa1b3c8bf54f1890a53c423f551b8982074c2435237828248da947d28f25cd51de17f9476aa33049c58b42cf8f320b3aa8bd2a50ca954565ec828917c9544e0938198aa23049c592550f89221c04283550b8f2a542aa86c01f0032038aa85c79f059a098c191486f824e0bf4248870110de471aa84c14f05d106661a68198aa0f049c5ac51c583ea141c40c9131024e471c8e281c101da06428d8d1b10a0954160fa81f11449540e8998502aa031024218463782d218daa73c1690282539aa44ca4514a204fca4446a990761aa2978d2f1271153fe09f86ff193653f63a98855275153ee0938b5aa9f305a4a7454f789a61422a7ac4cb069646daa79c43903ea536aa78c14908c121be0e0886ea9df074c17454ed827e5142a75c4bf097205ec8c451e58e1247943db54e9827e539e0938636a9cb18cc23b54e38e0a141aa70c13f02b918de0f4863702b9537e2468ca2a9bb18d417b8658a9b71c142f58506a72f00c49cb524fa49e0572a6cc6fd246d535e08d81e4a0971a8434e904a877315641dc410784c6041aa6ad2d922d6457a86fc4910e0205860b090df0ca9534e3bc9388a9a3053c17354cfa5de40aa99fd33f0ed9430e86185aca99b162c2d490c3905e20e43bf8777218608429c4c5592711532e0e58484a993072c2d754c78236523aa62c1ed29870d2c42954c1806e52f498f54bf806e029ca5ed305042152ee0b592a3254d37d66fa8e03055a38aaa5cc61b0df21d6c3ae885110ca45fc3678652a96f00ec10841bd89861b0a0b1c61b24a646b4329415f82c606f40af54b583820652161c28705850666265925322660662a59c61b024e3c1aa58c6fb0eb151d68dd914104e5330e2468cc2a2b7456ca3a4b8185de2e02a57d4af05fa0bc44f454af948e0bbc4fc54ad8c36049c77b54aba9560bf41788ad2a95730e41778b0ea953289c50f94a788722892a52cae705fa320a55ec2fd1579528e031822aa8eb51d4081523783e648daa50d0d705d1527e0fa8c54a93b136435f549b80ca08a2a4cc66f0629525e3c88796a92b127418742d18e0607cc1684c6398c610ec63f549383e652461bd934d0cb105be0a0813f1861050e65b812995f6124465841098c3632e2043c14319a101ae30d86f7019a13bc0f8865510aa213c3a987df038e4bd4413815d02c2109c08480870cfa049c094806b02de1c9aa47c32b053952360fa84910c6a04fc38085071036522e3a8879910a251440ae82b10ca952261449450a8f31b8c36d9478a90f1bdc30d8654a90b45ac20e54838c6a04fc8a15481880610c2a3fc14705394bc63be87cd2221498e0fd926285a30b44978837a876f1c8c1db547783e651daa3ec127238f471c283547b82ba07040c8547989ba1afaa3bc49124c551d606b85e2a36f46dc89087b6a4c71c2493187b6a8e7080c89454718d0245e29e1d3c30a0d51be39f9378815702ac28353a98c6a1962055c81b0c6a4ea2053c0ab0006029aa36d0fd109545168a2884aa8d746b4283546981aa09ca2f5c81d108217aaa33c2fb05f22c3a9fbc26d0bc51ca60428728a6df0b4c9fb936ea8cb148428e82d326de006414f4769872a) (ReplayFast.packedGroup 6 0x2cac5f284ed0282282a53bc4e90bfe11dc0b78b611416314a520ccc114820a042ff8c0c948305bc5b48c591417049caa649e7941627ac4f389e306823cfa505c6371416283c5278a750682539a505cbef14160dac0b14a0b948229dca7e8a0a97df28dc4ff94fd145918de5238a1314a604fc09383410c6d11d603085f32b623044562847517db12446814a59894a28ce52c8a3288eb17cc11982eb08ea340a562cbef190511d62f985a30b9207d423a85ff0ff32ff413e8c6e8bff10fca6d44a597da0a0413e8c7888ef1c040fa886b0c6603cc8d6865888eb17cc2ad858f0bc61724094836b02c629641dd840f07bd058e38081f509d221ac319814108ea196442a884f103e1fe43a988270a0611dc0ae84a50bfe0144085948b2b4104a651789ff29ea171c51d40618b0601847038c05060656c4a408b0f091627c40b182810251058e38082eb158a2a445608ab9087e535c31a816306ba2b22602d5b10b06340a5f7cc7705062fba5f6cbed05063012641d563150531fe5188a5704fe29ba52cca5904fe29da63bcc7f04fa302a608cc771c1a320c13e8c109c1b428c8c74c7798ee2a22703c061045e08cc175855b2b62160caa1830329022c3cace8f23079a50ec7a780f3087e381c706826315893d3e4f389f70bd23de2791d5811e9e3c8c4fb559d8e0202ac0fc8507103621449d4959b95a60a0455c40ab8e02278c4f481ef01552c3e5878ac7050227e2aa1c58300c256c4681510da21a01ca681d5431a0627b413f89e6ab332974aae8a1097df0a045f7554395ce27dc13e8ac4a9032b0c584828113e92c0e1a3949080c3160ca4086e900c254b411995b10de21bbc581830329ae0e04aa15563946a09fc52d4c77a146297a581c143160631daa6bc6db04b20e340479598a903160c030822f04660bacad886db2ac60c0c05b80c52b320e341ae948129ad566637481c903960e0424182592226568aacbc259071a023c0e495a2aac71ba4030952d046656c437886ef0412550e05b80c529020f7c1dd83c32ac600a407190b90232120aa40c6e9079a100c242952703b610c4ab14061846656c4030858302864c541408e658f0a3034603c48d180d1e16248848f1805018611785830db61bc437786e328a60bacad8806106061e141e6943b04b20d7409886292b8252040798e651bfe17a4a835481ab7e17a4ace543b8db6166412785e3071a0734a40478580c20c0c11782eb287609641a78784a9af569cacb95bf1e9e3c8e07995988f0b160cad881311e46541ca7d878505023c8ca7d9523166550ee2be85830db61bc437786e328a608342cc824f011e56442f1838d0392072c0e695a31ed203141ef839b287614e2030c57d0b0656c43748209061e221cae382592a860d8c06280b700c21034a0f862b256e14dc85b93a480c302dc06286970afa56c42c188872b8e0964187822f0db61bc437786e328a60f7cad395971e9e16ac41b87e92b36556cab183c9216e0184a6b559b883e566c222557baa0e0a0ca1655438afa56c42c188872b8e096419c830f045e0bac1ab95430c4e55ec09895c10bd23994079959cab4f565cac0c5e91e9d55eeabd956d2b4e50bca4895810c6646dc66284cb16c1571e18786db0de21bbc37194530dd208342cc808f2b2214e414895a303a64e92ae2c0c500513da61df80669e7f3da41318f3eab8744a40e582e6ab1f396cac7903aa8770a540144ded9bda50eaacbd0732b2e4232ae0cf190582423aacdc0f32b353d3e73280f31e9d56fe5448a111516545c52255bd999a33442658b68ab772a1454684cb142556e61408784981329f466382811811546e37186e92a3556de8208eed057e406aadac8b505ea22b2ad9c2890955260e4c182f3129d56c603f957ca9af1bc437786e905d20794a6b948eab5f049c77655adaa8e3272947c4cb251d5636093867f0f1d535e37886ef022e535aac4cb67199e545c61a539b8dc61b6c1b0958889c31b8c36d84e12735562631586c0a3e708148f95575812e564286fc1f521bd558e29685330bc50dee381837a988f0cf46234ff7854e4042661cff7055e417a63dc131024131deac681429607558c248827f17f52ba6248848f197d2b8e5718ae918ee56242458b0295d32b8caba8cc315d12b8e63d8c772b12122c571827f158131de248848f18ed31eeaba8ae9091a31eaad5c609053556a606b8430aaf755ec64155a78e021c0c63f552b999a2c3c5b4955319a13b861578ee088eb18cca958474a9231c0ca4855a582d22f5aad1c6e3049e0cccac84f4fa0f2151c7a755a1806201c2acfc54100a221b2ac0d589197e56045b354938e06524aaced09b0a8a3d3a791cf0b2b2e3c8aacdce652b33394cacbc54125dd55be031956e9e9f39949ef8f4eaaf755d4abd94f519a156560fd81ef03ea2a527bccf4f04c63de2ac9d07b055e3ffa9d2c22f274956462cc824cab1f054478c4ae995d22c3aac6cc7104fe2ffa620cc85168a0d14620557baaf62d1a574cae904fe2b1aac5c61b15fd56265848ae504fe2b0aac3c22110e9549ea969526967b0cec1a383491679561609384aaab07096c12f835504992d0e57281e9168556060a091dcaaff083412d4c7b980e09fc63d4c7798ee300aab6d56d18fd55f60608100aaef044cabb557b965e09fc5b45577aaee034aab0d1b70f6e)) (q (ReplayFast.packedGroup 6 0x72c0e482550ab61ba405582e521ae502451e85d90bd2411482683d70c3a533a2ecc70113fe141c2ec881b10c2285251ec48921d6279a2ecc6e32802551c5408a7b0982176489640ab813e1b6c9688389069e0d7489481e7071e28cc0e582550dd229fc05585e9087241144f38491222e27ba055c0ab13c6523450040ab8e0202ac24889fb0eb227aa055d54701562922519cb0f15122a145098a53151a56ec38295130bd2219a517c2fd1a0527fe380863309164f0a270c28304fa2cb41a381271dc9058e2c18163044308849968c6e84430a0c6014163ab62297c0b141bd84fe27fa0b1d5b10b06221c03086e902c654f41108a3d037a058cad885831a0630442be80610ab61b6c2708a33093243bc87590d7102a047c60385af0b3242840e49183281229e454594ad1421138660890db091e18cc0a084e114ba35dc51744e18c66123c9b28a771476138450441bd80c21ba40b182212a7a56c42c18887158a06f451ecf3f288106f6ad885831a0607d4608849102c615f4030855b013e06f452e8a3d146643bc2ec85e32ab629542cc843904b2543c19c881b10321d444289131199a195c502861b2736298251eca2f14ba124431981411aed06f6248858321b615f42ad81bd0c6628cc87785d90bc6166412c83390f6e55843d78a3b10c3214430d86568bb317641dd952e837b07d424886e30db61964a49936510aa0ce451d881f0379058ead885831a063044030855b0db6058c5628c772b62160c6818a572b62160c0308c1102c62b142ad86db0dd22184244848f146616bc0e58a2d890a0f541e1954890c328b409f863521b64d9451d84e11e4629020b1c58321b6156c51e8a2d17be2184129858f042608d42f183dd02c528f652e8a3d29fa031c5024bdf83ea124437186db145a18d45ef893726ca0ce440d8a3b037b06f42814f3faa7a02dc06288749d6f047c2304a5f9d6e297c17e89ec9d6f0be417d89f8948f291c60e4e0d85f64ae26bbc0c702dd32165a28b2385022c8a63cd4cb0b5d2fce642828117e531de2c785e30822447c1e8850897bf18d417a94908773015c1dc416397be12442e486e91aee058c5198f67222e0eecab790311e7a098c9784a45947a28b65168a4497a72f4c9888bdf85fe0bdc51e4bd3a572297a523c28117a501862c180608f23186c539474f86ba459a055d48d0155129615d8f0888eb0d241a38a1480c3031c03043c7a88242e41e392e90051018603083d10ab61b6c23a84a504aa163c1c685e3039a5402252c475060601841e8857d091208bc11982eb0ab6027cad885c9094a31dc523849925b2457c2618339069e0d743a78afb05021bfc5488ac115922aec27686330c3654e23a7c7912a0e04243a7479183e20a0437f87910c66050432c88550ea654440ae4a478912291c127835d164e04c4adc86291d6e2f7a593d4812b3a10fc54e954716211e463c88b26948f0f442ad8a4697b32f64140958897b32f645954c77ab62156c119822f00c215f41e884750606129424482eb14fe457c1a78e0c94ff0f44244849f14fe0d3c1ae8e07197e278caa389fa94ff1b6c3748259071a023c0e481cb2b46444c24344a589120bac04f84a5148e0dd41758339069e0d741c08f3e948f1b6c12c838d041a023c2cc93210392072c0e685e32b463da4218839d23420a54ae24637850230345978c7917b9129658786db14262a24523863703d2049c09f834f02ba457c12c838d0ea22a142cc81cd10361c142f18431117e0fc453f4475ab623044443806107a215f4244822f05d6156c04f86db0dd2340c18795c718ee163c2f18475231e129423b911f1589463e187814f258220549d24475910e1ba423a90a3288254cc8c74c77ab62340c608848905d6096419c8c7703e246b424c84a52af618cc0a0949302ba1d4c42a86590dfe31ba8d6c339061e56c46818c1107a215f4244822f05d6156c37186e9158a11dc2529533029e4b049d290d7023e2054a47835708c2165c99784bf2ada130c8db4c77891211d463b8ac50932463e519863302823c8e0b78f2298ef122463b8a56a23f1044204850f039a10c286dc7030dfe2972851c89b04fe22325edc27d17b528b613f8a2c878f037c85c83c700cd3d3e31a948702d219fc14490db109d3ade08495071d6e3af25efcb2d17b6545c6094791824e2f7c30d95170f212f7e5ef94f917d13cfe587808705022cbc5ee94f917cd3c8e5088a7714b938364f88e07aa4628fa666c1e9024e51ea5eccbd92a2e303a660cc0d0502333265fca8713ea290ca8b8a0e99071b8c36d911e98f31c14a3e4c7784fe31dc50883472ac131de51d827f29ea2842030c0c700c128ee51d827f1515301e10085ae80c3160c030914b17dd301630d958c8c6f18dc5874bef96062fbc3fc4c0384fa2ff25f7d32f160756c463f4a7994ae09fc5184a7783da2c0a520ca2f13fe28b40f68635160511d65178a3713fe1c1c09391dd03824a0a0b7c27f0dfe2814952865880c308bc11982eb0ab6027cad886e30db6172437480610b4617cc12a82530b1e178c23a8303071a079c0e481cb066a445c0b7814313ce0a0450594812ad62c3a505c785180e2fba4f3d31514f2520424589f282df279c0b79481161e56742ff80f3153a2b6c1a08e4882df290453b8bef050232fc0b78b6718ae13b45054bef9806) (ReplayFast.packedGroup 6 0x2ce45b3861b0cfe12448ef84c3098a12f45b241c396562cc417e84910d9e130c26284bd165105be9508b6882bb05740b781270386315c66784ab2aae130c25e8c0883870bf43808491238a03c421d8a0a82df0a0417e812702de303c5f2861b27ba4b6a0b7c2fd0dfe124421f91c482bb3304093815d18b20b44668415d85021c1421f8be70eb23052094ca3d02522c3c4f189eb13f6520430d867f0996477a094c16f0252057454582cf150505be5098a15141e0bf436784c3098a12f4506415d82521bfc17e812702ba130c25e816f150e555c53e416faaa6131c540415da96a2a1c2558a4e8253294c54695bb2b09021e5018a05068a292a030d5b10b92018419c8129069e0d740ae80870386566c1b4863505e20f1c54e8adb16220a2433f86f702dd0f1e17886ff050228b45488abb14ee2b24a4082890cfe122496d94210f3e130ca8f41c3838630ac1408bd4859f0bf4a8141c38b920da417b8635059e0f1c5b58b390dee0a2433f94ed0f2e1e643d0882903860c921e3cc4d040f049c09f82f7040d0b3e1408b2505020bdc0f882cf29fa049ca8b861b09120f1ca1084c3297206540b48be2878f0bdc5f295152856525ca7642cf827e0bdc5f48127040f0a240b4954d29da1b449c28796810f2c3c043861d1871021e0f88375059e0a045b4808718b23344093820705120b46ade84aa859f04fc1778be7165e3054144812725b655343d186d3059d05762e494af14e205744fb89e913c627ac4fd86ff06d218d4144867f02df4b6c3d187a10f3220b40e2945082bb28fc53894af02ba284451b8a51180a2a2a0aeca71295e0574244849102de50845398a09098607a409394b9032a05a4526416f950e293c5078c051469057653894af1c0d04a603083392b62304468185d916060b441ab81290912124456284dd02dd04a60f8813f05ee04a4642812702ba1d343ca94ed05122f82168cb03061e56c46818c110bb20bdc997886082df1b6c28440ab8c5e4932030c0612b6202ac8af8c111a061764187816f22be340c17b81312af613847368c8501e256ba0b7d5b122be176409f8c1105ee0da437190db14fe05bcacc8a5d142228dc3d787ab068e1e641688d6929da5224132872d050e0594199416fab62457c53c41298c6a0bdca4840ab80c2097cad886db02520e24119822f0156171c36d825f0b1e095c106855b02520e340e681cb03ce0e2417585e3083e168c371816f078e18dc2ff80f3087e050c59384770f1e2d8231bd48117b22ba414087848bff17242ff43c78dd2445c1dd83d708625154098804b073a0f1a2ffc9ff0bfe12440a18281158117fe4ff8b270bfe5234618416f84be1b6c2c782570ab604a41c681cb0392079c1c482eb0bc61b8c374816f197e1c043c986372752195c30d8a488c6f1c0442a884f103e1e5428184c30c6e093498d9455079a105231bc4c3066647fc1438a9929da18dc50040ab8db656c4030825f0a9204a41c4823305d6171c055416f8912445c4f340ab961e29c466080ab01da03c472282bd054e3984a048e26825330445628d032b2a1c0424885d905ee18d409f93a910aa215c40f87530f6a543c64d80f3025205bcacc45d98bb229125a4c34106862d22605c34d2aad300e2478c9694070cfc1a58a0297bf541c57d4bdb8c361bdc0fb82fb25ee4d3464b4a8585763c7a53fc1f303d2281253bca9115922aec7a78ab894eb2fcc13e8c12948f07a4521c1272b65290677282ad1fd128ee0fd8506946728ec5304a0b85fa1244380812723d254ecad694b51996130caa047938e022844a9d8a8a8f1f12440fc8701024e057c3a8881b117e140c261878f02c70d740b1478f83f21c04248953b024e13a4ad68c3b199604fc8ff954d18b518de0fa84910e0254eca7e8a488b87170c29c45d9948e0a0c5ed42c38b8e1b0a0b1c5c722cd02ae0fa84f9141633445b4834d028654aa030c58301561b6c03081632252072c0e481e707120d741a78339071e4b442ad809f2b621ba42ec948119820bf431b8c0b18ae2d9c6678169024e186c33f81910f1e1d6c61a879305860b9231bc2fd0dc60a045958be5181e049c0b4955703223024a5c84c32a9e12fa2ecc0ab0db601840b1912903ce0e241ae834f06724b4404f85d90ebe0bf431b475f8e0228b454e8adb162205a4265867f0ebe4b32516c281087e2a4455d8759159118de31b88618262541c08486291ded18de2488701050210fca7191c51036218459845d981561b6c03081632252072c0f3838906ba0d3c19c838f25a2156c04f95b10dd22c3c2ec82ef0c6e0b941438a0b18b233445b495bd2b09282e140843f165e544c60a4637a95618761408bdc8bb3187417290d70bb2122487586368bb354ac3828281087e176230ec61d091228b431bc1430502282a30ed52b087e18da2ecd1c5165d02ae2c186db00c2058c89481cb03ce0e241ae834f06720e3c968809f2b621ba42be8a33015652bc17290d7147a176417e94808bb31c0417e89e313f656944f540ab813e1b6c968838f07120d3c1ae912903ce28cc19c80ab29022a0c51a8a0f149e2a1c09386ff02d2186c33f819126621e3c3ad8a7514861e4c16190ee8157027c36d92d1071e0e241a7835d2252079c519870101562844545953f13ed02ae04f86db25a20e2419c834f06ba44a40f3838f1466)))) (q (q (q (ReplayFast.packedGroup 6 0x10bc21886e92307076c24350f3885e10c4371929c9b6b06049184d9f89b212e26a2cd9f1a8a0eac8798db4a1ab537486a8b2ea1e713bc27584e9191a268c65489a5077611e4a8d8453284d36d66cf8da589da13a46504d9f89321fec24c942509de13b46444479885e432c23c83c503aa1a3c2604d99aa3610ba347c68b0d1e14e26a2cd4507e213b46cc84ef191136666a283f109de13a424c8c8c9a8b35143fd4d8381ae10d26acd3170765351627584e9093232a2619c2f721de30ca699c013004a04ba687c00f27c533ce2ae86450a71339e38685f68ff713ac2768c9e8fd713bc27591828fcf1c5428447e58b2614e23f1c7e70f911f4601c911f0fa20ea21f7c4ef09d602242c683ee8a771c3c28444439a9e43cc6d443ab875615243f2853b09de13a46d284430fd61f8c3fd84408fd71f146a784071b31110e29d8ce719e6110c1608d0e888714846da803709de13a422187eb0e824c7c15e8d33055e360c6ac811326e91f9629d8ce70a9236946cf869b1a8a13bc27485e90fca11028c7c58b2415460e3e487230faa1ee41f480030751447e27784eb223d14ee29d92eea25b13ac27685fb089536d60788d44901b13ac27685fb1b5220342254da989d613a426647fb8bd23512249c4eb09da17ec24983a6899b1a6c2664493a39e112a085c4ed09d2054c249810b0fda1fea6a7c4ef09d616241f34ce7a25a339c27784e91b521f243f38d4f088536a68968ce726be36a427784ed1b6944b69af83db1b51447e04283e8821713ac276810b089943ce3e2880a9b6b0f346da50db822a00a2852c4eb09d232a27f4c7190a1136d66da8f4f80a20eca7a4c7e70ee1353e0798d4e9e7f1c441c44f238b120fb23c5c7050a091e260fd91e48dab188431194268d330dc432186f28b7716d42dd45738e0a10fc274878b226e1e2440f883d0daa455434c85ee8ad315cc2b485389d9f1b6c21a4eb7a14a08b274bc2c1055e3b62713c6490909381e93582988c1f26d430d89b08c17183c30586f29af719b49464d798bae35de38d8d698b8217da668c5610455333630286030de5332e336916a8c7f033c8e8463d9af635e40f245c38c7e18f429c45b78b6e170a660c5cb087a17ba32cc633091e196265fc641194b0eec88b8c9783b610d2642d37921ca4dca63fc28313cd31de0a0848f29c9319e38b947298bb15b462e4b7b8e0a2dea62ec5790d051afe38586be974b0eec9034b7b83f210fc28340778c82121203ac4590981000603b800100e9289e38a849d0a11285e50b8b7b144e09f45d24c59844231fa62bc59307f930f6a908bbe96e703bc7444a1796e60a0c13f8a1696e72dcc1408a1c98774bac01491b900ba09e261ccba714520a0c5e64c37841609ea61ac1f7149d30661a18349187d30560fb837c98274c146914c0f89be511a604c43d245530162e386c497e715ac2ba868297df053c93b90eb161e52825f4c0c703712f9e04f825c97cb1b8c36b85f697c315cc2b4868297b30c541714b918e2a16ba5b6c5490a4e16448a6858696d7062c0c78ec2967f2cfc61e834518cd2da658a8ba9068a2e425b2c33f16d52d0e1368830967700bc1d44a538b32294a598c1ad269129fe0f88a7e965f0bdca764b2b8b9e48ca594c54128c52c9e38a954496231934a684b0f8ace526a581c14925d112b634784ac95eb0d6495d4ae989d64f4230cc4ef0c312b4687983a2905b20b46594acd881a097a564d56921d52aee21c8c9109222bb254ec55b0bc52a6e1dd927694f329e46584a9998da2d042638c6a95233f8c546c2c11d9920c602e8a348fcb1f9441885aa9507035407e4a818ac6089a528ca5113cd29e6a6f8afa94ef1c148ed85ee941b28345d14a7595662a9c13f8aa08bd71c142f5850494c32aac5df84911775294e2b193f694a3211c4264a4fa3ea211c4304a4b81124c62524cb75173e09fc5de4a45914e244c246891a947b103435f4a378a8a3f9a51ac563045128b62a285471f7928569dd86009427054c7674a0d978e09fc5bc42f585ea2b32505cf0b02a240a2501c051009e3d22500c6131d6d27fe01d8dfa93f73f8c15b8f9c916b16642f147a38f4622d24f5c2f7183122d6aca8b428de31bc4377811908b91d7ea09875f05fe2b423acc8b50eb127a60b584c7282d279e383837e93074d7c7db48b5ab6a0bfc45a48618e0e17ba42ac70523b1213638385ec905b32942468afc9053211c8fa47f9a5862bd457c47a787360e641ef47a3ab2a07cc0f68a9a8f43030420b479b848605d41aa83348f2f090c1ab82588f270304a0e478f822a18523afd413186d1d664c188cc8ea71d4c19f834b16751d4e5b6833d18b91b462a794088caf186c31bc701091651aca08462f86c6097a30ec6f10dde16641269575012607922ffc3670c6a0bc4144884d0f361e9c2ecd45103820c92270c25b0652097a255ca7505062fca23bc4dd083901862c18060878f3a5c0768e3485a31704abf421b841a095a0e1c34d14c101ae17e848f0c660504035416fa1ae4b020aec057043504a698d825a80c31b6c03092d102521fe436d92d1265d04a603095b10db64b4463f4061ab621b8c36d86e900c22fbc181838922520e3c19c834f06ba079c0e481cb05ca0a1c86b812902ba2c3ca4087010ebe28b40788a9d15b61d64588415d82ba05bc0e1828116d6) (ReplayFast.packedGroup 6 0x196c57e42c38986131c57b86870585195638d83888aef2aac6b68303159e15dc19c835d069e350c57f45778c9e34e44f88573152e457c57c865515b245cc55f8d81069a2bfc3888689071a07248c585c70d821d3c95b84c304be027c85d857715f5360632a8ad922e62afc8af8af91a7227c42c18afb087e0a047d54655a2be35b41818acf0ae62a5c1a0865505122bfc190858315f50c862b98a9722be2be469c89f10b8e0c8426184c722ce1a1c57b432182d245548f58817013e1e7c12e8237064135b66ab8aff071e193c69c89f10ae62a5c314958b069a195456c9173069e2afc1c48fb30e360a0457d4d5786ba3cfa32ac573152e0d0457c864f1a7227c430d867f2962195421f85830285352e38d94729a87176456c4d39ab622aaa2b9c57315fa34c638b92d0925f1474294862c8ae70d6c8af81ff06b60d7c57f836d117222ec2b989f122a602f436e838715560c0c5678d2b15b205d4447892f0362044c94a91248ae70d7c57f857322e62b6455583e5159e34ae1a185d88ae72be496886d703fe0d6c1c3926915f6193c1af8aff157e0dac2e6828115560c0c314861b159e3ecc31a83430ae62b64942915c99f30a042e6870516f610fc8b14cf194024b02672c41518ae107266ece97200a0ab47874cd3994e123c57f4cc98a4e147c2c34cbd8a56148c2c34c378a5a14942c34b6b841a30da580d0eb21611b4e93b8b0f16211a9632182e4847b350c67e8b6b19ba013c6d38d570d4a368c3698d310b162c042a0803104221db43bf8779047a0a2410b4b6b9a861b4c580836f06e632f41198b6b16e132f66d38d57054235b25b5c6d31b4e355c6a18b0106e20dcc1448b6e960b03b405246d39a861b4c6788b6b01da337465e86a51b4633f4594876d0ef24e245824cbd86e60dbc98d8d970d4a368c3698cf10b12350c5b58281186531d601a8189015130ce2a0933d16512dae3698cf106e60dbc98d8d970d4a368c5948037163b51bc3ba46d3849e4d5c6c046a5a6ae350c67e8d8104a234c458086a519ba013c12a8cf119a61b4a352cd431b02094467e825519e24c7401b86a500ae2c161ea8d948d4b34c467e86a5160333f41318d308e271c4c2fb485783e607dc4fa45b78b6e1b02427cb6b1cd6063473d47fba7da104a39dd35f1b420f346d9873b26be36842018dbd1b96108442784f7191e372c42b87fb1bbd215e9af8da1081e1cea427d35f1b421cec20786ef0dba17da3fdc5e91a951cee39d8ce50ff60f6c6d047fb99f200dc2a392ec8ef74a64425473b99f200dc6a580ed0ff636f404280a50ef61cea3fdd3b51a7253042a385411b4210046ef479584c61b4a3bdc4f509ee013c0288d2a88a317ec22846d381061a9635285150a261b2e3bd823e8d4b0844333876d0a2e1dfc11f4667a67e0842329cab3024e2c722ecc2f1051218d433f86f70c36176442786528bb31e543cf85d88cab132c0f791de89ab2dec8908c7e88fb072c89443c58c8211fa1d5cde5055e37c20b0c3ab078a058427784ed093232221d5c16109de13ac64583ab0a96058427784ed08fa32241d586030c0e18141e2848303a6556223ec3c508fa1c3c26a850888fb0eac1e286250e2a53da215c4d90c5105fe0bf91e4878b05848ed437f86b649a20dfd2a30d4905860b083c5194a06fc6d2423b8e261c34312416182c20f141d5866704761acc31441bfa84a05861e281bf0e3a058423e837f09322c021bfc3c5037e1c740b0847d194a2c020e2c203070d06fe1e2847d02c213ac27484ed19760bac36d86d907760fec5828a011865058623e864f08560f1436d83ab0c2e1b4c27581bf038a1b2c27684e90ff632ec1dd8ca5086a122458280d70caa058453e854b10ae03cc31287b506fe1c4463e47fb8756152c1e2870f08fa193c2158625075511f61e2847d09d613b42748cbb0e2a32f223ec47d078a1b6c1d584eb09d233243338cbe88fb0f1424c8ca488f30814285442b88561fec1e283ab0c0e1b6c36c83bb07f510ae1d58607078a1b6c36b83f1085e10ac86543fba30610d21e2c3ab23ba0f1430383fb077646b21fdcc7509d613a41f88ca8878b477463a84e9214a0fec1e289a308fa509c1f8847888fb152c1d543c58756152c8ee90a507f631d427384e913460f121fdc39f073a0e6c6cc43c5a84e0f148ec868f0a720fec86581e108fa1bca852cc75214947fe1f883bb21e547766d28c7598ea12642d781cb039a47e263ad4250ff52c0627584ed18ea0bfc580511783021a4c1994d458c82126c88b447d8dc211f42154c97877647423f2c39d0a9e1f921d5cd45192e47fca7b923123fe325c6a283ab09de1b6436b952d241648cc28581c9039612fc25e91a308a6261c8ee5233992e134c8ff4ca58db61b6465243c58a5214b41e291d8a46313bc2768c89241747fca128c96a3ff476c27684e923fe48c48ed8d4509da13a49055231a3b6325c6a283ab09da13a41cf923123b613b427491fea463328422989a323b1482e8e88ca0a3ff0eec65051e582f600a28eec3f70a71476e27784e919194766a13842f086a0fec0ed8e270a7110ae0ea842b09814746240847f03b61ba421a4c978ff6351485284ef09d6325c1dd8c8aa39f1c3c26e8508992f13bc2758c970396073424286e9086a322a64bc5af0db21b6c2428c97238b13bc2758c8aa35b)) (q (ReplayFast.packedGroup 6 0x462e38883532a96462a996d173265923be47784c909962702477c8f3098a23ba996c3e5265a23cc46e88d9098a34ac47788fb135e0724967532d8992132c4e08965129226bc69581c9259e2742907c8e709962692410c5c708251f7690787dd10414c76320952ca63312748e752e7868a4b9a6cfc39d073e1a1c6cf53118bc20e6c1ce80e1086d4c2e2ea842e9e073c0c473530583f60cfc62a5239a50248e413346c787360e7406580cd0d8d4bc6248848d25e226c4320899ca5ef0e6c1cf813f02824bb2978c489091a54b44ce488f911e46f2977c399073a1052976c93f25822672363c9890d8e24aa781c027002a031c78152e9804e0054781c13303713bfe77d8f0309463bfa09bd3af21ae046c09b52cb860a0e22961c3050c860b940e5912aa57742c43b352b9a0820acc82f52b1a05a0ad478752a585062e8a951c2bd165d02ae1a280aaa543080c895529da4de2f1a94cc1ef098e46c2942c09907f908161028b909203247c480827f12112e0617c8b808d53132ca61834b0d521eb2937ca2505022de291fc39b07824ce46e552338b1e16443795231a9ea27f2910c909110a09f4480520b811654928f2c34d059d477e550828113c92b261e0864d159147762a7876a9dbf3c941578edea3b70adc1599062a3b317142dc8538a31f13946725183a36e28928b3c5db0a72165413b5163896612dc20a4e739e3203c4739512585261852056c17103fa079408180ad216d316e2c7859523dd31062bf8314960310cc5804b6584da096a59ccc4116ca2ce41a58c5a96cb0cf45b24bb1976210ec5e3474f8d121d3a0afc12702bd2cb6508827d165944862858509039a1b6c13b50ed8d76107286dc2fd1bbd430e2478ca2a14b1c546034ffb93ca2a9c1418ab29edb05246e54ed78c42188c29c4e9786b645ea6f2c34f2761377e9af902895cf10fca584ad395a60bbc1768ae69bb72b14681848d14b12f761778bdc9bb30a0c5cf4dd796fa0a045144c1d8e224db2569cad305f230726e9c64305d1372e32084829b67098c6d94dc581e24c7a6b1c52f1ac5115e1cd83c10292120c22b85388fcb181c3f24dbd84be023c12c4ae186422b826ddc5bf04b136ce01c8083014a1ce43a0877f0f8608fc28a83a89b632c3c858867b21de46ea578c43b15e1369e86b90ee9b47035413c483f83de131c28245ed907e17b26d0c64d2a11365e7c782ad1da5363e2588a009ac7091c438432786860a2484e92cb064d35660ab932a9a93013c9854b01960246ea69bc22b218e017c13b4d1b80a2119c6ac844c99ef154c3164ce1855e0af41608ed6965f2cbc15682bb1ff52cbe78382a71dc520e609f9333165d065e0b48345032d1e5626494ba82df05bc87747778a3e14bc3164391801e010491042a994560a0c5d44215842a37641548d8f072233dc1278d3719fa37146a486e78a82098c2f494cc8723352410a8dd9006e0e4467e836f06e62ca43b687750efe1cfc3ca8d3726364c1c6dd4215842a08f41548d8f19fa095467b80370dce015c0278db1079e33821c8c2a91b1e0dbc1b6818506c60e442e38dd887230db41548d8f06de06141b1869719fa0e442a0877719ee093c69b8d4904c6430a3bbc54106da0dbc1548d8f030a0d8c1c886970b5b16b441c877716511e561318f6c87230dbc1b9858b0b1234dc98d8dba85530e443ca8d1b05524d146b14b35967a2d2459a43918f2a0e4468d4a15818e06da3cac36f06e230b41538d628dcf33f41288d370f2a35221c8c2bf1bb5085610a8dd907221b9c12a8cf68dcf08546ec839104a234dc37386b9007e0dbc1b68363030a304c8764391872228546b1476b8c0e18b2373cd971bb50e461b78371268a376c1608c2d1a3508561b783711b2e376c10a8d251ac50a36258919e842b08541d08d0d0dce34dc01f853f06de0db41538d8f03560d8c34b918f042108563738d370b1614fc1c88cfd19ee00e4041828d030a348c10a8738851b1b9c69b8cf7054e363c04180390b1614fc1c88cfd1b4208563bf93711eda0a34145876b042a1c826d0c36f06da20bc9a8869706c51b9e3738a15854e363a373c37306de4c6c6cb8ddb0b460e8412786e7142a1aec20d46e79b2e376c1b9836f2636093c3738d1b03ba07840e781d70366332c151863c942b0dbc1b683628dcf36ec6cb8ddb0dce075c9ae84bf1bae467c6e984a31429366629784609b2f0dbc1b882c1055e346c6168d629b2b0d741c64d818f661f7c21e85cb019a48fc066843d0f661ec43a4884101ea330404f85a308310c8e27a926e859b132c92681690f4a040c3ae809f28290706144881b102e1e643cf83250646070411b82cd042609d26b6c7191ad1293e141843d149d1e4e06a879286ff07fc1bf4d43a19a04ca69ccaf506661a343164c4f80a2156403893f52561302602190da8ec30da409f876095fb32c4646843d14d91e2e0668c088ae70c54173432195560b0c57d85770b022bf2161c2c31a862be2161c573152e34e44f881eb087e1c146c082c31ada1e2c04f8c4f157e45cc56c8573152e34e44f8843f29622bfc1a08d810aee2bf438b838906420c141448ace9b0315cc54b835d069e2bfca588ad89adb34e44f8843f0ae62a5c0f582c30f1642ec40c8abf226245cc56c816906825052161c57715fa1c5c2b98a9709960b0c57f4d438aee) (ReplayFast.packedGroup 6 0x6b445683610a6a148c31683390f4e01a44da88bb0cae0d6c97b82eb29b225da456c027002a04d447388bb0732049c452d35f1e1521be81482a11ffd195e29a802707320e7443782b70542404c844907b053a4d4c18b83290f72195c7bd486f8a6a009c1cc839d114a40a414e9353062e0ca43dc877f10dd22968788fee90df40dc8b78f66835b0e640d6905126a61ef4419886f073a415c1cc90510a6a148c316869721a2171c830486f804e005483182c102663c020d6c1ad054e0aec9af886e911f030420a486f873200547ff93db1e1506b60d682bd057614d40138523002a138c31681331e4906b61cc839d03591e96018854126751d8637d8bd68eaf1c5c1c446578efe45ba31bc4c52779183e1578fe28aef17342e58995262224c22abd14500e514ae37086d70ced05762ac815c884b138c20942cf87360e74ad442cd817e170420b41c187320e7426f81ad818e10520cac39b073a4c2a0b1c0c104ad00760b18195035a25dc9888027002a0e6c1cf820322e604b400e927922be0e341c3871705d60b3447188fb114a23fc47b88f30872070430d81f5258218dc47542cd84060e3436d91ef046e14d429187170c4e457c8b982cf059a27544e894b311890b3e1a6834112e10b368b982cd12e225b416788b0859b080c06a82cd084a278200ec203003a14ac2ab92cf225608aca34824f2395155e4d88015004e04b447384258c1e14d4291862722e6257429a802722e60a74212855710de23422abc1271dc60a2449f442582d20d9c29a802722e60a74988839b073a0e7c9608edb0aee0bf40f481271e2e347c2ab8999137a334c212924e8aaf049c0f482fd0dee4cc44ce41c191ba23fc69588d8835b171c0b18399073a1e820cad21d02c725dc0b18195035a35e447382c5112a130c988839d073e137c8b98e9706be4b4417586d70db61c5c9bb87612622195c4ec89d112da155c8aa83430381195e69588b112d225644b2843d29190b0e1a8888e853f338459741ad832a25dc0b18895098606b414f88a51d2e0d6c0ff931122e60e3438b924306fe23140fc89930cae0b0c4a646578bca07e44c99155103220ec16189531266253c33f834322fd0b0e17585350a4614c4295839b073e4b0445e88d10cae233214fc1ad06be22920d6c1ad06be239a0d6d1732622130c44a829f07ca241c29a802722e60a7498884c3112a0a7c96183e5124214d4291802722e60a7498884c3112a0a7c961862707ca46741cd839f258222b417e84c3068619fc37b861b22fe218c42881ad180623aa0d6c35b1d3e06b4597429f91b2254c49981ff24864b441ad837f06860e1c4a4871713260bac4a784912a3906564bb8163112a130c988839b073e07ac16191730f4a0a7c45688ef127624cc27780cd0686049c1b381690cfe06543ab875d0e5a219409c814122fe250c4a78641090d23be29a8027053a07ac988839b073e4b041f292c312422434483891505fa123c27780cd06ce05a4093924e915b254c1f28924853f1e948b988952622009c29a82c5053e06144568999266625c2456c8ad12b91d8e09f83690ec64aa2456c1eb0986290a3d2c89526221e9406688b68f4b45cc44a84c30f4a22b41f2919d116205a446883450cfe07ac0c28535004e148c00a829d025a4b0c46686270dee186c6fa81bf01da365a3d2d31111de45cc3d28169116123be27788b68f4b45cc1b481eb11a222c41a288ef038e1e949b248ef8a6a148c298852b07360e7c09c8145117a121c32085d9119923563748274858725dc6bc897722e6058c26e889509864c4426c89a51312033419089a11356257497b92f102d61c141b3887282c722544bb82c302c5230646089d10e0a2762460c6ff0e022732437cd2b11591d864ee8971133227244f088d112a6172c37f836702da13bc066868103e2520a161c0c706b64ba20b1c97726224bbc04f917311aa0b0c96c8ff110de1d844da8535003a148c29587110b8e058c6ab835d071a1b8c36281cd04f208ac182862a8ec323bc3b0486fa692093c9a6476183d61d840cb89068ec344c440c925312390b0e8b9809f07ca1d848af838f2a6a35e4a10833906ba0bac244886f02d20b0ca74893e85870b0c464486f926622c44b6951712e11d861f281eb22e6027c9888ff11dfe23044ac8933019a1d844b8933d10de131c4b0476189d2494c40c88232262251419c9349116225840b58760928b4b34a0c933890df355c458830910de25b2460d3111fe245cc013853507ca0a7c0f5816929620d0446084c7283247ac3ab91310f3e206484e8505129a1c042c0894e918313a4460932f12a5230699e8d57128a23041758309291a271277fc3e503d645cc04f896512923bfc4ea932d032e1d5c3cf936585124b6a77fc027073a0e7c99e835d21422704462812706823bfa7f8c399073a104c2e08993139a10f44c74993887610fc4c948d5a2e64c4447188dd11aa0f9446c936511e610ec7f85365a2be54d419c835d11f6176447f4ff1a2e6009c29a83e5053e236446e88f326ca23ec1848d57114a23fc1778289265a3fc29b2c8a526af0bdca46534d873a0e7c4d784b903aa1b8c13b5349873a0e7c4d784b903921b5c1c6533f9d120abc73b533d873a0e7c9c0533992c205944d7533389de4cbe14488ff004e0054468812d027e049c177954d1d7d))) (q (q (ReplayFast.packedGroup 6 0x834870827301921ba495785c906ce11bc47e89db12a2271c0f58169087a11c431c81450d0203ac2f3914288df0d9c277892925d61ba4957820d041609cc06485c921c219fc4cf89a711ca24f40b686f903d611ba42ec99b11ca256cabf85a3134e11c64d9816906ce07ac277867f0df24b9c432885d0fbe071c4138471284522de2e5843910c122c676882ad1f191e56106825904ae168c04f8794915b168cabf48a9841e08341ab91ae912b031c10d488f8a6e14943164887841e08341aa88ac90e7027cabf484f86ba08346dd482386ba208610687b58b8e096223ec2e305c21b6423e4163841a058a1cdc20f165d06060c0839a8d9f124436747938ac208c48cb46c78cb2500c63b4693891a2312319cfd70aaf0b047654535a15e3eca212c84f23690e7674e905b03163bf21cdc20f041a1a4c19b437b83da07ac44641ad86920d1c5ae402797762c5c5cf94f51781008e5de8dd9144100760a881551c3100561bd81ad003a12744d28027002a04cc1cd837b035a008c00e866b0cea4b921cdc42507360e7421c843f112a56a44c444ff887e496a21bc3091aad1096488858313550e6638488ea832b170412c4023873222a400e802305d614d401382f912ee1c5c89481cb053a1a940ca439f8f8a292a011c2f900450e662c2801c86bf127496e43598c860b9a0e0c6fb0a050656177893e80470bac00e89770e2e0d3c1c4401d803a239c011801d032a0d642718f028047008c4ae401d804625741cf839d1b6a00744d888bb05fe0d940c281c10e020dec4d092f706be557c40d86c70ea2225464d80692af900761cf839d1b6a26c40e0870111760dec00e839913424bdc495955f0196033c31941c1838226921afc1c113620dec4d088e711b22692166c0330aad07061af8195804626c41ce839f084a25744da8db50dee2684275867d07320b344c4819503822692166c9b5073e0e74011895d1b6a268427581c1073226d41cf839d004625746da89a10cfa13ac4d886f7084a0b341bd89a5098a13fc40b88230f6a209c2e7892b119200721ccc36506d622c2166c02313620e641ce839f02c210944ae89b51b6a1bdc4d0867d086e26943c9898908760b3444a84e5111d1e4e988819506d624aa166c39d073210ec21c8895059a26aa21bc9b502c207060e088e7073e0e74011895d1b6a26840b584c90cfa26c437b842506f622ec97b81e90f26262421b892b003a0d2c17f9490886f0dac21b479383d24bdc1cd839d262210c449580c906d621ca27fc70109fd0b3e34483572349008e01181c10f26239a011c02313622084695893e832b0dec98882cf032a24ac44a89ab16f617348bc482187360e7c960837b093e06b2011c02313691e4e01189b5030a0e741cf87930986483c26489a1135e12e40e486d70a1d1e4e45d8425068a26c437b867f02d20d9c0f492f70f2624ac410898910e60b3c065889490e70dec1cd839d073e21cc4d29425235a10bc45b85c92285208627784368f274bdc0f489b106f64c4400e898905fe46dc44384ef134a1ecc0e3879311f518ce4c482cf1129008e6cf80228a630bfc0f98c7e884b26c41cd839f0c65008e011835f87320e7426e882080470d7c01185831231008e1af89a50b7a0c5c4d8837b004614c41cc839d0e02109447388d9098e20648988417013e47a492b8339003a093412c44258b7a0e641ce842486bf26ac4d089a5118223cc44a82cf06be172c4c4435f918223cc44a89b107360e7c47b843906be18ce319863525d90d7e34084eb06ce0dec4139471102e239c51d835e91ef0b3c4c448f38d0213ac1b389b106f62dec40b88f70c6623ca47bc37b16f6205c27589b107360e7c4ce92c1127e18d4479c8270b961734479898891df049c4f448eba23a28ea471c1f5238d2376030842e91b31c0445f48d19d720abc75e48cd86a222b2464c34905f61eda462c141286122de27684eb136d221e17f94c48a1b1c642fb44378b9e4d6a1bdc8eb09120e6c1cf84370902072c1bd952d0db2143447f88c486bf0d7c4bb482b8e2236523acc5cb149d10de4ce837b091210dc3f388ee886f233445d437b91de10dc4d8837b11ee26721bdc489263a0e6c1cf92c110561d6424081db2a5a1ba436c837b073210441ef85f7197a08c403f823304f2221c41fd35f1f2520ae244914b11dd1eee24b87bb07491b1e06486c68bd7097c12d834f049915de383827f0be10dee477837b11ee26c421bc48911c50dee4ce837b11ba23ba1bdc39b091254b4374839d073e12040ed843703a61b8426088d106d218c498e84c3120e23642f588b711820dec4e889c5132a27844ec857709d219f421c882b103e20fa1bdc1e907360e7421b836909220bdc4e0898f139a2754275816b0b9619f4a418827019e1eac1bd892c916f0e6c1cf8481073224341ef45eb87320e6c1ce88c5116e07bc1ef84170b4617ac464890d8b0655448ce45eb8872172c2f5490789ba23ba47fd2f1134923ee066889491c72c9c47148f7891e22ea479d311125523be4d288eba5e222ea471c39907360f7c2c2919c91bb1224a9686d92406239a46cc4892a5a1b641cd839f299212021bdc01d298a0dec19e922712e123461cd839f258224fa466c48f136122f632182e29163007449548ad82ea0cba3d3c2bd05763c9232bc71722a5148e0e484c0835b) (ReplayFast.packedGroup 6 0x7dc63f407582f601d20b0c1611a2923160b08d9a9183058466f48bb82c23722456c1611a51227e0b08d5e9137058469a489582c233d2444c1611b99221e0b08db890eb05846e0485f82c2373a426c1611b59211e0b08dc69077005413080c9237120e60f791b0840f0d0410348218df64a3a3f0c2f1126d1ed624894fe8f5b191cac34795841e55da3c5c2f12a2d1d8e1a695528eb307a4a89474b8b9653ca152c4c505491aa632388748d470cec5a444778b7a11da31cc0df1ed117fe33d94748bdb107426d83fc88e30324238827d050225f2238d0a3019111be107820b027e05044818da11225109e387925c873747b489c826886d30ddc38182eb117a273a198c95502d2237a05ec82101790cbe19884cb065d0cc647684c511e10cbe26489be863f13249544265a3da305444c421b8f5644dc3d9836b019607dc42f82cb038d058e37e8c1524aa220a05ec163121e02f42c28470817b009400980bd112a23f41a3812d119e049c18f40bd8436031c1758349017a07b437e87950736083412c821b055e53143d6883b03da1bf42d186a904ca1a8a18fc0c9041608347618ebb04c63ac205ec34907361bf4175820d04b2168c10d832f060e235c05e828910a6236c3d68181107623b495384c3098a0c7a197c0c90a6e1494105820d0c4e11bc47c431f841e0834198832f110e1b5c0e4850f11e102f60fb81f3110202f44514265813e083c10686790cfe0cc44b1895f01821704a12888b12ce1e2c4ab4163921e058c107820d130a086c1b4842712aa0604197831f110e25e40b2893509d617b40b188df019200941058013116604b40f481270ec63b0c1328eb08bdb132406388de8bb3083c10585ec884f058c107820b084e24d42ec85ed860e22f22ecc163130a032429b8525041608344c0862708df186c7d98f4104c63daa213c28907370324107820b041a3d7c7bf82631e690e2e0b08d8886d3058c1b48163130a221c1a688de86d32254a2d41958df2109a0b1c16303290c7e107820b041a0cc419786e129dd0656107820d032a2334064826100420e6a0cac46f063e0da41c5819512961be444480c9041a235c0f5821b22be096404f89470b4613fa18fc31f0a6e083c29289270eae189a18fc3690612149429b862701920984107802500420834009831f254604b4466839b818e4cd218fc36908de0c2429285370c4e17b4064831f0502083c106839b119a176430d8fb28bb3083c3f0896a8737083c0128013025a33841cd431f841e00941068013063e227c2ec861b11160e6c466812c8bdb065444d80c90196083c1068195118e275c0f88d2b12ce0604466832f138623d40b284eb09920d343b1446f86d20e2c450895108de06544ed44718a6e083c29295548717083c105830305c60b8436c81cb071511be467842913be0bdc8af89d3087e5232214c3090ead109e2f692a686d306548af891b01920834442891f12460a040fc85cd087e0da4482842911a607fc23790bb084e29da237c4c3098a245c0bb8a14885319fc1068345099605a48c891eb084f168c5f34369887e0324107820d119a459492988d28687134c96c431f841e08341a1834d111623344414195841a065218ec09f11590b2636d81cd22510b1e063957e819324a416480c92a52211c18f843b1176226a064c929019254a444940c981920b24494820f0416083497582730db61b8c0ea81cd066e0b1c4828909071a4b441ae88d32962248a163c92901924bac37492af041a082c13981cd058e24d49678537041e009429280130c560c660999436858f24a416480c925d61ba495782c706320c6e2c2830e8633082c11a8069116604742c28980858f4bac106820b04e6073436d838d259e1b6c29b820f004a149400992d106ba05160968627286d032616481f901ca13a4494847104160834384831b028a0a0c18c884d23da0c7497582730dd2172406492af058e24e218cc92905920c6c0a28283041e08347c383191eb10516106831f1176051419c833f0f6a276a0a2c0cd03f2082c10692eb04e61ba42e486e303aa076c957894b028a0bcc46341458e120d943db878924c61ecc26184890fbe10a421383af07c2121425f89bb138618e40a28ae8863724a4164831b041e082c10692eb21c209cc371956512cd0c7e238820b041a43844c8431b8e1207e4238820f05060c6c8f391ed063a255c0c0898b098e13144708af5132d0c7626182831b010c6e238820d06721d644ab821b04b2027c2d1874a859311bc4948471131a246c45d89cb0b9613bc107820b041a54a497582731132211c37486db0dc603240ea81cd255e0cdc4a3896306d20b1c4bd838d259e0ce446189cf03e21bfc2ff82891ec60c7c41c42c786d2083c105820d05061c1c0fb8f871eb23cbc18d831d058e0b248a148bb84160834870484788de24a423888bb108e226245dc46f125211c421f843d1319213691791e7108f10e44484379909a211c1bc485d89be42a23acc20f041a0cbc19881d50dc62daa340c4d307f9179e0fb875888e303842f08b6a88df24a497586db240624a4975820b041a09cc0e686db0a1e24a4a9492eb04161d9c10690e104e603240e6820f03aa1b8c19b86db0b92130c2d7921309a612644c3889310ba027c4cd892925d6082c1068273041e0754371833712b613bc49492eb0416)) (q (ReplayFast.packedGroup 6 0x439a0b3c0bd11c20d6c4b941258192014c140800b017a0ce4035d1ed0f6221042bb400b863202f41ae800b017a0494035836111c1049605e836111e101ae064806b0196014c140800b0b9a02f419c921511be1c1c61a922b182a168c04f87b30fbe478c1f084dd083101ae0058053017a220c0358361114101ae2f2872708e2223406485cd00d61ec442088610b460b1a035c8031101002e44980bd00160d74029897500ab032406582810b9a02f419c80548017014c005806b130e03241408185004a004c092888f025a05144674163830a14dc0128525002654d409688cf0c4e0512092c4ef03d6032414085cd06d6083c10586f9121e04940b4867f02ba21f4145809f2afe168c3c38cc124ea2114318931302720b2c174894682bb061429b80250a4a004c1c79535060604b43138145115634ac4654145841e049c095ced3055e3afa092c1850a6e0094292801312c654d409688af0c4e25ac093861b1da503ae0968d9680d7002c0c283630179015661a831d2455002e00588a91365002e02986f903020c5c06485cd0bca02f419c836b069e11c41bd800b1122225c44684ef019e05ac33e84c9248e0df43ee85a70f661eac3d487df226e209c8e68b2b04ce155402a400b8df2060405e83390016130c26489791316360460a400b862e002c4ba40558bfa1da2005c0c901961be42e680bd067230d49158c150b4a028405187b30f561d743a487df226e059c403915d04d2013c120878300160e4ca11887a80a702f419c80c908de269c2ec805300aa01ac4b188f103020d3c45481eb137e25ec4e9867d04fa057419792490b46086a035c0bd03f203ac092806b109e0d3c4b784cb120a02f419c858112d622bc17e86ce80d702f419c8955030222a44bc898502d61bec0354125817a0ce4064827d23ce132c263895b030222a44e340eb817a0ce406488db11e606041a788fd11be0cbc13e91e680d74614160929880ab014c2ec846f110622644458181112e131c0b580bd06720d3c454888d11421c243c4918505724a62029c89300d617644d380bd067203241b580cb028a13a40fc8053109e1704abf809f01ea1d0c3a28747226e1f6c898881d01d605a492994190e5a06444cb887f025604949368b2b04ce015411c861881d70dd443b40538bb2014c9db80bc80a705140fc84e90192032c03583170bb2269c05e833906d616fc0b1833111be21e44b9957f013e03d407592390e861d1411c91370fb644c431f926d03225064029812b024a18620b1c0c9017a0ce438488732459051603585d9134e11bc05e8339041e082c4c688f103d605a40a2897b02c6274c2df821b128e0bb41b4826485db082c10780c903d6086c4a38da113721ecc98981411185086e06480cb017a0ce417683770f661d2443980f482c711bc4d3806b131a1764478814512f605a406485cf09de02f419c816302ba1bf43d5821b25e9051643e884f13a62574145406b8bb2269c23780c906d6083c105877d04fa21dc0a2898d10fa246c4bd85cf0b02213c4e788c313a634ac03589471b4226e243bc0c906d6083c10588e110ee237c46985cf109e160447e88f9114634ac03588d71b4223a20a2c5d9134e14dc10780250a4a004c485884f2962248c2c081449217242c4d3477d934e160c44245d992ae269a0aec0bd067203244bd898d0dfa48b460a87b30f561d243ef9137100e2cac31f802d0416083c4a38da1137203242e7887d06d6246c0ae85d90efa273c39a806b2655257e9368b2b04ce18fc98487d90fa61cdc392932b091a44424abc5c1058d242e2c189588e4f0d6c05e446f88de269a145c16903d613bc06480cb017a0ce41b580f501d61d0c3a291370f3e1f6c89882670c7e4b6c9368197032208e4029828b099204ac30cc7270faa4c22237c9570632160c0648261017a11bc1ae922088df02f42df835701922214065836b11a6242c48281eb09de173c0b4895f09ba106445383e108de18624afc88511a607ac06480cb06d6027c075846f114d257604f82d092b30324130922092af02f41b08319911e083c0128013063120b62a5862c8ff31fe441649538af215b429c49518e0a47da4a7c9130365253606f8028929310f4a53494581da00c458e8b289287152c303866d0c5524fe23f92770c8a0a6a058c0b101fd24f602492fa92771584105854b0cca438c666859d0a7100be0179354802b00548b340ad802a02b249cc0151dad24de00a91d8926b00546b14933802a30222dbc0150b6d1a3e00a868e92630054679417f802a05fa496c015187505c600a81709257005462e4929802a2f822e1c0150b85249600a92348dab005436a4921802a2fca2b4c0150ad116ee00a85ba923b0054a134919802a510248bc0151471034e00a80d28bb700542ed4915802a49ea489c015252902e600a80b88ba700542e94871802a21c2488c01522a106ee00a81ba8d070054341490d802a433a483c015216d240e00a90b8805300540144539802a14e247fd45d013923ee34d85aa91ef082c1078f29055e3cca479c0bd11520d8446d485989a621622f6c5ed082d23b625e8ce491d7083c1058dd2904307bc410476183de1d823dac2f70f6915de2e6857689ab07ec26a48e7893632fa46cc08f2b451eb629b87ac8d5314dc35448cd8e2e4b2a464c54328c1215e0fd885682f7) (q (ReplayFast.packedGroup 6 0x4c43fc940b1a390e4e18c854b0cda0cc411792b70dd6077c17481fb0dba074435c8b0686cf077c1eb81d106ce0f6c1c983190aa6078c0ec839b19c634740a8863d0cda4adca05439b89e213d43fc866d073634240ab8cd48737054c0aa8cd88727033c9d0437b824e2d5a198c0cf09e213cc1984239847232321b3c0cf02610cc658b8bbb098e2ee2197d51915550c9e18c84c30a9619ac315852f0ff6107218cc6dd0dca130c9d381fb819e4ee406784f109e607ec9c58b5683f713c427993e483671614314416d8cd64662075c675093d033e1978339098613c427a81d103b213cc0b68ca9193e031c90c835b06c206cc6248c6b195e048c0fd92f3184e2ee427884f319521c240fd84f5193e13dc64581df0dd6033c173830715ee1fe407540cf842608745fc80cf0b9e0e6c13e827f0b0656c4537416d865e0ce426184f103a207640b68319064e031c1ad81b318e60cc417c8afe866331cc27a8ca702461edc3d787510d262bfa193c361065d0c661b08cb482db0cbc19c84c309e213d40e881d909ce13dc34b84c50cfa323465080c724320d6c0d98c4b18da4e4c1b3816d0dfa0cc41938c2906f6084c8dd846b08da0c64169839308460abc1bb8d2e8847119c210846908462014257446d86ce077c27386eb1aea0b946938287084611b4964911a88d735cc27a84f723764e4c18c8daf09ea13c465084671b850e4e6b084671ab90dee0ef84f10dd60ba4143911b0f3e1eac4018af886330b4c117836906320dde336862886d319d418a433189e20be457c432f898607440ec8a14863f19ac24f43198632377218ecd090cea347218cc2af1ac90c5e0a088e285db0b046ea42cb85964f3c69042cb85824fe2163c70d25150a2e56b8a93067e2a52134c33f236d09961608ee08483003c89a4239887610f4658421b80824a420c3c1f5024e132c9554181957e12445ff416384fa2de202acb0f24ed008649f81490901004e2a5866d2811002e10d8163001601542ea8021017a006c00985f7010206041348187110a03bc12a82408303006c00981630102008405e820f004a25641ad8181025a50dc0798884843708e40b180550042083c10586d90e3625645ec821a847315fc02a4181804202f41078025002637d41ad812c82c7160c02a415d85823b520a2c687293903ae0a093e680db05ac18f4055912606044d6814503020084107820b01d6015403681259b420c3a036c145004202f41078025041a004c092815d00da061a0aec12500420514075805505d602f419c806902c625f44dd870302b9058e37f8975017a0ce44cd815d891e48da092c021028a03ac02a8125004223dc1198187009e08e202ac05505f60bf4459412581d605140c08021062a229c17e805481d705140c08021017a0d741ad8125041e009400980ea828b05140c080bd019211c4140894b123e275c181835d06b6231c1c789db11ea47944e54145830202f40648265028a0a044eb835d069e276c6958966828b06040a282f105de232a0a2c181058a008402a831104ca02f4134835b04ca00840128013025a239405e8145118e10fc1ae834f1186058c0ae88ae84d3083c133cf87055e3f5a132c2c5030200842388acb061e0152120c20f267d08e601088f70016107c107803100e61cbc39b87230f864f249a98239055e3e0c1e68f8084733f141e68fbc84370c3456a8054838f1c54901406d80da04cc6cb406d80da0abc16085451ea23afc09681ab030a39dc6098210830f083c05441818b0a243a02ac20f00a73e8c1578f7c8043014c0108181030e247c44280551211061e411888e830314dc29285850c5504e69af8fb480d71c142f840218a6e1494010862b0a6e149498c862c8043002c03581390baa16040104139934e224c21f89a280d7014c48f8885087e246a029c00b0baa15fc010c0bd0a6e14948b68ce70c4d002e0058053112601ac4d38021130e10ec2c1891a815318ec707402180424b644ba4021a4960094009812d0a6e083c00d8525004214cc29684dd09a618b41fe857f024a02a44c384211db60f2424c914b12e904964d9861b135902a61078f17055a4022035c053134e255c44988e5019209f40128013026a22e40938537041e3afc15082af1d8235ec6cb40538016224c21e8986801702f419c80c900a6002c0c0828101ea01ac05440f585021c142e687db038d02a60298125030203d400591e3284602a406482812836129c25481f90192032c1408cf9075e1c1427480c90b9a0dac107820b091217c48648845107a18c42349313226e04e40c38268838f20f42f8418785960ba424289408153060402981250016032414087050b9a02a490040f581ea02f2054c0c9017a02a407ac99706ba25ca054c1f901960a043a480f501ee00b4382881f0a0a2dec274836b23c6508c042821b08d6071c0c384d110261d04054421b81960a042e6821b107a44dc8ae826926124314888421b850217342f84181824a02f4450818106ba22320c0c00b0192014c05e833904fe01aa0b3d3090f8a4302092c8930016014c09281f90e0a03240c084ff01960a042e685ef108a1d2407b802d107a44dc3ef8a77099602f419c8c5510aa257c0b341818302168c06484cb10e642ea0c0c0c905021734065870502ce48042d281f9103e1d243ef92d501ee03d401691e3010a) (ReplayFast.packedGroup 6 0x49c504487f8d1e1df243ec52f053121ee0e781e1020521e605b84190136096a25cc68f097121de36c86e90bed21ce0c181e490c331941798c2290ab1a8434f9094909f0b046cb483da06a3a6c2108812904f17a40788b291e92111a409c81d0a2a204a412d10311f5208e2a085451e4d20760788037297a2012409c0f1010a3544402480792061202402c03726f1200e2f185ce8ff7162461943319f823cc42ac833081ff174407f47dd857a3b0a3edd08f055e402a3e7c27d16ed1ea61608efc8f131e9c3b4832b0f0f3c0416090628f07173c14d477d8b360ff228dd03d20361a8481f44638d1e12fa198cfe11fb23f247ef83311fc50e5686b91fd08c50cc629e8589072a128c2fd88250a361f5439583308ef70aec15e8ed28ed33b7c16082ad20251d1e3a382b505423b723a3ceed055a3fb23a2c2bb1d811d0e15682b51fdd1cee78c82ad20151c9e081945d0242034a384c02d16091bce285850903964b8a377d1a10b2a105a375c32921ad1b96031805f03c91b7621c89f4872700cc1c946cf890a01dc92c41498906052409940e181c244ea1a8c1ff02ea0d440d8469984da5642342cbad098a2ed2067c0cf2521086e067821a8cff033c49d463f819e253a31ec0cf1c0d18ee067920a8c63033c91940ad819e02b2313c0cf1a85186606794348117033c045460b819e182a2fec0cf199917e60678eb68be3033c5b645ef819e1a622ecc0cf28a5173e067926a8b4f033c95f4119819e04622d2c0cf1225160606792928aab033c8b44271819e09c2296c0cf0d091496067919289ff033c8a644f7819e244227ac0cf21c513ce067911889e3033c48644e7819e434a268c0cf219912be06786f283cb033c0f244a982d219fc0df44a795562eec2468bb688df170c33b43eb819e066c86940098bd21e92002c009000a02921cfc51707d50e6e87e93d8863b01741189216863310fc5d742cb873e1db20f1d3d908424f1c3e441df8cd618a20ecc16b253107461ef855f0b0d05b62908586826b14bc1fe40ff8b6617da075c35709c9033e07580cf0e764f0407f8135058205b4244831d233103fe0ec80cf0e760b2c09a83ff1b7e103467d839b03c6074427b83d90632077c07f938285974d7c165439b826a0f442374135873604d427884f503be1fe42c2857f280d11be0ec846f1a250c660ec8ce905823352165c1d91b560b0468841df83be345a0fdc7cf084504d607582cb019e1cec6b283191a3a06bc0898135009207ea1cdc39b01d511be1608db683bf07640ef431983b20b046ee41df858237420ecc0eb019e1cec66581d881d74d7c075854b03b219b416581df256e356c1eb8d6483bf03ac18c81d881d70b2c067873b01d6359c6c982bb1a42044c97f8cfb281a33a42378135030a4d7c6d5840b1bc237442a080ef297d03ae0ec84f109ea0af40ef80eb1b21077e15e82cb1aaa0b046858113281a077a238c05d0891077e0ef82bd019e1cec0f184f503a2336c9af8d85079a10346c38cef1b1603fc23380ef14d101ce018804f00e51126117938685db044c9d141df83be375415e8d8c83bf11248ca939305d907660b681d91afe077c15e8d6a83bf11c40ef825b02da0b2c6a981d91afe0b046848113019e4bfc39d447182da033c39d81d91afe0b049c78d0883bf05b40ec8d7f058234241658d5306524f3429486eb03be30b417393b51ae2044c3778d41049e09446768d7d128a3364021805d0462245c90d446b822651620ecc16d0596354c0ec854b0c12033c39d862d0d7611aa0ecc54b02da0b2c6a98609041e033c39d86e503be076437593ad215a4ec41738335256e18b42b0824b12710b2e15382ca863319b418c42cb855a0b2a1cbc9f513e6122c4fc42cb850e05b4067873b072e0e6c6848ccb05950e6e06793c10e750e5e1cd816d1ad613c427a93f11b2219b43fc4327822650320b6c16d072e0c9c08982b70566364c067873b035e04d4237c04926be36aa193c2a1056e359a0b6c16d09ea13dc17586eb03be0c9c17391bb05ca1824159846f105a033c39d919509ea1aec6c88d871b1a119c5db446f85d61bac0ef832705ca152c2c292b688db1614a044327864e152c067873b232a0bac27a84f708da11ac35d846f23761e4c15a8d1d1a32344c66a82a108ce055c68294090b0a2ab2237c2b519fd0c9e17580cf0e760c9c23583970d760ad41508d050a964e7a1cbc2b5056e3482193c2eb0dd6077c10982e7019e1cec27884f3272611b4150846f07a20f5c15b82b31baa359c6db8dab1b260e5c0898c2d0ab2151c0d7938f05360ca42728de10bf234ec34b832688df0bac37581df04260b9c23686dd0cee0bac37581df04260b9c17586dd03a24e72236c2eb019e1cec85693ad27dd11ae2358d090566342a235c2b5057635aa1e4c55f0791113e2338423262e113a234c04302590e6e1cd8d93054e359a228c5272435108e233911087370abc15e8d54872703bc3bd42ed89e613d4165846305da3462198cf2300121142193c58b21f50c6627884f50ff107ee9af8d9c819f0c640b684f309e2033c36e81d1064e44a454c833103f50d9e2b885388663161419841fb83f64a3418c41fb864e0c640fd81e303be13c427a81d103b218841b382fb0ff218f21b3c0cf09e232b2193c36707260c9c18c854b0cda4adc06784f109ea)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x15fc43b8be5049e4c848d2860905d223648c5831315aa07246ef85110ff10e4612d825f06ae0e4489a95908b53162c2d445ed9ee241bc7a29067011241ca2d0c76120f106d6286800b0b4103862bf81b5062217b442185d107ba452c0da80e1063a0f6c2bf850d0caa0d3c1c88081002e09343778a611bbe24347bc935f0ec33d1483986e71ee11bbe53089828d033b041568f7c8bdb06d407083db07ba15fc28685e506262b5434085ed1fd2101c4828f931f423e5c01f92408bdb0f741ed81b50bd91a060da83db07ba096c37787191fd243742fb85d1082e026c34046ef87ba0f6c2f6c57f06262b544d941b581c20c741ea83dd0aea15fc43b850d00160dc493b81b50e364b44421914b0ba6570c2f6825904b60ce41c0809f043605943fc87608bdb17441b8850d0bda49a412f81c911b20a4499045ed869e0e041c88097019d06d6070857f062a0dc418e83db0aea15ac43b850d05c60b9c0e981cb0436033c12d84e1072214bc37740e187b60f5428685d7101203840da80810082097c12d8243048e003c2f6836292c33ef41608ec4920b24145cf495d92c24b92482ca2104fa2dd225ac4b5082d1d865dd8bc10ec22c5a3d0c609134114362e0850d2af918be0f489048a1b0f6c060862f23c21c6486e850d283a03443d084d3288524a60b492a88c5f15fc31748ff85ca54f4483462f818218ba170c95d04160b823afc02901a623fa317d57d0b8224a43af95510c5e21dc174883112460b924dbc25b09c20932317c57f018226dc6a585c112521d7caa8810110ee0b9c418831d058e475c90e862e93832efc5cf82ff155526de2e0875f05a646cc49483150e36080c8a9834f136e096a4b8c5f30bea15844b849ab97462f2417f8ab0934f4d7c81349a598e60d345a0492992522692492d53d12492696060875f134e26923afc583135504163af8104937f0d5c1264295817a0a5419a49bd823607924d5c9ab2af926ee5c08aaa936b4de493890f8935726ac6a589b50afe2b524dcc2a1201526deaa8861d0bed26d64d5857f07ba0f6c4d9ca611bbd26c65c48bcb179234ac5cb49ab925226aa429d4391e020ab47fc433f996a312c19f8c6c8dfb1bf49228852852b092c14a8332935f240c24145a18ba61682494c2332af9115e05e89290cda469204bc09704990096012845685a3030416848c390f6517446149ad967a2da24d5c57f0621269e10e91b2934b0404aa8831d05ce0b8436c86e90aba21dc10790b30b650c8e19184ae909f048c4274821868a20824d1c70d0d8516ce1b885f50b6616ec32585cf05d126863038120933f175c540499d865a0a624cdc6e5045126662ba8538932f22747c882b51d8526562fe928c92231b8448845a98a7e2b442d449938426089c292ccfd0a4926466d08b0f2581015602a8da0931f3d547d58f2d1f4e02247d448b985220c2a1e1c45309c90f061e083c3117126369638b169317492c24f498983a60274483463798d231b45708c730c6e31aa4c3cbc5156e12345e548318bae20c24c2cecb056a3e624c0cfbd055e3e024bec36f03c925ee7a98f991e563e5c0448f9492f32aa45d982ff173925de28e91be896b0ff425a841c82ff02640bf83fc92c7258c7ef4975aa4e1fe24b9c491278911169ec8421088902262c680890842341c9ec497186e214e432585cf029525be55b82fd17a125b61458a9e92d71c3436049699f660b04761496785ca257436c86e9216525962a08a3692c7284c70d4961856a0adc78f495f83e2283a4aec64b05c9230e2e788c292b7076c16c827892b30f5493b879292af134c912495588a6510a4a7c21d07ba08d24a5c417083a251e26993b2928b192c17449419bea03cca1b493f83fe517a486c90d05fa2f72486c90d158d16862d085388bf317e411a493ba8ae115c58146918d221a344a949398bb2449a3c2cac30f0a3032491c8430629247e38086f7199d236e19b868d11b517e62b085f892370f6c20b491384da08d2324c6e90db619da279c4f30c9124462d08930921f1a3419b490b8dc2242a486c2f11571242e2d0864a9213286417789e4920b049c60548fd87ea432a47dcda721d523e632584ae91ef017c11541b5802e06d247ac70b0bdd23ce292822a91d3444c01045918b2219263468538836b00340da43238646192429c48e595c231a42468c6c91c7282452b8a6d29ea29ca082cc1b020a3202470ca7314e228fc6958a4c91bf29ac2628a7291b71a4429c48d794c610e4536400181da0002469c68f2a15233e25893b289b34ecc26c841c919704648c448c7a342104a461c60b0241192e32586470a710e5e98a839691731a3c0bf84be8ce7166c257465f8cbe19a425740bb817600a2331c121107507863318673095d041617b8ae481c7073c0f081048127024c07148b3839a4992457c0f32af122a64548e9c915702f438689210d8122a607880ed1c890b7e1098cfd0b9e0b7c3188538914f18c440a48a3842633f40f289070bf1228638586c0836b006449641a983aa07340da41a1835206840f247e3845e46aa222c7e3088922662a486710bea46aa44bd02305823b9214ac2950a711ea63d4905e91271ac42fe48918bfa14e2447c20302052236169930c9117556c48c48858e1a18a2441c5cf0a7119f60898028837f05ac33e81be8ed7154c3b5488193e2) (ReplayFast.packedGroup 6 0x561288f908027004c00a82f3283a03548a580e114910bce48d801500264b4c387914b040a303c070816d256604c43a142e1894e1da200ac3db0029061e12183628207183c7c54015882e0384009801510f60e4463385f1082a130c38b8203071a0d6c1ae834f2396094419c866105d60c7495085a32aa20f5403b95a900d215b42f184af0cf217b44c381030df21a9c43188650ea21e643ae82e1030e2e2458d8a47172d0b865568aa52ae22a8a0c3c48d030e2c62081cbc7156612346188cc516c2291c629401585c2040c07080151202004c1ea95a9072201e403d856d0a4624042d1955110f6368c2388a0d06b2377c56982f30e9629d2291c88b12324874a3484150b8e18c2238c6610a460c2a081c0e1002a24042a4801300ba149c18e856101aa14e4081807b03fa11c45a182570ebe48a4278c5c706c511c6009831d01aa040c0fe854901c2158403d8527002a240429c879300ba11c41c842e1802655441c883d500ee129a00ac01507aa0b8427884168b1f0a4c01444f187aa00541c8801310f603842b684f104061c5c9508c67071a19b42f8834f04a226cc31e873b0b1e099c3ca82af1e6602247ae47959e5202247a8458f9f8a0abc7c144f1872215b4009807b00f210542d1955107aa01dcad4801501c22914278888b123217242c794691366079c0fe86310d6e239432482eb14a229e2318c245005201d427244f1802655441c883d500ee29141c884f10c8619743ca44f1802a004c6d183910ada15241ea95a92aa221ec07085230f2a199431884f08f2b004c03d83d5002a0c2c3dd8251132e249c9ed879522f91eee4dd897a8a4715241ac82e90ce217c4441401580260c7406a810303fa1e4c2b0839100ba01ec2bc8417082a00542e3852308e304c4238473b9f0a0abc7e64523863a035408181fd00ba082c5a189e088e355448f78917048a230c33886a887230f6c070801307aa56a40b684170b8e4acc1c843c3a6be41ca1cdc20f1b410b867e88fb71f823f24798839b26a5004e1ed801301c20b848a5802285c3004c1ea800b01c20b842bc856d082e10549eb85c70b7224dc2e183c30cda199497e86050c1211fc2388a17094e1cec219831888e34b44894852309c90f0e00582e100260f542bc841701c215b43dd89370b8e10549eb89cd00461c5c23892d1078627bc21881cd071a094425385ec93df002c20b85b90b8610542e380230e2e19dc968836d126e139434784ff2ab645cc14b8319286d1b764fb86dd13dd272e8b9955a87870f0c1e247bb882e004c170800b01c21e4c23880228c3b10c42179207039a076c30e465f8e2e190c4e544718c861c5c18292c3109e19dc304895285c30f5407084170b8e0b8208ec11d12910b860b692b300162464217839080270f6c0098416852b16742cc865e8027002c070801322960f542a493d7153e2e442b68715039607340e7843108e227e432e866d0a5e182427882e10f2609cc12889bb052911c65c881cf03ce429438a864f0a92452c27c85a3001628b454885b9126e170c96e82eb12c200fc1d487bb02561ee423885cf0e46172455c8ac31d952ae6a168a512a0d2a7e2a4914b02da18ac3a1c31513821d82009d3d70e863b2c2e382c1056a0ab47eb8f9900263e1a3a1c41527ae2a7c2a4800b01c216e455c85c312a62b2433692fd0c1211fc25387431d992b2654f800b01c24f5c2dc8ab90a92170c2b68a910256205423f84a695873b1c76493d91d5d2ae62a49537085e0c62531c43f14c52a7e09c80e106320eec549c4a7130529de9af8960949f038418c48f98ff22a42427c3710c8618c2095c84f0255149e2938c5b24351ed61b888f88313416c75481891e35047618c87b5023912c632084b108fd290e95d92069477127c8778d8f258128e620e941d01a2255a509ca13263504765c58bc7023a2aca51bc635027e437a069c0d3111d286637486e30c2a247250ad0fd2791284e88b93b2919f105c467841c9423255c20e416d8a5205b2179caa917060bcc5ce49df884a277a480c9c5120127e638a85af0cba254c0e7863093e7285c2ed89e9848227344968a1693c3139420280750ebd277e5ab8b53091a2a5a4eecf2f1f7e3e1c2278fce93b741cc7ba8ea71b663d2a4ecc43f087a31123dad1df24de1ed450c828116dd275e5a88a1108762d9a435d50510d62eda4a4cdd717990c66a548bb12952252418c49d5923a10d24e9ce7d006a3b120acc159122d2746229918e939f192c49249cd8022466a377cb0f0ace17fa15fcfad1fc60afc76645818dde06742c049cb860a570a18bc48d062d00564e28014911717cc44549c98a824d4207ac43f01e902c606880b0926b147c49a4871938a21c24cec6111339247e37f891e938f07bc8804899845e2262345c43d23c501d6345807485a30b4400549c5aa52002a292c2130a49270e91f807682eb05d469c49b38a1a456a4d0cac924ed20c63268bee8be3163c2f847619d820b047d145eda6be17b2070c5c101c11d167e08f5b1fa23f240448f308ddf11a4088858087232eac5df8bc126be186c838431385760af477b42958e8a3e420bcc17905290386286800b01c20b1c41885d124fa0f6c1ea83dd0afe21dc1c880410102005c02d9527062609641ae8573062a2b548e787f91bbd0c4e286800b0aea0b1c2e985d124fa)) (q (ReplayFast.packedGroup 6 0xbac1c780d301ca472c63381c507360f7418e8a6113b5034e06a8005139a090400580ad05d6004c20280d326be0ad478440d5800a03544d380ad0026223c068845118ae216405691cb063a0f741fa83d5000a004c9af90651d4241cc7a1803708e2098c7b7839b0cae298206ac0130b2602b4002800b139a116c74b84691dda0b04820874708b203544a986d088b74d7c07080ad0a92116c1ee914b07ea0f54002801320e641947508f43006e11c413082631ede0e6c82793d7094911c602b85590cce151483b866d14c1116e3c98305235508161e98012815b0f7405689c107aa116caa88077000a0f0c10284a688b7038401183f4815b001405689a688b325743048746815b001422c801301c20fd4480802306160f5435380ac88b30c544d343f5800a04e2101d20707a500161ed83dd000903ae8ef8ab281ab1ae479f40d386da11a40ff863f22f501ee2e3825b04be0d5c98d402ba782097a002c07b07aa00148a5802b002603840698451240e002c120831d07e60f4c2e280d50e2e197c2e191290cee072c36784a71bbe2ef4484843f24dd03568a5894914c2436c19040d3800a452c06a407b800a452c015807b01a61c5c89481cb1a8a2a4a069c02b000a01ec22883d5240e090400983d301c205b422883d5139a0904005914b06da455c48c843503aa07340ed83870b4a468c8b688f880f700148a5836d0056038403d945d2aa2319c0e294730406223c36c86d70aaa034461b83d502da121422c89330f2901ee002914b149d00560b6928c800b034c43d955128ba0014a1981fd23e6004c00a83d5240e0fc420e825b04be03ac98d401581a601ec03c887b2aa25174002943303fa00ac00980e1002a0f544808d8312321ba436d85dd02da0fd433b87e50052182463d401581a60014aa891f301ae47e4549400581a6001437c89c0800b034c1ea8005002a2c9caa880770056113200ac0d3005603846648ddf1472034caa887f907aa17b42404005800a0384069802b00260054aa883d500ee2c9c226c4a71bbd00562a4955122ae46aca9b91a31b46377c571840508f1001606986f901a60394015801313823e747c98e79007200547d083a70f721f0c3f687411f2639e401c80e5263e00147a9859f2766233c51c84a11f361fe4232844c802b39e401c93530f861efc3a0880f002a4c7c7a94015a76610142508f9f09f6133c0c7801481a700ac070845b01a60f54903831d083e11c44e0856d0af2002c00983f30b8614e49eb852707f114ce4dd86808a4f18240a589ba88e33e4c7ca8f2b142a4d4a22dc631139a0904015801301c2116c52793d7239e149c20e8b910e2a255c26981cf0b2e1ddc2cd84708a4f27040b6928d0ec1116e00980e1080a03549eb85090e2a2a7a1fcc5270ec10f4e12d859f0bd5034e1ea9207142d00ae01583f906da5544a2e82032866034c32d80d487370d3c98d4351aab617f20f0c5970ce500ae1fc80d30cb60c1438b836d05d6004c0708241005612240f0879914864b442f585c706420b5c5e087631775047e1b68783052e272c14d402b87f2034c32d811f07aa090400583050e2e004c070879914860e6c97c92d107e60fc42f584010b8a170c336802b06420b5c09384a71ce62882015c41f00161c5c03b952723a2072c0158a01071a3b6c66e825106420b5c1d281270f721f0c46887230e824f246e28e68823f27341fc80d3060a0384527841f14864be408f866f07b20f4c1cd83210c1e28b40958961052e0ea41a887b90e460b5c0938ec727923aba16bcb59141210fc5ab411f87f2034c1828a4f14862734120801327ae19b41ea812b052e444c1f991d10bd60d44202834f13be2a42069c3f906da004c18883d501a65174aa8807b0406223ca1980d1023e1eec96c915f0e3a4f0442c877d07fa510c257852f0a660b5c22d87268f770db4aa8945d040650cc06a40d381a60f5418883f905d60384034824107ba33248a592770f32481c4a485eb0b8e247c43583208f330fe40098a4f25b2251c202825a8b0336641fe40d386220fe41b680e1186e0f741ea83db02da452c93b858128ba554403c807b2396080c44780d3063a50cc06884591266044c17486d90dc20e343cad3c111d916061ee831124ee0fe407083dd27ae160231fc19d0c7d16068a5816d08b31fe49468a9088a3035c447439b939a0db40218469010207fc02c8581086a1b6c8de411f911e03448e595510c9a121c08f80d304160e6a08fc455023e0ff42288da087f30c541858643002603841ea857908b2554403c807b11d60fe222cc3d506160c54175801301c209043ca8459240e2dd45cf8bbd155628842e692b503e608dc94b8a508f2b0f541208a17240e116237ccb2701a913c65dd8bbd087e288222cc319093a1c5428484d30b350fe63ca80ad80f601e4aa8945d0ada19b4338864306e2116406883f9013602b44a986f9063a0b4c8f786e316ca0cdc27882568f2b360c9039455123a0c74014875f85260ba237cc37128d2200c17444598ada15e432180290b3621fc1fb895308b24492353d207149118c607080228b371df4a2185ee83c3165c2cd81e08c1f274c01e80391cd517b6467825a8bc74d7c83b4527856a0adc76942c988620b242174523855a3e1a238c7830255004e1ee80128723044c49342f3856a3b2a06ac0e12809) (ReplayFast.packedGroup 6 0xf7c0e28d0f14220114850893b00320f220e2c4c11ada49fc32e86cf0a1a002c2e987190b5e072c43b838f038a120c43541c58c0e184c48281c490e738fc1608df690d72edc555848f177d219651489e5091e288a2d4cfa11f2616a47a94863856e0a8471548599fd60abc8164825921e093c19946cf9f3a38e479e804f0d9d200e1258538898315fc26046cfa0524114457903a8d0b2a9c13e8aa08983298440189c128be072432a83391d2e1c6c6ab856b0aea1434005887717ca202442190dd0ba2174c4128b0f218e08a41ef814b002e42d43048613136e27ec04f8403081a13045dd86cf2b1e2884079843b0d0a398a412c9c12b86080a401d0451c723e7481d80f31bbe0f34acf90308fff2e9c13e8b7c8fdb031402547e5803e245a3a9c541104a0842145c28b12da2bac19e8adc80bb1d4c02e47dda2ee3e620c1c01903051a8e71a81531dd9186630c84f4803b45d4351801c8f7714944cd4799891e2d4a32bc6571fd917b68ed85ec8f2b10041ef4789841a13da2d0c89d0b420adc7d9401d9f3a0074766477d886a037c90b43c7a2ee0f1c7cc474b8bb214e23a1cc2918561d2c61047278a9a46aa37cc64b05cd1b464f28a2905fe2872367cab1156a2a3ca008aae8d5b158469b4183802e060c37246a78c960b8a351c15702aa37ca339c14b218d00f6019803d1bed197e2a585868c63254c2cec5990b3a13d2170c2e10c61197658783de85e30af480d420384062ad41788aa284070bf41014657855e4102329c57909ed18fe37292168c6342c4a51807689ef199432e84f70bfa20b230cc6050d5a20b22b2d0eb216211fc2408565294508963698225161e089c0a68e268c1f38ec34d8e3c8bdb43d480e45a5822e0a722d0c89d1f21165e21784310dd24ab21a2c91d085d017602e8c43068a321a0d6c1ad1349034696f80d088c3053c96081e522c61182299d20719c9149e15e8a8489b31a8c59e8c3e89a329a44f8848f14e1125e8618cb688f3091c325433f88f20cfc543843d19310cfe21c843f14cd02be19f80af27fd0fd609f8c2487133a341578ea4869741fc157900285c3126c93b42a998d231c42478ae08437126c03b41198c16254a07dd07701f30abc7fe40e1a0fa0abc80040d58e464f22067cb3f0ea6033c4b6848f1699033e1a58c46815f10e45314079996a44f4653405d8ea62d1a02dd05305823be202cc4d9082d001600280c127ae01641ed8d0c80b3001402c80c100150166002805900b603ec07c84d100f1016e02c800500820fd40404059800a0304057800507aa0f741ed80410102016c02e80d5019e1994336807700b2196c1c4824f04aa129c9af85a080b3273400280410102017402d866d06b256ac02c854b01c2285c4f98ffb04e604643108b81049e290406382a881ab0014020808100ba016c4e680af07aa0f741ed80cf0cda01dc1ac95ab1526196c29940cf815e038400a40af800a010406780fb0102165c10d80050082033c07d808100ba27341ea80af07ba03841ed81cb00ee008c38b865f0cb607fc170811f240e129c06a88a48437001402083db07ba02bc06780fb07aa020402e81cd0c9e03843198a91145a031c10d84f90fce101c218896107461ee43df87230ffe2b0c24b8881024e541c21e8b4a8437082416b8321024e0fe476983810fb9033e00280c1000a086c02080cf07d60f5405783dd000a0104040805b00ee017406780e10a4e2e4401187170cbe0e34ab982e08a4f02bc1ee80e11722149a08cc0050082090c8e140af800a010408c80fb010202bc2cbc1a3216902be002811901f62734070816d07ba165c057802303fe008c8a587f900461da414e9173069e035408ecf25057a3c02057c597000a010407d89cd039a072c07080af07aa0f7403492772a4e47e437489e9125a452c08e4597800a010407d89cd01c205b405783d507ba169454885970ff116960e681cb100e47e423086331522169426986f28b4b4ffc120cabb15f9046600280af0082086c08c84d107d6169208cc00501c20f7402081190482452c2d786db018227a2120c0050182001402080cf0232038405783d507ba090407087f9139a05b41ee87690f120a72120d2772a4e1b641889129004502be0578240823304641ee8597a2961d0a08cc3dd1522001410d83d500821fe42cb80af023201e22cbc00507aa0f7402082410b2e201a2cfc6dd087e2bc203cc0790171165e54887f924ee444c095421b83aa03e410d45558d1e12f2293c4f10c650fd61fa90b489632c0458741198232201a252c6e9121511f614e955b0c3111e65458ccf08763272238d35f1d8911a676582bb1f55116e3148459a6be337208bc117137902267e28f331eba02247e64451882610d494243f58082066c0d180ce87a71c543878628878751fc23e439b95622a3c158caa529622ada154cb39166a0d34154418784b6061c12f42059d8e0b047e2411bab56182408d811712fa0a62101c2ef171907167608fa305623df2072c2bb0159034e1b68381069e21ca068d44906c502b61568f7e80274d7c7d2400587b60014056888f01a2472c0698204800b004c05680d304820f4c1ee914b07aa001410183c301ca071428f852f0b3e21c20e2c41d07fa129c2588a6081cb452c4ac84a681ab194c8ef812713fa0a0458940d387ea02b4002801301aa))) (q (q (ReplayFast.packedGroup 6 0x152424f8315045e15c4187812506e2193445392c080f355f40c7832d00f209441858671109e008c005866d12a60ce418583710b460bac15585cf0b922ef41bc8b9e855728b40958981267e04c401f83a9030a1f0c3a08d23014e25f413340798556063c19685c70ab619b4009800b061619c44278549134201e44a945358d220cca03cc079052223aa03cc7c700f214d22adc18f00450aae196818f06160b4c2e3866d04ae008c14f8981267e14d401f83a505561f0c3a0855b030a029c07789e28ab7136485a8243242d0cb618a818faafa16142e3822f031e09442dc855b0e3e1524187832d06aa0c3c38f800b11b6435c16a83231419236e6d08a0c865b002c2a4864b06c60cac46d832d052224643da48db801615c446d455b8a9209d42ad830f134217fc1ef418f8b0a171c314818e941b1fe462c8982831f08bc18782570b2a15244d087f9141a283a0c6c18d031e39c249cc6ab0d6224e2507d35f20a128369af82bd20f518fe16c82710c7d281e1ef893b0bfd163e31c858e93f7278c7d540c3a6be030ca6049f9958a2fb460845b393064d7c2d949f7826213c429346358c6a27924fac871160627ba4f9cf1b13b622024f7c83b04e527a610f802893c70af47eb49e1872e1f1a4efd35f1ead276e7e98ea901da39724e9c48b09222b024e6c0ef26be3852100cafb13e20a0c57040978402025a4e5c131053d025e26f81b72302025a061c0ef1c2902ce05980c3005126f60988629053d0d461a8862a936730fc1a08b40934b10c421780df1469266e8c693910a52118a4cbd35f1f790496092849e931b4d7c73e48d5a6ce0e4a183c22d060e08a2155ce0f0556387a331c27303aa076c33141b183aa07340d8475f91aa1d7a4c4c90b0bce26246368cb1050629b24c4d49f1311179e6458a6b18d6179c655498995b22b849828af68657074c19582e88f1f09d443882730dd21b8c41d81130f1d261e9af8fb892fb03bc704497ba7c204cc483811305d11d7e438827303b61d7c41d42cb859608424b9c30b05d222e426c4439887210fc52a496d899613246638c7d192a179c53e496b887a31824acd35f1e11255e36e8aef087a2c22041c5430105253619f861b14c9036e06d894c9267149c9e681a6914b22949af8932910710e450343238646120a0d3c8831985067e0d3819f03c9255615d82bd1e1d22a624f8da111524b024a3c09d120517662ec915692673fd41579052925b4d7c827491b9216186c6388cb714e2179c648491796b22d0450485e716950e4e48382e88107020c1c9490b98e632e464985e714e524069af905291f318e401448eda2ae157c1ef4087810e29ea475cc1918e60cec62848e5931a2eea03cc8e5069201e2471d0eb0ff1237e0bb84ba87332eec1cc8b9e91a32ffc5388cb719f232ca454c8a91401230e0dc9181279922be9af907a91534d1c86b48a5854e0af444ed35f2009223e500944f21ad1e663cc8b5a9117444c14f4883857a3fda3e3c7c7057a0a9c80947c7a0c60abc7fc47a993ae283c21e8b4e86471b8437486ed0645149e29387a88d832af45f844ad895a511429c45a98d061b020e2c8a901e203cc6f440339cf63eac0778e12804f17042bf8033004e1c6486e894b04b500ce3e38235138207143e383d10bca00cc12785a88067009c38c910b0a1a179448280329043174c2fb47c7871e009a3b1cb8905de2ac2367cba306922f2a342d04b209a1a7c82440278afe009a31aca2b144a1d8c4fe41c183f207022d9ce5301da3a8a013c583004d11d673580ef1d95009e23a8027138215ac2fa85490be614340059129039616cc10144758b06071401382031622127a11dca25143a28ac1348a1a81ff28944fe8a2b1042286a013c5c1004d00f650e8a25246228aa013c583007a0ce407f86850a1a009c1e3841d0986460c50e40278b0607141e888770aea00f407f86850a1a002c12780c7016e031423a849f1206009c243870d058e437411d447592f64d7c8138e2f2056114e3e38008838718d44b9403d807a097a094c4750386281201ec9a70d0a1b3c1e880c5016e031c43b850d001604a47178e3d1c0a38c424f8465120644442438723217a1ee401e83a68253179434286cf07a200cc2ba856b01e6127c06280b7018e1a1443b8be501fe14340058903090e04a420389a311c508ee286800b12aa174a094c0c717ca143400584130252174c29c81b50bee092c11d90d7124d04a6303845312d61392019cf931c223cac7d08f911f323e5401983a70f721ef4391883327b216ac7cb86a1080e3e7a07fc6550b0603fc1a7871b0aea143400585f70ba644a40e581cd07a2019c86c88830252105a441c50d001602dc06280291606127a2d4c5a926be40ac79d8f650dce409a43dc1db1311219646f8a6c8fff21943ff8ae490cb0bf417c8c808fff0bec58547dd83d627d23e7c1f903de278a342c5c10912160c0e2c57f0389130645e89ba888b1a144f241c589820e3c4e081c5079a130438c85110ad6072c2848877221617dc24285d1088a08a4863801705ca10344db44458e321424885840d071e17941ff87cf1e7a40ec8189037287a11123e7c40d0a1a28843ee88650d0a1ffc24787cf17410716260927f01fe13041c78511039621dc56a865d05cd03fe2ba84c10e3235b443b80ff21ba492c286800b0ba6) (ReplayFast.packedGroup 6 0x8de1608eae831b03c44334177a1320b047904149831a0e72057ce1b01de3a12019c0130aa2171c200840f009208dc20581230016168c175800507ae0f340988c0f062a19c43308033067206740d2830b127a04cc0a484bb06e225ec00c8113242e18fc219867900460cac19f873b0c6e179c42b924909461bf41578f888067001400590a9215610c403b817711be04cc08981110a6a008c19580af006621947d74177a72205dc4cd42378b72004c0058551045e012411b831a865b19140a4432b9c2e3efc7e98f871f8e3a047e7803100a21ca2161ce1f16e63f5a155c115100d0a2e28488b30a15004e009823d84660012056c0ad1d8508de325897a8403036c21a41c3848a27ba0d6cd0f217a26ba0cac02901b623f2092d0a50261047e9af823c8233049452e40cf83860e5c140814281570804154409d839a16ba03fc07f0009025e018806e810f060c114407996fe2f3c1408a2a80bb304430d804b895628ca012c871245227ba009d57d00f2004c012804b018e490c2e38675062a08bc90186290db609d462c8a2d046e04e2025c4df018e16e4128809709ae09141e88532804b009412a85b90016004c33a85c700f21524098804b0e3a0d3c96c84d300ba0c448ab95370d2a1ed202ec629060629dc31488e10362178c190895929f6049c30d8b5c809709442dc86750a92525418a864b045e15c41958936804b004c2e38079004a095c20480c522be19d42a483d1292a0c540d6822f131e1d7c62c402584a601e48af85b90016004c33a85c70a9252543148131062a192c025822f0ae224dc15584d9120200cc3c88a708027004c6078078802755f42e383770016171c03c80130b0a15b4012805d229624dc50b8131025622e41b1405d84a209542b6858500f215241b985f1126e0f7c5c887e7026217fc0e481cd080a012c04e81c4804b01e42e38013004a457c2b685850cc2002c02e89371722072c196405d80f2171c009802522be15b42c286610016152449a85391722072c01182c2804b457c2c287150016168c1098cfd0be20f7c5c887e7161e44fc0e484c3080a104426984330a6a12c426c81190066242c2f385c90046065453740138016171c03c854905d623b411785710156094c12a915f0b72104405b80c5081224dc1ef85090a1600940e283af0dea1b5c36d81c9039a047c19a90cb002604e44c1828b16720174067848f087a021a1bcc0f327bd02ae03c914b01550cf672c82af1c490cde28983b70e5d02ae03c85c711da15c4117800b0a9202ac12885b9126e0cdc28486d906570d8c195830e866f0f7c4768571045e15249e0804b004a31645168633046f277c061898c804b09d44f785ff0dd2009208fcd0318221b1c52c40ab80f223b42b8822f0016152412b85950a7202ac20a85090a161b5c36d81c9039a09e498d9567066502ae03c85c711da095c11b822f0b460bac2618405023e02ac62c8013027226344e6812881571bd4928843309b200cc4858a090156293208fc2570b2a23b42b8800b0a9214e42d185af039a04c4025811f18b206b4009411f84ae002c122824304f2071426c85c9023e283a120c1cd0a1d047e154811d285e08040098a51023d080626882010506125a08fc33d189904763cc8a9680f301e40608079018e01e412a8241023a19b418489f6823b01e412a8253023a448c8ab855f023e0f7a08ec0790b8e090406280b70b72095405e8549060615c449b811d07a2127c4988b031206121c85086291115047605e81c5026218a43fc811d0642049c16b8526848301e412a80bd04a6171c2a482410cea19c433085850ada0c2c4278539016e03140e28a0707be241c377832d942e0b0e4b980128483095405e82530a921c7c187831506e208bc2b885b9016e031449b864b0ebe0aac48382e9052623e423e41c5926224ea03cd57d00f1070e3c28e6513a62b1a0d8c0f301e24d7c6f54033838a00ca08fc8a9062101e608f86750b8e06c48ab89770aba05b42a4953722460f4403c836d0622127c9608da11402115486b834f222a0e1423081c3287e230a0e1c00b0262012c06d83190a4d047e17585c700f206c41b685f1038619b43388661060a4b44098804b0016254c2a48241094e24ec00f83df07760c6408f9436848316cc31a41c391da06c600580790b8e0c0c184822f0ae218a40d883d1093e070c1a7835b026224dc5818297025618a44a088e08387127c1e88489001615242d182570b2a14e44988b0303864b4437a86db048245cc161828722260fec19088d121aa1d0a120c629052e22920e1c00b04ae165429c8b030262012c0e18249120600a4243863913a1070e0988629065906c600585710b8e01e41818309126e16e4117854905d606c41a7835b0262012c0e1860d052e007c470893b0ff216ca0e1c13108b506c6314833725a207fc36d81b122e6499c26183df0642070c3fc8143077609042f182bd1259070e2d988d1147e070c53641b186f206c48d3827926690de63148c2d11490cde12b800b126e18a42a4813100960cdc2c8824902f2515c3fc85b31102047219bc1310096002c49b85b90a920cdc4de9113052e007c47085b3135e1fe219bc629001624c430687f90b662782196c297053d0cae2c8832b05220cda155c29111a9063e98d861c824b10e452d407980f20f442e386750e3e)) (q (ReplayFast.packedGroup 6 0x3fe1ad834f026203fc4ae81b107f1118e11c895c87870154005825100ee0b7c1ee83d70a9209541de83c3071e285c23189c101050f0e005805504a201dc16f854907ba05b489183bd0b720f5c244825504a2168c1e18a17138245b404143c380160d6c1a780ff078e080c1e186f885bf0f741eb85490b6a15ac2fa85f3004e1ab44b882df23aa076c4b3412982520f1c512453589e204e224bc33909864f0400e8aa713ca2acc9178ab083ff015412a81fe82e345c41b1407780aa170429a817100660d6c03b41718cda470203bc44d07ae0f342e080550802001412a8251001600cc8a583ad02e22884a1e84a7092e01da0b8c055089a170429a83d722960d3c00282550b4605c229ac35d0d7200ca25cce611d5a03b47eb444d8b82004a219c56b0b7501562e3805482533e7c7ce84fb1f31015609481b300a90dde11a930d07bd04a629a83770b8201542a7800b000a1ddc8ee862926b224bc0dd87570c121134200840b081e0eb425c843304ae091447f89bb078e04a409881c710ca0c6481e412997d204a2226c05526b214d4304892f0c5217041b983770a9e002c2c78131018e095c0ef844d117a09b427b444d8c5204c40e393590c121d5c49791dd13761134006822b0ece0c64853444d865a11322c7c0550eee002c2a781bb125e4d6400285350fda163c2c88253016e281a2c8c0050b8201543f693590a6a18241bb86290eae1ddc005854f0376095c12288ff1376008c340458f83be01522adc01f02f2093229ac3770b82015431493590eae18241f18a1713763e441538f7c88c725dc8ab437786ee015222dd43d10ca3f7a02ac5c100a905260768e70815f276c22d80ae80ab01542e385c10ab614d400580130066154420784011a62457c38b8131081600141c681c9039a15b41e68463086208e40a4455b8a6a0c242e08032829305249c689f28a6b15fc3ab858500461682049c26b012514ce80682a720b50d6643d83588a1f2bb457d843d13e1135e6488a71087a32da264c2a1203112c618993cd124d0c8e258886083af075c19141738d1a209206fc0df251102d605a817286a70d4c60e44bb938a24d2230c07f2af91096107867c8823148449d43eb8dd224420dfc4c9037d0e4610588a285bf083c16f432383920faa0e8c49b138501d605e85b680ab01d400284250b8a015420781d080ab01d42e28323072210948a581b70b720c44098830b0ff20a7c02a888f21d50e4619185c700ea0014019813108c10c8e2128075000a303c0ffca61037350f45104189881607420b8ca61287a03fa03ac171026210940c4914b00e906261918171026210940c4831306160a7c18187f922260f34010418982e204c403ac075062505c6191840f072206e42129447075a002c49e81330032044c0b881ff03120c3c8758410831306240dc44118ff21f1a191c3230026031c06284ba86470c8c00981b68647004c2e285c7072210542c984250016511c8bd90ab0e3e10443fc8323124d104600984d684734ffc11c88d6832b0efc0ca4323a346205419143918822102c00983908823104403e807509b3062418944d7884a17b2208c41104ae01d42e3840b084a002c2b88235126e135c60781b689af135c1ef871f261e1fe449383bb14a6173a26bd43d14be377a25dc31327b6249a258c2ff13d50efe1df820089571b744ec8ada892f074c0ed894688fb275c3d4843f13ae220c3d44239887e08e21c8d17b036f04c4189417182e206da0c4c391026505260a4818888c32704094c3c7110204a4772442587ae109222dc0f301e237ba22ac10f090d10962e38013084a115422d89c1187a0eda22ac42508aa04c49f080c710ba137c26b920319ca1b6c1e8843488ab1094009845508b745ec0984455884a11542e3871f0026168449382f102260edc02e894d06e6253c2f0878288ab004c00582e7073a168221cc90d29560a04a5740839f2639e47a98e111f46020c7cc442580260c4a202c15502ae37f211bc2371e650fee0fa87ce87c714a4323814a876f4d7c8164313876e0c4c44b42e793820b9c56542f185e20adc95c43bda35605b443842f185e24ae2173c2e723a60f8c37086e90b2a15f43da43b7856a0acc15b8f0685cf474c10e8245046a0b9c03e8906873b28bc608431b822e0a5a02ac9a124ee223402a430b8f4e1e1a08ec42f08621b6c1204089877a17742174033823a0c2c00985c708020224128811d0066168c205831b0b0a13c21c2c0f301e2378c1608df0863718cc19c8c590cf60c6c1aa943721ae237c4c4431b86720d8c8fe867b2852245c4b6890a81130474044830b8616289a044c01300660c2c5f4840f0b8e0c6c21282d701110c6e08e858500450c2e2058012857f0a0c591408981123eaa0bbcb1b163e122c58c411d80ea0c52044c08916b902ae2198b0f134902267eb869f1fa501d618d8013075a171c205840f080200cc00585510b460f34055833904a208cc1eb8571126e01d462c863301120c3c48d887b0b2e51542c7407593de27d413a80750db614243fc81768157004c1e6840b081e00cc5f480ab084a0f5c15f863305ae1bcc08e40ab8026103c019840b17d20c6c1e685b90aa208cc1eb909f061e0b144d080ab06150c6e18d830f043a316218dc03312fe04aa0bbd43d10ca05da185cded11023ad46ff8c4f1e21) (q (ReplayFast.packedGroup 6 0x178a2a8c55117520d1c59045e384a604022f0c393061d17766878424807700c401d8dfc8b8b097c4df825a8b87170c2f085c51c060f3478980511e3e3b4c07980310b2201c4289872f0e4617722f0c3cd1e263c7c2e28e031da6014441185908bbb0ed421085dc81ab00c410893df0eda10f406a45dd88023c5a2e7c15706bd17161ed85c3a6be3c3a2ddc2a1000116e6077886c8b6f1914469439f8f8a1c8c0288421073e0ed22dac1db05ca23da2d9c90303a116c68d58cc90d4d16b65a282bf140916a63429023203e1a6c810459788c2004a2cac0ff08bd164e137825a822329b48f38a5680bb044402e458f9c7e0abc7104525806e34b4594423f800e013411f826104510b6e37086d90a4a0b6a288c36d042a285c2888a60800300042c790068003000479c85931c56013c018901126be40142ca80710e5e1cc4391876f27b240242008403202e2ca474845958b2638ac80880f31f1d164e9af83db20091646079886c80033e3c2c88e910b26000471545918b2238ac2c9c231000916467c7858f200e01442c89017081e22722c8c54110da03cc808458f879a22722bdc24f04ed0cde233805110da0cdc038457780a20d7a04fc73f21fd000644e809f0aee405c07680010e661cf440284012011027e2bb901701da027c9af900500d20f5c2059013202a055c80881011fe613ec44c822f0a1228922bbc0ed0062150459487750e7e02942b7c00710d915461a683491629153e38d83148a6b1dec4b4451d8a1a004a0b7cb11161e05ba283c6c105f60be456344fd8bb6564227bc0bd0e1615bc2bd85a8878702f41e144c18026097a02dc95500b512ae027835e86330c640f244978cde4ada23dc5210a3a4dba231c70d0a961aac2d885f311261d2a22dd11325be4a7a04ec45b09320eec652809d0869116e1dd84338db61ba424c8c788837488c0028100878724ac45043b78982270213fc27f105215da1bbc5450a8e40b2030c061107d098e2ac826286bf00c4886412183aa048216dc2db044d02fe05f813086b30d6c12f433f881e28f218cc47b1195098e13180570d95059e251816685eb19ac00a42e78a8216b214ac5530cd20a5444842df8ada22d427f42d78b8e01ec20d415984da0562165ccf121dd09d6259841284cb099480b82ad1e4d09562a3914884271a1ca7541d19262121a0e2c54510d906e671482af1ccd06c6270887d136d04860ed812101b506360f487dc83132e645b88281143505c6125825882530c7432e41198df6141a07fd27711d103461538ebe818708743b340b59be60b0470f407d87760d1203bc11918c610fc4b5405d833a04b202ad1d511ee09d2009c5c700ee16140094033a85e2a52010c2f515bd004e314805504aa004c019807d079a008402e840104a2030c05a8fa31d12461c7ae8fcd1f8a292c01b87d90e6e35641ed8e1e816b0adc73c8f531f2a02d47cb40c39eb63a0c7f18fc91f8202d62a2803708420b2a02ecfd11d023f5c7cc8fbf0a8a00dc10887750e6a35641ed8e1680430154009807d079a1704200825504a20ce42d1802100ba02d41c782c90471017602e883d2071017602e838f05922532010c055002601f41e680330b82008405a834f071e02ac15b87f901fe0a8480840ab856e423a010d03b0cae2574089840b009224f40968021288e1fe203ec07d0026265c15b883e80fb00cc00985c100aa09442d180ab00fa02d41ad834f071e0adc45780c30cf610e454d80ce818711f4532833f123e0bf44ab84ab0dba13f427d818c80fb02ac01980130b82015412883390b460edc02e801300aa01dc6ef85c104a2002c1c785b90b8a253433d80cf15360eec498837728aa01f4a9340ab8026269c15b85e2806701541eb8033145a04e412a825113be02ac4c640338066015400983d70b82094419c85a300ba02d41db405d80ba19ec48d40b580160b9c1ce40ab87ba030a019c01300aa0e3c1a7835b07a2170412a8251093e05bc019867b02620e3c1fc843912ba0c8447082d7024e03c473640338262118a009c6290156170400984010aa2015403b8251001600cc1ad834f229604c405a83cd01a21fe407f9437047216e41d69455038a0d1207fd0d7004103463a295c1047219ec46e40b5845e01da055c5c107ae004a03bc5c7000a03fc2a4807700aa094400581890ada02ac1c78b91214a07242dc89370b8605c41af40ab831215b407f807700aa09540058937037202ac324860914420f1ca1e89bb21de129a055c1b900aa094412a807701fe0624005856d126e15fc0d883190cf6239c50b80ab0c0a181c24b80d1094e116a055c0ff031215fc02a82510cf602ac0dc8a1704aa01dc2dc800b0a920fe409881af016a04a44dd89cf075a2a4a055c0ab161e1e520d8c1b900aa094412a807701fe06242dc800b0afe15240d88275142e3e6409c89bb08020eb41ac41b18ada002c10986ad19fa06c417084a709ee07fa0dcc05504aa01dc07f81890b72002c2a485c30e2e4b1433b81cb03a2129c0dc41ffa11e0adc81d41b19b621bbc16e88151b95062607f854900ee0154128800b03620e3c0ff83bd22ae448c4768189142e157c20086f310d61d120ffc2510bea17cc2198511180e07240e783630b9e243a0d8c1ff01ff01dc02a825504a2168c005848907ae0f7416f83c30cd6127407f80230a69) (ReplayFast.packedGroup 6 0x2be21d4c89507520fbe1e688c487532134462804909d60f6c46086850f961f24395880f0faa447c44383ff11760e2c0c285e727b621d4300889e871713ac27484ce842b1f546a74039871600e444a8215081a231210ac38b10be0854444853d0072225401f83a90f721f146a78407110d0e2e42f8215111222ec1c588c51b52203c3df9352871700e444a88bb042a222442f84030886221a01cc85f042a22241f788bb007221d46d4880f106a0af443482af0716226c375889e87df217c10a8889007221d424988c509660fbc44344b38a7a1f42249c3ff0926221a1f7c2af07dd124e27793730fb21d0401c8875006e0b0498384b302c100e601c88c50926221c40683ff1175124e27793730fae1cac89640398072124a259c1850bcd0ee627784ed077106ce25981b284a713bc27687d30f8a1c943dc93fb07650856129821487df363c44f425384a61024207889b110e23141f787c50f724d4a0b1c16317451a1627784ed1e9d17c62a5866b0b0d040608083c70be23e84708883f0a820f3443680511f2917c62f883cd07ae1a1471e8e350bd229ba342c685208a40cc02881dd038a410c364904c8d0b00c42a0886d0422001c0288775205e027c74a45f18be219fc34283d11bbe4d7c81590270a8217a4413939709222a222c8c0510b211a169af902b2b3e409233fd35f1c5d19f62a595370c5217949bd46778cee18a21cfc085073d1176378950d08b9008e23080228a0f293451f8a7314da132cad9417b82f616145ba418187a20f5c19b83dd004d05ee0bd858316e905ee33e8beb17fa1184518850702f62fec0c084d482f7141c55f8bfd0cfa2fac2308a3102f61ebc4288bff0dfe458432c8bf5013a2fda283c5070cfb2ff45ff8abf05fa19f20cbc4cb032d19f655f868517f61184518843f0cfa2dd45fd8abf17fe19fc7cc468597fe1c741c78b7506062f548a5920924061224600878b164919f655f846114622dd45ff867d17f610fc33f8d571d2e30048f28b248cff0c0c9ab8bd48cfb1184518838f22be490c181834f164a2f541038be28cf7186c09385c286f70dec57c404381c6010c02280fc8213042465b4647868224a22dec5c707b616f4080800b045e19b42a692b7075a097c1ae928703761aec43c85e08b7b16f433d86bb04bd16f62de86468cf719b420c80150cee175c03d4677802a1c3431e46738e1e13743394241848227520aeced105823f9a000c15d0b860ab4000415d855e0572339c3d70a1119a6387947925150c9688d832502d22d52329c2d31339193609881ec8c4f049c0f640e381c6189a231c0e308c50d4607183508bf3038c2fc429581c60a5216fc0e305bd0c6e071831a8bb3038c2ec464781c624e2043c0e3010d067e071819e8c7b038c4ca41a181c6068231dc0e30f7518e607186528b4b038c2d2418381c6060a2fac0e30be91676071859c822f038c08b41e181c60782318c0e311e5182e07186e48bfb038c31e45b981c618ea045c0e30115169e071860a8adf038c2fe452d81c6169a27fc0e30a5913d607184fe89cf038c27a44af81c6139a18cc0e3095d079607181e48367038c18c41758366093c2dc856f02ea04c4416860907c626ec2a88a4082eb038c2a5824f0b7215bc314859d264205d441645b98eae18a22b7c0c70add16be07185ae8adf090c127808f0ade18a22d7c26d0cfd15be4d680e30cca156c2fe86090d3204c41db8a408ab7038c10686308a230ad476c44f3856e170a260c34103d91016202958e890b1b8427941c383d25382007c00f03850dc61aa824304b1065e40c9131102e1e7c1b881968387007c0e143a792ba34943a343738d4a33421b8d21f24990dbe201825a866f1754903877c83db0cdc77c8efd03da3c141b78efb0b120f6c6fc80091d850dbe19b8ef908060cdc77c8e6f06de0f6c6fc436f83da3c1459481ed1e0a15043ba873f1dfa0db6077856f21fd0cde01f93610eea1f040f683a71e090c8e05e8539049a1a342ad42b9804e285a10ac41b002507b60f6801300fe512a0f6d35f1df107760188336804b090c01241cf8486092c54e402186460084579411f8a82173a019c1ed14fe00ca071c2b901c614342c1836e81c7047c1ed82b903ba1b7c0e786ed06e60db41e683d7090a085407185af1bb50dbe1b9836d142e047c0e783d70afe144215cc639057234fc9f48ceb023e33f41b7866d1a9a15141ed8cd71a8e013c2dc436f85724c0469f42b986de0dc41508d3d1a4a0a8469e93410572340212bc25709810ae615c8d4c8c7f004c12d444d889a097a31ccd010c724d141608d4c8c730ab469e46378ac219ca216c42d0831036e06d84308c6b3a1c0778fd482eb18240ba463381da03cc75545658aca1bba10cc0510ab2086230ec3cb1099186625c80ef01e63a22306d3b308310fd60a083f48be719d41ef44fd8c124f4a208c52f08210efe10684fc8037006c1df45b78a6e16da0f7d35d0be5075e0ea81d6831b07bc0c6409380be024a058c07f016111460ea845081a70d6c06941ad9a6606b2208c53708210efe00683be81cb0ce407245b78a5216da170c49b05c117d62a587888be718648b545f1a6be3a4a2f1c4dd180906d629c83f70369095e12f85e304ad122e4d8848b170e2f146958b948bcf012485e43678afa0d9a0f6c1e903d607b44f645e380fe))))) (q (q (q (ReplayFast.packedGroup 6 0x377a08bc0691bbe01c681d8e39079a40c402880311f3a03cc2c880710a26150439790450e460ed2087c09f242d02e600c8cd10f2602e42c1846126be409c33f935f1f2603cc53785e9002640aa05cc0430a96006466885850d92010c1e68561003208b49038cd10b0a1e4c00883d70b06007c105880708c202cc20680b90ce605d489040b98ff20912021c793008602e44d383f926be38bc81283770b2103f62cf895681731e4c02180df07a20fe44d38ddf08c2133c079815313e1010e00c8cd10f260f341eb8561045a160c90380df08c2010c26782c102a6411a021c9f115f62b848b08aec8003082c0e58063008608c40ed8001022e0b640e982dd0bf202e414b829b0c22090c19a879b22e6046c2c180b3220e037c29c83f8817302e454140018086072c11881db000203f416c80b38b0615f42c280130201000616c80b30002043c19740b385b202cc00885610396076c0e9801f0722145489483870db615ea28ac0430b0a074c05980110ac2072c0ed801f07220b64087868101be18a4118858303964af4a168bdf050644bc44040b38086160c03182d9041602e405990a101be1a0428a8539910250b41418bde8a2b010c2c281cb105618a2197c001220e249a0a3c561041618e433b40438ac2018c11582dd028e0b640ed81cb0416145402180df0d020ab429c80b3065d14e60028e2101fa3a2c0768a2080871584031822b028e485c0ed813127e6010c95e86290b5e18fa28ac56100c608ac16e82d903b6072c00080e300924d7c42c419d833a06940f244f3aa0e19320fdc05703f600ba277c2bb057a170a276c2b70b750fae21e8c9284d70faca934245847240ea0c7d207031d065e34d905a810f082404341838b06001208eca2513fa28ac50d8197138d027e08e858321d21c6c2bf89c11bbe0474874857f0b061c6c04f89c1207600141e692072062060c2019036830738e47ce80f30b0614342108a1e813f04742c1800521d21c6c28e857f0a1a50f43688e391d32411404f903a823b160c874871b0e321b642bf85d70a1a04741e68183075a091400b87e4848b0014005952709d9060e874857f023a0f3438c86d90bae1434005944d008e25d208ec583000a43a438d87190db2143401383df2162019408e8245048609ac0c180c7018a082447f86a90b49060e2c18005004e04742bf90e90e320f7c858871b0a1a060c276c39713820f1a0c1c24311f504762c190e9000a009c2b083df0a1a1b5c28e800b0aca36c42ba8613036a2802086c1830455037e776935f1dce13b473680df08063baa06fd35f1dce15342768e6d008e0f842778ef3081e0f6c1eb8ef51bee3bc41e684fb1dd2108406f811d191a473c649869b0b8650249818ed51dde04342518d1a823b16145138bae81bf56a406f9455085e0474218800b005224740ea81db16061e8432487f889df4d7c77384ed081a39b2276c4ed1bee4d7c1ed8ee689db3b049af8ee709da150477a84011dd6204c21083cd1dd113b6760935f1dce20747758401013e3bd2275c0f3272d13a63148c3d0262170a26fc51d21b9133e15f8872813f03bc2a0946310da1dd4003809e896f0bf4632402188760082259d2bd0c511296848869d2125124e2bf82eb127e11d62c189c0876b0ed42108401206d058e0b18a2488c7012430493db09c633da0fed1c90a961c342318820808704c40fe804288870f1430394f088131a6c350905287df00c44ff43c18c6618d20a4c47501e6052215fc2b509e509d625b8274837b0afc0de43bf803e0a3c126420f8c120ca49e5801f077d04de23086b9026e0f2c876413787961aec304820f0aa60d5c14e8299026e007c31583c108310fa61f9834487cf1c4c31543d994ca0bec03b43cf8b0a4a321e5c357257a182414e835d049e0a640a38019298e083c1e58553080619cc25280e5123a032410485b887971aec209820f0c120a6435d8137053a007c94683c18d6a1abc2f786d50b350ee624488e28763143400585d28193098406485da81cf1aac35884630bb102b630480ac807300e407343a980721d521d1c0390e59039635a86af06310346273863c815b02b407280d08717109447f427184e218ea129c12b05a60fe210ac60b045505862eb83e31502009a085c005004d0206169899280ff16d413b86368083152c2b78538807300e4426935f07dd00e610a810b007213bc27688c5111214fc0b0804100fe0e8c3dc872307720ecc456804d0462020210ac10b007213bc27584ed0812231444382150a2a144c1f390c50761085627784eb09da1fac12983b3000e0fa20b0c10b118a230429f946d0d09042e1ed803911821a1420784030f92222410a888680734d7c01c40d7a1ca4c1a01cc3a9112a23140b0810b01ae22ec0c580390aa613bc27584ed09d20eb41c58b4f11e22d8c5af83f1078243ca1c5c4ef09da2d2c04e8b5281af13bc274838b191a0ffc01c85531b4a47ec1dd80d7085e46b4005860712390e2e27584ed09a6471404e8c9e821706140858847079622ec1ec88c10716202c39186850c390f2e01c83ff09b6138c1e5876b09be13bc27584ed09d232548d68cba8217058401c8489088622ec1e788c1021621d4271876a879f00e427784eb09da13a41e78c0f09b6138c64a8cbb0ed64742221c44307b62302221c4890986511c0b084e902a6) (ReplayFast.packedGroup 6 0x118453781c11962004c11c80e918de4af465c8141091a05940df8c9b0d2603cc09193d5098613140d48cab07e212ba0b2c46114de1d343a887f71036059428e8caa83834af465c80e918de11845378afb019b071c65b85451946123c5ed4013819a2bec0748c6f08c213e411c8bbd0aca0d540098c4d09860be4134401388c2031c1ad836100260d546378cb9083231341f083f1054a32aa0dfcc6f03270be457d40e981d216145de40e9996e2bec17e846114de193c0df80f101de2bec0e081931962050c11c80e90c9e4af4084862905ee3e8c1818c2a81d32d642b78bdf060603a46154193a5b2064c2698caa837f2bec65b8461037e482495e8cb1028608e45ac8bdf02620bf406f80e918560c0c5de40e995f60bf4380846114de07c43f0813f03861d6c074874c837f32dc65c86f708c229bc57d81f10212080427c92d924860b742698b59037e32aa100cafb196e118465891e504022d620b5c4c502d5080600983588327482492181928383118453780ef000a070495e8bdf0401070631481091c3d064e65c862f16b105ae8ff8caa81d3206c3fb846114de07e40b28cab0a3a32e495e8b59117e131c0b586cd0a02064c07483a282cb206c2308a6f03f248141f8817b06d6032c1d48165241a32e44e381c116b2130c25791ff21e611cc651456f82622f7c06f456589f216140a140cda57a32e2061c0cb019a05ec0618c8e87f730f419085c2877f0d34313418d831a0fec4af4149816a05241608618840304c46f940778db602dc2e386d911fe002c03b842f240e08041f98113077e096409b83f880ef1b64386870f016e1c2c38892bd005611f403b88ff07b20d1c7c8813727b60fe22a7d0951d5a1fec843453f8ec6242421d8aa905de2e0a28ec4c50381143e0c284e888f3297c2f2850f087a135c17f8c5e86e700041b941bd8b5a06f45964457a40e23721c6d29b08f2474a195c91323a506062bf85830302153c86e42918a3a09646de825f03fa14340058583062a0c4438d838d10860724ac8853f11b10936297829104990c66056857f0c5102b6286800b0b7e1c342b588ab04b202b42eb8247008102b622b85bf11561434005825f015a2484386858305b6020418c832b1209115e2df825f115615d42b584570e1a160c2b282c7256e0cac18a45658a1a002c25d85d70081155e2c18c40861b15cc18641fd8b0635e462040ada57a1434005866d026202b40fe448b89162efa281c905013e008a0cec23d209a0ad42e184ed05da4d7c83f414d8ff2045a05dc19d216902c60a69551016202ea162c2c5216107d60fa85032266191a2a2c499181d0c86a8c83208a7f0a440b883868a4708bc2be89448a2b08bc33a85e08a27423c15e90588557007c15544fd86b6112a0d5c2590356096a272c3cd28a90b661a082d885ef0bdc51b406d869a01b219bc583066d138e2a090f6890b1b5c24244118c8a10421f7c137281100fe01f83ee8037006400d44778a4216da0ebc04503ad0b463398476836b0b440da44df986e16c21dbc4ed10b10a5617583b6820b083414a40558bae0152010cbd300420412257d0cb0dc64842250c1cb03b6169224bc3b5161911a638d84de86b3031c1ac444b818e095a211c37f0629107e85a83b50bb9105602484ae881715142a09094820f3d347bb8107210910168b291548803519ca5243ed89fe1712029c4ed00a50ed62cb804500920ece12f93c108390e4620e8a3b082d0e1e2b5899886ef13b432b4345807e00dc75040dbab52002c06d4125893a0492116c415082e08b427241e582624af43bb40998aa618241d84095812a02640f2432f8c862492195c6db2b2d0b7619c834d22be2d9a16cc169183d0abe21780db0226286214dc1cd1d9d0a369f4825e828f0d1421886070c12048209cc1ed056a2902015c02b08d2051c7eb81390aa600ac765852304cf182409b862c828f00ac2ab40bf8c524af4098402b817e3f4c0158f99056e0a841598fd71f0e3eac2a584fc826b0194224402b805608f409a402b817e3f4c206840b005504d67da85472476385a05fc139098604d402480bf081e0f6c20083cd161a0caa09ac049017e3f3c14d8fd1026a3f5c1ed83cd1f7e099c0a3940f065d051e70b80311faa0a6c7e887f50fde1cdc41981471ab23e620a3c66d045e19f40a3426785363f4458689dc826b3f542a083db1c2e04d43ba9322826b02fc7e7829b07b6385c15b8f990bf63f443e687f3079a3efc028940f08ce108c7c3844b07663cbc08984490942128c20f936b002e04d47e340bf817e3e6415b82a105663f5c7c38fab0c0e04dc41640bf817e0a344a18fd7055e250c13342af9fa63f5434d8fb526a61ef441982bd055e27247d58f870dd63d62146c28d05b1099e14d83cd0b2a099a146c9431f324bf416e828d1f690b7623182dc851b0a347e38fd50b12467c25093530f721f141f6808516623a0216cd3c113f50a6e14d898505b23f5c14d8ecb0cde11a41568629026e3e1a19ac5530d910b662ab829b82720a6c176826685370b64765829b1f3204e402482a1065f2c347c342f39aae18a216ec2a11f0d0b6609c855302460bcc1568f99092e3e1a14dc131257a4d3a122d58f080a1a8a05fc013017e106a116c4e30d7a1adc0db41758262037a08dc2af1f19045e08b8e3902360f6c814411b8742)) (q (ReplayFast.packedGroup 6 0x2dc048807f26c60f5c02085830162002c335854b0c12180c28a87ad1596021c33180b913d1021e09889a7010e023a065c07f07ae165c335841d22d60972048c07f0b2e077c1ae8258811f299423e80fd024e0bf406f407f8cd618a4047807f0082160c335854b0d660d42047c07f26c60f5c1e885970162002c335854b0122105c04780c5048e16cc31484dd063d024603f866b08564eca03fc3dd26c60f5c02083d10b2e02c4005854b019a1074209852f0c0a1824047824f14260ff425e80c503a60754a98817e80830bd42cb856b07ae0f74058800b0cd60244297860900fe0584442804080ff19ac07383d101960cdc048860907ae01fc209841d049e07f450940cb812214bc30483d107ae01fc1ee80e90826107406583f1031e175422881728197093c0658a1281d319ac073cccb052102462a583b107cd01fe058800b0cd6152c1e881df01ce01fc904870f09ba104c20e8091023217c4a9b816d1992157407280e8823302c4005866b01ce0f7443b84ff070e17dc304949902c101fe058800b0cd6039c03f855d10ee17c203fc0b1001619ac07383dd05ea1c3427f83872216181c304807f0622264424f40f7942e00aa074c4270e1e09041fe407f8a52009c0b0887700fd03362b888c68163077c91e83d10cd6152c3159287093e14dc3038b0303a2072c05840cb804e43841278318810f0f4c1a8407b9ca20544784401380260f3433f40138b2e38f471a8e31010e38bc1eb8117019638ec27d80131c5a1a8471a8e110bd216ac41b87e9088e11041e38421080638ca009c0871c5e152c1338e2107ae045c71885971c7a38d40098e05089e38dc30383cf1c2211842f4850301420ec44214013810e38bc06585971c7a38d4066858300f6004a066c00107ae045c2a580cd01d2431c04f920708c246ac513823881d3088c36983e30d4a1fe43398624819b1584115822906e6027c26f40cb810e38bc71885971c7a38d41ff840d1c66379c042842103c64dcc70287d900021d040658e2d019a037c01a83c7190903362a5826722d607bc0d785850cca1a9437190b50c61032e2068de718ea037c23182a71c41021e1d0867e80f717a47084077879a1bca03ac0770196021c03d846100e901ee2e392bd0e1a19a40a2807b0459021e90b80cb257a030485a890507f101d62e3820b0ac201d434192bd23561c2c4509319028a0d5c0434077a42e00348638b0f0196082c2b080750d06033419f80c10e1a285c03b40cd8b8e485c00b90c70b8a096c2cc88f5058e1c9a065c20b0ac201d43418597045e485c16d8017019603348d5870b114213d41ab8699067e096a066c0170e1a0cfc1f640cb845e31041178075235619d4094407580ea08bc065835d0416148428f8953062901d62be80750a42032c07493cd019a00042a685492782507c8d4841d05ca093c35640e9819a15d4065835d00461d82066c0cb06ba148428f820b12a60d9c4e040cb8afa01d495e8521096211ec4e5407588c215342a48797063a082c28f852106ce2c3c1ef921706ae0034863825f0ac201d41a982cf142e0da403b40758d120d5c03a40c389260002051c00105c901ae69880e90cb634c41ba8ae1031a028c06181090262049c050843f0e0a0dd4570806b05d60c2418b8bb680d701ac253806b01be10fc1ba8ae116f6206c3a88bb705de05045c2815b019603b401540cb8eb22f041ae88cc80d7037c21f837515c201ac0bd842907ca0fd407b848d16f6206c40c87512262056c015833901da06440b49173019901ae06f843f06ea2b842e682810196211403540f785de3092065c0cb050210fc40f874916f6055c07b40c38cb6030c084c5851775030e69880c3021210a458b4109818634c409880a30142042408c817b086e171c1ba8ae1024e07b41a08b930e9e130c20241198212030c6988131086e45cc19084c1172504260618d3106ea2b840988429077e2f02061c0a31a620d3c09880c301d3161458b40c3818602841ba8ae101d204241ae8c5082130ce4050843f0e0a0dd45708169024e20e40ec84c302120d74617410986ea2b84093833905de04fc14480df00720c2475f845b177103a60618ae7019b305c09382ef01be0c245c940c3860a126c47d40a38cb60dd45708d31031a02845368a090e0a030c53984cb0262220405181ed019a29a41a78a4d0a0e07d4182848911f50336265870506ea2b8424681f5069e2932061c4371441028e1a68a0881432ef4009c0a118de03a40098cb7014632e49048d5719620c0c57d93571855028e0518013814231bc074801316b210dca9a8429197232c41a794b1189902860c985850142028e34b8013021218a40988bdf0b8502862c28cb7019a1ebc3a887ab0e062bec1b2837508c229bc0098b5903d626a465c81190b2e04c45ef830f068e030c2798357189a05a494183a30142028c09d813d0e421ee441783a50b563c343398f1d028603bc0af4119802615ba066c703002655745ac401395f6118453780131962485465c8119019a31ba08cc013248632c2009c4f902ca05ac74b8d31196e118453781f1257a32e4009811910361bec5de83030fc230aa0b5cd31028505966378bbd00264af465c834928ee161465b401388c229bc95e8cb901d231bc0e08cb104722bec0df8013177a328c2b28ba504424f54261816a8027) (ReplayFast.packedGroup 6 0x13e00580cf13f20aac1c192d1025901362cb878f240e093c306402f87ae00bc1e68061092e1f6c1eb893d078a0494253402f8a9a00bc1ed80610b2e24f41eb8049079a11fcabe804d17ca013c24b8614809f01242a683d7005e24f41e6847f07b655f402685970762248a026c00b005e01840b6802b062a0d3c1ae835b22964f340268079253a06243ed94b102ed0136007839309161f6a017c5970aba198443b8586804b1f9c7f48726801b0934401829c8007000c1e8802f001a027c030907724fa15fc02b8c3c801b000c1e890730b2e015c1ea8e51005e09842af800d0cbe41dc8a3803104222efc3b686510ef2409c0128f43009e4e5410b402580060f4483980570abe003432f9077177e1944813913f01f10036017800d009a1d9a006c64f00060f440178461001600341e48025076a013400784bb0822254a026c64f00ae000c5de804d204e018489f80fa809b00ac001805707aa39442cb90750a8200c410887730f3a1dd439a83d120e6055c0a18d4905063d0c1628300804b119400183d120e6165c83a83d51ca23c240a98541296e1dd44008494801b013400183d120e6165c83a83d51ca2003483b8061023e409a006c02b0006015c1ea8e5100ca00bc006801913de15e4012804d0b2e41d430b853d10da03b4750824f018e413c06883c3135901ce1da842480af01ec001802f07aa394409e90270b2e01848a393230eea1cd411784bb001e3d0c230800b07a20d9c039907300ae054c1da8f0880f700bc130813d204e08bc7a1859700c2451c015800307aa3944018804f0cce145c9918771106641dc83a855f0bfe21b40768ea1049e1fc4827405787a21042017c02b08c2000c01782eb00ae04f41ea8b0f0571015e01782b7056a0acc15090771e12413c6f28ffc805f000c090902700ae08cc728802b0b2e01848a393230eea1cd41178f43009e00bc78493df01da047202bd0270b2e01848a390770006118401583d5161e39447a180312646013c3b9884900ae01ec24481531e120ed49ef80ed1d42031c09d8a17177a452c140929d0cce2c4c24885190332187a09dc4890b2e21dc2bf81ad10d501ee090800280af165c030914700060f547288b0f09563d0a001c057027601ec0b68461000600ac4a4813f07be010483b8a170b2e186c03c835d06a624ca03dc02b08c2000c02b813b027e0f7c50b86751a62409c075813100f504ee09d8057000a0f7a09dc151027619d403085971086320c1bf8057017d054609d867500ae0c5209dc13b027f015c002413b87be04ec81340578b06015a09ec2b3056e0a8482790771ffa152c09b846c80af015c015800300b3118462c405780ae01641199026823b4fa4750405980ae000c18e82eb1d2e118401582b51e120ed49ed812d0b0a497c21c40578b2e41d48328e5100a200ac2a0805701da21b202bc59720ea15040158e51006208443ba87350eda1de48328ea100ae093c7b782191e8608bc09f902680af413c159902700c20af483b4003823a09842cb90750a82000c813823320ca3944991822f0eda534c7a1400380060acc82740038b2e41d42a0811d00b20984832802b049e3dbc2c5813d1ca208c47a1855900ae098c0018666827b01a415a83df1e12010488484ec823b0474813800502760f7a08ec005023a17cc18a411d84c241940028e510b2e41d42a093230eda1de49c49173101217cc0308f432356519407d40599d420d1402c859720ea09848328b290eda1dd43bc873527123d0c1179065005600149948e5080b300ac750906500b2394402880ed027a21b202cc00500b2409c1a28ea120ca00ac1308461027a08443b687710ef21e349c48f430462087472880ed1c1a0a1202cd20720ca04742cb841d082e096c02c93b309b6061a08ec02b204e0d14750826106ea3a5c8b98d57071e1c5c89481e7023a04f4108876d0ee21de43c69389050a3d0c07682311ca104760158461000a0e6c728859702ae03b408e413d8a8204f20a1d39710da055c028907307a2419209fcd59027641ca09ec59720e904ee02082b720ed04861e890728233142414d850a8147028c17140fd85f62bca074c3f32b05039e55582f9173d03462bf871722a601aa066c5971599032e9f4825681830fe48848052817f04c41fd40bd87de3cfca0440998132139a058c8770a1a19541c7893f0e36001486e95c31aae0d3c29f839b02620912048c15301bd021e2c180610082009c04f863680ff24844d140618082021c03f80610cda152c95b813110a501f629783f300f9021e03f80bd0cda01042a5928d0c524a1c0dd8607239e0ee43fc830f0906072c8ac407f8cda01fc1ae862880ff19b42a583ef061e0c54117807f016e0304062800b07261b6437086e901a101fe3368315045e08f4187854b07de01848b581310b2e55fc336854b0c5216f416b87ed0976003c325839280c319b425940418cd602fc03080910a9602c4005804107a201fc04386090a5e19aca6a94950c52148c0e59212812301042a580b100160f4403f80870a5e51541ee936307ae0242030c54b0162002c02083d100fe021c297945507ba4d8c1eb866b00c25354048c7ed0b660c7a030c54b0162002c02083d100fe021c3049455240e0f749b183d70cd61fb409087ad086a2b2c030408787d20d9a03fc66b251a032c0638131018a))) (q (q (ReplayFast.packedGroup 6 0x9c1e8856b0afe066c24c818d00be056c20e419b8afe262a061c58307ba0f5c013856b01861c6485a910b0451030e1eb80c30b060f7401383d10ad615fc85a818d87ae0e4411540c38b060f741eb80270ad6011406186d90db642d4114822b289a0e2a061c58307ba0f5c013910b216a485a037c3d70186107406192d907a215fc063804510ee01ba061d3e92782095a045c0450ac2160c0d1819b01860854045860b0715056e061819e812b105c0f08095031a12d413840fba85a26cc0f6404b82c206f4025867b02b503de23080f6801b118407d400b80160032047c461011d01f6005807c8413118423c406b88c201aa010c4610041080600582aa83ff002c1c641fd88c20f620fcc00b055d051e005814683eb002c1c341f180160fa20f7c00b08dd079e230853883cb002c13540b388c202ca0b1c46102c5078e230845c83bf002c242403388c200ca0ecc00b06cd06f623081bc8223118408841d188c208ea0cac00b0329070e23084d68127118404941c188c20e72025c461009503ae23080ea837f002c498403d88c200f20ddc00b095906c623084d0835b118436841a988c213c20ccc00b100d065e23082388327002c4e7419188c224120c6c00b10fd062e005864a83131184440417f88c230e20bbc4611ff505ce005868e82d7002c495416588c2297a0b0c4611a05057e005952682b711846084151801624720a6c4612a09052e2308208828711844f84029801600a209fc46113f904f62308a0882771184510413988c229ca096c46114ad04a6230839682431184512410f88c22792085c4611455041e2308a8a8017118400540c185f212da056c0c10b41029e24f814c8103194c040407f80fe4d7c720407f814e168c12f840f1c9a391470985e90a82391420684031c96390c87c8837102202b472780611c5a01fc058c2b503d902b616081ed07ae24f47248e4709f6128c26640a78b2e393203fc04905422c34711407580fe01d4043c35d015a355a03fc583000a01fc0438061008210342c1865d004d01d62c1807f081a49f403a85570b06042a04cc2fb177d021e0208061013d01fe38685c12216160c2e0870d0a1a002c49086c3220a01841e5856b0afe010443b91cf0c6e052c530811701622b5201dc1f923e2443a01bc09f025100be097803b006e00bc293403b8b060f6c01b802f0a1a01840434037805e170412f812f0a1a00dc01785c10b06002c1d083db07ae0194206908b1fd215fc1e6807f212239745e58bbf210215042488576806f00bc2e085830a1a002c261803726be000c1eb807f1fd200ea043c65507ae00ac04f80868077031c47240378b82097c017c03b005e060c08785c126be102ca3187750e7e00dc096818b014e0b0425c403780764d7c017804d006e50a201dd35f0272170400183db009a00ec2a68be50056093c20181211e3a397c0a982ad201e041c205809907dd041e2e081211eee42142c6858304221db43bf81070ac208fc1af41218bca15049938120827304e42e0800307b6093c2f2908d1cb63dd42c587a482730f5c001412d8b82000c1ed804d007600dc2f28f1b1e3a1d4c2e14037827204b42e085e5021e00bc9af80370816000c02682111e3a1dc441990f907fe3c52096c12d02731034097d35f000504b601785c10bca4d7c00183ff0582153a090d0f909c63dca08fc55307dd021e1228444805f152c286800b0b82096c12f811f005e18241f7859d0ad100be03085830082027c2e08877010e18dc0178746823f170412f83db0afe521208ec5970839043e9af811d1ce2043c1608eac821f165c12f8ea10aa604747388267021d0476750804d1d3a0bb41538e8e821f0ab474740f981f238c207dcbbb175610ec51040f9884238ca067c13905660aec06f40cd8362096c12493428073049c1a08038817714a42b087fc815726ec374814b0ac60a5203dc13106f6037a03cc20d05be1a44930406f825e42f422a849e80cb000c1eb806f000601342cb807900f61a8403285530d2e18b4304853280f7165c03c83db1c8a416403d851b0a82173c02883cd20a901ee030806580ca065c82f4079a0ba01942a986970c5a1824153900e80df000c02680cc80cb2154252406380de001c384404d8006018c02640578006013402b80650aa6099c80580570542045a032c003009a015c0ff406380ca018c02f80ba80cb015c1eb806500c211243ed406580ae0f5c08b854d00ca099c4dc406587ae02aa02ec561021e161a02bc04900ae24f4244820b02624c9409980790a5a017403283b906b60c3a032c5671eda4504183405d89120aac3fc8585094d015e02b805d009201940994079835e511a032c11306ed017624480490aa645ac314862b127a14ec19687f880af04942b08585079a0b84253404f809211aa026c003005f00bc1eb8049278201341ed934b00ae045c20d804f287a09444f2887905fa24241978bbe80af00bc026934b278224f420d800b009e094402b805d026207949f0958280bb0f5c024805d0afe3fa4530405d8056285c1bb8e9727b5015e1eb80490516003c1e68807094d013e2cb825a809b0f6c11a802f87ae01242cb806107b600ac017840b0fb64f6c88481851bda52fc753402f805e1614015893d079a01841ed957d0016160c02483d70a9a01742b893c10aaa0134027914b18b1) (ReplayFast.packedGroup 6 0x4d7c7dd401780a23eec00b8fe70a864cdc1608ed102360af40898fb1220e0f0200bc05100c201047d08fe102ae151c166400d8afe005c0438629002e160c0028d79001615fc017800d0b82009c188806f0522452c098834f10621fe4a1e81891d99009e00b85831aee17446bc800b005e00342e085eb1a1e0fe200bc57f0b060c5400b809f0afe01d42e0800d00ba160c93f81831296002c01380370082020a04fc57f08e9005e2bf858307ae005c4e0858310d6045a017c02f00ba160c92580a70afe0dfc04f8074814f15fc2c18422808b0e543b440378b0600da006c0a70b820114037914b0b060174006802e814f155c022c57f0089027e0d689ab087625e203ac017014d011604f80750c5203d402280f7961a014a07ac0750c520fe404fc5830016027c07a858324fe002a07ac017093d030606080fd15bd00460088072806b004c01a859720563e4c0028583014217a400140c3837e057a051c553256e429a04dc2c101bd00d61ed80139c6a4d7c71780130a9a03dc07a84cf0092030c0898329279a30b4297803501364c6c0ac8192806b004c07c8de726be38bc2cb80351c7e183c71e853d014638ca07cc0f7049e03d207bc0351c764d7c71785971c7a382c2a080f71bce03e406f84031c66004c71f893d0c1e059c71b40f98026048c26740f78b2e38f4705858b006a004c71f860f05cd03d60098e3f057a01fa01ac0130069032615680de806b00d49af8e2f00922c3406140a3a17e0f3407c40358146037c9af8e2f0b2e38f471f853d1bce00d41ff8e331c220f1c2f489b481474d7c2068e2e80d701ac019859709ed01ae95e8023006604c429a4039804600aa019c03309ce4c64311862102a2165c019870b0146130c361833900d603241d880a102f64af43d1819704fe188431183b10142042405184c300d603240bd81510b2e4af40968a9918be03d4345942307c20ebc01c8212814701ac310862301920ec402c80a102a217240519319032e04249cc81108147188431183b1014203240bd815100d64af4051813d16822d2c0fb810d0e0e10f407592d716ad03ae8b28504814701ac310862301920ec4050817b02a24af41a389b3025a317c21e92d7021245944a840338d1201ac95e8033021a26ca019d2bd0d5e193403592bd0066028c3cf87ab0d121abc1bd80fb0f6e47b4073858303cd00ce051879f0f561a24357806b257a03ac098803301f60284086870703da079c1be40a38d0e1a2435786790dc201ac95e813101f604340f6810f01ee0c9414382a302420184051406b810e01aa07dc13101f504865998ace821f2b640938b36821b0cec1a38b3681ef0b6484e8b5481af00bc07b401380c2004a008c0110401025628f809481a7008c0bf40cd833a399a00fc01f0645030e431858e812b14bc0f8408b84b6022c0664093818e1072039c3b50265017e6de80728073190410d816b0936074c35f84bf0885002e005817b177a0a0409d400b801600e40118290801700e40bd813b05022ef432a85c100be05c412f8dbd04b2024c06b80230ad615d419181df012a249c0058ad5218e00142d48acd004d0256a04833303ae033a02fc03902f604ec1408bbd0b8209646de959102f604ec13e803905022ef432a805d173a017c6b6843b02c5024e2e0803900ea097a01cc039012a29245de835b012502560c8803906fe2c5a01cc023177e0ce404a80d30322021c1c7834f018600e430d810d0dee2ac44d882fd024e4cc40b78bc2821b008c5df861b01861c048f284cb021e2a9415880f1095100e60118bbf156e042c4b78b9b040e00e45c7814102de2f12069c02301a60c52075c07505a1035e5d48b7f04fa042a069c1850642008c04a80870a1d030e0f481eb021d02560c2802314920d74075812709d1024e5898281027d008e011857f00d50236903940480330a5c14c801926fd022e18d826f0bf9008e2bf802280fb4a940904071a7c2560c098405f805e292202acbbd06fa1ecc3d887490fbe21045d5813b23ce4a0434588b7005a2f0404284c501ae3c8a021c1a71ade149a010c1ab0261005e03883d707ba009c2c1856b004201f411580170b82089c404899f11ee010402f8043000212641e8857500ba21dc02a8487011606ec2c084130342233a045c22711ee052c10a8275244e043203ec3d707ba009c24c83d10b8215d42b5805d21de0b2c96088150c2605cc2e885f70e360fdc0da81bb0826024c0a581b2804301c41eb83dd004e12641e885c10aea15ac2c1857f00ba008487792c1102a17442fb871b1381008601785c1044e202401040718b06170404f82250306009c1e680710e3210cc2fb40718b06027c369857f0406060c2c1809f044a009c038857f14c101762bf858300ba11a418a405d8b821754421808b00ba3fa42ba857f0baa02343fc8c97194a169c03e81f4811b022c2c1857f1382045a02ec05d079a0ffc985405d8aea160c045857f0baa006c002858300ba009a045c5c1030101be2ba856b00de160c33a83150e36022c6b485d1102a0ec486e8be510ee0e04404831100820f5c1e880c31b42053c23b8b030c7602540ea808d01a5030e24f834303c5022e33a829080df010433a83d10b060c44960849f0b060c54043924b017d017e2c1806f06d20f741eb80270186017c43b808a80bf0f5c061858307ba)) (q (ReplayFast.packedGroup 6 0x63c12c401f800e003c1eb8597003e2b343f3401f81120bc200dc00706260f5c003800f0b0a03440e68b910032037406c8049084a249a00cc08901ad003e2cb825f000e0f5c1e6854d00320bcc0074019808e1362007c5971b7a011c19a81990c52165c0078259008e03f4201801f0ff2038c08b400f8742028c025400780c2001c00780cb0a4d003e003801b079a003c9038018801f001c00d800f00330164015400f8a9a009407c800700c2165c00781cb03b6256c13986db01a6093c00c82d5011500661d0804d286d003e00c854d004a03e425d81d9001e006c1e683db005e09e403386e9061e0ba414983ad005100be2a6802501f2006425d81d9005e062c1748293075a20ea017c02500360c3a00cc54d004a03e400d800701ae01bc2ae801903b60c32012c01b000e193c2c281068037001c00d85850071006e003806107ae165c1e6801b0742037c8a5804d286e03fc3fc401b8086097a00cc0f90bbd001e2a683cd07ae018400c80f9000e4fa4023859707b6103420180b7003603fc0f2824f053d006e00d845f008a043409580f30361006e00d87f901fa452c066828b00b2009200dc76906620c2c00d808908ae0252003c0070092001c1ed83cd07ae01842a6801901f200bc01b806107ae0f3458680110362040a01bc02f0b2e03ec58681b9140600dc008812901fa452c607818700b100de0e2909a800f0f6c1e683d700c2153400c80f9005e165c003803701f6015201bc59704b6097c07d82650dd600dc84d908303ba425a01bca030389001e030859707b6005c00380b5046e14f49ef402f8b2e097c0178037002e0b0c29e807901de39fc73a933f006203540278753015d01e60248b0d015100de01780f301e2125c1d5402f870a052200cc06107ae161401180191fc6040c1768a8c803300bc1e68037240e0064092808880330f3401b920707ae165c2c28023002e01841ed8079000e081429e8019081a1f9c0444019816a138400c80e880f316140118061025500de01b80790b2e161401180170ce201841e683db000e02d41028535025614f404080e981aa08da03cc59702624f8403c81aa806f1614011806107ae165c1e6854d07b6043c02480370262139420180e8821f044420687e7021d044612d818f09c204aa087c109087e13ec4b1814281bf423c28982c1009a3c62066c11907fe10c421781cd25c102460ab8090818b045c00980df02a60f1c0a140bb8aba128405d404b80960bc2052c2a11c49021e14180f480ab03341608e00809701344ae4025800e00ac012861b0149006e07e82eb0b2e021c51380c725b20d8c19480c5016e44244bf830f05aa0a3c01489ef0096001c00d83d7058211c200dc0fd0a12142c36d81cd00360f6c1e680668037001c00b89870d36006c02a4087944e03f43144085810e1244042410587760412086c3951be9041e043802a820b481c06b40bf8cb603f431480be820300cc0a240fd8ce613742cb841d01fa093c90a9213039a473c9048041283e09dc02c813114ed03f62f18041239d00d69af803481f717a401740ab852a09b4055402d87ba00b202ac139005e31cc8b08c92804b0094017400d801a0152025c00d009501e60068078811f003404740f9801a1f8a07ac00d1779038e00681fc81b7003408040d3801a073a061c00d09bd00560068014814f00341de40a5801a070a050c00d0381027e00693aa812f00348e04095801a06a2046c00d02d902260068196810f00340694085801a05da02cc00d00b1020e006816080ef0034a9b4075801a46aa037c00d0b0d009e0988597018e097c0d280c70b2e096c2cb8027035e097a013c00d257a18a44978597023a154c02481050c5a038c216826f2ab500961f58138803f036c04a92070112007a003c99707b6170c0958597004e00ac0038e89080610340128f3307b6387c1e683d71f8a03fc7f181fb072a3f72012c00d00560fe4095822f0ac204d412983d7004a023411340078b2e259470f85c301de2ca429294bf0eea001c0938735012d0066169801880a30034200403781b604540fc402d805a165c1eb83b2805b165c01683d727fa104a016c05d049e00b41eb8597008209541e88075006e4d7c03740378082101c36283d704aa0f44028935f081200da028c00d0bd20f441eb80410b56041c41b80f30f8201fc9a982bd00a101d61eb812e80df395c2c8906a80bb165c01040519cb2164483640379caa1644834402f801a0282016c59727d200b430b802f267e0bb44c6402f87ae00b430b80170a8200ac59487750e7e1f04017937d28c2061420f8980805f2ca43ba87c111923852016c0170a8200b40208e1f07ae3ef4015884b0f861d049df937c805b01047444017802e38749af83db1f75005e01783d11f8600b400b402f805a009c01793e9083900be01b802f078100de7f080270286055c7d093c100c23ec415e8fe6805f4ff4013402d879a3f0c015802f081a0ffc74383c11f9600b41cf80850e720292017c00d00560f347e1802707ae3f840248fe5005e303ca1080770fce046485e82a903623f6c23380a104124584644402f801a00ac1e6802707ae00bc0cb854d022a0f341eb804901b60fc41f984e501864e42017cfe1005613ec7e18fdb08ce003465091d1032d009e458802702ba49cc013815d0aa600cc9cf88b0804f) (q (ReplayFast.packedGroup 6 0x294009400f800640ac15090028013000400a80310082003c2a082110ee220cc00b82a11eca162c9a8800900c9005e018854104221dc4419800100063fac7b0815726a213ac03240058082000400282a126be00449b48003001e005471290031d1a2ca400b8774800b152c008800501b5005e39f87351fd63a340ab80ed00c500560018f8105423e4a007c00310dd001e006800126be001c00185111fd50036001800d00020184452400d8b2e00040068027002a003c00b40158006004400a400f8b2e0004006802704aa00c410887750f82212c007800d049e009c00085970006260400c840708a6013200cc003005a564c4c08255006208443ba87e901c2006402685e927d50066079804c802f4d7c001834a801f00340008027000600440078015a6be0cf2007c59700020034013825526be00449b482110eea1cfc007836d0099003e0018388801b000400180148017000c9af83b6800f0a8406440038002001c03080070b2e000c005811327e61132005c255002200fc277805b042201fc0f687750f822cea003c0070006165c0068011046a087c10e800f215a56ac00580b8801f017c189400d8b2e000c006811327e6097a006c00d0006018400b400d801a000c225400d800600343ab81b70a9602f2006c003001a04c49af8018801b1224020800e8007125c0018061001a000a00cc0110032020c76282b51f25000e9af801b12c2001c00e859704aa08bc0018379003d006600c80131ca605546fd401f9e8e0b04759401d802237ec1608e5880374d7c15f809b256100668a78a0a802300449f4801c8023006c008801900c2033a00dc3270022002c00d806900c200d200ec5970022097a00dc327003300441ed8017a6be016a008c001047a4d7c0088069006a0a8400b8597200600641278f61000617a437380f504623cda00cc01100d200d42768597000a521200bd35f1f010056030845880230c9c11e8069006a0afc006c1370c1200148e4400b856602c2003c00709fa2c5c00a800d00222e6c1a08015001a00445cd81690016042c07a8bcb087e1c140c28aab11ca049c41c4011802a0034005810b01ea2f2c21f8705030a2aac0a6800722e6005c0bd400d82762aac005800d00462efc8f28bba801b002c07a802b087e2eea005c019000f003400a85510016001c555801517822c5c07a8b9f03e6008c8fa8715093a53dc5dc87b30eba01b2006c007038e002a003c13b177e2aac5cf80f50a621ebc42882ff00161c1c00680071756027432c8bb6800f1ec442080f5050610f4003400d802a2f02005caab002a002c0068bbb173e0be45cf81f301ea279c3d9881f002204ea006c00b173e005407a8023010e01f404281ad0079002e2cb8b9f002a03d400680230016021c03e808513820dc40e880010986024a006c015001a1b3c015800d173e005407a843f0692042a006c0f5001a2eec21f813a801b039c1cc818501ce005455584a701ea2e7c0f991f50f622104082800d1796001c5d7400d81ea07cc383800d027600ec5d54015955603f400a8b9f05f24af400e8315003601ea00ecb9f05f203d407e814d004601ac00e89e706721ecc3ae8b170e16165c08088ef1771007607e810880372aac00a8b9f05f200d495e80f50036054c09384d5027d006e00a92bd15562e7c17c8174802b006c5c9835d0b2e01ac00a835280370d7495e8131064207b41a08b168033490c05f401791ca03aa008c8e522a9003e2f6802d0625001e2e58780800b161400285850046001c1fc8041003a2b842c28023000e0fe4019857906ea4e7c0738680800f16141da802301ee15b42cb805d0b3a17d409880c700e6097c296859300e1000600b8585001e001c1eb83cd074200048a5834f0022015c00c87f924ee0e9a00cc117056a3c62008c3cd07ae001c00780170b0a000474b834f2296165c00882c9031e0dba008c131011d000600b858507ae0f34000801100a20594050802b087a10fc06080cd0ffd004600080170b0a003c00383d70b2e0f6c08b80130032093c008811f00b200843404019800e005c1ed80b28003005c2c2800f000e0f5c2cb854d07b6006456581170026000405980118742093c056804b01e6050c01080908003001c1eb80170b0a0f6c2a680191596045c00783cd066a45ac008824f046a448400084810ff1004608b80c5078e00440d84019865607fa00bc0070b2e0f342a683db0032006c03a80a7001600ac00b801f173e02640098f951e56150406a80f4803f153400c801b014e002c046806f001e001c6ab834f12ee02ec029401b87b6001c00c83d70b2e0f342a6801b003e1f9c206825a803f008c00e83ad0056165c04f83f904b6100c0a3401b80ba006600380190036008c1d680f707f1006e2a683db000e003c037824f0b2e036c046820301860ca405d4019801e153400c807700de157407280968033003c00383d7079a15341ed856d004617d4015820f003204c4340801d0156452c1a7818f013d0066011802b214a0d540c78088801f001c2cb800f003209642ad8609051a033a00cc007001e03442c283d7079a14ac324801f0032481c3cd885b0eca090c00d81c902fa09ec5c883ad082a24544dd80892b6d00662a6800f0ada001c1eb852b003e05e4324858501a2165c12c824b03de0eb40ca87150031007e2cb83cd003e) (ReplayFast.packedGroup 1 0xd000200149af8003054e1322001c0031fea0acc7f54005801a00040058597000e0014127935f0002000c008800f0012)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31343 : (runProg 6 (evenMask 217) (s31343,get4 s31343 0) p31343).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.H2 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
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
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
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
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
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
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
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
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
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
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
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
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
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
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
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
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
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
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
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
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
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
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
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
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2980 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3042 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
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
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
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
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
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
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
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
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3903 := (m.poolC true [13] [16, 32] 1 0 (by decide))
  have Z3931 := (m.poolC true [31] [16, 32] 1 0 (by decide))
  have Z3943 := (m.poolC true [38] [16, 32] 1 0 (by decide))
  have Z3959 := (m.poolC true [47] [16, 32] 1 0 (by decide))
  have Z3971 := (m.poolC true [61] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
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
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4663 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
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
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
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
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6267 := (m.poolC false [18, 39] [46] 0 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6356 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6382 := (m.poolC false [23, 43] [30] 1 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6451 := (m.poolC false [27, 29] [46] 0 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6473 := (m.poolC false [27, 43] [30] 0 0 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6508 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 43] [30] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6634 := (m.poolC false [39, 43] [30] 1 0 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [23, 24, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [23, 24, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [23, 24, 40] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [23, 24, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [23, 40, 43] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  intro h18 h20 h26 h42 h76 h82 h86 h88 h90 h100 h102 h104 h106 h116
  have u18 := posOk (f:=f) (i:=18) ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mpr h18)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u36 := (R u100 Z1818 100)
  have u38 := (R u102 Z1924 102)
  have u49 := Z2507
  have u113 := Z2508
  have u52 := (R u116 Z2647 116)
  have u63 := Z3230
  have u127 := Z3231
  have u17 := (R u49 (R u18 (R u1 Z821 1) 18) 49)
  have good : Claims4 f s31343 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3730,Z7593,(R u1 Z3 1)⟩,⟨(R u79 Z788 79),Z4755,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R u102 Z1956 102),(R (R Z5493 u42 42) u106 106),(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨(R u49 Z2932 49),Z6746,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R Z188 u76 76),(R Z3974 u76 76),(R Z7778 u104 104),(R Z188 u76 76)⟩,⟨Z1192,Z4897,Z1192,Z1192⟩,⟨Z2237,Z5748,Z2237,Z2237⟩,⟨(R u63 Z3140 63),(R (R Z6952 u88 88) u104 104),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),(R Z4194 u20 20),(R (R Z402 u88 88) u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨(R Z1419 u20 20),(R Z5042 u76 76),(R Z1419 u20 20),(R Z1419 u20 20)⟩,⟨Z2476,(R Z6114 u88 88),Z2476,Z2476⟩,⟨(R u63 Z3270 63),Z7123,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u79 Z660 79),Z4546,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1644,(R Z5236 u20 20),Z1644,Z1644⟩,⟨(R u116 Z2691 116),Z6494,(R u116 Z2691 116),(R u116 Z2691 116)⟩,⟨Z3519,(R Z7491 u88 88),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3763,Z7641,(R u65 Z29 65)⟩,⟨Z951,(R (R (R Z4777 u20 20) u42 42) u106 106),Z951,Z951⟩,⟨Z1978,(R (R Z5625 u42 42) u106 106),Z1978,Z1978⟩,⟨Z2992,Z6806,Z2992,Z2992⟩⟩,⟨⟨Z249,Z4046,Z249,Z249⟩,⟨(R u26 (R u18 Z1290 18) 26),(R (R Z4922 u20 20) u76 76),(R u26 (R u18 Z1290 18) 26),(R u26 (R u18 Z1290 18) 26)⟩,⟨Z2295,(R (R Z5839 u42 42) u106 106),Z2295,Z2295⟩,⟨Z3197,(R Z6994 u104 104),Z3197,Z3197⟩⟩,⟨⟨Z455,(R Z4248 u20 20),Z455,Z455⟩,⟨Z1468,(R Z5072 u20 20),Z1468,Z1468⟩,⟨(R u113 Z2527 113),Z6168,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3317,Z7163,Z3317,Z3317⟩⟩,⟨⟨Z706,(R (R Z4656 u42 42) u106 106),Z706,Z706⟩,⟨Z1712,(R Z5262 u20 20),Z1712,Z1712⟩,⟨Z2750,Z6556,Z2750,Z2750⟩,⟨Z3591,(R Z7510 u88 88),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3829,(R Z7672 u104 104),(R u65 Z62 65)⟩,⟨(R (R Z1048 u17 17) u22 22),Z4832,(R (R Z1048 u17 17) u22 22),(R (R Z1048 u17 17) u22 22)⟩,⟨(R (R Z2051 u36 36) u38 38),Z5660,(R (R Z2051 u36 36) u38 38),(R (R Z2051 u36 36) u38 38)⟩,⟨(R u127 Z3050 127),Z6829,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u102 (R u86 Z289 86) 102),(R Z4104 u76 76),(R u102 (R u86 Z289 86) 102),(R u102 (R u86 Z289 86) 102)⟩,⟨(R u26 (R u18 Z1308 18) 26),(R Z4960 u76 76),(R u26 (R u18 Z1308 18) 26),(R u26 (R u18 Z1308 18) 26)⟩,⟨Z2347,Z5858,Z2347,Z2347⟩,⟨Z3225,(R Z7083 u88 88),Z3225,Z3225⟩⟩,⟨⟨(R u15 Z519 15),Z4446,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R u26 Z1506 26),(R (R Z5141 u42 42) u106 106),(R u26 Z1506 26),(R u26 Z1506 26)⟩,⟨(R u49 (R u18 Z2548 18) 49),(R Z6356 u88 88),(R u49 (R u18 Z2548 18) 49),(R u49 (R u18 Z2548 18) 49)⟩,⟨Z3380,Z7352,Z3380,Z3380⟩⟩,⟨⟨(R u15 Z731 15),Z4696,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u100 Z1799 100),(R (R (R Z5297 u20 20) u42 42) u106 106),(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R u102 (R u86 Z2795 86) 102),(R Z6631 u104 104),(R u102 (R u86 Z2795 86) 102),(R u102 (R u86 Z2795 86) 102)⟩,⟨Z3639,(R Z7534 u88 88),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3875,Z7725,(R u65 Z127 65)⟩,⟨Z1129,Z4858,Z1129,Z1129⟩,⟨(R Z2134 u106 106),Z5728,(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u116 Z3106 116),(R Z6868 u104 104),(R u116 Z3106 116),(R u116 Z3106 116)⟩⟩,⟨⟨(R u79 Z346 79),Z4158,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1388,(R (R (R Z5005 u42 42) u76 76) u106 106),Z1388,Z1388⟩,⟨Z2390,Z6010,Z2390,Z2390⟩,⟨(R u127 Z3253 127),Z7105,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z590,Z4496,Z590,Z590⟩,⟨(R u86 Z1546 86),Z5180,(R u86 Z1546 86),(R u86 Z1546 86)⟩,⟨(R u116 (R u113 Z2624 113) 116),Z6428,(R u116 (R u113 Z2624 113) 116),(R u116 (R u113 Z2624 113) 116)⟩,⟨Z3460,Z7413,Z3460,Z3460⟩⟩,⟨⟨(R u79 Z754 79),Z4732,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1871,Z5443,Z1871,Z1871⟩,⟨(R u127 Z2852 127),Z6712,(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3688,(R Z7559 u88 88),Z3688,Z3688⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3741,Z7611,(R u1 Z12 1)⟩,⟨(R Z810 u76 76),(R (R Z4761 u42 42) u106 106),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨(R u102 Z1960 102),Z5499,(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨(R u113 Z2947 113),(R Z6779 u88 88),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u1 Z213 1),Z3998,Z7811,(R u1 Z213 1)⟩,⟨(R u26 Z1236 26),Z4901,(R u26 Z1236 26),(R u26 Z1236 26)⟩,⟨Z2242,(R (R Z5817 u42 42) u106 106),Z2242,Z2242⟩,⟨(R u127 Z3154 127),(R Z6958 u88 88),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u1 Z411 1),(R Z4210 u20 20),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1438,(R Z5051 u76 76),Z1438,Z1438⟩,⟨(R Z2501 u104 104),Z6124,(R Z2501 u104 104),(R Z2501 u104 104)⟩,⟨(R u63 Z3274 63),(R Z7130 u104 104),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨Z688,(R (R Z4624 u42 42) u106 106),Z688,Z688⟩,⟨(R Z1654 u88 88),(R Z5243 u20 20),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u49 Z2706 49),(R Z6507 u104 104),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3540,(R Z7495 u88 88),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3771,Z7647,(R u65 Z34 65)⟩,⟨Z966,(R Z4782 u20 20),Z966,Z966⟩,⟨Z2002,(R (R Z5634 u42 42) u106 106),Z2002,Z2002⟩,⟨(R (R Z3014 u90 90) u106 106),Z6816,(R (R Z3014 u90 90) u106 106),(R (R Z3014 u90 90) u106 106)⟩⟩,⟨⟨(R (R Z272 u22 22) u38 38),(R (R Z4056 u20 20) u76 76),(R (R Z272 u22 22) u38 38),(R (R Z272 u22 22) u38 38)⟩,⟨(R u26 Z1294 26),(R (R Z4929 u20 20) u76 76),(R u26 Z1294 26),(R u26 Z1294 26)⟩,⟨Z2304,(R (R Z5843 u42 42) u106 106),Z2304,Z2304⟩,⟨Z3203,(R Z7018 u104 104),Z3203,Z3203⟩⟩,⟨⟨(R u26 Z473 26),(R (R Z4342 u42 42) u106 106),(R u26 Z473 26),(R u26 Z473 26)⟩,⟨Z1478,Z5097,Z1478,Z1478⟩,⟨(R u113 Z2531 113),(R Z6267 u104 104),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3323,(R Z7307 u88 88),Z3323,Z3323⟩⟩,⟨⟨Z712,(R (R Z4663 u42 42) u106 106),Z712,Z712⟩,⟨(R (R Z1736 u36 36) u42 42),(R Z5267 u20 20),(R (R Z1736 u36 36) u42 42),(R (R Z1736 u36 36) u42 42)⟩,⟨(R (R Z2776 u22 22) u38 38),Z6567,(R (R Z2776 u22 22) u38 38),(R (R Z2776 u22 22) u38 38)⟩,⟨Z3613,(R Z7514 u88 88),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3847,Z7683,(R u65 Z70 65)⟩,⟨(R u86 Z1057 86),Z4837,(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨Z2083,(R (R Z5688 u42 42) u106 106),Z2083,Z2083⟩,⟨(R u127 Z3061 127),Z6834,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z300,(R Z4112 u76 76),Z300,Z300⟩,⟨Z1356,(R Z4965 u76 76),Z1356,Z1356⟩,⟨Z2358,Z5864,Z2358,Z2358⟩,⟨(R u63 Z3233 63),(R Z7087 u88 88),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u79 Z551 79),Z4456,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u26 Z1513 26),Z5147,(R u26 Z1513 26),(R u26 Z1513 26)⟩,⟨(R u116 (R u113 Z2568 113) 116),(R Z6382 u88 88),(R u116 (R u113 Z2568 113) 116),(R u116 (R u113 Z2568 113) 116)⟩,⟨Z3397,Z7368,Z3397,Z3397⟩⟩,⟨⟨(R u79 Z742 79),Z4708,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1817,(R Z5308 u20 20),Z1817,Z1817⟩,⟨Z2806,(R Z6639 u104 104),Z2806,Z2806⟩,⟨Z3645,(R Z7541 u88 88),Z3645,Z3645⟩⟩⟩,⟨⟨⟨Z141,Z3880,Z7737,Z141⟩,⟨Z1154,(R (R Z4883 u42 42) u106 106),Z1154,Z1154⟩,⟨Z2197,(R (R Z5732 u42 42) u106 106),Z2197,Z2197⟩,⟨Z3110,Z6885,Z3110,Z3110⟩⟩,⟨⟨Z357,Z4166,Z357,Z357⟩,⟨Z1393,(R Z5010 u76 76),Z1393,Z1393⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6028,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3257 127),Z7109,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u15 Z621 15),Z4504,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5190,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u116 Z2678 116),Z6451,(R u116 Z2678 116),(R u116 Z2678 116)⟩,⟨Z3465,Z7439,Z3465,Z3465⟩⟩,⟨⟨(R u15 Z759 15),(R Z4738 u76 76),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R Z1893 u38 38),Z5453,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨Z2875,Z6720,Z2875,Z2875⟩,⟨Z3694,Z7567,Z3694,Z3694⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3747,(R Z7617 u104 104),(R u65 Z21 65)⟩,⟨(R (R (R u18 (R Z887 u17 17) 18) u20 20) u22 22),Z4765,(R (R (R u18 (R Z887 u17 17) 18) u20 20) u22 22),(R (R (R u18 (R Z887 u17 17) 18) u20 20) u22 22)⟩,⟨(R u102 Z1970 102),Z5506,(R u102 Z1970 102),(R u102 Z1970 102)⟩,⟨(R u113 Z2956 113),(R Z6794 u88 88),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u65 Z227 65),Z4018,(R Z7828 u104 104),(R u65 Z227 65)⟩,⟨Z1274,(R Z4906 u76 76),Z1274,Z1274⟩,⟨Z2261,(R (R Z5821 u42 42) u106 106),Z2261,Z2261⟩,⟨(R u127 Z3165 127),Z6970,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u65 Z437 65),(R (R (R Z4228 u20 20) u42 42) u106 106),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R (R Z1444 u76 76) u90 90),(R Z5055 u76 76),(R (R Z1444 u76 76) u90 90),(R (R Z1444 u76 76) u90 90)⟩,⟨(R Z2505 u104 104),Z6132,(R Z2505 u104 104),(R Z2505 u104 104)⟩,⟨(R u127 Z3294 127),Z7140,(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨Z692,Z4638,Z692,Z692⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5247 u20 20),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2731 113),Z6516,(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3564,(R Z7501 u88 88),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z38 1) 18),Z3811,Z7655,(R u18 (R u1 Z38 1) 18)⟩,⟨(R u116 Z1006 116),(R (R Z4806 u42 42) u106 106),(R u116 Z1006 116),(R u116 Z1006 116)⟩,⟨(R Z2025 u104 104),Z5640,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨Z3018,Z6820,Z3018,Z3018⟩⟩,⟨⟨(R u102 Z277 102),(R Z4076 u76 76),(R u102 Z277 102),(R u102 Z277 102)⟩,⟨(R u26 Z1298 26),(R (R Z4933 u20 20) u76 76),(R u26 Z1298 26),(R u26 Z1298 26)⟩,⟨Z2326,(R (R Z5847 u42 42) u106 106),Z2326,Z2326⟩,⟨Z3214,Z7057,Z3214,Z3214⟩⟩,⟨⟨(R (R (R Z508 u76 76) u90 90) u106 106),Z4364,(R (R (R Z508 u76 76) u90 90) u106 106),(R (R (R Z508 u76 76) u90 90) u106 106)⟩,⟨Z1495,Z5101,Z1495,Z1495⟩,⟨(R u113 Z2535 113),Z6310,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3352,(R Z7315 u88 88),Z3352,Z3352⟩⟩,⟨⟨Z718,(R (R Z4668 u42 42) u106 106),Z718,Z718⟩,⟨(R Z1786 u36 36),(R Z5289 u20 20),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨Z2781,Z6582,Z2781,Z2781⟩,⟨Z3617,(R Z7520 u88 88),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3860,Z7692,(R u1 Z92 1)⟩,⟨(R u86 Z1111 86),Z4846,(R u86 Z1111 86),(R u86 Z1111 86)⟩,⟨(R Z2108 u42 42),(R (R Z5692 u42 42) u106 106),(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨Z3087,(R Z6841 u104 104),Z3087,Z3087⟩⟩,⟨⟨(R u79 Z328 79),(R Z4120 u76 76),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1366,(R Z4987 u76 76),Z1366,Z1366⟩,⟨(R (R Z2373 u38 38) u42 42),Z5872,(R (R Z2373 u38 38) u42 42),(R (R Z2373 u38 38) u42 42)⟩,⟨(R u63 Z3239 63),(R Z7093 u88 88),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨Z579,Z4466,Z579,Z579⟩,⟨Z1529,Z5169,Z1529,Z1529⟩,⟨(R u113 Z2573 113),Z6402,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3434,(R Z7398 u88 88),Z3434,Z3434⟩⟩,⟨⟨(R u79 Z746 79),Z4716,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u116 (R u100 Z1852 100) 116),(R Z5312 u20 20),(R u116 (R u100 Z1852 100) 116),(R u116 (R u100 Z1852 100) 116)⟩,⟨(R u127 Z2834 127),(R Z6652 u104 104),(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3661,(R (R Z7547 u88 88) u104 104),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z3884,Z7747,(R (R Z164 u20 20) u36 36)⟩,⟨Z1174,(R (R Z4887 u42 42) u106 106),Z1174,Z1174⟩,⟨Z2209,(R (R Z5736 u42 42) u106 106),Z2209,Z2209⟩,⟨(R u116 Z3115 116),(R Z6894 u104 104),(R u116 Z3115 116),(R u116 Z3115 116)⟩⟩,⟨⟨Z369,Z4174,Z369,Z369⟩,⟨(R u26 Z1398 26),(R Z5033 u76 76),(R u26 Z1398 26),(R u26 Z1398 26)⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6062,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u127 Z3261 127),Z7113,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u79 Z645 79),Z4512,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5210 u20 20),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u116 (R u100 Z2683 100) 116),Z6464,(R u116 (R u100 Z2683 100) 116),(R u116 (R u100 Z2683 100) 116)⟩,⟨Z3491,Z7448,Z3491,Z3491⟩⟩,⟨⟨(R u15 Z763 15),(R (R (R Z4744 u42 42) u76 76) u106 106),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u102 Z1899 102),Z5462,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R Z2884 u52 52),Z6730,(R Z2884 u52 52),(R Z2884 u52 52)⟩,⟨Z3703,Z7574,Z3703,Z3703⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3759,Z7633,(R u65 Z25 65)⟩,⟨(R (R Z940 u17 17) u20 20),(R Z4771 u20 20),(R (R Z940 u17 17) u20 20),(R (R Z940 u17 17) u20 20)⟩,⟨(R (R u102 Z1974 102) u104 104),Z5600,(R (R u102 Z1974 102) u104 104),(R (R u102 Z1974 102) u104 104)⟩,⟨(R u26 Z2972 26),(R Z6801 u88 88),(R u26 Z2972 26),(R u26 Z2972 26)⟩⟩,⟨⟨(R u65 Z238 65),Z4034,Z7845,(R u65 Z238 65)⟩,⟨(R Z1283 u90 90),(R Z4916 u76 76),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨(R u100 Z2273 100),Z5834,(R u100 Z2273 100),(R u100 Z2273 100)⟩,⟨Z3185,Z6977,Z3185,Z3185⟩⟩,⟨⟨(R u65 Z447 65),(R Z4236 u20 20),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1452,(R Z5067 u20 20),Z1452,Z1452⟩,⟨(R u49 Z2515 49),Z6148,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u127 Z3298 127),(R Z7153 u104 104),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨Z697,Z4648,Z697,Z697⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5255 u20 20),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2739 113),Z6539,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3575,(R (R Z7505 u88 88) u104 104),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3817,Z7666,(R u1 Z42 1)⟩,⟨Z1037,Z4811,Z1037,Z1037⟩,⟨Z2038,Z5650,Z2038,Z2038⟩,⟨(R u63 Z3037 63),Z6824,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u86 Z285 86),(R (R (R Z4094 u42 42) u76 76) u106 106),(R u86 Z285 86),(R u86 Z285 86)⟩,⟨(R u26 Z1304 26),(R Z4953 u76 76),(R u26 Z1304 26),(R u26 Z1304 26)⟩,⟨Z2342,(R (R Z5851 u42 42) u106 106),Z2342,Z2342⟩,⟨Z3221,Z7069,Z3221,Z3221⟩⟩,⟨⟨Z512,Z4438,Z512,Z512⟩,⟨Z1500,Z5135,Z1500,Z1500⟩,⟨(R u113 Z2540 113),Z6336,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3372,Z7331,Z3372,Z3372⟩⟩,⟨⟨Z722,Z4678,Z722,Z722⟩,⟨Z1791,(R (R (R Z5293 u20 20) u42 42) u106 106),Z1791,Z1791⟩,⟨(R u102 (R u86 Z2789 86) 102),(R Z6603 u104 104),(R u102 (R u86 Z2789 86) 102),(R u102 (R u86 Z2789 86) 102)⟩,⟨Z3632,(R Z7527 u88 88),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3866,(R Z7713 u104 104),(R u65 Z115 65)⟩,⟨(R (R u86 (R Z1124 u82 82) 86) u88 88),Z4853,(R (R u86 (R Z1124 u82 82) 86) u88 88),(R (R u86 (R Z1124 u82 82) 86) u88 88)⟩,⟨Z2128,Z5705,Z2128,Z2128⟩,⟨(R Z3096 u52 52),Z6847,(R Z3096 u52 52),(R Z3096 u52 52)⟩⟩,⟨⟨(R u79 Z340 79),Z4140,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1375,(R (R (R Z4995 u42 42) u76 76) u106 106),Z1375,Z1375⟩,⟨(R u102 Z2382 102),Z5984,(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨(R u127 Z3249 127),Z7097,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z586,Z4484,Z586,Z586⟩,⟨Z1536,(R (R Z5175 u42 42) u106 106),Z1536,Z1536⟩,⟨(R u49 Z2610 49),Z6411,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3452,(R (R Z7404 u88 88) u104 104),Z3452,Z3452⟩⟩,⟨⟨(R u79 Z750 79),Z4724,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u100 Z1859 100),Z5439,(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨(R u127 Z2846 127),Z6682,(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3670,(R Z7552 u88 88),Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u100 Z174 100),Z3931,Z7761,(R u100 Z174 100)⟩,⟨(R Z1180 u88 88),Z4892,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2217,Z5740,Z2217,Z2217⟩,⟨Z3124,(R Z6947 u88 88),Z3124,Z3124⟩⟩,⟨⟨Z380,Z4182,Z380,Z380⟩,⟨(R u26 Z1406 26),(R (R (R Z5038 u42 42) u76 76) u106 106),(R u26 Z1406 26),(R u26 Z1406 26)⟩,⟨Z2454,Z6088,Z2454,Z2454⟩,⟨(R u63 Z3266 63),Z7118,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u79 Z656 79),Z4534,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1628,(R Z5218 u20 20),Z1628,Z1628⟩,⟨(R u116 (R u100 Z2687 100) 116),Z6474,(R u116 (R u100 Z2687 100) 116),(R u116 (R u100 Z2687 100) 116)⟩,⟨Z3498,Z7481,Z3498,Z3498⟩⟩,⟨⟨(R u15 Z767 15),(R Z4749 u76 76),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u102 Z1907 102),(R (R Z5489 u42 42) u106 106),(R u102 Z1907 102),(R u102 Z1907 102)⟩,⟨Z2912,Z6737,Z2912,Z2912⟩,⟨Z3722,Z7583,Z3722,Z3722⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3733,Z7595,(R u1 Z4 1)⟩,⟨(R u79 Z792 79),Z4756,(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R u102 Z1957 102),Z5495,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u113 Z2940 113),Z6747,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u1 Z200 1),Z3978,Z7796,(R u1 Z200 1)⟩,⟨Z1202,Z4898,Z1202,Z1202⟩,⟨Z2238,Z5750,Z2238,Z2238⟩,⟨(R u127 Z3151 127),(R Z6954 u88 88),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R (R Z403 u88 88) u104 104),(R Z4202 u20 20),(R (R Z403 u88 88) u104 104),(R (R Z403 u88 88) u104 104)⟩,⟨Z1425,(R Z5044 u76 76),Z1425,Z1425⟩,⟨Z2477,Z6118,Z2477,Z2477⟩,⟨(R u63 Z3271 63),Z7124,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨Z669,Z4548,Z669,Z669⟩,⟨Z1645,(R Z5239 u20 20),Z1645,Z1645⟩,⟨(R u116 (R u100 Z2692 100) 116),Z6495,(R u116 (R u100 Z2692 100) 116),(R u116 (R u100 Z2692 100) 116)⟩,⟨Z3524,(R Z7492 u88 88),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3764,Z7642,(R u65 Z30 65)⟩,⟨Z960,(R Z4778 u20 20),Z960,Z960⟩,⟨Z1983,Z5630,Z1983,Z1983⟩,⟨Z3002,Z6807,Z3002,Z3002⟩⟩,⟨⟨Z258,(R Z4050 u76 76),Z258,Z258⟩,⟨(R u26 Z1291 26),(R (R Z4924 u20 20) u76 76),(R u26 Z1291 26),(R u26 Z1291 26)⟩,⟨Z2300,(R (R Z5840 u42 42) u106 106),Z2300,Z2300⟩,⟨Z3199,Z6996,Z3199,Z3199⟩⟩,⟨⟨Z459,(R Z4250 u20 20),Z459,Z459⟩,⟨Z1469,Z5091,Z1469,Z1469⟩,⟨(R u113 Z2528 113),Z6242,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3318,Z7165,Z3318,Z3318⟩⟩,⟨⟨Z708,(R (R Z4658 u42 42) u106 106),Z708,Z708⟩,⟨(R (R (R Z1733 u36 36) u38 38) u42 42),(R Z5264 u20 20),(R (R (R Z1733 u36 36) u38 38) u42 42),(R (R (R Z1733 u36 36) u38 38) u42 42)⟩,⟨Z2753,Z6562,Z2753,Z2753⟩,⟨Z3593,(R Z7511 u88 88),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3830,Z7676,(R u65 Z63 65)⟩,⟨(R u86 Z1051 86),Z4834,(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨(R (R Z2052 u36 36) u38 38),Z5661,(R (R Z2052 u36 36) u38 38),(R (R Z2052 u36 36) u38 38)⟩,⟨(R u127 Z3051 127),Z6831,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u86 Z290 86),(R Z4106 u76 76),(R u86 Z290 86),(R u86 Z290 86)⟩,⟨(R u26 Z1311 26),(R Z4962 u76 76),(R u26 Z1311 26),(R u26 Z1311 26)⟩,⟨Z2348,Z5860,Z2348,Z2348⟩,⟨Z3227,(R Z7084 u88 88),Z3227,Z3227⟩⟩,⟨⟨(R u15 Z529 15),Z4448,(R u15 Z529 15),(R u15 Z529 15)⟩,⟨(R u26 Z1507 26),Z5144,(R u26 Z1507 26),(R u26 Z1507 26)⟩,⟨(R u49 Z2549 49),(R Z6362 u88 88),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3392,(R Z7355 u104 104),Z3392,Z3392⟩⟩,⟨⟨(R u15 Z734 15),Z4698,(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R u100 Z1800 100),(R Z5299 u20 20),(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨(R u86 Z2797 86),(R Z6632 u104 104),(R u86 Z2797 86),(R u86 Z2797 86)⟩,⟨Z3641,(R Z7537 u88 88),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3876,Z7726,(R u65 Z128 65)⟩,⟨Z1130,(R (R Z4876 u42 42) u106 106),Z1130,Z1130⟩,⟨Z2135,Z5729,Z2135,Z2135⟩,⟨Z3107,Z6874,Z3107,Z3107⟩⟩,⟨⟨Z349,Z4160,Z349,Z349⟩,⟨Z1389,(R Z5006 u76 76),Z1389,Z1389⟩,⟨(R u102 Z2394 102),Z6012,(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨(R u127 Z3254 127),Z7106,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z591,Z4498,Z591,Z591⟩,⟨(R Z1549 u90 90),Z5183,(R Z1549 u90 90),(R Z1549 u90 90)⟩,⟨(R u113 Z2633 113),Z6430,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3462,(R Z7416 u104 104),Z3462,Z3462⟩⟩,⟨⟨(R u79 Z755 79),(R Z4733 u76 76),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1885,(R (R Z5447 u42 42) u106 106),Z1885,Z1885⟩,⟨Z2855,Z6713,Z2855,Z2855⟩,⟨Z3689,(R Z7560 u88 88),Z3689,Z3689⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u17 17),Z3742,(R Z7613 u104 104),(R (R u1 Z18 1) u17 17)⟩,⟨(R u113 (R u65 Z853 65) 113),Z4762,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u102 Z1967 102),Z5503,(R u102 Z1967 102),(R u102 Z1967 102)⟩,⟨(R u113 Z2952 113),Z6781,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u65 Z221 65),Z4002,(R Z7823 u104 104),(R u65 Z221 65)⟩,⟨(R u26 Z1241 26),Z4902,(R u26 Z1241 26),(R u26 Z1241 26)⟩,⟨Z2248,(R (R Z5818 u42 42) u106 106),Z2248,Z2248⟩,⟨(R u127 Z3162 127),Z6959,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u1 Z415 1),(R Z4222 u20 20),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R (R Z1441 u76 76) u90 90),(R Z5052 u76 76),(R (R Z1441 u76 76) u90 90),(R (R Z1441 u76 76) u90 90)⟩,⟨(R Z2502 u104 104),Z6128,(R Z2502 u104 104),(R Z2502 u104 104)⟩,⟨(R u127 Z3291 127),Z7132,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨Z689,Z4630,Z689,Z689⟩,⟨Z1655,(R Z5244 u20 20),Z1655,Z1655⟩,⟨(R u49 Z2707 49),(R Z6508 u104 104),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3542,(R Z7496 u88 88),Z3542,Z3542⟩⟩⟩,⟨⟨⟨Z35,Z3773,Z7650,Z35⟩,⟨Z967,(R Z4783 u20 20),Z967,Z967⟩,⟨Z2016,(R (R Z5635 u42 42) u106 106),Z2016,Z2016⟩,⟨(R (R Z3015 u90 90) u106 106),Z6817,(R (R Z3015 u90 90) u106 106),(R (R Z3015 u90 90) u106 106)⟩⟩,⟨⟨(R (R Z273 u22 22) u38 38),(R Z4070 u76 76),(R (R Z273 u22 22) u38 38),(R (R Z273 u22 22) u38 38)⟩,⟨(R u26 Z1295 26),(R (R (R (R Z4930 u20 20) u42 42) u76 76) u106 106),(R u26 Z1295 26),(R u26 Z1295 26)⟩,⟨Z2318,(R (R Z5844 u42 42) u106 106),Z2318,Z2318⟩,⟨Z3208,(R Z7020 u104 104),Z3208,Z3208⟩⟩,⟨⟨(R u26 Z476 26),(R (R Z4344 u42 42) u106 106),(R u26 Z476 26),(R u26 Z476 26)⟩,⟨Z1479,Z5098,Z1479,Z1479⟩,⟨(R u113 Z2532 113),Z6280,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3324,(R Z7308 u88 88),Z3324,Z3324⟩⟩,⟨⟨Z714,(R (R Z4664 u42 42) u106 106),Z714,Z714⟩,⟨(R u102 (R u100 Z1750 100) 102),(R (R (R Z5285 u20 20) u42 42) u106 106),(R u102 (R u100 Z1750 100) 102),(R u102 (R u100 Z1750 100) 102)⟩,⟨(R (R Z2777 u22 22) u38 38),Z6568,(R (R Z2777 u22 22) u38 38),(R (R Z2777 u22 22) u38 38)⟩,⟨Z3614,(R (R Z7515 u88 88) u104 104),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),Z3854,Z7684,(R Z87 u82 82)⟩,⟨(R u86 Z1058 86),Z4838,(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨(R Z2104 u42 42),(R (R Z5689 u42 42) u106 106),(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨(R u127 Z3062 127),Z6835,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u15 Z308 15),(R Z4114 u76 76),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1361,(R Z4980 u76 76),Z1361,Z1361⟩,⟨Z2364,Z5867,Z2364,Z2364⟩,⟨(R u63 Z3235 63),(R (R Z7088 u88 88) u104 104),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u79 Z555 79),Z4458,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1516,(R (R Z5165 u42 42) u106 106),Z1516,Z1516⟩,⟨(R u116 (R u113 Z2569 113) 116),(R Z6388 u88 88),(R u116 (R u113 Z2569 113) 116),(R u116 (R u113 Z2569 113) 116)⟩,⟨Z3399,(R Z7378 u104 104),Z3399,Z3399⟩⟩,⟨⟨(R u79 Z743 79),Z4710,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u100 Z1846 100),(R Z5309 u20 20),(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨(R u63 Z2814 63),(R Z6640 u104 104),(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3647,(R Z7544 u88 88),Z3647,Z3647⟩⟩⟩,⟨⟨⟨Z146,Z3881,Z7739,Z146⟩,⟨Z1167,(R (R Z4884 u42 42) u106 106),Z1167,Z1167⟩,⟨Z2198,(R (R Z5733 u42 42) u106 106),Z2198,Z2198⟩,⟨(R u116 Z3111 116),(R Z6887 u88 88),(R u116 Z3111 116),(R u116 Z3111 116)⟩⟩,⟨⟨Z359,Z4168,Z359,Z359⟩,⟨Z1394,(R Z5011 u76 76),Z1394,Z1394⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6046 u88 88),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3258 127),Z7110,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u15 Z622 15),Z4506,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5191,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u116 (R u100 Z2679 100) 116),Z6452,(R u116 (R u100 Z2679 100) 116),(R u116 (R u100 Z2679 100) 116)⟩,⟨Z3467,Z7443,Z3467,Z3467⟩⟩,⟨⟨(R u15 Z760 15),(R Z4739 u76 76),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R Z1894 u38 38),(R (R Z5457 u42 42) u106 106),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R Z2880 u52 52),Z6721,(R Z2880 u52 52),(R Z2880 u52 52)⟩,⟨Z3696,Z7568,Z3696,Z3696⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3749,Z7626,(R u65 Z22 65)⟩,⟨Z917,Z4766,Z917,Z917⟩,⟨(R (R u102 Z1971 102) u104 104),Z5507,(R (R u102 Z1971 102) u104 104),(R (R u102 Z1971 102) u104 104)⟩,⟨(R u113 Z2958 113),(R Z6795 u88 88),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z4022 u42 42) u106 106),(R Z7829 u104 104),(R u65 Z232 65)⟩,⟨Z1277,(R Z4909 u76 76),Z1277,Z1277⟩,⟨(R (R Z2264 u36 36) u42 42),(R (R Z5822 u42 42) u106 106),(R (R Z2264 u36 36) u42 42),(R (R Z2264 u36 36) u42 42)⟩,⟨(R u127 Z3166 127),Z6972,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4230 u20 20),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R Z1445 u76 76),(R Z5058 u20 20),(R Z1445 u76 76),(R Z1445 u76 76)⟩,⟨(R u49 Z2509 49),Z6136,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 Z3295 127),Z7144,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨Z693,Z4640,Z693,Z693⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R (R Z5251 u20 20) u42 42) u106 106),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2732 113),Z6532,(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3566,(R Z7502 u88 88),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3813,Z7658,(R u1 Z39 1)⟩,⟨(R u116 Z1016 116),Z4807,(R u116 Z1016 116),(R u116 Z1016 116)⟩,⟨(R Z2027 u104 104),Z5643,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u63 Z3024 63),Z6821,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u86 Z281 86),(R Z4078 u76 76),(R u86 Z281 86),(R u86 Z281 86)⟩,⟨(R u26 (R u18 Z1299 18) 26),(R (R Z4934 u20 20) u76 76),(R u26 (R u18 Z1299 18) 26),(R u26 (R u18 Z1299 18) 26)⟩,⟨Z2328,(R (R Z5848 u42 42) u106 106),Z2328,Z2328⟩,⟨Z3215,Z7058,Z3215,Z3215⟩⟩,⟨⟨(R (R (R Z509 u76 76) u90 90) u106 106),Z4424,(R (R (R Z509 u76 76) u90 90) u106 106),(R (R (R Z509 u76 76) u90 90) u106 106)⟩,⟨Z1496,(R (R Z5120 u42 42) u106 106),Z1496,Z1496⟩,⟨(R u113 Z2536 113),Z6311,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3353,(R Z7319 u88 88),Z3353,Z3353⟩⟩,⟨⟨Z719,(R (R Z4670 u42 42) u106 106),Z719,Z719⟩,⟨(R Z1787 u36 36),(R Z5290 u20 20),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u102 Z2782 102),Z6588,(R u102 Z2782 102),(R u102 Z2782 102)⟩,⟨Z3618,(R Z7521 u88 88),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3861,Z7696,(R u1 Z102 1)⟩,⟨(R u86 Z1112 86),Z4847,(R u86 Z1112 86),(R u86 Z1112 86)⟩,⟨Z2121,Z5695,Z2121,Z2121⟩,⟨(R Z3093 u52 52),Z6843,(R Z3093 u52 52),(R Z3093 u52 52)⟩⟩,⟨⟨(R u79 Z331 79),(R Z4122 u20 20),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1369,(R Z4988 u76 76),Z1369,Z1369⟩,⟨(R u102 Z2376 102),Z5954,(R u102 Z2376 102),(R u102 Z2376 102)⟩,⟨(R u63 Z3242 63),(R Z7094 u88 88),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨Z580,Z4468,Z580,Z580⟩,⟨Z1530,(R (R Z5172 u42 42) u106 106),Z1530,Z1530⟩,⟨(R u113 Z2575 113),Z6404,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3437,(R Z7399 u88 88),Z3437,Z3437⟩⟩,⟨⟨(R u79 Z747 79),Z4718,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u100 Z1853 100),Z5432,(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨(R u127 Z2837 127),Z6654,(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3663,(R (R Z7548 u88 88) u104 104),Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),Z3885,(R Z7749 u104 104),(R (R Z165 u20 20) u36 36)⟩,⟨(R Z1176 u88 88),(R (R Z4888 u42 42) u106 106),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2211,(R (R Z5737 u42 42) u106 106),Z2211,Z2211⟩,⟨Z3116,Z6896,Z3116,Z3116⟩⟩,⟨⟨Z372,Z4176,Z372,Z372⟩,⟨Z1400,(R Z5034 u76 76),Z1400,Z1400⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6063,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3263 127),Z7114,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u79 Z646 79),Z4522,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5211 u20 20),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u116 Z2684 116),(R Z6468 u104 104),(R u116 Z2684 116),(R u116 Z2684 116)⟩,⟨Z3493,(R Z7461 u104 104),Z3493,Z3493⟩⟩,⟨⟨(R u15 Z764 15),(R Z4745 u76 76),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R u102 Z1900 102),Z5463,(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R u116 Z2886 116),(R Z6734 u88 88),(R u116 Z2886 116),(R u116 Z2886 116)⟩,⟨Z3704,Z7577,Z3704,Z3704⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3760,(R Z7636 u104 104),(R u65 Z26 65)⟩,⟨(R (R Z941 u17 17) u20 20),(R Z4772 u20 20),(R (R Z941 u17 17) u20 20),(R (R Z941 u17 17) u20 20)⟩,⟨(R u102 Z1975 102),Z5604,(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨(R u26 Z2978 26),(R Z6802 u88 88),(R u26 Z2978 26),(R u26 Z2978 26)⟩⟩,⟨⟨(R u65 Z239 65),Z4038,Z7848,(R u65 Z239 65)⟩,⟨(R Z1285 u90 90),(R Z4917 u76 76),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨(R u100 Z2276 100),Z5835,(R u100 Z2276 100),(R u100 Z2276 100)⟩,⟨Z3194,Z6981,Z3194,Z3194⟩⟩,⟨⟨(R u65 Z449 65),(R Z4238 u20 20),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1464,(R Z5069 u20 20),Z1464,Z1464⟩,⟨(R u49 (R Z2524 u17 17) 49),Z6150,(R u49 (R Z2524 u17 17) 49),(R u49 (R Z2524 u17 17) 49)⟩,⟨(R u127 Z3299 127),(R Z7154 u104 104),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨Z702,(R (R Z4650 u42 42) u106 106),Z702,Z702⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5257 u20 20),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2743 113),(R Z6543 u104 104),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3579,(R Z7506 u88 88),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z43 1) 18),Z3823,(R Z7668 u104 104),(R u18 (R u1 Z43 1) 18)⟩,⟨Z1038,Z4812,Z1038,Z1038⟩,⟨Z2039,Z5651,Z2039,Z2039⟩,⟨Z3042,Z6825,Z3042,Z3042⟩⟩,⟨⟨(R u102 Z286 102),(R (R (R Z4096 u42 42) u76 76) u106 106),(R u102 Z286 102),(R u102 Z286 102)⟩,⟨(R u26 (R u18 Z1305 18) 26),(R Z4954 u76 76),(R u26 (R u18 Z1305 18) 26),(R u26 (R u18 Z1305 18) 26)⟩,⟨Z2343,Z5853,Z2343,Z2343⟩,⟨Z3222,Z7071,Z3222,Z3222⟩⟩,⟨⟨(R u15 Z513 15),Z4440,(R u15 Z513 15),(R u15 Z513 15)⟩,⟨(R u26 Z1501 26),Z5136,(R u26 Z1501 26),(R u26 Z1501 26)⟩,⟨Z2541,Z6348,Z2541,Z2541⟩,⟨Z3373,Z7333,Z3373,Z3373⟩⟩,⟨⟨Z723,Z4682,Z723,Z723⟩,⟨(R u100 Z1796 100),(R (R (R Z5294 u20 20) u42 42) u106 106),(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R u86 Z2792 86),Z6610,(R u86 Z2792 86),(R u86 Z2792 86)⟩,⟨Z3633,(R Z7529 u88 88),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3868,(R Z7714 u104 104),(R u65 Z116 65)⟩,⟨(R (R u86 (R Z1125 u82 82) 86) u88 88),Z4855,(R (R u86 (R Z1125 u82 82) 86) u88 88),(R (R u86 (R Z1125 u82 82) 86) u88 88)⟩,⟨(R Z2130 u106 106),Z5706,(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R Z3097 u52 52),(R Z6864 u104 104),(R Z3097 u52 52),(R Z3097 u52 52)⟩⟩,⟨⟨(R u79 Z341 79),Z4142,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1376,(R Z4999 u76 76),Z1376,Z1376⟩,⟨(R u102 Z2383 102),Z5988,(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨(R u127 Z3250 127),Z7098,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z587,(R (R Z4486 u42 42) u106 106),Z587,Z587⟩,⟨(R u86 Z1540 86),(R (R Z5176 u42 42) u106 106),(R u86 Z1540 86),(R u86 Z1540 86)⟩,⟨(R u116 (R u113 Z2621 113) 116),Z6412,(R u116 (R u113 Z2621 113) 116),(R u116 (R u113 Z2621 113) 116)⟩,⟨Z3454,(R Z7406 u88 88),Z3454,Z3454⟩⟩,⟨⟨(R u79 Z751 79),Z4726,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u116 (R u100 Z1860 100) 116),Z5440,(R u116 (R u100 Z1860 100) 116),(R u116 (R u100 Z1860 100) 116)⟩,⟨(R u127 Z2847 127),Z6686,(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3680,(R Z7555 u88 88),Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u100 Z180 100),Z3943,Z7762,(R u100 Z180 100)⟩,⟨Z1181,Z4893,Z1181,Z1181⟩,⟨Z2219,Z5741,Z2219,Z2219⟩,⟨(R u63 Z3125 63),(R Z6948 u88 88),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨Z390,Z4184,Z390,Z390⟩,⟨(R u26 Z1407 26),(R (R (R Z5039 u42 42) u76 76) u106 106),(R u26 Z1407 26),(R u26 Z1407 26)⟩,⟨Z2465,Z6100,Z2465,Z2465⟩,⟨(R u63 Z3267 63),Z7120,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u79 Z657 79),Z4538,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1629,(R Z5219 u20 20),Z1629,Z1629⟩,⟨(R u116 Z2688 116),Z6476,(R u116 Z2688 116),(R u116 Z2688 116)⟩,⟨Z3500,Z7482,Z3500,Z3500⟩⟩,⟨⟨(R u15 Z768 15),(R Z4750 u76 76),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z1911,(R (R Z5490 u42 42) u106 106),Z1911,Z1911⟩,⟨(R u49 Z2920 49),Z6738,(R u49 Z2920 49),(R u49 Z2920 49)⟩,⟨Z3725,Z7587,Z3725,Z3725⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3735,Z7596,(R u1 Z5 1)⟩,⟨(R u79 Z793 79),Z4757,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R u102 Z1958 102),Z5496,(R u102 Z1958 102),(R u102 Z1958 102)⟩,⟨(R u113 Z2943 113),Z6767,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u1 Z201 1),(R Z3982 u20 20),(R Z7801 u104 104),(R u1 Z201 1)⟩,⟨(R (R Z1203 u20 20) u22 22),Z4899,(R (R Z1203 u20 20) u22 22),(R (R Z1203 u20 20) u22 22)⟩,⟨Z2240,Z5751,Z2240,Z2240⟩,⟨(R u127 Z3152 127),(R Z6955 u88 88),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R (R Z404 u88 88) u104 104),(R Z4206 u20 20),(R (R Z404 u88 88) u104 104),(R (R Z404 u88 88) u104 104)⟩,⟨Z1427,(R Z5047 u76 76),Z1427,Z1427⟩,⟨Z2478,Z6120,Z2478,Z2478⟩,⟨(R u63 Z3272 63),Z7126,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨Z671,Z4550,Z671,Z671⟩,⟨Z1651,(R (R (R Z5240 u20 20) u42 42) u106 106),Z1651,Z1651⟩,⟨(R u116 (R u100 Z2693 100) 116),Z6496,(R u116 (R u100 Z2693 100) 116),(R u116 (R u100 Z2693 100) 116)⟩,⟨Z3525,(R Z7493 u88 88),Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3765,Z7643,(R u65 Z31 65)⟩,⟨Z964,(R Z4780 u20 20),Z964,Z964⟩,⟨Z1990,(R (R Z5632 u42 42) u106 106),Z1990,Z1990⟩,⟨(R Z3012 u106 106),Z6808,(R Z3012 u106 106),(R Z3012 u106 106)⟩⟩,⟨⟨(R (R Z270 u22 22) u38 38),(R Z4052 u76 76),(R (R Z270 u22 22) u38 38),(R (R Z270 u22 22) u38 38)⟩,⟨(R u26 Z1292 26),(R (R Z4925 u20 20) u76 76),(R u26 Z1292 26),(R u26 Z1292 26)⟩,⟨Z2301,(R (R Z5841 u42 42) u106 106),Z2301,Z2301⟩,⟨Z3200,Z7000,Z3200,Z3200⟩⟩,⟨⟨(R u26 Z465 26),(R Z4252 u20 20),(R u26 Z465 26),(R u26 Z465 26)⟩,⟨Z1470,(R (R Z5095 u42 42) u106 106),Z1470,Z1470⟩,⟨(R u113 Z2529 113),Z6246,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3320,Z7166,Z3320,Z3320⟩⟩,⟨⟨Z709,(R (R Z4660 u42 42) u106 106),Z709,Z709⟩,⟨(R (R (R Z1734 u36 36) u38 38) u42 42),(R Z5265 u20 20),(R (R (R Z1734 u36 36) u38 38) u42 42),(R (R (R Z1734 u36 36) u38 38) u42 42)⟩,⟨Z2755,Z6563,Z2755,Z2755⟩,⟨Z3595,(R Z7512 u88 88),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3831,Z7680,(R u65 Z66 65)⟩,⟨(R u86 Z1052 86),Z4835,(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨(R (R Z2053 u36 36) u38 38),Z5683,(R (R Z2053 u36 36) u38 38),(R (R Z2053 u36 36) u38 38)⟩,⟨(R u127 Z3056 127),(R Z6832 u104 104),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u102 (R u86 Z292 86) 102),(R Z4108 u76 76),(R u102 (R u86 Z292 86) 102),(R u102 (R u86 Z292 86) 102)⟩,⟨Z1341,(R Z4963 u76 76),Z1341,Z1341⟩,⟨Z2351,Z5861,Z2351,Z2351⟩,⟨Z3228,(R Z7085 u88 88),Z3228,Z3228⟩⟩,⟨⟨(R u15 Z531 15),Z4452,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1510,Z5145,Z1510,Z1510⟩,⟨(R u49 (R u18 Z2550 18) 49),(R Z6363 u88 88),(R u49 (R u18 Z2550 18) 49),(R u49 (R u18 Z2550 18) 49)⟩,⟨Z3393,Z7357,Z3393,Z3393⟩⟩,⟨⟨(R u15 Z737 15),Z4704,(R u15 Z737 15),(R u15 Z737 15)⟩,⟨Z1808,(R Z5302 u20 20),Z1808,Z1808⟩,⟨(R u102 (R u86 Z2798 86) 102),(R Z6634 u104 104),(R u102 (R u86 Z2798 86) 102),(R u102 (R u86 Z2798 86) 102)⟩,⟨Z3642,(R Z7538 u88 88),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3878,(R Z7734 u104 104),(R u65 Z130 65)⟩,⟨Z1135,Z4881,Z1135,Z1135⟩,⟨Z2189,Z5730,Z2189,Z2189⟩,⟨(R u116 Z3108 116),Z6876,(R u116 Z3108 116),(R u116 Z3108 116)⟩⟩,⟨⟨Z353,(R (R Z4162 u42 42) u106 106),Z353,Z353⟩,⟨Z1390,(R Z5008 u76 76),Z1390,Z1390⟩,⟨(R Z2397 u106 106),Z6016,(R Z2397 u106 106),(R Z2397 u106 106)⟩,⟨(R u127 Z3255 127),Z7107,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z618,Z4500,Z618,Z618⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5184,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2635 113),Z6432,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3463,Z7424,Z3463,Z3463⟩⟩,⟨⟨(R u79 Z757 79),(R (R Z4734 u20 20) u76 76),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1886,Z5450,Z1886,Z1886⟩,⟨Z2859,Z6718,Z2859,Z2859⟩,⟨Z3690,(R Z7562 u88 88),Z3690,Z3690⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3745,(R Z7614 u104 104),(R u65 Z19 65)⟩,⟨(R u113 (R u65 Z856 65) 113),Z4763,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u102 Z1968 102),Z5504,(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨(R u113 Z2953 113),Z6788,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u65 Z225 65),Z4006,(R Z7825 u104 104),(R u65 Z225 65)⟩,⟨(R u26 Z1242 26),Z4903,(R u26 Z1242 26),(R u26 Z1242 26)⟩,⟨Z2249,(R (R Z5819 u42 42) u106 106),Z2249,Z2249⟩,⟨(R u127 Z3163 127),Z6961,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u1 Z426 1),(R Z4224 u20 20),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R Z1442 u90 90),(R Z5053 u76 76),(R Z1442 u90 90),(R Z1442 u90 90)⟩,⟨Z2503,Z6130,Z2503,Z2503⟩,⟨(R u127 Z3292 127),Z7135,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨Z690,Z4634,Z690,Z690⟩,⟨(R Z1656 u88 88),(R Z5245 u20 20),(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R u49 Z2719 49),Z6512,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3547,(R Z7499 u88 88),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3774,Z7651,(R u1 Z36 1)⟩,⟨Z969,Z4800,Z969,Z969⟩,⟨Z2019,(R (R Z5636 u42 42) u106 106),Z2019,Z2019⟩,⟨(R (R Z3016 u90 90) u106 106),Z6818,(R (R Z3016 u90 90) u106 106),(R (R Z3016 u90 90) u106 106)⟩⟩,⟨⟨Z275,(R Z4072 u76 76),Z275,Z275⟩,⟨(R u26 (R u18 Z1296 18) 26),(R (R Z4931 u20 20) u76 76),(R u26 (R u18 Z1296 18) 26),(R u26 (R u18 Z1296 18) 26)⟩,⟨Z2319,(R (R Z5845 u42 42) u106 106),Z2319,Z2319⟩,⟨Z3209,(R Z7021 u104 104),Z3209,Z3209⟩⟩,⟨⟨(R (R Z506 u76 76) u90 90),Z4356,(R (R Z506 u76 76) u90 90),(R (R Z506 u76 76) u90 90)⟩,⟨Z1480,Z5099,Z1480,Z1480⟩,⟨(R u113 Z2533 113),Z6290,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3325,(R Z7309 u88 88),Z3325,Z3325⟩⟩,⟨⟨Z715,(R (R Z4666 u42 42) u106 106),Z715,Z715⟩,⟨(R u102 (R u100 Z1751 100) 102),(R Z5287 u20 20),(R u102 (R u100 Z1751 100) 102),(R u102 (R u100 Z1751 100) 102)⟩,⟨(R (R Z2778 u22 22) u38 38),(R Z6575 u104 104),(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩,⟨Z3615,(R Z7517 u88 88),Z3615,Z3615⟩⟩⟩,⟨⟨⟨Z88,Z3855,Z7687,Z88⟩,⟨Z1075,(R (R Z4842 u42 42) u106 106),Z1075,Z1075⟩,⟨(R Z2105 u42 42),(R (R Z5690 u42 42) u106 106),(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨(R u127 Z3063 127),Z6837,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u15 Z309 15),(R Z4116 u76 76),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1362,(R Z4983 u76 76),Z1362,Z1362⟩,⟨(R (R Z2369 u38 38) u42 42),Z5869,(R (R Z2369 u38 38) u42 42),(R (R Z2369 u38 38) u42 42)⟩,⟨(R u63 Z3236 63),(R Z7090 u88 88),(R u63 Z3236 63),(R u63 Z3236 63)⟩⟩,⟨⟨(R u79 Z556 79),Z4460,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u26 Z1519 26),Z5166,(R u26 Z1519 26),(R u26 Z1519 26)⟩,⟨(R u116 (R u113 Z2570 113) 116),(R Z6398 u88 88),(R u116 (R u113 Z2570 113) 116),(R u116 (R u113 Z2570 113) 116)⟩,⟨Z3432,(R Z7381 u104 104),Z3432,Z3432⟩⟩,⟨⟨(R u79 Z744 79),Z4712,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u116 (R u100 Z1847 100) 116),(R Z5310 u20 20),(R u116 (R u100 Z1847 100) 116),(R u116 (R u100 Z1847 100) 116)⟩,⟨(R u63 Z2815 63),(R Z6647 u104 104),(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3649,(R Z7545 u88 88),Z3649,Z3649⟩⟩⟩,⟨⟨⟨Z152,Z3882,Z7740,Z152⟩,⟨Z1168,(R (R Z4885 u42 42) u106 106),Z1168,Z1168⟩,⟨Z2203,(R (R Z5734 u42 42) u106 106),Z2203,Z2203⟩,⟨(R u116 Z3112 116),Z6889,(R u116 Z3112 116),(R u116 Z3112 116)⟩⟩,⟨⟨Z365,Z4170,Z365,Z365⟩,⟨(R u26 Z1395 26),(R (R (R Z5029 u42 42) u76 76) u106 106),(R u26 Z1395 26),(R u26 Z1395 26)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6056,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3259 127),(R Z7111 u104 104),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u15 Z634 15),Z4508,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5192,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u116 (R u100 Z2681 100) 116),Z6454,(R u116 (R u100 Z2681 100) 116),(R u116 (R u100 Z2681 100) 116)⟩,⟨Z3488,Z7445,Z3488,Z3488⟩⟩,⟨⟨(R u15 Z761 15),(R Z4740 u76 76),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R Z1896 u38 38),Z5458,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R Z2881 u52 52),Z6726,(R Z2881 u52 52),(R Z2881 u52 52)⟩,⟨Z3697,(R Z7571 u104 104),Z3697,Z3697⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3756,Z7629,(R u65 Z23 65)⟩,⟨Z936,Z4767,Z936,Z936⟩,⟨(R (R u102 Z1972 102) u104 104),Z5508,(R (R u102 Z1972 102) u104 104),(R (R u102 Z1972 102) u104 104)⟩,⟨Z2961,(R Z6796 u88 88),Z2961,Z2961⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z4024 u42 42) u106 106),(R Z7832 u104 104),(R u65 Z233 65)⟩,⟨Z1280,(R Z4910 u76 76),Z1280,Z1280⟩,⟨(R (R Z2266 u36 36) u42 42),Z5828,(R (R Z2266 u36 36) u42 42),(R (R Z2266 u36 36) u42 42)⟩,⟨Z3175,Z6973,Z3175,Z3175⟩⟩,⟨⟨(R u65 Z441 65),(R Z4232 u20 20),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R (R Z1446 u76 76) u90 90),(R Z5062 u20 20),(R (R Z1446 u76 76) u90 90),(R (R Z1446 u76 76) u90 90)⟩,⟨(R u49 Z2510 49),(R Z6143 u104 104),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u127 Z3296 127),(R Z7145 u104 104),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨Z694,Z4644,Z694,Z694⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5252 u20 20),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2733 113),Z6534,(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3572,(R Z7503 u88 88),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3814,Z7659,(R u1 Z40 1)⟩,⟨(R (R Z1017 u82 82) u88 88),Z4809,(R (R Z1017 u82 82) u88 88),(R (R Z1017 u82 82) u88 88)⟩,⟨(R Z2028 u104 104),Z5647,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u63 Z3025 63),(R Z6822 u104 104),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u102 Z282 102),(R Z4080 u76 76),(R u102 Z282 102),(R u102 Z282 102)⟩,⟨(R u26 (R u18 Z1302 18) 26),(R (R Z4935 u20 20) u76 76),(R u26 (R u18 Z1302 18) 26),(R u26 (R u18 Z1302 18) 26)⟩,⟨Z2330,(R (R Z5849 u42 42) u106 106),Z2330,Z2330⟩,⟨Z3216,Z7063,Z3216,Z3216⟩⟩,⟨⟨(R (R Z510 u90 90) u106 106),Z4426,(R (R Z510 u90 90) u106 106),(R (R Z510 u90 90) u106 106)⟩,⟨Z1497,Z5127,Z1497,Z1497⟩,⟨(R u113 Z2537 113),(R Z6323 u104 104),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3357,Z7321,Z3357,Z3357⟩⟩,⟨⟨Z720,(R (R Z4672 u42 42) u106 106),Z720,Z720⟩,⟨(R Z1788 u36 36),(R Z5291 u20 20),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u86 Z2783 86),Z6599,(R u86 Z2783 86),(R u86 Z2783 86)⟩,⟨Z3619,(R (R Z7524 u88 88) u104 104),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3863,(R Z7698 u104 104),(R u1 Z103 1)⟩,⟨(R u86 Z1122 86),Z4851,(R u86 Z1122 86),(R u86 Z1122 86)⟩,⟨Z2122,Z5700,Z2122,Z2122⟩,⟨Z3094,Z6844,Z3094,Z3094⟩⟩,⟨⟨(R u79 Z334 79),(R Z4124 u20 20),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1370,(R Z4989 u76 76),Z1370,Z1370⟩,⟨Z2377,Z5960,Z2377,Z2377⟩,⟨(R u63 Z3247 63),Z7095,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z581,Z4470,Z581,Z581⟩,⟨(R u86 Z1534 86),(R (R Z5173 u42 42) u106 106),(R u86 Z1534 86),(R u86 Z1534 86)⟩,⟨(R u49 Z2608 49),Z6408,(R u49 Z2608 49),(R u49 Z2608 49)⟩,⟨Z3445,(R Z7400 u88 88),Z3445,Z3445⟩⟩,⟨⟨(R u79 Z748 79),Z4720,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u116 (R u100 Z1854 100) 116),(R (R Z5436 u42 42) u106 106),(R u116 (R u100 Z1854 100) 116),(R u116 (R u100 Z1854 100) 116)⟩,⟨(R u127 Z2840 127),Z6672,(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3665,(R (R Z7550 u88 88) u104 104),Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R (R Z166 u20 20) u36 36),Z3886,(R Z7752 u104 104),(R (R Z166 u20 20) u36 36)⟩,⟨(R Z1177 u88 88),Z4890,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2212,Z5738,Z2212,Z2212⟩,⟨(R u116 Z3117 116),(R Z6918 u88 88),(R u116 Z3117 116),(R u116 Z3117 116)⟩⟩,⟨⟨Z377,Z4178,Z377,Z377⟩,⟨Z1401,(R (R (R Z5036 u42 42) u76 76) u106 106),Z1401,Z1401⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6075 u104 104),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3264,Z7116,Z3264,Z3264⟩⟩,⟨⟨(R u79 Z647 79),(R (R Z4526 u42 42) u106 106),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1606,(R (R (R Z5215 u20 20) u42 42) u106 106),Z1606,Z1606⟩,⟨(R u116 (R u100 Z2685 100) 116),Z6472,(R u116 (R u100 Z2685 100) 116),(R u116 (R u100 Z2685 100) 116)⟩,⟨Z3495,(R Z7469 u104 104),Z3495,Z3495⟩⟩,⟨⟨(R u15 Z765 15),(R Z4747 u76 76),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u102 Z1901 102),(R (R Z5481 u42 42) u106 106),(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨(R u116 Z2896 116),Z6735,(R u116 Z2896 116),(R u116 Z2896 116)⟩,⟨Z3706,Z7578,Z3706,Z3706⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3761,Z7638,(R u65 Z27 65)⟩,⟨Z948,(R Z4773 u20 20),Z948,Z948⟩,⟨(R (R u102 Z1976 102) u104 104),Z5605,(R (R u102 Z1976 102) u104 104),(R (R u102 Z1976 102) u104 104)⟩,⟨(R u26 Z2980 26),(R Z6804 u88 88),(R u26 Z2980 26),(R u26 Z2980 26)⟩⟩,⟨⟨Z244,Z4040,Z244,Z244⟩,⟨(R Z1286 u90 90),(R Z4918 u76 76),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨(R u100 Z2285 100),Z5836,(R u100 Z2285 100),(R u100 Z2285 100)⟩,⟨Z3195,(R Z6985 u104 104),Z3195,Z3195⟩⟩,⟨⟨(R u65 Z450 65),(R Z4240 u20 20),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1465,(R Z5070 u20 20),Z1465,Z1465⟩,⟨(R u113 Z2525 113),Z6152,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u127 Z3300 127),(R Z7156 u104 104),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨Z703,(R (R Z4652 u42 42) u106 106),Z703,Z703⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5260 u20 20),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2744 113),Z6552,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3585,(R Z7507 u88 88),Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3826,(R Z7669 u104 104),(R u1 Z44 1)⟩,⟨(R (R Z1045 u17 17) u22 22),Z4827,(R (R Z1045 u17 17) u22 22),(R (R Z1045 u17 17) u22 22)⟩,⟨Z2040,Z5655,Z2040,Z2040⟩,⟨(R u127 Z3045 127),Z6827,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u86 Z287 86),(R Z4098 u76 76),(R u86 Z287 86),(R u86 Z287 86)⟩,⟨(R u26 (R u18 Z1306 18) 26),(R Z4955 u76 76),(R u26 (R u18 Z1306 18) 26),(R u26 (R u18 Z1306 18) 26)⟩,⟨Z2344,Z5855,Z2344,Z2344⟩,⟨Z3223,Z7081,Z3223,Z3223⟩⟩,⟨⟨(R u15 Z517 15),(R (R Z4442 u42 42) u106 106),(R u15 Z517 15),(R u15 Z517 15)⟩,⟨Z1503,Z5137,Z1503,Z1503⟩,⟨(R u49 Z2546 49),(R Z6350 u88 88),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3375,Z7338,Z3375,Z3375⟩⟩,⟨⟨(R u15 Z727 15),Z4692,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u100 Z1797 100),(R (R (R Z5295 u20 20) u42 42) u106 106),(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R u102 Z2793 102),Z6616,(R u102 Z2793 102),(R u102 Z2793 102)⟩,⟨Z3635,(R Z7530 u88 88),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3873,(R Z7716 u104 104),(R u65 Z117 65)⟩,⟨(R (R u86 Z1126 86) u88 88),Z4856,(R (R u86 Z1126 86) u88 88),(R (R u86 Z1126 86) u88 88)⟩,⟨(R Z2131 u106 106),Z5707,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u116 Z3099 116),(R Z6865 u104 104),(R u116 Z3099 116),(R u116 Z3099 116)⟩⟩,⟨⟨(R u79 Z343 79),Z4144,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1381,(R Z5001 u76 76),Z1381,Z1381⟩,⟨(R u102 Z2388 102),Z5990,(R u102 Z2388 102),(R u102 Z2388 102)⟩,⟨(R u127 Z3251 127),(R Z7100 u104 104),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨Z588,(R (R Z4488 u42 42) u106 106),Z588,Z588⟩,⟨(R u86 Z1541 86),(R (R Z5177 u42 42) u106 106),(R u86 Z1541 86),(R u86 Z1541 86)⟩,⟨(R u116 (R u113 Z2622 113) 116),Z6416,(R u116 (R u113 Z2622 113) 116),(R u116 (R u113 Z2622 113) 116)⟩,⟨Z3456,(R Z7410 u88 88),Z3456,Z3456⟩⟩,⟨⟨(R u79 Z752 79),Z4728,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u116 (R u100 Z1864 100) 116),Z5441,(R u116 (R u100 Z1864 100) 116),(R u116 (R u100 Z1864 100) 116)⟩,⟨(R u127 Z2849 127),Z6688,(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3682,(R Z7556 u88 88),Z3682,Z3682⟩⟩⟩,⟨⟨⟨(R u100 Z183 100),Z3959,Z7765,(R u100 Z183 100)⟩,⟨Z1190,Z4894,Z1190,Z1190⟩,⟨Z2229,Z5743,Z2229,Z2229⟩,⟨(R u63 Z3127 63),(R Z6949 u88 88),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R Z400 u88 88),Z4186,(R Z400 u88 88),(R Z400 u88 88)⟩,⟨(R u26 Z1410 26),(R (R (R Z5040 u42 42) u76 76) u106 106),(R u26 Z1410 26),(R u26 Z1410 26)⟩,⟨Z2472,Z6106,Z2472,Z2472⟩,⟨(R u63 Z3268 63),(R Z7121 u104 104),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u79 Z658 79),Z4542,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1630,(R Z5220 u20 20),Z1630,Z1630⟩,⟨(R u116 (R u100 Z2689 100) 116),Z6488,(R u116 (R u100 Z2689 100) 116),(R u116 (R u100 Z2689 100) 116)⟩,⟨Z3505,(R Z7489 u88 88),Z3505,Z3505⟩⟩,⟨⟨(R u79 Z786 79),(R Z4751 u20 20),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1923,(R (R Z5491 u42 42) u106 106),Z1923,Z1923⟩,⟨(R u49 Z2926 49),(R Z6741 u104 104),(R u49 Z2926 49),(R u49 Z2926 49)⟩,⟨Z3726,(R Z7590 u104 104),Z3726,Z3726⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3739,Z7604,(R u1 Z8 1)⟩,⟨(R u79 Z794 79),Z4760,(R u79 Z794 79),(R u79 Z794 79)⟩,⟨(R u102 Z1959 102),Z5497,(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨(R u113 Z2946 113),Z6774,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u1 Z212 1),Z3992,(R Z7802 u104 104),(R u1 Z212 1)⟩,⟨Z1235,Z4900,Z1235,Z1235⟩,⟨Z2241,Z5752,Z2241,Z2241⟩,⟨(R u127 Z3153 127),(R Z6957 u88 88),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R (R Z405 u88 88) u104 104),(R Z4208 u20 20),(R (R Z405 u88 88) u104 104),(R (R Z405 u88 88) u104 104)⟩,⟨Z1429,(R Z5050 u76 76),Z1429,Z1429⟩,⟨Z2479,Z6122,Z2479,Z2479⟩,⟨(R u63 Z3273 63),Z7127,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨Z680,(R (R Z4622 u42 42) u106 106),Z680,Z680⟩,⟨(R Z1653 u88 88),(R Z5241 u20 20),(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨(R u116 Z2695 116),Z6500,(R u116 Z2695 116),(R u116 Z2695 116)⟩,⟨Z3536,(R (R Z7494 u88 88) u104 104),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3769,(R Z7645 u104 104),(R u65 Z32 65)⟩,⟨Z965,(R Z4781 u20 20),Z965,Z965⟩,⟨Z2001,(R (R Z5633 u42 42) u106 106),Z2001,Z2001⟩,⟨(R Z3013 u90 90),(R Z6811 u104 104),(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨(R (R Z271 u22 22) u38 38),(R (R Z4054 u20 20) u76 76),(R (R Z271 u22 22) u38 38),(R (R Z271 u22 22) u38 38)⟩,⟨(R u26 (R u18 Z1293 18) 26),(R (R Z4926 u20 20) u76 76),(R u26 (R u18 Z1293 18) 26),(R u26 (R u18 Z1293 18) 26)⟩,⟨Z2303,(R (R Z5842 u42 42) u106 106),Z2303,Z2303⟩,⟨Z3201,(R Z7017 u104 104),Z3201,Z3201⟩⟩,⟨⟨(R u26 Z471 26),Z4328,(R u26 Z471 26),(R u26 Z471 26)⟩,⟨Z1471,Z5096,Z1471,Z1471⟩,⟨(R u113 Z2530 113),Z6248,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3321,Z7172,Z3321,Z3321⟩⟩,⟨⟨Z710,(R (R Z4662 u42 42) u106 106),Z710,Z710⟩,⟨(R (R Z1735 u36 36) u38 38),(R Z5266 u20 20),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨Z2764,Z6566,Z2764,Z2764⟩,⟨Z3596,(R Z7513 u88 88),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3832,Z7681,(R u65 Z68 65)⟩,⟨(R u86 Z1053 86),Z4836,(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨(R (R Z2056 u36 36) u38 38),Z5686,(R (R Z2056 u36 36) u38 38),(R (R Z2056 u36 36) u38 38)⟩,⟨(R u127 Z3057 127),Z6833,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u102 (R u86 Z293 86) 102),(R Z4110 u76 76),(R u102 (R u86 Z293 86) 102),(R u102 (R u86 Z293 86) 102)⟩,⟨Z1355,(R Z4964 u76 76),Z1355,Z1355⟩,⟨Z2352,Z5863,Z2352,Z2352⟩,⟨Z3229,(R Z7086 u88 88),Z3229,Z3229⟩⟩,⟨⟨(R u79 Z550 79),Z4454,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u26 Z1512 26),Z5146,(R u26 Z1512 26),(R u26 Z1512 26)⟩,⟨(R u49 (R u18 Z2551 18) 49),(R (R Z6374 u88 88) u104 104),(R u49 (R u18 Z2551 18) 49),(R u49 (R u18 Z2551 18) 49)⟩,⟨Z3395,Z7361,Z3395,Z3395⟩⟩,⟨⟨(R u15 Z741 15),Z4706,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1809,(R Z5307 u20 20),Z1809,Z1809⟩,⟨(R u102 (R u86 Z2799 86) 102),(R Z6635 u104 104),(R u102 (R u86 Z2799 86) 102),(R u102 (R u86 Z2799 86) 102)⟩,⟨Z3644,(R (R Z7539 u88 88) u104 104),Z3644,Z3644⟩⟩⟩,⟨⟨⟨Z139,Z3879,Z7736,Z139⟩,⟨Z1153,Z4882,Z1153,Z1153⟩,⟨Z2191,Z5731,Z2191,Z2191⟩,⟨Z3109,Z6883,Z3109,Z3109⟩⟩,⟨⟨Z356,(R (R Z4164 u42 42) u106 106),Z356,Z356⟩,⟨Z1392,(R Z5009 u76 76),Z1392,Z1392⟩,⟨Z2401,Z6027,Z2401,Z2401⟩,⟨(R u127 Z3256 127),Z7108,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u15 Z619 15),Z4502,(R u15 Z619 15),(R u15 Z619 15)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5187,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2636 113),Z6448,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3464,Z7429,Z3464,Z3464⟩⟩,⟨⟨Z758,(R Z4736 u76 76),Z758,Z758⟩,⟨(R Z1892 u38 38),Z5452,(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨Z2874,Z6719,Z2874,Z2874⟩,⟨Z3691,(R Z7566 u88 88),Z3691,Z3691⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3746,(R Z7616 u104 104),(R u65 Z20 65)⟩,⟨(R u113 (R u65 Z857 65) 113),Z4764,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u102 Z1969 102),Z5505,(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R u113 Z2955 113),(R Z6793 u88 88),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u65 Z226 65),Z4008,(R Z7826 u104 104),(R u65 Z226 65)⟩,⟨Z1273,(R (R Z4904 u20 20) u76 76),Z1273,Z1273⟩,⟨Z2252,(R (R Z5820 u42 42) u106 106),Z2252,Z2252⟩,⟨(R u127 Z3164 127),(R Z6964 u104 104),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u65 Z434 65),(R (R (R Z4226 u20 20) u42 42) u106 106),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R (R Z1443 u76 76) u90 90),(R Z5054 u76 76),(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨(R Z2504 u104 104),Z6131,(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨(R u127 Z3293 127),Z7136,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨Z691,Z4636,Z691,Z691⟩,⟨(R Z1657 u88 88),(R Z5246 u20 20),(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R u113 Z2727 113),Z6514,(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3563,(R Z7500 u88 88),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3810,(R Z7653 u104 104),(R u1 Z37 1)⟩,⟨(R u116 Z1005 116),Z4802,(R u116 Z1005 116),(R u116 Z1005 116)⟩,⟨(R Z2024 u104 104),(R (R Z5637 u42 42) u106 106),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R (R Z3017 u90 90) u106 106),Z6819,(R (R Z3017 u90 90) u106 106),(R (R Z3017 u90 90) u106 106)⟩⟩,⟨⟨(R u86 Z276 86),(R Z4074 u76 76),(R u86 Z276 86),(R u86 Z276 86)⟩,⟨(R u26 (R u18 Z1297 18) 26),(R (R Z4932 u20 20) u76 76),(R u26 (R u18 Z1297 18) 26),(R u26 (R u18 Z1297 18) 26)⟩,⟨Z2321,(R (R Z5846 u42 42) u106 106),Z2321,Z2321⟩,⟨Z3210,(R Z7054 u88 88),Z3210,Z3210⟩⟩,⟨⟨(R (R Z507 u76 76) u106 106),Z4360,(R (R Z507 u76 76) u106 106),(R (R Z507 u76 76) u106 106)⟩,⟨Z1494,Z5100,Z1494,Z1494⟩,⟨(R u113 Z2534 113),Z6292,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3351,(R (R Z7313 u88 88) u104 104),Z3351,Z3351⟩⟩,⟨⟨Z716,(R (R Z4667 u42 42) u106 106),Z716,Z716⟩,⟨Z1765,(R Z5288 u20 20),Z1765,Z1765⟩,⟨(R (R Z2779 u22 22) u38 38),(R Z6576 u104 104),(R (R Z2779 u22 22) u38 38),(R (R Z2779 u22 22) u38 38)⟩,⟨Z3616,(R Z7518 u88 88),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3858,(R Z7690 u104 104),(R u1 Z91 1)⟩,⟨(R u86 Z1110 86),Z4845,(R u86 Z1110 86),(R u86 Z1110 86)⟩,⟨(R Z2107 u42 42),(R (R Z5691 u42 42) u106 106),(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨Z3071,Z6838,Z3071,Z3071⟩⟩,⟨⟨(R u15 Z320 15),(R Z4118 u76 76),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1364,(R (R (R Z4984 u42 42) u76 76) u106 106),Z1364,Z1364⟩,⟨(R (R Z2370 u38 38) u42 42),Z5870,(R (R Z2370 u38 38) u42 42),(R (R Z2370 u38 38) u42 42)⟩,⟨(R u63 Z3237 63),(R Z7091 u88 88),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u79 Z557 79),Z4464,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u86 Z1528 86),Z5168,(R u86 Z1528 86),(R u86 Z1528 86)⟩,⟨(R u113 Z2572 113),(R Z6399 u88 88),(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3433,Z7390,Z3433,Z3433⟩⟩,⟨⟨(R u79 Z745 79),Z4714,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u100 Z1848 100),(R Z5311 u20 20),(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R u63 Z2826 63),(R Z6651 u104 104),(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3651,(R (R Z7546 u88 88) u104 104),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3883,Z7743,(R Z162 u20 20)⟩,⟨Z1171,(R (R Z4886 u42 42) u106 106),Z1171,Z1171⟩,⟨Z2205,(R (R Z5735 u42 42) u106 106),Z2205,Z2205⟩,⟨Z3113,Z6890,Z3113,Z3113⟩⟩,⟨⟨Z366,Z4172,Z366,Z366⟩,⟨(R u26 Z1397 26),(R Z5032 u76 76),(R u26 Z1397 26),(R u26 Z1397 26)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6060,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3260 127),Z7112,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨Z643,Z4510,Z643,Z643⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5209 u20 20),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u116 Z2682 116),Z6460,(R u116 Z2682 116),(R u116 Z2682 116)⟩,⟨Z3489,(R Z7446 u104 104),Z3489,Z3489⟩⟩,⟨⟨(R u15 Z762 15),(R Z4743 u76 76),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1897,Z5460,Z1897,Z1897⟩,⟨Z2883,Z6727,Z2883,Z2883⟩,⟨Z3701,Z7573,Z3701,Z3701⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3758,Z7632,(R u65 Z24 65)⟩,⟨(R (R Z938 u17 17) u20 20),(R Z4769 u20 20),(R (R Z938 u17 17) u20 20),(R (R Z938 u17 17) u20 20)⟩,⟨(R (R u102 Z1973 102) u104 104),(R (R Z5591 u42 42) u106 106),(R (R u102 Z1973 102) u104 104),(R (R u102 Z1973 102) u104 104)⟩,⟨Z2965,(R (R Z6799 u88 88) u104 104),Z2965,Z2965⟩⟩,⟨⟨(R u65 Z237 65),Z4030,Z7842,(R u65 Z237 65)⟩,⟨(R Z1282 u90 90),(R (R (R Z4914 u42 42) u76 76) u106 106),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R (R Z2268 u36 36) u42 42),Z5833,(R (R Z2268 u36 36) u42 42),(R (R Z2268 u36 36) u42 42)⟩,⟨Z3177,(R Z6975 u104 104),Z3177,Z3177⟩⟩,⟨⟨(R u65 Z446 65),(R Z4234 u20 20),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1447,(R (R (R Z5066 u20 20) u42 42) u106 106),Z1447,Z1447⟩,⟨(R u49 Z2514 49),(R Z6144 u104 104),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u127 Z3297 127),Z7151,(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨Z695,Z4646,Z695,Z695⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5254 u20 20),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2738 113),Z6538,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3574,(R Z7504 u88 88),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z41 1) 18),Z3816,Z7662,(R u18 (R u1 Z41 1) 18)⟩,⟨Z1023,Z4810,Z1023,Z1023⟩,⟨Z2029,Z5648,Z2029,Z2029⟩,⟨(R u63 Z3036 63),Z6823,(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u102 (R u86 Z283 86) 102),(R Z4092 u76 76),(R u102 (R u86 Z283 86) 102),(R u102 (R u86 Z283 86) 102)⟩,⟨(R u26 (R u18 Z1303 18) 26),(R (R Z4936 u20 20) u76 76),(R u26 (R u18 Z1303 18) 26),(R u26 (R u18 Z1303 18) 26)⟩,⟨Z2339,(R (R Z5850 u42 42) u106 106),Z2339,Z2339⟩,⟨Z3220,Z7067,Z3220,Z3220⟩⟩,⟨⟨(R (R (R Z511 u76 76) u90 90) u106 106),Z4428,(R (R (R Z511 u76 76) u90 90) u106 106),(R (R (R Z511 u76 76) u90 90) u106 106)⟩,⟨Z1499,(R (R Z5131 u42 42) u106 106),Z1499,Z1499⟩,⟨(R u113 Z2538 113),Z6330,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3359,Z7322,Z3359,Z3359⟩⟩,⟨⟨Z721,Z4676,Z721,Z721⟩,⟨(R Z1789 u36 36),(R (R (R Z5292 u20 20) u42 42) u106 106),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u86 Z2788 86),Z6600,(R u86 Z2788 86),(R u86 Z2788 86)⟩,⟨Z3620,(R Z7526 u88 88),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3864,Z7707,(R u1 Z104 1)⟩,⟨(R (R u86 (R Z1123 u82 82) 86) u88 88),(R (R Z4852 u42 42) u106 106),(R (R u86 (R Z1123 u82 82) 86) u88 88),(R (R u86 (R Z1123 u82 82) 86) u88 88)⟩,⟨Z2125,Z5702,Z2125,Z2125⟩,⟨(R Z3095 u52 52),Z6846,(R Z3095 u52 52),(R Z3095 u52 52)⟩⟩,⟨⟨(R u79 Z335 79),Z4138,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1371,(R Z4991 u76 76),Z1371,Z1371⟩,⟨Z2378,(R Z5974 u88 88),Z2378,Z2378⟩,⟨(R u127 Z3248 127),Z7096,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z585,Z4482,Z585,Z585⟩,⟨(R u86 Z1535 86),(R (R Z5174 u42 42) u106 106),(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨(R u49 Z2609 49),Z6410,(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3451,(R Z7401 u88 88),Z3451,Z3451⟩⟩,⟨⟨(R u79 Z749 79),Z4722,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u116 (R u100 Z1858 100) 116),Z5437,(R u116 (R u100 Z1858 100) 116),(R u116 (R u100 Z1858 100) 116)⟩,⟨(R u127 Z2841 127),Z6674,(R u127 Z2841 127),(R u127 Z2841 127)⟩,⟨Z3666,(R (R Z7551 u88 88) u104 104),Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R (R Z167 u20 20) u36 36),Z3903,(R Z7753 u104 104),(R (R Z167 u20 20) u36 36)⟩,⟨(R Z1179 u88 88),Z4891,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2214,Z5739,Z2214,Z2214⟩,⟨Z3120,(R Z6946 u88 88),Z3120,Z3120⟩⟩,⟨⟨Z378,Z4180,Z378,Z378⟩,⟨Z1404,(R (R (R Z5037 u42 42) u76 76) u106 106),Z1404,Z1404⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6082,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u63 Z3265 63),Z7117,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u79 Z648 79),(R (R Z4528 u42 42) u106 106),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1627,(R Z5216 u20 20),Z1627,Z1627⟩,⟨(R u116 Z2686 116),Z6473,(R u116 Z2686 116),(R u116 Z2686 116)⟩,⟨Z3496,(R Z7472 u104 104),Z3496,Z3496⟩⟩,⟨⟨(R u15 Z766 15),(R Z4748 u76 76),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u102 Z1905 102),(R (R Z5488 u42 42) u106 106),(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R (R Z2909 u88 88) u104 104),Z6736,(R (R Z2909 u88 88) u104 104),(R (R Z2909 u88 88) u104 104)⟩,⟨Z3716,(R Z7581 u104 104),Z3716,Z3716⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3762,Z7639,(R u65 Z28 65)⟩,⟨Z949,(R Z4776 u20 20),Z949,Z949⟩,⟨Z1977,Z5606,Z1977,Z1977⟩,⟨(R Z2986 u42 42),(R Z6805 u88 88),(R Z2986 u42 42),(R Z2986 u42 42)⟩⟩,⟨⟨Z247,Z4042,Z247,Z247⟩,⟨Z1287,(R Z4920 u76 76),Z1287,Z1287⟩,⟨(R (R Z2291 u76 76) u106 106),(R (R Z5838 u42 42) u106 106),(R (R Z2291 u76 76) u106 106),(R (R Z2291 u76 76) u106 106)⟩,⟨Z3196,Z6991,Z3196,Z3196⟩⟩,⟨⟨(R u65 Z452 65),(R Z4242 u20 20),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1467,(R Z5071 u20 20),Z1467,Z1467⟩,⟨(R u113 Z2526 113),Z6167,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3316,(R Z7157 u104 104),Z3316,Z3316⟩⟩,⟨⟨Z704,(R (R Z4654 u42 42) u106 106),Z704,Z704⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R (R Z5261 u20 20) u42 42) u106 106),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2745 113),Z6555,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3589,(R Z7508 u88 88),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z45 1) 18),Z3827,(R Z7671 u104 104),(R u18 (R u1 Z45 1) 18)⟩,⟨(R (R Z1046 u17 17) u22 22),(R (R Z4831 u42 42) u106 106),(R (R Z1046 u17 17) u22 22),(R (R Z1046 u17 17) u22 22)⟩,⟨Z2050,(R (R Z5656 u42 42) u106 106),Z2050,Z2050⟩,⟨(R u127 Z3049 127),Z6828,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u102 Z288 102),(R Z4100 u76 76),(R u102 Z288 102),(R u102 Z288 102)⟩,⟨(R u26 Z1307 26),(R (R (R Z4959 u42 42) u76 76) u106 106),(R u26 Z1307 26),(R u26 Z1307 26)⟩,⟨Z2345,Z5857,Z2345,Z2345⟩,⟨Z3224,(R Z7082 u88 88),Z3224,Z3224⟩⟩,⟨⟨(R u15 Z518 15),(R (R Z4444 u42 42) u106 106),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1504,Z5140,Z1504,Z1504⟩,⟨(R u49 Z2547 49),(R Z6354 u88 88),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3378,Z7348,Z3378,Z3378⟩⟩,⟨⟨(R u15 Z730 15),Z4694,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u100 Z1798 100),(R (R (R Z5296 u20 20) u42 42) u106 106),(R u100 Z1798 100),(R u100 Z1798 100)⟩,⟨(R u86 Z2794 86),Z6628,(R u86 Z2794 86),(R u86 Z2794 86)⟩,⟨Z3637,(R (R Z7532 u88 88) u104 104),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3874,(R Z7717 u104 104),(R u65 Z126 65)⟩,⟨(R (R u86 (R Z1128 u82 82) 86) u88 88),Z4857,(R (R u86 (R Z1128 u82 82) 86) u88 88),(R (R u86 (R Z1128 u82 82) 86) u88 88)⟩,⟨(R Z2133 u106 106),(R (R Z5725 u42 42) u106 106),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨Z3101,(R Z6867 u104 104),Z3101,Z3101⟩⟩,⟨⟨(R u79 Z344 79),Z4146,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1382,(R Z5004 u76 76),Z1382,Z1382⟩,⟨(R u102 Z2389 102),(R Z6003 u104 104),(R u102 Z2389 102),(R u102 Z2389 102)⟩,⟨(R u127 Z3252 127),Z7102,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z589,Z4494,Z589,Z589⟩,⟨Z1542,Z5179,Z1542,Z1542⟩,⟨(R u116 (R u113 Z2623 113) 116),(R Z6423 u104 104),(R u116 (R u113 Z2623 113) 116),(R u116 (R u113 Z2623 113) 116)⟩,⟨Z3458,Z7412,Z3458,Z3458⟩⟩,⟨⟨(R u79 Z753 79),Z4730,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R (R u100 Z1866 100) u104 104),Z5442,(R (R u100 Z1866 100) u104 104),(R (R u100 Z1866 100) u104 104)⟩,⟨(R u127 Z2850 127),Z6696,(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3686,(R Z7557 u88 88),Z3686,Z3686⟩⟩⟩,⟨⟨⟨(R u100 Z186 100),Z3971,Z7768,(R u100 Z186 100)⟩,⟨Z1191,Z4896,Z1191,Z1191⟩,⟨Z2236,Z5747,Z2236,Z2236⟩,⟨(R u63 Z3128 63),(R Z6950 u88 88),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R Z401 u104 104),Z4188,(R Z401 u104 104),(R Z401 u104 104)⟩,⟨Z1413,(R (R (R Z5041 u42 42) u76 76) u106 106),Z1413,Z1413⟩,⟨Z2475,Z6108,Z2475,Z2475⟩,⟨(R u63 Z3269 63),Z7122,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u79 Z659 79),Z4544,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1631,(R Z5221 u20 20),Z1631,Z1631⟩,⟨(R u116 (R u100 Z2690 100) 116),Z6492,(R u116 (R u100 Z2690 100) 116),(R u116 (R u100 Z2690 100) 116)⟩,⟨Z3517,(R Z7490 u88 88),Z3517,Z3517⟩⟩,⟨⟨(R u79 Z787 79),Z4753,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R u102 Z1955 102),(R (R Z5492 u42 42) u106 106),(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨(R u49 Z2929 49),Z6743,(R u49 Z2929 49),(R u49 Z2929 49)⟩,⟨Z3729,Z7592,Z3729,Z3729⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31343 ok31343)
