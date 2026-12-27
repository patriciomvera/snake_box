import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def s28174 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3539325) (lf 90117) (lf 90117)) (node (lf 1035920284480454790) (lf 92365419872296) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 100949364644900102929465358) (lf 118757188689940) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 8121147447) (lf 118759872757772) (lf 8121147447) (lf 8121147447))) (node (node (lf 92368641532038) (lf 756683909751963664) (lf 92368641532038) (lf 92368641532038)) (node (lf 4362461229) (lf 14630469678) (lf 4362461229) (lf 4362461229)) (node (lf 135804116164807) (lf 882810542942093372) (lf 135804116164807) (lf 135804116164807)) (node (lf 139105067245757) (lf 972886381095862292) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 10182728842672787832836) (lf 1116987273641295896) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 105565532897448) (lf 16643981408) (lf 105565532897448) (lf 105565532897448)) (node (lf 942187) (lf 122610312216668) (lf 942187) (lf 942187)) (node (lf 3293449) (lf 134154915053604) (lf 3293449) (lf 3293449))) (node (node (lf 270363) (lf 10469670940) (lf 270363) (lf 270363)) (node (lf 565315) (lf 860268901815189512) (lf 565315) (lf 565315)) (node (lf 16846250187) (lf 9002839845076273135624) (lf 16846250187) (lf 16846250187)) (node (lf 3424585) (lf 8117459206319666413624) (lf 3424585) (lf 3424585)))) (node (node (node (lf 1204363) (lf 13087604776) (lf 1204363) (lf 1204363)) (node (lf 11342766217) (lf 1135001672419229740) (lf 11342766217) (lf 11342766217)) (node (lf 6510223439) (lf 115455096930340) (lf 6510223439) (lf 6510223439)) (node (lf 1693423836756623476) (lf 1098993765584617484) (lf 1693423836756623476) (lf 1693423836756623476))) (node (node (lf 9887652990688889487364) (lf 100065222246416) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 7583834153) (lf 1135012667535654958) (lf 7583834153) (lf 7583834153)) (node (lf 104576584825608357357961242) (lf 118760410701892) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 9445872513900345000124) (lf 936839987327189028) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 14429642887) (lf 917528) (lf 14429642887) (lf 14429642887)) (node (lf 1548349) (lf 1135007169977909302) (lf 1548349) (lf 1548349)) (node (lf 1876069) (lf 882780298318807048) (lf 1876069) (lf 1876069)) (node (lf 3375389) (lf 7231952432688632627242) (lf 3375389) (lf 3375389))) (node (node (lf 1269903) (lf 981870487116922908) (lf 1269903) (lf 1269903)) (node (lf 6912860231) (lf 1004423672310235144) (lf 6912860231) (lf 6912860231)) (node (lf 16980484269) (lf 8117504215927661133832) (lf 16980484269) (lf 16980484269)) (node (lf 3342675) (lf 8707854095871248138296) (lf 3342675) (lf 3342675)))) (node (node (node (lf 10000343173) (lf 917539) (lf 10000343173) (lf 10000343173)) (node (lf 1417261) (lf 9297978762848117375020) (lf 1417261) (lf 1417261)) (node (lf 102157552558725185994768402) (lf 122610043371558) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 17249018041) (lf 6936741465019331723284) (lf 17249018041) (lf 17249018041))) (node (node (lf 1140957193) (lf 963849491537641488) (lf 1140957193) (lf 1140957193)) (node (lf 1089973376620322978) (lf 138550679928886) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 68725718605909) (lf 990900776048754758) (lf 68725718605909) (lf 68725718605909)) (node (lf 2105535) (lf 1098976173398310948) (lf 2105535) (lf 2105535))) (node (node (lf 10537361555) (lf 113256140750872) (lf 10537361555) (lf 10537361555)) (node (lf 106115557073053) (lf 9298122889031309770816) (lf 106115557073053) (lf 106115557073053)) (node (lf 6912794663) (lf 7748299118475156291592) (lf 6912794663) (lf 6912794663)) (node (lf 3227943) (lf 8707800044979138199594) (lf 3227943) (lf 3227943))) (node (node (lf 6509830169) (lf 927833887449923624) (lf 6509830169) (lf 6509830169)) (node (lf 180325276237832) (lf 107758515421196) (lf 180325276237832) (lf 180325276237832)) (node (lf 7852679219) (lf 1098959680723648524) (lf 7852679219) (lf 7852679219)) (node (lf 3440993) (lf 8707800059272789360708) (lf 3440993) (lf 3440993)))) (node (node (node (lf 13355835527) (lf 702640708586242064) (lf 13355835527) (lf 13355835527)) (node (lf 7315234829) (lf 963864884700430380) (lf 7315234829) (lf 7315234829)) (node (lf 46734814781461) (lf 118760075051058) (lf 46734814781461) (lf 46734814781461)) (node (lf 16846250171) (lf 8707691946493453205524) (lf 16846250171) (lf 16846250171))) (node (node (lf 5570207763) (lf 819747494782369816) (lf 5570207763) (lf 5570207763)) (node (lf 35737953558553) (lf 13825212494) (lf 35737953558553) (lf 35737953558553)) (node (lf 778331) (lf 122610043715664) (lf 778331) (lf 778331)) (node (lf 8658034753) (lf 1098981670956531748) (lf 8658034753) (lf 8658034753))) (node (node (lf 51131384569869) (lf 756690506821730332) (lf 51131384569869) (lf 51131384569869)) (node (lf 1564855) (lf 7516979284) (lf 1564855) (lf 1564855)) (node (lf 16644882600) (lf 972868788104249352) (lf 16644882600) (lf 16644882600)) (node (lf 3350935) (lf 7231970454783723536440) (lf 3350935) (lf 3350935))) (node (node (lf 88255274378863047984037892) (lf 7084369471799921393704) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 14027415749) (lf 134153237331980) (lf 14027415749) (lf 14027415749)) (node (lf 68727597867093) (lf 909820588183601164) (lf 68727597867093) (lf 68727597867093)) (node (lf 3178869) (lf 1098997069622706246) (lf 3178869) (lf 3178869))))) (node (node (node (node (lf 155655) (lf 10939924496) (lf 155655) (lf 155655)) (node (lf 2751782949) (lf 92366493712424) (lf 2751782949) (lf 2751782949)) (node (lf 131405666967755) (lf 1062930883168428052) (lf 131405666967755) (lf 131405666967755)) (node (lf 16712130791) (lf 118760409694220) (lf 16712130791) (lf 16712130791))) (node (node (lf 2885787659) (lf 7084324422609508073488) (lf 2885787659) (lf 2885787659)) (node (lf 3154452497) (lf 16912449582) (lf 3154452497) (lf 3154452497)) (node (lf 9076798002144061571222) (lf 118760075132988) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 141304224719085) (lf 7748569341049868779540) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 85771907383428) (lf 117653515911192) (lf 85771907383428) (lf 85771907383428)) (node (lf 33539064487979) (lf 138555109113976) (lf 33539064487979) (lf 33539064487979)) (node (lf 1990885) (lf 134154915053663) (lf 1990885) (lf 1990885)) (node (lf 3260685) (lf 7231952430489609371686) (lf 3260685) (lf 3260685))) (node (node (lf 221207) (lf 136349911810076) (lf 221207) (lf 221207)) (node (lf 1614019) (lf 860288693024784392) (lf 1614019) (lf 1614019)) (node (lf 1941613) (lf 972885280778911752) (lf 1941613) (lf 1941613)) (node (lf 3244363) (lf 972888582535069752) (lf 3244363) (lf 3244363)))) (node (node (node (lf 7158066364012550996100) (lf 819749701120606252) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 32438747488267) (lf 113261241024556) (lf 32438747488267) (lf 32438747488267)) (node (lf 53331750412305) (lf 120952655151140) (lf 53331750412305) (lf 53331750412305)) (node (lf 1693423836756607032) (lf 801722100888141844) (lf 1693423836756607032) (lf 1693423836756607032))) (node (node (lf 1171471) (lf 9664462864) (lf 1171471) (lf 1171471)) (node (lf 11216124835160998084624) (lf 7516880942) (lf 11216124835160998084624) (lf 11216124835160998084624)) (node (lf 121510733439131) (lf 1004423676336767044) (lf 121510733439131) (lf 121510733439131)) (node (lf 1056887) (lf 828755793682972708) (lf 1056887) (lf 1056887))) (node (node (lf 31337759285257) (lf 981884780365135896) (lf 31337759285257) (lf 31337759285257)) (node (lf 33539064438813) (lf 1135009369001033786) (lf 33539064438813) (lf 33539064438813)) (node (lf 7852564549) (lf 945830694041518088) (lf 7852564549) (lf 7852564549)) (node (lf 3522845) (lf 8707709972986590625834) (lf 3522845) (lf 3522845))) (node (node (lf 1564823) (lf 1134992876326617116) (lf 1564823) (lf 1564823)) (node (lf 98531217821735768159698950) (lf 105013292728332) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 7584210991) (lf 8117513223126915891208) (lf 7584210991) (lf 7584210991)) (node (lf 3424599) (lf 972886383780216892) (lf 3424599) (lf 3424599)))) (node (node (node (lf 2617319431) (lf 16912449603) (lf 2617319431) (lf 2617319431)) (node (lf 7315234859) (lf 864785692898099244) (lf 7315234859) (lf 7315234859)) (node (lf 133605361377491) (lf 1098969576328912934) (lf 133605361377491) (lf 133605361377491)) (node (lf 2056315) (lf 6936777493816350752788) (lf 2056315) (lf 2056315))) (node (node (lf 82209907356971112272592904) (lf 1134986279256850448) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 1499191) (lf 12483166266) (lf 1499191) (lf 1499191)) (node (lf 53332555767837) (lf 936859779543466058) (lf 53332555767837) (lf 53332555767837)) (node (lf 2056383) (lf 936849882931986468) (lf 2056383) (lf 2056383))) (node (node (lf 12550627475) (lf 119853210615832) (lf 12550627475) (lf 12550627475)) (node (lf 864795044787617948) (lf 1116998268758130752) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 1892519) (lf 747672307484622856) (lf 1892519) (lf 1892519)) (node (lf 3260715) (lf 9002839868166017318962) (lf 3260715) (lf 3260715))) (node (node (lf 10805813393) (lf 1134999473395974184) (lf 10805813393) (lf 10805813393)) (node (lf 12175256455500754599946) (lf 111057050353676) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 16577896691) (lf 101158828146700) (lf 16577896691) (lf 16577896691)) (node (lf 3539297) (lf 9002956971651933814852) (lf 3539297) (lf 3539297)))) (node (node (node (lf 1122313) (lf 864770297587499024) (lf 1122313) (lf 1122313)) (node (lf 59927477723149) (lf 9298140892434703007788) (lf 59927477723149) (lf 59927477723149)) (node (lf 64327672045589) (lf 1098983324385181746) (lf 64327672045589) (lf 64327672045589)) (node (lf 68727732084845) (lf 7453331363877431509012) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 12013707411) (lf 92365419511832) (lf 12013707411) (lf 12013707411)) (node (lf 66524279136281) (lf 786516) (lf 66524279136281) (lf 66524279136281)) (node (lf 1827031) (lf 1098992666073096272) (lf 1827031) (lf 1827031)) (node (lf 17249050873) (lf 1098986069003108388) (lf 17249050873) (lf 17249050873))) (node (node (lf 85837127663780156267462668) (lf 7084324429206577840156) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 4362543137) (lf 117655261151318) (lf 4362543137) (lf 4362543137)) (node (lf 8255283307) (lf 7748398197666958622728) (lf 8255283307) (lf 8255283307)) (node (lf 3547567) (lf 9002857885863061717048) (lf 3547567) (lf 3547567))) (node (node (lf 30239724216359) (lf 9297978760649094119464) (lf 30239724216359) (lf 30239724216359)) (node (lf 15906463941) (lf 860278798225293332) (lf 15906463941) (lf 15906463941)) (node (lf 13724936103172250566740) (lf 846777889042399244) (lf 13724936103172250566740) (lf 13724936103172250566740)) (node (lf 3252619) (lf 972892982192259152) (lf 3252619) (lf 3252619))))) (node (node (node (node (lf 1138821) (lf 1335320) (lf 1138821) (lf 1138821)) (node (lf 2751782921) (lf 819749693805674540) (lf 2751782921) (lf 2751782921)) (node (lf 113813078204559) (lf 105015708942372) (lf 113813078204559) (lf 113813078204559)) (node (lf 16577880247) (lf 936857579513495564) (lf 16577880247) (lf 16577880247))) (node (node (lf 11476787339) (lf 9297933711458680799248) (lf 11476787339) (lf 11476787339)) (node (lf 7583686673) (lf 100062001020974) (lf 7583686673) (lf 7583686673)) (node (lf 1777878) (lf 891820491177246788) (lf 1777878) (lf 1777878)) (node (lf 141304224653501) (lf 972892978165727252) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 10470203524) (lf 12214255640) (lf 10470203524) (lf 10470203524)) (node (lf 138001394393267) (lf 8043645207327418089526) (lf 138001394393267) (lf 138001394393267)) (node (lf 1990887) (lf 1098999263142862940) (lf 1990887) (lf 1990887)) (node (lf 3490065) (lf 7674728331454972461094) (lf 3490065) (lf 3490065))) (node (node (lf 778255) (lf 864776896805077020) (lf 778255) (lf 778255)) (node (lf 1613893) (lf 909801897895477256) (lf 1613893) (lf 1613893)) (node (lf 13429788191944845590572) (lf 8117459179931387346952) (lf 13429788191944845590572) (lf 13429788191944845590572)) (node (lf 3359055) (lf 8707800052675719594040) (lf 3359055) (lf 3359055)))) (node (node (node (lf 2483101701) (lf 94568939651116) (lf 2483101701) (lf 2483101701)) (node (lf 102815948431499) (lf 11543511084) (lf 102815948431499) (lf 102815948431499)) (node (lf 7583965201) (lf 860285396503117862) (lf 7583965201) (lf 7583965201)) (node (lf 16712130745) (lf 118757188206612) (lf 16712130745) (lf 16712130745))) (node (node (lf 5301985295) (lf 837748701971038224) (lf 5301985295) (lf 5301985295)) (node (lf 11289668611578869858322) (lf 138546787385390) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 8191345281055680184474) (lf 1098986069003329604) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 974959) (lf 1062942977795899428) (lf 974959) (lf 974959))) (node (node (lf 10330428900450345598984) (lf 864793387331960856) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 68723839311901) (lf 9298086860234290741312) (lf 68723839311901) (lf 68723839311901)) (node (lf 2007269) (lf 1098953083653816328) (lf 2007269) (lf 2007269)) (node (lf 3178789) (lf 7453376411968333201450) (lf 3178789) (lf 3178789))) (node (node (lf 8191210140627507527822) (lf 6715389554328785485864) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 1035941177349128326) (lf 105014500835340) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 16040911055) (lf 9003001974662858768392) (lf 16040911055) (lf 16040911055)) (node (lf 3178845) (lf 990910677894529084) (lf 3178845) (lf 3178845)))) (node (node (node (lf 2617434119) (lf 105564055928896) (lf 2617434119) (lf 2617434119)) (node (lf 33538124898317) (lf 927836086876094508) (lf 33538124898317) (lf 33538124898317)) (node (lf 981902380672499858) (lf 909832139498405930) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 8255135803) (lf 6936804515414115024916) (lf 8255135803) (lf 8255135803))) (node (node (lf 936836693155233928) (lf 864776894657298456) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 135801968418983) (lf 12885590080) (lf 135801968418983) (lf 135801968418983)) (node (lf 12839366271999406669852) (lf 990902975072010314) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 1958079) (lf 882808885621522468) (lf 1958079) (lf 1958079))) (node (node (lf 14698373275) (lf 138546787385368) (lf 14698373275) (lf 14698373275)) (node (lf 1135012671898615964) (lf 981897974907617358) (lf 1135012671898615964) (lf 1135012671898615964)) (node (lf 16577781927) (lf 882780298319003656) (lf 16577781927) (lf 16577781927)) (node (lf 3162419) (lf 972886383109128242) (lf 3162419) (lf 3162419))) (node (node (lf 319523) (lf 113260972589096) (lf 319523) (lf 319523)) (node (lf 14698537163) (lf 14497079308) (lf 14698537163) (lf 14698537163)) (node (lf 16577880275) (lf 114354578292748) (lf 16577880275) (lf 16577880275)) (node (lf 3244397) (lf 9003002007648207601732) (lf 3244397) (lf 3244397)))) (node (node (node (lf 2751668233) (lf 6346382602065745772560) (lf 2751668233) (lf 2751668233)) (node (lf 129754989961386) (lf 1116987273641852972) (lf 129754989961386) (lf 129754989961386)) (node (lf 1761367) (lf 909832140437930040) (lf 1761367) (lf 1761367)) (node (lf 68727329366077) (lf 8117414150532183326740) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 12013756563) (lf 11543085080) (lf 12013756563) (lf 12013756563)) (node (lf 66524279021593) (lf 14362214486) (lf 66524279021593) (lf 66524279021593)) (node (lf 12987084341976450695200) (lf 122610043732050) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 3162371) (lf 1098987168514752548) (lf 3162371) (lf 3162371))) (node (node (lf 103914654638229) (lf 774704905331245084) (lf 103914654638229) (lf 103914654638229)) (node (lf 141300197728441) (lf 1135026961187078234) (lf 141300197728441) (lf 141300197728441)) (node (lf 8255266891) (lf 9002812823478508863496) (lf 8255266891) (lf 8255266891)) (node (lf 3293509) (lf 7748515317645549535288) (lf 3293509) (lf 3293509))) (node (node (lf 56628003266567) (lf 864783493874843688) (lf 56628003266567) (lf 56628003266567)) (node (lf 15906611409) (lf 1004410478975811604) (lf 15906611409) (lf 15906611409)) (node (lf 1135043461982863588) (lf 118759604289548) (lf 1135043461982863588) (lf 1135043461982863588)) (node (lf 3473785) (lf 1098997070293794896) (lf 3473785) (lf 3473785))))) (node (node (node (node (lf 1138823) (lf 10939662360) (lf 1138823) (lf 1138823)) (node (lf 31338833158153) (lf 963864884029014060) (lf 31338833158153) (lf 31338833158153)) (node (lf 8781650092566125297806) (lf 108864469516324) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 9150697582724241866934) (lf 990906273405468684) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 909820593553129611) (lf 963849490866225168) (lf 909820593553129611) (lf 909820593553129611)) (node (lf 4362444817) (lf 963875879145439278) (lf 4362444817) (lf 4362444817)) (node (lf 2031833) (lf 936856487451033668) (lf 2031833) (lf 2031833)) (node (lf 139104664395965) (lf 1098997066267262996) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 5838921751) (lf 688152) (lf 5838921751) (lf 5838921751)) (node (lf 9224227824150620029098) (lf 927841586313281590) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1925283) (lf 74769206706184) (lf 1925283) (lf 1925283)) (node (lf 3326229) (lf 8707800042780114944038) (lf 3326229) (lf 3326229))) (node (node (lf 1319055) (lf 927827292662120476) (lf 1319055) (lf 1319055)) (node (lf 15369543813) (lf 118756383383560) (lf 15369543813) (lf 15369543813)) (node (lf 15906726061) (lf 972888579313844232) (lf 15906726061) (lf 15906726061)) (node (lf 3293521) (lf 9002956965054864048184) (lf 3293521) (lf 3293521)))) (node (node (node (lf 4630618117) (lf 12886237248) (lf 4630618117) (lf 4630618117)) (node (lf 1053944578930204834) (lf 7084369473998944649260) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 14027440272) (lf 936853736994242598) (lf 14027440272) (lf 14027440272)) (node (lf 16712114393) (lf 7674593213570546450452) (lf 16712114393) (lf 16712114393))) (node (node (lf 13892706443) (lf 927820694518611984) (lf 13892706443) (lf 13892706443)) (node (lf 133603213631667) (lf 117659958689846) (lf 133603213631667) (lf 133603213631667)) (node (lf 1810525) (lf 945864779774967878) (lf 1810525) (lf 1810525)) (node (lf 2105595) (lf 909824986230177828) (lf 2105595) (lf 2105595))) (node (node (lf 1946378251) (lf 105559559241752) (lf 1946378251) (lf 1946378251)) (node (lf 139101174472891) (lf 105560633147456) (lf 139101174472891) (lf 139101174472891)) (node (lf 16443547845) (lf 6936642379230459625480) (lf 16443547845) (lf 16443547845)) (node (lf 3309861) (lf 8707773023381373927466) (lf 3309861) (lf 3309861))) (node (node (lf 4362346525) (lf 9297933724652820332584) (lf 4362346525) (lf 4362346525)) (node (lf 4765294601) (lf 105015708942348) (lf 4765294601) (lf 4765294601)) (node (lf 7584194641) (lf 882786895388639244) (lf 7584194641) (lf 7584194641)) (node (lf 3342685) (lf 972886384317087812) (lf 3342685) (lf 3342685)))) (node (node (node (lf 10134560903) (lf 119857706958938) (lf 10134560903) (lf 10134560903)) (node (lf 3020201997) (lf 94564443127852) (lf 3020201997) (lf 3020201997)) (node (lf 51132995625029) (lf 1004423674591936554) (lf 51132995625029) (lf 51132995625029)) (node (lf 16980598971) (lf 7674674278363839266836) (lf 16980598971) (lf 16980598971))) (node (node (lf 114359947894920) (lf 1134992876326060056) (lf 114359947894920) (lf 114359947894920)) (node (lf 9076653869361651826838) (lf 12885819456) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 16980353181) (lf 945870277333106768) (lf 16980353181) (lf 16980353181)) (node (lf 8658067553) (lf 945859281344233508) (lf 8658067553) (lf 8658067553))) (node (node (lf 18143888187405) (lf 7084306414808068325404) (lf 18143888187405) (lf 18143888187405)) (node (lf 516151) (lf 981902372551442516) (lf 516151) (lf 516151)) (node (lf 16644882660) (lf 1062924286098178056) (lf 16644882660) (lf 16644882660)) (node (lf 3277113) (lf 9002956961756329164850) (lf 3277113) (lf 3277113))) (node (node (lf 1400995) (lf 11275075624) (lf 1400995) (lf 1400995)) (node (lf 14698504331) (lf 120952655151116) (lf 14698504331) (lf 14698504331)) (node (lf 16309182643) (lf 828753594659684364) (lf 16309182643) (lf 16309182643)) (node (lf 3441009) (lf 9002947965552190685254) (lf 3441009) (lf 3441009)))) (node (node (node (lf 756683911430455428) (lf 6346436645261274316816) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 7449468971) (lf 12482723886) (lf 7449468971) (lf 7449468971)) (node (lf 135804250415315) (lf 122610043519032) (lf 135804250415315) (lf 135804250415315)) (node (lf 114852675792889672658288700) (lf 972885281584218132) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 1220629) (lf 94563637493784) (lf 1220629) (lf 1220629)) (node (lf 106115288719529) (lf 14630649946) (lf 106115288719529) (lf 106115288719529)) (node (lf 876645) (lf 1098993765584724050) (lf 876645) (lf 876645)) (node (lf 3318163) (lf 1062963868517138468) (lf 3318163) (lf 3318163))) (node (node (lf 990879889489084564) (lf 85769423536156) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 9445602264933595545760) (lf 12818571276) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 15906726091) (lf 7674674271766769500168) (lf 15906726091) (lf 15906726091)) (node (lf 3260743) (lf 9002893914660080746552) (lf 3260743) (lf 3260743))) (node (node (lf 88859811084653856798556166) (lf 7896134297435675148328) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 129757137682628) (lf 936830092729516052) (lf 129757137682628) (lf 129757137682628)) (node (lf 138555110105316) (lf 882808885621522444) (lf 138555110105316) (lf 138555110105316)) (node (lf 3375485) (lf 1098997070428012626) (lf 3375485) (lf 3375485)))))) (node (node (node (node (node (lf 155653) (lf 3359103) (lf 155653) (lf 155653)) (node (lf 8486322021408760414342) (lf 92366493614120) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 100949364644900102929432590) (lf 122610043224084) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 7986798647) (lf 1062952873400696844) (lf 7986798647) (lf 7986798647))) (node (node (lf 92368641532036) (lf 774698303832293392) (lf 92368641532036) (lf 92368641532036)) (node (lf 3154485265) (lf 786478) (lf 3154485265) (lf 3154485265)) (node (lf 118211661586583) (lf 882808887433527356) (lf 118211661586583) (lf 118211661586583)) (node (lf 139105067180253) (lf 8117459186528457113620) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 10182981044251920580612) (lf 376856) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 136352328261814) (lf 16912449632) (lf 136352328261814) (lf 136352328261814)) (node (lf 106994141370981130044981282) (lf 129756869156972) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3178765) (lf 1099008059235991588) (lf 3178765) (lf 3178765))) (node (node (lf 270359) (lf 119857237147676) (lf 270359) (lf 270359)) (node (lf 581699) (lf 105012487553032) (lf 581699) (lf 581699)) (node (lf 16846250155) (lf 972880882732335112) (lf 16846250155) (lf 16846250155)) (node (lf 3457353) (lf 8707755016679445807160) (lf 3457353) (lf 3457353)))) (node (node (node (lf 1335435) (lf 864783498371137576) (lf 1335435) (lf 1335435)) (node (lf 12416524425) (lf 100067101294636) (lf 12416524425) (lf 12416524425)) (node (lf 7583965263) (lf 14497079332) (lf 7583965263) (lf 7583965263)) (node (lf 13872528070710259515448) (lf 120960775323660) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 9887652997286160605194) (lf 102264245534736) (lf 9887652997286160605194) (lf 9887652997286160605194)) (node (lf 7583637521) (lf 113256140750894) (lf 7583637521) (lf 7583637521)) (node (lf 104576584825608357357895706) (lf 118760409915460) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 9445872513899808129212) (lf 118758396182564) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 14429905047) (lf 16643981336) (lf 14429905047) (lf 14429905047)) (node (lf 35738222026797) (lf 102261024522298) (lf 35738222026797) (lf 35738222026797)) (node (lf 7852630117) (lf 891787497707765768) (lf 7852630117) (lf 7852630117)) (node (lf 3391773) (lf 7453313361573549899818) (lf 3391773) (lf 3391773))) (node (node (lf 1564827) (lf 981870488190664732) (lf 1564827) (lf 1564827)) (node (lf 5302181895) (lf 1062924286098661384) (lf 5302181895) (lf 5302181895)) (node (lf 1135037413930598572) (lf 8707800026287440527368) (lf 1135037413930598572) (lf 1135037413930598572)) (node (lf 3424597) (lf 9003002001051137835064) (lf 3424597) (lf 3424597)))) (node (node (node (lf 13221568645) (lf 1335408) (lf 13221568645) (lf 13221568645)) (node (lf 3020251173) (lf 7600923344060025405484) (lf 3020251173) (lf 3020251173)) (node (lf 102158438002440724053245970) (lf 990896932522786854) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 141303956054201) (lf 7453250299084138692628) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 44531361882121) (lf 963849492611383312) (lf 44531361882121) (lf 44531361882121)) (node (lf 1089971177395601554) (lf 105565599039546) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 51133398294557) (lf 1004423676470984774) (lf 51133398294557) (lf 51133398294557)) (node (lf 2056439) (lf 846777889042399268) (lf 2056439) (lf 2056439))) (node (node (lf 10537361547) (lf 113257214492696) (lf 10537361547) (lf 10537361547)) (node (lf 139101174472877) (lf 981890278326222912) (lf 139101174472877) (lf 139101174472877)) (node (lf 1958119) (lf 972858892499451912) (lf 1958119) (lf 1958119)) (node (lf 3326247) (lf 990910676686569514) (lf 3326247) (lf 3326247))) (node (node (lf 4362346513) (lf 92364614254632) (lf 4362346513) (lf 4362346513)) (node (lf 180325276221448) (lf 108864469516300) (lf 180325276221448) (lf 180325276221448)) (node (lf 7986896947) (lf 91262015537164) (lf 7986896947) (lf 7986896947)) (node (lf 3473761) (lf 9002947964452679057476) (lf 3473761) (lf 3473761)))) (node (node (node (lf 11208417415) (lf 774698303697911824) (lf 11208417415) (lf 11208417415)) (node (lf 33538124849165) (lf 963864885774172204) (lf 33538124849165) (lf 33538124849165)) (node (lf 64327135158293) (lf 118759201955890) (lf 64327135158293) (lf 64327135158293)) (node (lf 16846119099) (lf 9002839851673342902292) (lf 16846119099) (lf 16846119099))) (node (node (lf 5570453523) (lf 864783491727163416) (lf 5570453523) (lf 5570453523)) (node (lf 66524816023607) (lf 13825343566) (lf 66524816023607) (lf 66524816023607)) (node (lf 778327) (lf 990906273606893648) (lf 778327) (lf 778327)) (node (lf 8657969249) (lf 936856480001851428) (lf 8657969249) (lf 8657969249))) (node (node (lf 85837127537679366701088780) (lf 9297915703657241051164) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 1581121) (lf 138546787385428) (lf 1581121) (lf 1581121)) (node (lf 16644866216) (lf 6567806576947399835656) (lf 16644866216) (lf 16644866216)) (node (lf 3408193) (lf 7305757431078695960632) (lf 3408193) (lf 3408193))) (node (node (lf 10773348921001831055364) (lf 7600878305864728363048) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 14832771275) (lf 134148203995148) (lf 14832771275) (lf 14832771275)) (node (lf 13724936103172250681428) (lf 118758664650764) (lf 13724936103172250681428) (lf 13724936103172250681428)) (node (lf 3277173) (lf 9003002008747719229510) (lf 3277173) (lf 3277173))))) (node (node (node (node (lf 155659) (lf 13087408144) (lf 155659) (lf 155659)) (node (lf 31338833174565) (lf 1134999473396383784) (lf 31338833174565) (lf 31338833174565)) (node (lf 131405666967751) (lf 1098959680724262932) (lf 131405666967751) (lf 131405666967751)) (node (lf 16712130775) (lf 990899676335603724) (lf 16712130775) (lf 16712130775))) (node (node (lf 5033271307) (lf 774698307187736592) (lf 5033271307) (lf 5033271307)) (node (lf 7583686697) (lf 837769590141796398) (lf 7583686697) (lf 7583686697)) (node (lf 9076798002144061472918) (lf 122610043551804) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 141304224719069) (lf 972891878654083092) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 10470203538) (lf 6442827800) (lf 10470203538) (lf 10470203538)) (node (lf 94905178124558541550665754) (lf 7084387493895012302902) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1876163) (lf 134155385634932) (lf 1876163) (lf 1876163)) (node (lf 3293453) (lf 7305739406784581795878) (lf 3293453) (lf 3293453))) (node (node (lf 778267) (lf 138548935098396) (lf 778267) (lf 778267)) (node (lf 1630403) (lf 882810539452432392) (lf 1630403) (lf 1630403)) (node (lf 68727060930605) (lf 8117450172732132589576) (lf 68727060930605) (lf 68727060930605)) (node (lf 3260747) (lf 8707773031077955321912) (lf 3260747) (lf 3260747)))) (node (node (node (lf 1089541) (lf 864785697394393132) (lf 1089541) (lf 1089541)) (node (lf 90067113590792198824411146) (lf 11543412780) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 62127843434513) (lf 122610311200804) (lf 62127843434513) (lf 62127843434513)) (node (lf 16712130805) (lf 828743699055018004) (lf 16712130805) (lf 16712130805))) (node (node (lf 3154255887) (lf 9664593936) (lf 3154255887) (lf 3154255887)) (node (lf 1466419) (lf 136347495596078) (lf 1466419) (lf 1466419)) (node (lf 138003542139083) (lf 1062957277017636932) (lf 138003542139083) (lf 138003542139083)) (node (lf 1056863) (lf 846770192460890148) (lf 1056863) (lf 1056863))) (node (node (lf 10330320810210796666888) (lf 100062001020952) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 68723570860061) (lf 927847081992372288) (lf 68723570860061) (lf 68723570860061)) (node (lf 7852564517) (lf 118756382703624) (lf 7852564517) (lf 7852564517)) (node (lf 3359007) (lf 7453367404769078444074) (lf 3359007) (lf 3359007))) (node (node (lf 1826967) (lf 1134992876326748188) (lf 1826967) (lf 1826967)) (node (lf 127008023109831) (lf 81370235961356) (lf 127008023109831) (lf 127008023109831)) (node (lf 7449927727) (lf 990910674404868104) (lf 7449927727) (lf 7449927727)) (node (lf 3359067) (lf 972888582803505212) (lf 3359067) (lf 3359067)))) (node (node (node (lf 4764803079) (lf 100066497790006) (lf 4764803079) (lf 4764803079)) (node (lf 33538124898341) (lf 864785693971841068) (lf 33538124898341) (lf 33538124898341)) (node (lf 133605092909203) (lf 860288695306485802) (lf 133605092909203) (lf 133605092909203)) (node (lf 8389615707) (lf 7674647256766074994708) (lf 8389615707) (lf 8389615707))) (node (node (lf 114908697059465) (lf 1116971880479064080) (lf 114908697059465) (lf 114908697059465)) (node (lf 31339772796967) (lf 136351925076026) (lf 31339772796967) (lf 31339772796967)) (node (lf 68725987057693) (lf 945866978798223434) (lf 68725987057693) (lf 68725987057693)) (node (lf 2023663) (lf 118759604289572) (lf 2023663) (lf 2023663))) (node (node (lf 14698111123) (lf 119854284357656) (lf 14698111123) (lf 14698111123)) (node (lf 1135012671898730668) (lf 1135012667536048192) (lf 1135012671898730668) (lf 1135012671898730668)) (node (lf 16040911047) (lf 801715503818375176) (lf 16040911047) (lf 16040911047)) (node (lf 3309867) (lf 9002857882564526833714) (lf 3309867) (lf 3309867))) (node (node (lf 12953329821) (lf 100066832859176) (lf 12953329821) (lf 12953329821)) (node (lf 12175328513094792527882) (lf 114355585286156) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 16846332147) (lf 103358119837708) (lf 16846332147) (lf 16846332147)) (node (lf 3162467) (lf 990910678431400004) (lf 3162467) (lf 3162467)))) (node (node (node (lf 22541666230281) (lf 79171279847440) (lf 22541666230281) (lf 22541666230281)) (node (lf 130304812884139) (lf 94565516967980) (lf 130304812884139) (lf 130304812884139)) (node (lf 64327135043605) (lf 882810542673657912) (lf 64327135043605) (lf 64327135043605)) (node (lf 70926889558125) (lf 7674692292762348781588) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 14161191059) (lf 92366493253656) (lf 14161191059) (lf 14161191059)) (node (lf 35737953443865) (lf 917588) (lf 35737953443865) (lf 35737953443865)) (node (lf 1827023) (lf 1099000918584492112) (lf 1827023) (lf 1827023)) (node (lf 17249050817) (lf 936857579513495588) (lf 17249050817) (lf 17249050817))) (node (node (lf 85837127663781805736230924) (lf 774704903452196892) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 8657575993) (lf 1135024762163822678) (lf 8657575993) (lf 8657575993)) (node (lf 7315742795) (lf 972870987127537672) (lf 7315742795) (lf 7315742795)) (node (lf 3178821) (lf 7305793459875714990136) (lf 3178821) (lf 3178821))) (node (node (lf 25841275035655) (lf 7600923341861002149928) (lf 25841275035655) (lf 25841275035655)) (node (lf 15906611403) (lf 846758100181942292) (lf 15906611403) (lf 15906611403)) (node (lf 139104933028083) (lf 882806686598234124) (lf 139104933028083) (lf 139104933028083)) (node (lf 3375481) (lf 8117513262709334491216) (lf 3375481) (lf 3375481))))) (node (node (node (node (lf 1204357) (lf 1597464) (lf 1204357) (lf 1204357)) (node (lf 31338833174537) (lf 864785690750468140) (lf 31338833174537) (lf 31338833174537)) (node (lf 131405532684431) (lf 105015977410596) (lf 131405532684431) (lf 131405532684431)) (node (lf 16577781975) (lf 118760543928332) (lf 16577781975) (lf 16577781975))) (node (node (lf 11476885643) (lf 9664053264) (lf 11476885643) (lf 11476885643)) (node (lf 4362444841) (lf 1135007169977434158) (lf 4362444841) (lf 4362444841)) (node (lf 16644776150) (lf 891820484734795844) (lf 16644776150) (lf 16644776150)) (node (lf 141304224522429) (lf 8117513229723985657876) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 1237015) (lf 12482723864) (lf 1237015) (lf 1237015)) (node (lf 103916399583387) (lf 864791190456238134) (lf 103916399583387) (lf 103916399583387)) (node (lf 1892547) (lf 1099000919389798492) (lf 1892547) (lf 1892547)) (node (lf 3178773) (lf 972885282792177702) (lf 3178773) (lf 3178773))) (node (node (lf 86441664369572614215221262) (lf 864776897878818844) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 6778691653) (lf 936823495659749384) (lf 6778691653) (lf 6778691653)) (node (lf 13429788193594314358828) (lf 9002902895471056437256) (lf 13429788193594314358828) (lf 13429788193594314358828)) (node (lf 3440975) (lf 9002947957855609290808) (lf 3440975) (lf 3440975)))) (node (node (node (lf 4630585349) (lf 1335342) (lf 4630585349) (lf 4630585349)) (node (lf 129205167038635) (lf 11543642156) (lf 129205167038635) (lf 129205167038635)) (node (lf 62128917192721) (lf 860288695038050342) (lf 62128917192721) (lf 62128917192721)) (node (lf 136905775325369) (lf 1098959680723779604) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 9731956875) (lf 7896071233846752313360) (lf 9731956875) (lf 9731956875)) (node (lf 11289920813158002606098) (lf 102266795671606) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 9224371956933029675162) (lf 1099000917779185732) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 974943) (lf 846774590507466788) (lf 974943) (lf 974943))) (node (node (lf 10330428900450345582600) (lf 927847081589604376) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 68723570745373) (lf 963875879145603136) (lf 68723570745373) (lf 68723570745373)) (node (lf 1876165) (lf 666607514057605128) (lf 1876165) (lf 1876165)) (node (lf 3195173) (lf 972886382572257322) (lf 3195173) (lf 3195173))) (node (node (lf 1318945) (lf 7084324435803647606824) (lf 1318945) (lf 1318945)) (node (lf 1035945575395639430) (lf 105014769303564) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 131407344877774) (lf 81366276538380) (lf 131407344877774) (lf 131407344877774)) (node (lf 3244381) (lf 1098997068951617596) (lf 3244381) (lf 3244381)))) (node (node (node (lf 4764917767) (lf 113260637192270) (lf 4764917767) (lf 4764917767)) (node (lf 59927477723179) (lf 927836088755142700) (lf 59927477723179) (lf 59927477723179)) (node (lf 1089988771729391762) (lf 936842187357421610) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 16980599027) (lf 7231952420594004721684) (lf 16980599027) (lf 16980599027))) (node (node (lf 114358941237384) (lf 981870486713761816) (lf 114358941237384) (lf 114358941237384)) (node (lf 7010591510958326464662) (lf 117660629778496) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 12839492374438441861148) (lf 1004423676739420234) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 9445859000902036996286) (lf 891816085010481188) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 1286173) (lf 138546787516440) (lf 1286173) (lf 1286173)) (node (lf 1564735) (lf 113257214640206) (lf 1564735) (lf 1564735)) (node (lf 15503777959) (lf 936823494652755976) (lf 15503777959) (lf 15503777959)) (node (lf 3195187) (lf 9002902918560800620594) (lf 3195187) (lf 3195187))) (node (node (lf 352291) (lf 11274977320) (lf 352291) (lf 352291)) (node (lf 15772278987) (lf 14496292876) (lf 15772278987) (lf 15772278987)) (node (lf 16577880243) (lf 14495809548) (lf 16577880243) (lf 16577880243)) (node (lf 3260781) (lf 9003074065242245660740) (lf 3260781) (lf 3260781)))) (node (node (node (lf 79790579942186610048679940) (lf 85771570872336) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 129754989961386) (lf 1135001672419770412) (lf 129754989961386) (lf 129754989961386)) (node (lf 12618104422856248672278) (lf 909828286174543928) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 68727329235005) (lf 8707709960891962720276) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 14161240211) (lf 819749693805658136) (lf 14161240211) (lf 14161240211)) (node (lf 11511056563710617518104) (lf 136353804124246) (lf 11511056563710617518104) (lf 11511056563710617518104)) (node (lf 106390194929471084095471648) (lf 990907373118521426) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 3187075) (lf 945870276460675108) (lf 3187075) (lf 3187075))) (node (node (lf 121506840682645) (lf 9297933718055750565916) (lf 121506840682645) (lf 121506840682645)) (node (lf 141300197728417) (lf 1135026961187209306) (lf 141300197728417) (lf 141300197728417)) (node (lf 7181262891) (lf 6936804508817045258248) (lf 7181262891) (lf 7181262891)) (node (lf 3342661) (lf 972885284000137272) (lf 3342661) (lf 3342661))) (node (node (lf 56628540137479) (lf 864783494948585512) (lf 56628540137479) (lf 56628540137479)) (node (lf 15906611397) (lf 891817739512496148) (lf 15906611397) (lf 15906611397)) (node (lf 138555110105330) (lf 990893079265738764) (lf 138555110105330) (lf 138555110105330)) (node (lf 3506553) (lf 9003002014245277368400) (lf 3506553) (lf 3506553))))) (node (node (node (node (lf 1204359) (lf 89620667432988) (lf 1204359) (lf 1204359)) (node (lf 3825541129) (lf 94564442816556) (lf 3825541129) (lf 3825541129)) (node (lf 8781650092566125265038) (lf 108858027065380) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 2039929) (lf 1062963868517138444) (lf 2039929) (lf 2039929))) (node (node (lf 24740957921293) (lf 79171280027664) (lf 24740957921293) (lf 24740957921293)) (node (lf 7583834157) (lf 105559559241774) (lf 7583834157) (lf 7583834157)) (node (lf 1794139) (lf 936856481008582724) (lf 1794139) (lf 1794139)) (node (lf 139104127525053) (lf 9003001981259928535060) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 12282159251) (lf 14362001432) (lf 12282159251) (lf 12282159251)) (node (lf 9224227824150620029082) (lf 963870383332311094) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1990851) (lf 801715503818178568) (lf 1990851) (lf 1990851)) (node (lf 3408153) (lf 9002947947960004640806) (lf 3408153) (lf 3408153))) (node (node (lf 1564833) (lf 981870486714220572) (lf 1564833) (lf 1564833)) (node (lf 125357547602052) (lf 122610043125768) (lf 125357547602052) (lf 125357547602052)) (node (lf 16980484325) (lf 8117477194329896861704) (lf 16980484325) (lf 16980484325)) (node (lf 3162451) (lf 990910677626093624) (lf 3162451) (lf 3162451)))) (node (node (node (lf 2483200005) (lf 13087801408) (lf 2483200005) (lf 2483200005)) (node (lf 1053936882281627786) (lf 819749696624312364) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 1728595) (lf 936839988334166054) (lf 1728595) (lf 1728595)) (node (lf 16712114361) (lf 972868788909555732) (lf 16712114361) (lf 16712114361))) (node (node (lf 13892706439) (lf 927820695592353808) (lf 13892706439) (lf 13892706439)) (node (lf 133602945163411) (lf 12214599734) (lf 133602945163411) (lf 133602945163411)) (node (lf 53332555817045) (lf 118760544919622) (lf 53332555817045) (lf 53332555817045)) (node (lf 2105591) (lf 936846584397053988) (lf 2105591) (lf 2105591))) (node (node (lf 3959660571) (lf 105560632983576) (lf 3959660571) (lf 3959660571)) (node (lf 103916399599773) (lf 1135012667535818816) (lf 103916399599773) (lf 103916399599773)) (node (lf 1892455) (lf 7305577260705321746440) (lf 1892455) (lf 1892455)) (node (lf 3326245) (lf 9002920928561263624234) (lf 3326245) (lf 3326245))) (node (node (lf 6509830173) (lf 11274666024) (lf 6509830173) (lf 6509830173)) (node (lf 5436399625) (lf 105015977410572) (lf 5436399625) (lf 5436399625)) (node (lf 13577380161132323242064) (lf 936830091722391564) (lf 13577380161132323242064) (lf 13577380161132323242064)) (node (lf 3318163) (lf 7674755369545411149892) (lf 3318163) (lf 3318163)))) (node (node (node (lf 11208302727) (lf 119857707090010) (lf 11208302727) (lf 11208302727)) (node (lf 7315234853) (lf 94565516869676) (lf 7315234853) (lf 7315234853)) (node (lf 64327672045651) (lf 882810542271004722) (lf 64327672045651) (lf 64327672045651)) (node (lf 16846315739) (lf 7748461254658811691028) (lf 16846315739) (lf 16846315739))) (node (node (lf 1204243) (lf 774711497837576216) (lf 1204243) (lf 1204243)) (node (lf 9076653868811560468630) (lf 136352327729216) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 138553297944732) (lf 1004418179583852624) (lf 138553297944732) (lf 138553297944732)) (node (lf 8658067521) (lf 118759872757796) (lf 8658067521) (lf 8658067521))) (node (node (lf 33537050976269) (lf 756690504942682140) (lf 33537050976269) (lf 33537050976269)) (node (lf 516143) (lf 117654187327572) (lf 516143) (lf 516143)) (node (lf 136354878750888) (lf 1098953083654012936) (lf 136354878750888) (lf 136354878750888)) (node (lf 3359035) (lf 1098997068280528946) (lf 3359035) (lf 3359035))) (node (node (lf 1466531) (lf 11275206696) (lf 1466531) (lf 1466531)) (node (lf 129207314800843) (lf 122610311200780) (lf 129207314800843) (lf 129207314800843)) (node (lf 9224480056519836713138) (lf 1062940778772611084) (lf 9224480056519836713138) (lf 9224480056519836713138)) (node (lf 3457393) (lf 972892981521170502) (lf 3457393) (lf 3457393)))) (node (node (node (lf 79174032212100) (lf 756683905322778640) (lf 79174032212100) (lf 79174032212100)) (node (lf 3154436111) (lf 12885426222) (lf 3154436111) (lf 3154436111)) (node (lf 119311441748119) (lf 990896933730746424) (lf 119311441748119) (lf 119311441748119)) (node (lf 114852675792889672121417788) (lf 8117450179329202356244) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 46730922074131) (lf 963864884028997656) (lf 46730922074131) (lf 46730922074131)) (node (lf 136902151184567) (lf 136354072559706) (lf 136902151184567) (lf 136902151184567)) (node (lf 942181) (lf 1099000918718709842) (lf 942181) (lf 942181)) (node (lf 3326211) (lf 1098992666072973348) (lf 3326211) (lf 3326211))) (node (node (lf 990895282853224602) (lf 100066027552796) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 1153027620231151776) (lf 14497079391) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 15906726059) (lf 972878683709046792) (lf 15906726059) (lf 15906726059)) (node (lf 3293511) (lf 7453376419664914595896) (lf 3293511) (lf 3293511))) (node (node (lf 88859811120682653817520134) (lf 8043708250025619996712) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 129757137731780) (lf 945837291984273428) (lf 129757137731780) (lf 129757137731780)) (node (lf 2023543) (lf 891816085010481164) (lf 2023543) (lf 2023543)) (node (lf 3391869) (lf 9003002015344788996178) (lf 3391869) (lf 3391869)))))) (node (node (node (node (node (lf 286725) (lf 3383707) (lf 286725) (lf 286725)) (node (lf 1035927981061849222) (lf 1134999473396285480) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 100949364644899552838074382) (lf 990873288258060308) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 7986667575) (lf 936856480001851404) (lf 7986667575) (lf 7986667575))) (node (node (lf 1138699) (lf 94567664025616) (lf 1138699) (lf 1138699)) (node (lf 7583686701) (lf 917550) (lf 7583686701) (lf 7583686701)) (node (lf 9076798002144061571270) (lf 909830485197799484) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 139105067180221) (lf 9002902902068126203924) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 10182981046450943836164) (lf 105557411610648) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 136352328261800) (lf 16643981424) (lf 136352328261800) (lf 136352328261800)) (node (lf 1892581) (lf 129756868477023) (lf 1892581) (lf 1892581)) (node (lf 3195149) (lf 7453250308979743342630) (lf 3195149) (lf 3195149))) (node (node (lf 270351) (lf 10469769244) (lf 270351) (lf 270351)) (node (lf 614467) (lf 74773166325768) (lf 614467) (lf 614467)) (node (lf 15772246187) (lf 8117414143935113560072) (lf 15772246187) (lf 15772246187)) (node (lf 3162443) (lf 9002902921859335503928) (lf 3162443) (lf 3162443)))) (node (node (node (lf 1335443) (lf 92369916395560) (lf 1335443) (lf 1335443)) (node (lf 101166412513416) (lf 102266124582956) (lf 101166412513416) (lf 101166412513416)) (node (lf 5436465169) (lf 14496292900) (lf 5436465169) (lf 5436465169)) (node (lf 1693419988264583224) (lf 129756868476940) (lf 1693419988264583224) (lf 1693419988264583224))) (node (node (lf 9887652997285959254020) (lf 105562780467216) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 7583834129) (lf 113257214492718) (lf 7583834129) (lf 7583834129)) (node (lf 121510733439179) (lf 122610043617348) (lf 121510733439179) (lf 121510733439179)) (node (lf 9335178535360133824700) (lf 1062940778772611108) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 963870385950048390) (lf 16912449560) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 35738222026781) (lf 981886979791339578) (lf 35738222026781) (lf 35738222026781)) (node (lf 7315693637) (lf 909801896485683208) (lf 7315693637) (lf 7315693637)) (node (lf 3440925) (lf 972878685990748202) (lf 3440925) (lf 3440925))) (node (node (lf 1826971) (lf 9298140883638609985564) (lf 1826971) (lf 1826971)) (node (lf 6912925767) (lf 1098983321566609416) (lf 6912925767) (lf 6912925767)) (node (lf 1957999) (lf 9002947931467330224136) (lf 1957999) (lf 1957999)) (node (lf 3359063) (lf 9003074058645175894072) (lf 3359063) (lf 3359063)))) (node (node (node (lf 13221666949) (lf 917571) (lf 13221666949) (lf 13221666949)) (node (lf 4094009387) (lf 864785692092792876) (lf 4094009387) (lf 4094009387)) (node (lf 102158438020455122562727954) (lf 1004423674323501094) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 16711884985) (lf 972870987932844052) (lf 16711884985) (lf 16711884985))) (node (node (lf 5435957261) (lf 981863890047156240) (lf 5435957261) (lf 5435957261)) (node (lf 1089973376418857106) (lf 12482936890) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 68725718605853) (lf 1062958370959122502) (lf 68725718605853) (lf 68725718605853)) (node (lf 2056431) (lf 882806686598234148) (lf 2056431) (lf 2056431))) (node (node (lf 12550643867) (lf 119852807913496) (lf 12550643867) (lf 12550643867)) (node (lf 139101174472861) (lf 105560633245760) (lf 139101174472861) (lf 139101174472861)) (node (lf 2023655) (lf 8117233999950018412552) (lf 2023655) (lf 2023655)) (node (lf 3162411) (lf 1062968270724628522) (lf 3162411) (lf 3162411))) (node (node (lf 6509830161) (lf 92365419561000) (lf 6509830161) (lf 6509830161)) (node (lf 1663051) (lf 108858027065356) (lf 1663051) (lf 1663051)) (node (lf 8255332435) (lf 93461307228172) (lf 8255332435) (lf 8255332435)) (node (lf 3490145) (lf 972892981386952772) (lf 3490145) (lf 3490145)))) (node (node (node (lf 13355901063) (lf 79167924404240) (lf 13355901063) (lf 13355901063)) (node (lf 59927477723173) (lf 9298122878036193493036) (lf 59927477723173) (lf 59927477723173)) (node (lf 64327672045637) (lf 122610043469874) (lf 64327672045637) (lf 64327672045637)) (node (lf 9298289549712696230074) (lf 7231970434992514236436) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 10134659219) (lf 927833887449874456) (lf 10134659219) (lf 10134659219)) (node (lf 31339772715033) (lf 136353267253326) (lf 31339772715033) (lf 31339772715033)) (node (lf 778319) (lf 1004423677142073424) (lf 778319) (lf 778319)) (node (lf 8657969217) (lf 118760409694244) (lf 8657969217) (lf 8657969217))) (node (node (lf 85837127663781805736280084) (lf 774704900902060060) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 4362575929) (lf 136347495825492) (lf 4362575929) (lf 4362575929)) (node (lf 1925227) (lf 7453250292487068925960) (lf 1925227) (lf 1925227)) (node (lf 3440961) (lf 972880885953560632) (lf 3440961) (lf 3440961))) (node (node (lf 10773348923200854310916) (lf 819747497601056808) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 15906513099) (lf 105013292859412) (lf 15906513099) (lf 15906513099)) (node (lf 13724918087124272316500) (lf 1062942977795899404) (lf 13724918087124272316500) (lf 13724918087124272316500)) (node (lf 3309941) (lf 972891882277961802) (lf 3309941) (lf 3309941))))) (node (node (node (node (lf 77978150488493595035746308) (lf 89619862126608) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 22542605918217) (lf 1134999473396514856) (lf 22542605918217) (lf 22542605918217)) (node (lf 114912858267791) (lf 1099000914557960212) (lf 114912858267791) (lf 114912858267791)) (node (lf 16712130743) (lf 1062957271447273484) (lf 16712130743) (lf 16712130743))) (node (node (lf 5033287691) (lf 774698308261478416) (lf 5033287691) (lf 5033287691)) (node (lf 4362461201) (lf 864791188308672558) (lf 4362461201) (lf 4362461201)) (node (lf 9076798001593970114710) (lf 990895278490615868) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 141304224719037) (lf 8117504222524730900500) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 10000416900) (lf 7516569624) (lf 10000416900) (lf 10000416900)) (node (lf 94905178124558541550600218) (lf 864791189650931766) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1876131) (lf 1062970465587028060) (lf 1876131) (lf 1876131)) (node (lf 3326221) (lf 7674674288259443916838) (lf 3326221) (lf 3326221))) (node (node (lf 188431) (lf 7084369465202851627036) (lf 188431) (lf 188431)) (node (lf 1663171) (lf 882780300131205128) (lf 1663171) (lf 1663171)) (node (lf 13429734148749317144620) (lf 7674737322161552801800) (lf 13429734148749317144620) (lf 13429734148749317144620)) (node (lf 3293515) (lf 9002920936257845018680) (lf 3293515) (lf 3293515)))) (node (node (node (lf 872488965) (lf 864785690951942188) (lf 872488965) (lf 872488965)) (node (lf 90068884478223274941366282) (lf 117659287601196) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 7584096337) (lf 129749620613156) (lf 7584096337) (lf 7584096337)) (node (lf 136905775554777) (lf 846758097832935444) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 5301739535) (lf 136349106503696) (lf 5301739535) (lf 5301739535)) (node (lf 32439284424723) (lf 117655261069358) (lf 32439284424723) (lf 32439284424723)) (node (lf 138003407855819) (lf 1062957271447494724) (lf 138003407855819) (lf 138003407855819)) (node (lf 1007727) (lf 909820588183601188) (lf 1007727) (lf 1007727))) (node (node (lf 10330428900450345598996) (lf 100063074762776) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 35738221912093) (lf 927847082797678656) (lf 35738221912093) (lf 35738221912093)) (node (lf 6778560549) (lf 990866690986311688) (lf 6778560549) (lf 6778560549)) (node (lf 3490079) (lf 7674728333653995716650) (lf 3490079) (lf 3490079))) (node (node (lf 1564815) (lf 774711497971826728) (lf 1564815) (lf 1564815)) (node (lf 1035945575865442498) (lf 12818087948) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 7449731119) (lf 1062968268442927112) (lf 7449731119) (lf 7449731119)) (node (lf 3391835) (lf 8117504244514963456060) (lf 3391835) (lf 3391835)))) (node (node (node (lf 2617368583) (lf 102265520914490) (lf 2617368583) (lf 2617368583)) (node (lf 24741897609229) (lf 9150449846254446313516) (lf 24741897609229) (lf 24741897609229)) (node (lf 133605361344659) (lf 882810541734133802) (lf 133605361344659) (lf 133605361344659)) (node (lf 8389615675) (lf 7748434233061047418900) (lf 8389615675) (lf 8389615675))) (node (node (lf 114909770817673) (lf 85764994203672) (lf 114909770817673) (lf 114909770817673)) (node (lf 93696104730989123407757334) (lf 138550948364346) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 68725718556701) (lf 118760813355082) (lf 68725718556701) (lf 68725718556701)) (node (lf 2023615) (lf 1062950674377408548) (lf 2023615) (lf 2023615))) (node (node (lf 12550627467) (lf 1135026961187029016) (lf 12550627467) (lf 12550627467)) (node (lf 1135012671898730652) (lf 113256140800078) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 16040911015) (lf 828737101985251336) (lf 16040911015) (lf 16040911015)) (node (lf 3359023) (lf 972885283597484082) (lf 3359023) (lf 3359023))) (node (node (lf 12953329809) (lf 102265856147496) (lf 12953329809) (lf 12953329809)) (node (lf 12175328519691862294538) (lf 115461539381260) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 16443662547) (lf 107756703219724) (lf 16443662547) (lf 16443662547)) (node (lf 3342691) (lf 1062968272469459012) (lf 3342691) (lf 3342691)))) (node (node (node (lf 1677860873) (lf 79172353589264) (lf 1677860873) (lf 1677860873)) (node (lf 12617883818) (lf 1116987273641721900) (lf 12617883818) (lf 12617883818)) (node (lf 12544200348022960848916) (lf 882806688410271800) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 70926889492541) (lf 7748479269057321205780) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 12013723795) (lf 1134999473395925016) (lf 12013723795) (lf 12013723795)) (node (lf 66524816023593) (lf 16912449620) (lf 66524816023593) (lf 66524816023593)) (node (lf 12987084341976450695248) (lf 118761350226002) (lf 12987084341976450695248) (lf 12987084341976450695248)) (node (lf 17249018049) (lf 118760543928356) (lf 17249018049) (lf 17249018049))) (node (node (lf 103914386186389) (lf 8043555121041219354652) (lf 103914386186389) (lf 103914386186389)) (node (lf 96718788228421268288241696) (lf 119854284406874) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 7315742763) (lf 8117333079141820743688) (lf 7315742763) (lf 7315742763)) (node (lf 3227973) (lf 7453367412465659838520) (lf 3227973) (lf 3227973))) (node (node (lf 30239724199943) (lf 864783493069537320) (lf 30239724199943) (lf 30239724199943)) (node (lf 14832771269) (lf 882810540257738772) (lf 14832771269) (lf 14832771269)) (node (lf 139104933028069) (lf 891813885987192844) (lf 139104933028069) (lf 139104933028069)) (node (lf 3424633) (lf 9002956978249003581520) (lf 3424633) (lf 3424633))))) (node (node (node (node (lf 1335429) (lf 105564055535640) (lf 1335429) (lf 1335429)) (node (lf 3825541157) (lf 927836086473179180) (lf 3825541157) (lf 3825541157)) (node (lf 8781650092566125297862) (lf 107764957872164) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 16577781943) (lf 1062958370958917644) (lf 16577781943) (lf 16577781943))) (node (node (lf 13624369291) (lf 819734300642885648) (lf 13624369291) (lf 13624369291)) (node (lf 3020234769) (lf 927847081589604398) (lf 3020234769) (lf 3020234769)) (node (lf 16644776150) (lf 909834889686761540) (lf 16644776150) (lf 16644776150)) (node (lf 139104664527069) (lf 9002956945263654748180) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 3691192343) (lf 12885426200) (lf 3691192343) (lf 3691192343)) (node (lf 138001394393259) (lf 864791191529979958) (lf 138001394393259) (lf 138001394393259)) (node (lf 1892515) (lf 1099008059235991647) (lf 1892515) (lf 1892515)) (node (lf 3277077) (lf 972886382303821862) (lf 3277077) (lf 3277077))) (node (node (lf 1319067) (lf 8043708243428550230044) (lf 1319067) (lf 1319067)) (node (lf 5704818693) (lf 945830694914506760) (lf 5704818693) (lf 5704818693)) (node (lf 16980484331) (lf 7674755336560062316552) (lf 16980484331) (lf 16980484331)) (node (lf 3457359) (lf 972892980581646392) (lf 3457359) (lf 3457359)))) (node (node (node (lf 1409392645) (lf 1597486) (lf 1409392645) (lf 1409392645)) (node (lf 129204227498123) (lf 136350985551916) (lf 129204227498123) (lf 129204227498123)) (node (lf 12396716473473078771728) (lf 882810541465698342) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 17249018101) (lf 6789149498030877360148) (lf 17249018101) (lf 17249018101))) (node (node (lf 9731956871) (lf 864770299735310352) (lf 9731956871) (lf 9731956871)) (node (lf 11289920815357025861650) (lf 105565330604086) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 9224371956933029609626) (lf 909835982755938374) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 909407) (lf 882803388063301668) (lf 909407) (lf 909407))) (node (node (lf 1269787) (lf 963875879145439256) (lf 1269787) (lf 1269787)) (node (lf 106115557187757) (lf 981890277923520576) (lf 106115557187757) (lf 106115557187757)) (node (lf 16443613413) (lf 6272559592575707807752) (lf 16443613413) (lf 16443613413)) (node (lf 3227941) (lf 7674755355251759988778) (lf 3227941) (lf 3227941))) (node (node (lf 2214830105) (lf 774711501327269928) (lf 2214830105) (lf 2214830105)) (node (lf 8486466157489704943750) (lf 93464864047116) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7584211053) (lf 828743699054886924) (lf 7584211053) (lf 7584211053)) (node (lf 3277149) (lf 7453376426261984362564) (lf 3277149) (lf 3277149)))) (node (node (node (lf 4765048839) (lf 10939531348) (lf 4765048839) (lf 4765048839)) (node (lf 59926403964941) (lf 9298086849239174463532) (lf 59926403964941) (lf 59926403964941)) (node (lf 1089990970752647314) (lf 118760074985514) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 16980599019) (lf 7305739396888977145876) (lf 16980599019) (lf 16980599019))) (node (node (lf 114359947894926) (lf 85768349646872) (lf 114359947894926) (lf 114359947894926)) (node (lf 9076653869361651925158) (lf 119859653066816) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 16980353243) (lf 1062960569982378058) (lf 16980353243) (lf 16980353243)) (node (lf 2105473) (lf 909830483788398628) (lf 2105473) (lf 2105473))) (node (node (lf 15944730714125) (lf 756690502392545308) (lf 15944730714125) (lf 15944730714125)) (node (lf 532543) (lf 1117005965339394126) (lf 532543) (lf 532543)) (node (lf 16711999657) (lf 118756382900232) (lf 16711999657) (lf 16711999657)) (node (lf 3309875) (lf 9002920932959310135346) (lf 3309875) (lf 3309875))) (node (node (lf 417827) (lf 117659019165736) (lf 417827) (lf 417827)) (node (lf 13893197963) (lf 14967046156) (lf 13893197963) (lf 13893197963)) (node (lf 16846315731) (lf 120952453365772) (lf 16846315731) (lf 16846315731)) (node (lf 3342701) (lf 972891882009526342) (lf 3342701) (lf 3342701)))) (node (node (node (lf 92918464454791) (lf 7084252365015470014480) (lf 92918464454791) (lf 92918464454791)) (node (lf 15839232173) (lf 9298276000423524368428) (lf 15839232173) (lf 15839232173)) (node (lf 12618104422856248573974) (lf 936849883938816056) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 68726792364093) (lf 7674728321559367811092) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 14161436819) (lf 864785690750451736) (lf 14161436819) (lf 14161436819)) (node (lf 11511308769138242404392) (lf 138552827412566) (lf 11511308769138242404392) (lf 11511308769138242404392)) (node (lf 12987084341976450596896) (lf 1004423677276291154) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 3219847) (lf 118761215098916) (lf 3219847) (lf 3219847))) (node (node (lf 121508719730837) (lf 10469359644) (lf 121508719730837) (lf 121508719730837)) (node (lf 869299194305118368) (lf 138546787516512) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 16040960235) (lf 7231952413996934955016) (lf 16040960235) (lf 16040960235)) (node (lf 3162439) (lf 8117450199120411656248) (lf 3162439) (lf 3162439))) (node (node (lf 88858040197222780681601030) (lf 9298023796645367906344) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 120960239354052) (lf 891794096455729172) (lf 120960239354052) (lf 120960239354052)) (node (lf 136355885498596) (lf 1062950674377408524) (lf 136355885498596) (lf 136355885498596)) (node (lf 3187075) (lf 9003074071839315427408) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 1335431) (lf 89620667564060) (lf 1335431) (lf 1335431)) (node (lf 101716168335497) (lf 94565516558380) (lf 101716168335497) (lf 101716168335497)) (node (lf 8781650092016033906830) (lf 111057050353700) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 66528440393785) (lf 1098992666072973324) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 80999653353768227677749252) (lf 79172353769488) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 7583670289) (lf 105560632983598) (lf 7583670289) (lf 7583670289)) (node (lf 51133398278219) (lf 945863680263340100) (lf 51133398278219) (lf 51133398278219)) (node (lf 9445872513900345131228) (lf 9003074038853966594068) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 14429642899) (lf 14630469656) (lf 14429642899) (lf 14429642899)) (node (lf 9224227824150619963546) (lf 981884780768084022) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1990819) (lf 828737101985054728) (lf 1990819) (lf 1990819)) (node (lf 3424537) (lf 990910676418134054) (lf 3424537) (lf 3424537))) (node (node (lf 1826977) (lf 85768350105628) (lf 1826977) (lf 1826977)) (node (lf 1630279) (lf 990866690986729480) (lf 1630279) (lf 1630279)) (node (lf 139104127590573) (lf 9002920909869565952008) (lf 139104127590573) (lf 139104127590573)) (node (lf 3227987) (lf 1062968271664152632) (lf 3227987) (lf 3227987)))) (node (node (node (lf 4630683653) (lf 13825761358) (lf 4630683653) (lf 4630683653)) (node (lf 8633913990596238000266) (lf 819749697698054188) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 50033618231379) (lf 945860936248999974) (lf 50033618231379) (lf 50033618231379)) (node (lf 136905641107641) (lf 9002758786880050085908) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 1187857) (lf 79171280338960) (lf 1187857) (lf 1187857)) (node (lf 133603213598867) (lf 12214730806) (lf 133603213598867) (lf 133603213598867)) (node (lf 68725987057755) (lf 118760544133190) (lf 68725987057755) (lf 68725987057755)) (node (lf 2105583) (lf 118759201587236) (lf 2105583) (lf 2105583))) (node (node (lf 6107144219) (lf 1116998268757737496) (lf 6107144219) (lf 6107144219)) (node (lf 139100906021037) (lf 963875879816708160) (lf 139100906021037) (lf 139100906021037)) (node (lf 7449927719) (lf 7453151213295266594824) (lf 7449927719) (lf 7449927719)) (node (lf 3162407) (lf 972891880130478122) (lf 3162407) (lf 3162407))) (node (node (lf 2214797329) (lf 819747494782418984) (lf 2214797329) (lf 2214797329)) (node (lf 5436383241) (lf 103360468844556) (lf 5436383241) (lf 5436383241)) (node (lf 1990771) (lf 945837291111350284) (lf 1990771) (lf 1990771)) (node (lf 3375457) (lf 972888583340376132) (lf 3375457) (lf 3375457)))) (node (node (node (lf 13355786375) (lf 10939662432) (lf 13355786375) (lf 13355786375)) (node (lf 4094009357) (lf 1116987273641623596) (lf 4094009357) (lf 4094009357)) (node (lf 51132995624981) (lf 882803389875388466) (lf 51132995624981) (lf 51132995624981)) (node (lf 16846315707) (lf 972878684514353172) (lf 16846315707) (lf 16846315707))) (node (node (lf 1812111379) (lf 92362064068632) (lf 1812111379) (lf 1812111379)) (node (lf 1515577) (lf 138551351017536) (lf 1515577) (lf 1515577)) (node (lf 1826911) (lf 118761216008272) (lf 1826911) (lf 1826911)) (node (lf 8658034801) (lf 990895278289027108) (lf 8658034801) (lf 8658034801))) (node (node (lf 51129237020685) (lf 8043537106642709839900) (lf 51129237020685) (lf 51129237020685)) (node (lf 1581247) (lf 119853210615892) (lf 1581247) (lf 1581247)) (node (lf 15436906664) (lf 6789149491433807593480) (lf 15436906664) (lf 15436906664)) (node (lf 3506491) (lf 9003001997752602951730) (lf 3506491) (lf 3506491))) (node (node (lf 10773096719422698307588) (lf 136350717116456) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 129206509461643) (lf 129755190755340) (lf 129206509461643) (lf 129206509461643)) (node (lf 2007157) (lf 828755793682972684) (lf 2007157) (lf 2007157)) (node (lf 3482023) (lf 990910678565617734) (lf 3482023) (lf 3482023)))) (node (node (node (lf 756683911430455428) (lf 92368640737296) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 91277957943849737030778894) (lf 13825065006) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 135804250415303) (lf 1062954527768805432) (lf 135804250415303) (lf 135804250415303)) (node (lf 139105067245805) (lf 9002893894868871446548) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 46731190509587) (lf 94564442800152) (lf 46731190509587) (lf 46731190509587)) (node (lf 136901614297257) (lf 138553095848026) (lf 136901614297257) (lf 136901614297257)) (node (lf 876647) (lf 120960776134748) (lf 876647) (lf 876647)) (node (lf 3350935) (lf 118761349333028) (lf 3350935) (lf 3350935))) (node (node (lf 990895282651873428) (lf 102265050841116) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 1153027620231119008) (lf 105012487356424) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 16040943819) (lf 8117396129536604045320) (lf 16040943819) (lf 16040943819)) (node (lf 3342663) (lf 7674737348549831868472) (lf 3342663) (lf 3342663))) (node (node (lf 100616656707719) (lf 927833888658145320) (lf 100616656707719) (lf 100616656707719)) (node (lf 1695823) (lf 1004418175557320724) (lf 1695823) (lf 1695823)) (node (lf 8121147495) (lf 936852081955274764) (lf 8121147495) (lf 8121147495)) (node (lf 3416479) (lf 1062970472834891868) (lf 3416479) (lf 3416479)))))) (node (node (node (node (node (lf 90119) (lf 3506559) (lf 90119) (lf 90119)) (node (lf 1384489) (lf 963862685677174824) (lf 1384489) (lf 1384489)) (node (lf 114912858300615) (lf 1004423673115541524) (lf 114912858300615) (lf 114912858300615)) (node (lf 16712130803) (lf 945863679390810124) (lf 16712130803) (lf 16712130803))) (node (node (lf 1006739467) (lf 6715389541134645952528) (lf 1006739467) (lf 1006739467)) (node (lf 4362461225) (lf 16643981358) (lf 4362461225) (lf 4362461225)) (node (lf 8191327264458147414166) (lf 936852082962071612) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 139105067049149) (lf 9002920916466635718676) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 85771907383428) (lf 113254932529176) (lf 85771907383428) (lf 85771907383428)) (node (lf 1531963) (lf 16912449648) (lf 1531963) (lf 1531963)) (node (lf 1925349) (lf 134154915668084) (lf 1925349) (lf 1925349)) (node (lf 3244301) (lf 9002812839971183280166) (lf 3244301) (lf 3244301))) (node (node (lf 778273) (lf 10469900316) (lf 778273) (lf 778273)) (node (lf 680003) (lf 860278797419986952) (lf 680003) (lf 680003)) (node (lf 9224444023324234301610) (lf 7674728314962298044424) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3195211) (lf 7748542339243313807416) (lf 3195211) (lf 3195211)))) (node (node (node (lf 1597587) (lf 11544059948) (lf 1597587) (lf 1597587)) (node (lf 1400875) (lf 105564659515436) (lf 1400875) (lf 1400875)) (node (lf 62128917192783) (lf 14967046180) (lf 62128917192783) (lf 62128917192783)) (node (lf 1693423836756623416) (lf 134154915053580) (lf 1693423836756623416) (lf 1693423836756623416))) (node (node (lf 9887652997286160605188) (lf 9664364560) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 11215908652483279650832) (lf 6443139118) (lf 11215908652483279650832) (lf 11215908652483279650832)) (node (lf 138003542139091) (lf 990899676537126980) (lf 138003542139091) (lf 138003542139091)) (node (lf 9445872510601273245884) (lf 801734195516096548) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 31338296188949) (lf 864791188308672536) (lf 31338296188949) (lf 31338296188949)) (node (lf 68723839311931) (lf 102262098362426) (lf 68723839311931) (lf 68723839311931)) (node (lf 7315693605) (lf 936823494652559368) (lf 7315693605) (lf 7315693605)) (node (lf 3490077) (lf 9002839863767970807850) (lf 3490077) (lf 3490077))) (node (node (lf 1237135) (lf 85769423945756) (lf 1237135) (lf 1237135)) (node (lf 5839052807) (lf 1098953083654496264) (lf 5839052807) (lf 5839052807)) (node (lf 7584211023) (lf 972892977360420872) (lf 7584211023) (lf 7584211023)) (node (lf 3408215) (lf 972885284268572732) (lf 3408215) (lf 3408215)))) (node (node (node (lf 1105927) (lf 1597552) (lf 1105927) (lf 1105927)) (node (lf 3020251149) (lf 7896071249239915102252) (lf 3020251149) (lf 3020251149)) (node (lf 102158438020456222074355730) (lf 1098983323579875366) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 9445854497302812229816) (lf 9002776801278559600660) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 5435957257) (lf 79172354179088) (lf 5435957257) (lf 5435957257)) (node (lf 8929061901273685835922) (lf 12483035194) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 68725987057749) (lf 1098987168514957382) (lf 68725987057749) (lf 68725987057749)) (node (lf 2056415) (lf 891813885987192868) (lf 2056415) (lf 2056415))) (node (node (lf 14698127515) (lf 117655261069336) (lf 14698127515) (lf 14698127515)) (node (lf 139100905906333) (lf 1135012667535917120) (lf 139100905906333) (lf 139100905906333)) (node (lf 1892551) (lf 9002677715489687502856) (lf 1892551) (lf 1892551)) (node (lf 3195179) (lf 7231952437086679138354) (lf 3195179) (lf 3195179))) (node (node (lf 6510092321) (lf 92366493302824) (lf 6510092321) (lf 6510092321)) (node (lf 12175328519692063694914) (lf 111063492804620) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 7718199347) (lf 97859890610188) (lf 7718199347) (lf 7718199347)) (node (lf 3514795) (lf 8117513256112264724548) (lf 3514795) (lf 3514795)))) (node (node (node (lf 13356032135) (lf 9663873040) (lf 13356032135) (lf 13356032135)) (node (lf 59926403915789) (lf 981879283209945132) (lf 59926403915789) (lf 59926403915789)) (node (lf 51132995510293) (lf 1004423675128807474) (lf 51132995510293) (lf 51132995510293)) (node (lf 2072701) (lf 7305757411287486660628) (lf 2072701) (lf 2072701))) (node (node (lf 10403094675) (lf 963862685005709336) (lf 10403094675) (lf 10403094675)) (node (lf 66524279136297) (lf 14630469716) (lf 66524279136297) (lf 66524279136297)) (node (lf 1827035) (lf 1062963868517261392) (lf 1827035) (lf 1827035)) (node (lf 8657838145) (lf 1062957271447273508) (lf 8657838145) (lf 8657838145))) (node (node (lf 85837127663781805736280076) (lf 94568469331996) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 4362575905) (lf 981902372954128470) (lf 4362575905) (lf 4362575905)) (node (lf 7449976939) (lf 7674611221371986198536) (lf 7449976939) (lf 7449976939)) (node (lf 3506497) (lf 8117414170323392626744) (lf 3506497) (lf 3506497))) (node (node (lf 1368103) (lf 819747498674798632) (lf 1368103) (lf 1368103)) (node (lf 14832722117) (lf 81370236092436) (lf 14832722117) (lf 14832722117)) (node (lf 13724936101522781798484) (lf 1098976173398310924) (lf 13724936101522781798484) (lf 13724936101522781798484)) (node (lf 3342709) (lf 990910678834053194) (lf 3342709) (lf 3342709))))) (node (node (node (node (lf 1106053) (lf 94568939094040) (lf 1106053) (lf 1106053)) (node (lf 3825541159) (lf 11543101484) (lf 3825541159) (lf 3825541159)) (node (lf 131405532717255) (lf 105014500835364) (lf 131405532717255) (lf 131405532717255)) (node (lf 16577880279) (lf 1098986069003108364) (lf 16577880279) (lf 16577880279))) (node (node (lf 5033517067) (lf 9150359758868735950864) (lf 5033517067) (lf 5033517067)) (node (lf 7583834159) (lf 927841584031383598) (lf 7583834159) (lf 7583834159)) (node (lf 16644776150) (lf 1062952873400983612) (lf 16644776150) (lf 16644776150)) (node (lf 141304224653533) (lf 9002947938064399990804) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 85771907383428) (lf 138546786975768) (lf 85771907383428) (lf 85771907383428)) (node (lf 103916399648939) (lf 7896071254737473241142) (lf 103916399648939) (lf 103916399648939)) (node (lf 1925351) (lf 1062972122370768988) (lf 1925351) (lf 1925351)) (node (lf 3457297) (lf 972878685722312742) (lf 3457297) (lf 3457297))) (node (node (lf 778263) (lf 819740901605031964) (lf 778263) (lf 778263)) (node (lf 1728707) (lf 891787499385962504) (lf 1728707) (lf 1728707)) (node (lf 13429788193594314407980) (lf 972886380290555912) (lf 13429788193594314407980) (lf 13429788193594314407980)) (node (lf 3342667) (lf 972891881070002232) (lf 3342667) (lf 3342667)))) (node (node (node (lf 1409359877) (lf 94568939520044) (lf 1409359877) (lf 1409359877)) (node (lf 90068884532266470469812234) (lf 119858310889516) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 6510223377) (lf 134148203995172) (lf 6510223377) (lf 6510223377)) (node (lf 16712130777) (lf 936830091722522644) (lf 16712130777) (lf 16712130777))) (node (node (lf 3154239499) (lf 138548129792016) (lf 3154239499) (lf 3154239499)) (node (lf 63225878470707) (lf 7516979246) (lf 63225878470707) (lf 63225878470707)) (node (lf 9224371956933029675210) (lf 1098986074036666436) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 1007711) (lf 118758664650788) (lf 1007711) (lf 1007711))) (node (node (lf 10330428896601853558792) (lf 1135007169977434136) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 68723839311917) (lf 927847083871420480) (lf 68723839311917) (lf 68723839311917)) (node (lf 1941733) (lf 1062924286097981448) (lf 1941733) (lf 1941733)) (node (lf 3522847) (lf 972885283060613162) (lf 3522847) (lf 3522847))) (node (node (lf 1826959) (lf 94569274638376) (lf 1826959) (lf 1826959)) (node (lf 963883583311200390) (lf 6375637004) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 16040943823) (lf 1098997065461956616) (lf 16040943823) (lf 16040943823)) (node (lf 3490139) (lf 972892980850081852) (lf 3490139) (lf 3490139)))) (node (node (node (lf 4764852231) (lf 105564055797824) (lf 4764852231) (lf 4764852231)) (node (lf 59926403964965) (lf 9298023798844391161900) (lf 59926403964965) (lf 59926403964965)) (node (lf 1089990970954113218) (lf 882798991828877354) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 8255332443) (lf 9002812830075578630164) (lf 8255332443) (lf 8255332443))) (node (node (lf 87970662170760) (lf 10469212184) (lf 87970662170760) (lf 87970662170760)) (node (lf 135802102669491) (lf 113262583201856) (lf 135802102669491) (lf 135802102669491)) (node (lf 12839492374438441861204) (lf 118760812568650) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 1958111) (lf 1098979471933243428) (lf 1958111) (lf 1958111))) (node (node (lf 14698111115) (lf 7516979224) (lf 14698111115) (lf 14698111115)) (node (lf 1135011022429847708) (lf 963883576398102606) (lf 1135011022429847708) (lf 1135011022429847708)) (node (lf 16577781959) (lf 846751500763168776) (lf 16577781959) (lf 16577781959)) (node (lf 3244337) (lf 9002893911361545863218) (lf 3244337) (lf 3244337))) (node (node (lf 303139) (lf 105564391079976) (lf 303139) (lf 303139)) (node (lf 99740291233317385788735498) (lf 115455096930316) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16443662515) (lf 108856349065228) (lf 16443662515) (lf 16443662515)) (node (lf 3178861) (lf 1098997069488488516) (lf 3178861) (lf 3178861)))) (node (node (node (lf 2751602697) (lf 1116971880478343184) (lf 2751602697) (lf 2751602697)) (node (lf 15839109290) (lf 1135001672419639340) (lf 15839109290) (lf 15839109290)) (node (lf 12544308438262509879316) (lf 891817741928415288) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 68727329366109) (lf 972880883537641492) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 14161207443) (lf 94561087356952) (lf 14161207443) (lf 14161207443)) (node (lf 66524816023577) (lf 14362083414) (lf 66524816023577) (lf 66524816023577)) (node (lf 12986944728738600452128) (lf 118761349439570) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 141304157634752) (lf 1062958370958917668) (lf 141304157634752) (lf 141304157634752))) (node (node (lf 121506572230805) (lf 774704904257503260) (lf 121506572230805) (lf 121506572230805)) (node (lf 106115557171361) (lf 1117012562409160794) (lf 106115557171361) (lf 106115557171361)) (node (lf 7449960523) (lf 972875385174114312) (lf 7449960523) (lf 7449960523)) (node (lf 3260741) (lf 7674728341350577111096) (lf 3260741) (lf 3260741))) (node (node (lf 56628540203047) (lf 7896071247040891846696) (lf 56628540203047) (lf 56628540203047)) (node (lf 15906513093) (lf 882786897200971796) (lf 15906513093) (lf 15906513093)) (node (lf 1135043461982863588) (lf 936849882931986444) (lf 1135043461982863588) (lf 1135043461982863588)) (node (lf 3449251) (lf 990910679236706384) (lf 3449251) (lf 3449251))))) (node (node (node (node (lf 1597573) (lf 10939531288) (lf 1597573) (lf 1597573)) (node (lf 2751766537) (lf 94563637510188) (lf 2751766537) (lf 2751766537)) (node (lf 8191291231262545068174) (lf 107758515421220) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 16577650871) (lf 118761215098892) (lf 16577650871) (lf 16577650871))) (node (node (lf 13624500363) (lf 864770297587679248) (lf 13624500363) (lf 13624500363)) (node (lf 7583670313) (lf 105558753935406) (lf 7583670313) (lf 7583670313)) (node (lf 16644776150) (lf 909834883244310596) (lf 16644776150) (lf 16644776150)) (node (lf 139104664527037) (lf 990910675210174484) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 5838675991) (lf 13825064984) (lf 5838675991) (lf 5838675991)) (node (lf 138001260109995) (lf 9298023804341949300790) (lf 138001260109995) (lf 138001260109995)) (node (lf 1990891) (lf 666607512983797768) (lf 1990891) (lf 1990891)) (node (lf 3293461) (lf 972891879862042662) (lf 3293461) (lf 3293461))) (node (node (lf 1319063) (lf 927827291588378652) (lf 1319063) (lf 1319063)) (node (lf 11953940565910645915652) (lf 118760074706952) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 139104127639725) (lf 7748542312855034740744) (lf 139104127639725) (lf 139104127639725)) (node (lf 3490127) (lf 8707809059874974351416) (lf 3490127) (lf 3490127)))) (node (node (node (lf 2483134469) (lf 12215148598) (lf 2483134469) (lf 2483134469)) (node (lf 837764100167843978) (lf 138550008840236) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 14027448465) (lf 882796792805621798) (lf 14027448465) (lf 14027448465)) (node (lf 141303956283609) (lf 6936723450620822208532) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 13892722831) (lf 864770300809052176) (lf 13892722831) (lf 13892722831)) (node (lf 102816619585683) (lf 12214501430) (lf 102816619585683) (lf 102816619585683)) (node (lf 9224371956382669815962) (lf 936857580520210502) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 115457138689183988937637950) (lf 891810587452260388) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 1946378259) (lf 981890277923356696) (lf 1946378259) (lf 1946378259)) (node (lf 106115557187741) (lf 105559559405632) (lf 106115557187741) (lf 106115557187741)) (node (lf 15906676933) (lf 6789068426640514777096) (lf 15906676933) (lf 15906676933)) (node (lf 3260709) (lf 972888581595545642) (lf 3260709) (lf 3260709))) (node (node (lf 2214830097) (lf 774711502401011752) (lf 2214830097) (lf 2214830097)) (node (lf 5436399685) (lf 105015306240012) (lf 5436399685) (lf 5436399685)) (node (lf 8657969261) (lf 846758097832804364) (lf 8657969261) (lf 8657969261)) (node (lf 3293533) (lf 7674737355146901635140) (lf 3293533) (lf 3293533)))) (node (node (node (lf 9597689991) (lf 13087014996) (lf 9597689991) (lf 9597689991)) (node (lf 4094009381) (lf 963864884029325356) (lf 4094009381) (lf 4094009381)) (node (lf 8929206034056095482002) (lf 990885382885965866) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16980599003) (lf 7453313349478921994260) (lf 16980599003) (lf 16980599003))) (node (node (lf 936836693155233928) (lf 85769423388696) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 9076653869361651925142) (lf 12885688384) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 14832853149) (lf 1098989367538212938) (lf 14832853149) (lf 14832853149)) (node (lf 8658067577) (lf 936852081955274788) (lf 8658067577) (lf 8658067577))) (node (node (lf 33537051025429) (lf 92369446043676) (lf 33537051025429) (lf 33537051025429)) (node (lf 516155) (lf 1135020364117311566) (lf 516155) (lf 516155)) (node (lf 16711983273) (lf 990866690986508296) (lf 16711983273) (lf 16711983273)) (node (lf 3359031) (lf 9002947954557074407474) (lf 3359031) (lf 3359031))) (node (node (lf 1368227) (lf 119858042454056) (lf 1368227) (lf 1368227)) (node (lf 15772377291) (lf 120959097602060) (lf 15772377291) (lf 15772377291)) (node (lf 16846315699) (lf 129749620129804) (lf 16846315699) (lf 16846315699)) (node (lf 3285391) (lf 8707800060372300988486) (lf 3285391) (lf 3285391)))) (node (node (node (lf 92918464454789) (lf 702640713149677584) (lf 92918464454789) (lf 92918464454789)) (node (lf 3154468903) (lf 12214255662) (lf 3154468903) (lf 3154468903)) (node (lf 119311441748167) (lf 118760075100216) (lf 119311441748167) (lf 119311441748167)) (node (lf 114852675792889672658419804) (lf 7748515297854340235284) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 7748434236364146507923) (lf 927836086473162776) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11511308765289750265880) (lf 14630518874) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 843877) (lf 1062964968028889170) (lf 843877) (lf 843877)) (node (lf 3285391) (lf 990906273405468708) (lf 3285391) (lf 3285391))) (node (node (lf 846764701413228692) (lf 864776894657445916) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 1153027620231151800) (lf 1135043453861691504) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 16846266603) (lf 7453313342881852227592) (lf 16846266603) (lf 16846266603)) (node (lf 3211591) (lf 8707746009480191049784) (lf 3211591) (lf 3211591))) (node (node (lf 88859811120685952419553314) (lf 927833887852838952) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 129756332376260) (lf 909808494965243924) (lf 129756332376260) (lf 129756332376260)) (node (lf 138554908754148) (lf 1098979471933243404) (lf 138554908754148) (lf 138554908754148)) (node (lf 3219847) (lf 990910679370924114) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 1597575) (lf 92369915854888) (lf 1597575) (lf 1597575)) (node (lf 12416524455) (lf 1116987273641312300) (lf 12416524455) (lf 12416524455)) (node (lf 1712209) (lf 114355585286180) (lf 1712209) (lf 1712209)) (node (lf 70926621122617) (lf 118761349333004) (lf 70926621122617) (lf 70926621122617))) (node (node (lf 9887580933094851559428) (lf 1116971880478523408) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 4362412049) (lf 1116998268757737518) (lf 4362412049) (lf 4362412049)) (node (lf 67626072694859) (lf 1004418178778546244) (lf 67626072694859) (lf 67626072694859)) (node (lf 9445872513900345131196) (lf 828753594659684388) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 12282159239) (lf 786456) (lf 12282159239) (lf 12282159239)) (node (lf 9224227823600260169882) (lf 100063075106870) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 8929278100447367282850) (lf 846751500762972168) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3490073) (lf 9002812842170206535722) (lf 3490073) (lf 3490073))) (node (node (lf 1269911) (lf 1134992876326518812) (lf 1269911) (lf 1269911)) (node (lf 5839118407) (lf 990866691188293640) (lf 5839118407) (lf 5839118407)) (node (lf 15906676909) (lf 972891877848776712) (lf 15906676909) (lf 15906676909)) (node (lf 3277139) (lf 1098997068683182136) (lf 3277139) (lf 3277139)))) (node (node (node (lf 4630814725) (lf 1335392) (lf 4630814725) (lf 4630814725)) (node (lf 1053944578863022218) (lf 9150404810258172526636) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 102158438020456222141603906) (lf 118760074952742) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 17249018073) (lf 6789167512429386874900) (lf 17249018073) (lf 17249018073))) (node (node (lf 1140973577) (lf 1116971880478834704) (lf 1140973577) (lf 1140973577)) (node (lf 837769598262853778) (lf 136351656640566) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 53332555816989) (lf 122610043633734) (lf 53332555816989) (lf 53332555816989)) (node (lf 2105567) (lf 990889780730806308) (lf 2105567) (lf 2105567))) (node (node (lf 6107389979) (lf 1135012667535654936) (lf 6107389979) (lf 6107389979)) (node (lf 139100906021021) (lf 963875880890449984) (lf 139100906021021) (lf 139100906021021)) (node (lf 7986798631) (lf 7674512142180183867400) (lf 7986798631) (lf 7986798631)) (node (lf 3211559) (lf 8117504234619358806058) (lf 3211559) (lf 3211559))) (node (node (lf 4362346521) (lf 864783491727212584) (lf 4362346521) (lf 4362346521)) (node (lf 180325276237892) (lf 107764957872140) (lf 180325276237892) (lf 180325276237892)) (node (lf 7852679251) (lf 118757188075532) (lf 7852679251) (lf 7852679251)) (node (lf 3408225) (lf 972891881875308612) (lf 3408225) (lf 3408225)))) (node (node (node (lf 11208351879) (lf 138549404860512) (lf 11208351879) (lf 11208351879)) (node (lf 7315365933) (lf 1135001672419541036) (lf 7315365933) (lf 7315365933)) (node (lf 64327135158341) (lf 936846585403932722) (lf 64327135158341) (lf 64327135158341)) (node (lf 16846250203) (lf 8117396136133673811988) (lf 16846250203) (lf 16846250203))) (node (node (lf 3422724115) (lf 11274616856) (lf 3422724115) (lf 3422724115)) (node (lf 35737953558569) (lf 13825114190) (lf 35737953558569) (lf 35737953558569)) (node (lf 794719) (lf 118761215221840) (lf 794719) (lf 794719)) (node (lf 8658034785) (lf 1062952873400696868) (lf 8658034785) (lf 8658034785))) (node (node (lf 51131384569877) (lf 756690505747988508) (lf 51131384569877) (lf 51131384569877)) (node (lf 1564859) (lf 1135026961187029076) (lf 1564859) (lf 1564859)) (node (lf 136354878750888) (lf 7674593206973476683784) (lf 136354878750888) (lf 136354878750888)) (node (lf 3522875) (lf 9003074055346641010738) (lf 3522875) (lf 3522875))) (node (node (lf 10773348923201055662114) (lf 138549740404776) (lf 10773348923201055662114) (lf 10773348923201055662114)) (node (lf 8634058124478159274122) (lf 129749620613132) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 68727329415253) (lf 846770192460890124) (lf 68727329415253) (lf 68727329415253)) (node (lf 3506545) (lf 1062968272603676742) (lf 3506545) (lf 3506545)))) (node (node (node (lf 92368171745412) (lf 756683908678221840) (lf 92368171745412) (lf 92368171745412)) (node (lf 3154485289) (lf 688174) (lf 3154485289) (lf 3154485289)) (node (lf 119311441649815) (lf 1098983324787834936) (lf 119311441649815) (lf 119311441649815)) (node (lf 139105067245789) (lf 7674737328758622568468) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 46731190542357) (lf 94565516541976) (lf 46731190542357) (lf 46731190542357)) (node (lf 136902151184553) (lf 917600) (lf 136902151184553) (lf 136902151184553)) (node (lf 942183) (lf 120960775348316) (lf 942183) (lf 942183)) (node (lf 3211529) (lf 129756868476964) (lf 3211529) (lf 3211529))) (node (node (lf 990895282853224596) (lf 105563585773596) (lf 990895282853224596) (lf 990895282853224596)) (node (lf 1597507) (lf 74773166129160) (lf 1597507) (lf 1597507)) (node (lf 16040943787) (lf 8707691939896383438856) (lf 16040943787) (lf 16040943787)) (node (lf 3375433) (lf 972886383511781432) (lf 3375433) (lf 3375433))) (node (node (lf 1035927981128999074) (lf 927833889731887144) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 44535523139655) (lf 118760074805268) (lf 44535523139655) (lf 44535523139655)) (node (lf 8121147479) (lf 945859281344233484) (lf 8121147479) (lf 8121147479)) (node (lf 3506557) (lf 1098999269853921372) (lf 3506557) (lf 3506557)))))))
set_option maxRecDepth 524288 in
private def p28174 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x11ce271847288eb138c23a440589ca1012201c4e508050f261c283c8879b0e141e643c7870a0f1a222c3870889439626f84f089db137c27644ef89be13ba869c1c721a50c661af831887370e241cd420383ae080a85bc1d9216d42be1af90aea16b0e3c85a4ee78a663b9a83fc1c520fd42562b99094a0eb176483a50498702412282bc52720ad411e0ed9046a1c714cc811441d89d6107211bc1d9046d08ee0ec823a8473076411c44af89ce12ba1efc38d07bd405e0ed9016882f13ac20b441589d6105220dc4eb08350b561b082d485b30d8416c42db86c20b6a227c38f089d0c7e1af831e840b075c102423d83b208f215fc1db057d0b0e0ed82c288af0e3c22b4451871e11421d9c38b07651236274848c891713a4245448989d21222169c36105a50b5e1b082d6a0330d7c80c42c783b60b1a160c1db05810b160ed82c4847f076411f43b187160ec21d6c38b07590ebe1c583ae88ab0e3c22a448589d21212243c4e9090d0dde1ae837686f30d741bc437586ba0dd225bc4e7096d12ce27384b28963139c25844b589ce12d21dac38b076942ce1c790b2868b072c1a2504189d24102831c1db20c541561b09054a1c314c42f840a989be0d5c09d903f0152033a86fc12d21bb1f0438ec7ef0e39436e28885f0a1b305140bb50d78ee21f9286ac7170fc90ed603385530769434e26f86e709e14346868846308be39e2868ce9108d63f12229c38f08a5433e0dc8325219b04ec0b24fc788c63f1a865c0b303614326297855ea18f1b7c26490bf218b06ec3e481650e531da439450c3827e194421e84a08633196418c44f589be13d21cdc043073543063e087ed8fde1fb285fc4df037613242784d859b0a42fc0af81611a2d42fe6a2815b1a5942f62a4855a9b0b34e468f815d1b093fee74d8fd108c23fea85dc6bb0d861a72229c5d908a542e60a1817688a703d42294dff9bfe36dc2308df8a16f0e342c2851e86370d7c18d50b581d6115203cc01b00f1080e02d8202a167139c274844e8aa315442a686d28567075415950b1871e03ac22950af8cb20c6a856c38f08a51c063dd8700a157010403f50a98716151c1d841ff83ae15240ff433f83920cfc26c90a6863b0d7c18e50a7828a05ea852c1c901a9428e1ae81cb06e9428612f82451bc908ae0e980890455427e0e98089045d42763a28702a137426c84e8ab505de2afa84ec2e105d22b6a84dc92312220b8c48a509986be172c2e7831ea12f00e4849509583a6023c11750938a4a0e5a3b8c7bb0ee11c5e3dd8716a1230bc42f2508f8a6a1a5c2f8508d8d3217ca845c38102ba412483087730e331d8438c50898a1e144433250878a0e142433250858a5e15248374345868a420e375837aa1031b6c1b6507f89be1b8c21984f2a0fb07341bd507b8112416a3bbc5230eed3b9e2978ee6a0f341bc37486d2a0ef18c432086d28ea3023c11640d98fea1d42069c0d90332034a7e9c0b701a13ba6774852b0a4e3f4a774cee70a463ba27fad0771f8214a47fa50778a4614947e1507581ea115a15dc02920360aec16b474d900a1d32839c19b035a03420b1c4df09e6058c838c7bf0e471ff4391506f8caa194c28f506d8afa16ca100c1d704010df61ae86ed05f60df2835c35d06f941a63b387c58f8e1f12833c3430d3d4196273835f0cc61b4a831c5d901ea0b0a0bfc1cd019d05f60be819502fd418623580df02091fde39986ff8fee1bfa379c5331ee614c42978f9d0de637c282fc7850e6941763378590a0b700b406180a0a0b3089c1375057839e00dc82b47d18ad61632189c31303611e163f487d08df3054c08446f39d96099c01b8f9f039e14840f283810a42142c28487310e721bcc37c87850ee20e5c824846508be39747cd8f9501d6115424d84a51f12022c2b583cca0af099c0f250558c2e048c16b50538f0a1fd43b55051818235ea827c15d0149413600c801100f5412e3c287f50e614126294803d08d60e5a823c5d70cc60b12822c46301c20412821c52b03c9410630b8123091140fe0dd819309e21cac40287bca07b041439b87158fae1c5281dc7850fea1c0a81cc62b0c6a1b4a81bc15d014d40d608b85ff026240ce31381118e3e1f1c3f9410b86b2045430082cd0c4e1d5c40287ea81070444009810a8103020c0078080a06315642c9c62f0c7e1b4a2c7c59309f2163a817c6a7020d403e2b585908f3f147c2d985cb0da51a9e07380e503611a9635286b90d4d1d0e0ed900e883313ac20c46fd8dfa1d0a3bdc7bb0ef51e363fa87848eeb1bcc3ba47458fea1d12002c005000215b411647778ce2164237bc6f70f3d1bd637a87768ea71e243f4879c8e7f1cfc3fb87528e971e343a5502d8b2240ae3c287f50f9d40a63fb873ea04f14c42998ee88f1b1be43c650258e7e1fdc3a3473d8fea1cf2811c38907354086075810e8e1f1f74387501f839205e280ec11d024200a280dc11f023600a21bdc35d06f5406619b81cb06f5405e07482c28bf301d403b80288be717e428485f2a02b096c12c82431bc9404e77f82611ba540467b984591f29403e07485cf058540360cb819f02f5402e0cc81a102f507860e781e0a013075c28882b90409401e36086b9028a0c6a802c05f00c606c2801d003200a00b40188db2a00b400c69980371a2d400e017803500763462800c1c706d9) (ReplayFast.packedGroup 6 0x4400c807ea2b71b7c849c1c12125456626283cca2af0d7c0a281b0a2ab051c1eb84b4a2a301b48a84989847616bc4c451418af608ea2b1c347228115862b085050ac5454e29a85f0a29f01240fd50bfa17e05928a5c6c3208e0b5a8a1c04100f544fe08d82d28f2b1e543e1512981d20afa88fc1230915422e872908b0cf144563c887a5229e100a886c6d92219201e020880700f5440e1e89102a20f447c3c951038d721af425a90fd8342106285fc7270eb91ca639486789f67068425a4b09822a04b2582c3e3096d2c062a9806707652b963868772826b04d45824adb9bd209647614acb8a62408a55fc35f22852a1e020907b005128d67d98e6f08d63e9a4eed08b21c904d687e81349313161420c49238cae440a456c1bb01fe452c85f4135826a4452301c0e9021904d63018989115a072409a90a5034205dc069892301f2402c25c806920fa0dd458086d505ba07048a584f2931322b4301898921062b6c4ee8a3505362c124eec603228226264c48b08856f08c415b49899312441c5828acb160244ac86e88ad026a034c30181cd06ea2a1c58282dd0516277417c8923157e0454572511b8f521f0288cc7270ecd43ae3d287bd09e90ade15b8028a10b05040a185f895e704ec8944ae580d204c2200c141028600a209acb01026a07044914135960a2b2c45681351312072458086e3068a2c2484284f30f861f5c88d8603115a10dc57285a716021b8c89f85ba826b2b2c456843715ca04d40588a86826b22b4580860321062c248959119146a1ef43c8843715ca169c875840308022bcc1ce83c50c0607341bd86b90d76454c09a9155150d44a61959128a2ab2c0426f835b0df6044c57dc499091504d609a813d15f5454e30183f104e9454608a8130a1070734841514f8d6211d28a6c4f52297437409951498e1a1f528a3c60f0da545162d68400a287197418d85d38ba61b4a8a0c5a104e944fe2c48274a27b00e4052513b80ba01ea89cc6610639421630184b9097a42140bd51378de21cc40f251358b9217d2899c7c122631e041e0512f836e44ac2d5c32b0b5544ae26586d909e522b689588aca25b2b6c45682a5160944ae5828291150d44a6326830ca24f2b942108b00a24b15ec11c47638cf61f343b151238f061f0a890c7970d6d447e3d4847495f712d457d4603960a2b2c3018341223544763e284eca12713d486e8130a0ff1b8c849907e8c072c14301911b946a44661428a86a1d30db48748130a22f406c16c46038c060d0c88acacb160943d63b387c509e9201605884028c072c244c48b010c0628d44028b04a1e7198c25b4805885a0c84400c4cb0b161b640dd90f309e5180e4008b048b57193409d835709961b640dd84df0f7a1efc3ad87230f9a0c34185816502ce19ec33c8805011215b42e080df0b1a1f3c3a280d90a0608b415986030b561cba400c98916122c044008acb95b60a3c543480189961b640dd8801115a073488a90f49003132c36c8acb20fd1ca63948800a22b107c06a80b708462b92889c13f0ca20c326f1cde304ce3d12888c2b705a5443e11f826ea21b424c279510b8a920802884c5470829441e0da89228e371c6c09551058b120fea881c3d109694406133905721ff417c2c850efa1de1002878c1c921e143f62168b00a1f7054433184b4a1f303fc0b250f78d96122a87acacb09e543ce3df87c30f9a1f5c33d86ad0b7543c605b80d4a1df0f141fc50eda0d213ca875c5a7073e100a38dc7230e3543a638f8766a1cf0e7c1e04acb8f7e1f343de875b06420cd4565813b0c9a0c3433d90c3844e162413750a18dee1dba849c67b21171f343df5085828e2bea840c1cb20d541ee02b80590361418680d82d6a0bb064c35b50438db240fe26590e48ebf1d7c3e4503781ea17641625001801e201e00d810e900b19e4291867a85770d8415d480389be40fa0b1c1bb02c51ff612e90a089e31b7c27847fb806a40da3fac52320b9042e174810a8fdf138486147e983ae42123f1c35521011f761c090928fb700f484547518ae61d423e3c25520f51eee01d90428f5f00f483042b183aa0ac20eec1cf03b908be0e9822e845b074c11643cf870a0f3a279c4df09e50b361ac82cc83f707440fd41f783a207da0fcc1d103f107d60e881f487970e141e5427d86b609f20f1c1cf03c5077e0e781de83cb073c0f242b583aa0ad23b4c35520010db61aa836c872f0e041cb4443870e110a1d4c383075110fe1c3843e888f0e1c2234441870e1102251c4e10945100627284008e571da4395475f8ed21d7a0c9c7c703251c9e3e387268f2f1f1c3cb47618f8e1eba388c7c70e211c7e3e3871e801b1d84006473b8ec21cea386c7610e191ede3dd87b68f331eec3cc470b8f761c2a3ebc7dd0fb51e563ee87948f071f743c147a38fde1e8a3d4c7ef0f511e063f787808f9b1ff43fd47ad8ffa1eb2397c8050e5d1bee40286fa8f5720143d547a5900a1e923c8c8050f211d6e402875a8eaf20143ab47cb8fae1f8a3dac7d70f691d663eb87588f671fa43d947898fd21e223a7c7e90e9d1c1e3f487068a071fd428146f18fea1bc23cdc7f50f351ade40386b68e5f200c35b45038f96140a396c7cd0a05064e39681928e571cbc0c946fb8e56064a006c6fb00191bc6378800c86170d5c185430d86ae0c32250c4e10941)) (q (ReplayFast.packedGroup 6 0x1cec38b82ae8e5b2e040e8835f0e590abe06f8381170247fc1658bb9240a1ebc8f78309055e2eca8f7c381170207441af8a7903da1bc404291ee855f2e040e8835f06ba0abc1928a7b0e5b07bc0f6872d0de21594042823e8f5f0d841ae87af17c230fc5e8520586be0d745128a27064a259a5eec241049609945d98c0f17b9480e8db81e48b2315b42c84c478a6a311a8ffc35f06c20d745598ab5064a25ea8fec547238147ee0fb84ff05650e1e1c38baca3cb0cac5614b79a3f61f92586c73d03f10e1e15583870a5a14ac8ec4387a3fa2efc8f28ba923622f3423080e116f200fc2df91ff03c60e1c39c87370e2e1f2c0818b0d0bc948062b6858ca3ff08245c04b0d86c20d7417482ef161947f62518be0a3f71dc482451f7a36e07821c3c38703c540d6297855889470d7c1b091a6870f16fc23180e1070e2e040e883530e621ce439b879b0e2e1f2c2218445208a040c2f285e70bfe045c32584c5027a06d436b8627206a1fcc024876103261bc404684a2a3d701240948072a3cb0d7c1b09128a39711841cb51b7a36e1ce2650c26703c11fd62b687f498df022c24e83cc983300841634bf383be2f9682f858c974b2efc1268c4c971343540f04b7d96fa00cc0168bbe96fb2e2c01c8b7c85330a0c14c8a9c970f1c0c3c683ca97070a44152890497032e1c1b08549040a003c5c090e3170630525c0cb8706c22e04295852d0a92081400790e3183232ba5c0c361170e07fc11091eb1702081c5c481e2970300ec5f28b80971332845c3836103fe087c1108bf3174a2e225f9c7390e0232848f58b8706c21524102804703fe081c8e58be518de47dc1dc8bf3025247928fbcb8723d6328439c870118de0d840ff8be50a920814023800f040e438c5f6812900e603045df51f381c2040a637c36103fe1524102800f043e31fc2988c6f204631aa650d1eb06c22e1c0ff820723ee2f940f191eb23ee1ce43b891f3194147e60079022a3e72e1c8e5904907722fca650d1f3194247de8f58b8706c21524102800f03fe081c1108b810076078c39c87712092438c5c551f5883a10e2650c7390e1600c45c38ca1177e03048f480a0a3e72e1c1b08549040a003c87151f186c223bc1708a10a3df0d7c8f351eba3d62e1a8f6c639093147ae1b08549040a006c007810ca38f145c11f4ca18482090c8e38c4c983314c48f18ca0974b0d841ae8b9723d62e925c1c36103fe08848e58c1907722e0a8f5c639213547a6044808b189a475464a51e784ea09b42bd823ea3cb01cc1dc80c11785478e31c855898df0d840ff821f04422e248e583b918dd478617482ef1471471e1af83610472471c11b51df82ea0422088c1110259477629a86950bdd476e3e585e4a317462c4e551d986be0d8465791a718b5475e04480a0a3ab0d7c8e9c585012e08fa8e8c57307952f96018802f17c9473e378873103c5473627280b10325472e1b091c98aa6019c10251c78a1e471600c820488571cc439c87350f1a1c2c3c283cb014210ac2c651c3811646d28e0c477237f01741d951bd811e15cc1e651bb811602928dcc477092146de3b88396a36b1ce438580a4a36717342f751b186be0d848d7c0f50bb20b1a8d6c04521c546ae0ee90d5a3260282848ca4d05c228fa607c35f22491f8617182e1181d1d562e080df21aa0acc3aa80d90e2e1f848488102a1ab0b941738c0f820643542f24b87970e303a8d4cad9051a2a128d3c5cf058146961928acca347022405251a1804204328cfc3090ada427a8c9c7070e692b2e0228aca987f18f41814b87970e30fc1b0835d0c8a0c0a2fac5310be946460208bb0a0e71a542f94c478b9a1a542fb4c4382ee056c61ec97f12fa0c9c4c54c398d360d3261ac61b060530ce23b90b0986311dc5f4c54707652e1e619836106ba426c5c38639187d2ec6075810c923b247425e8924970f2e1c015803f21c630d25c3cc33188e0d841ae909b170e2fa48c8919318621704295861b040e078c39b87cb0bca2ec48c78041186a043422f80eb18792ec61129190970f0d841ae909b2322464c61885c10a56186c103803b03c61cdc3e585e508d611a461a8c43231e2e1c5d883ed025230e483980c310cd464e8c8820706be0d841ae82c120c644a42e78c3d17d2311c231803b0a56078c39b87cb2326186c181909b186546760f285e523331f2c39b519186c246441ae8ab52332272a8cdc045204546661438a76a3230d841ae83012321465e29c839aa32b17042f2519386be0d8416085bd0b9e1794623519186ba462c619518f8a660e6a8c6c5cd2169462e8c582df05ca24528c5c8df05c2273a8c4c3570c9a1cba8c3c44b0919174e2eb85d2a30b193433d5183807607728c0c199083145fe0cf84b6a28b02c48a2517d839205ea8bdc1510cc612ca845c6d9211545e605980b500510c2e09d864d061545de30a82daa2eb0d041bd5173838a10bc27a5171839a45be17f9168a2db045c2ff8472a2d7109c47b51698dda41aa358c7c10f861fb43eb86270d6216ea8b3c4c509862d8a4ccc42d084226628afc2e922bd459617481150c020b328b1c26104b63722534cdf504b23b324b9c15f02c236fa4b6c96d14d212fc4b9496d897a132c4b65013a026096c12c8e24a2c3048c24648d9897a2362098c1c10261457e08a915a81e703cc07781b0a2bb) (ReplayFast.packedGroup 6 0x1f142768a489123097c51986bd04be224433885610c8a3c024dcc6c50d7a1a7c77092bf13713b5602e90a8937314cc76882dd25a6088c2ab8a331a9e1af42dc8ed713720dec0e6843908162b961dc8ed2937316e42db89b9149e29bc3b481c721e926e62dc8ed71a9e00cc283850513722b9414792c111052b963378edd149a0f8c2f08dcb15ca3b524dcc0c11b9522464dc8891054241f452752d38d7a4b4c4db92d914960dec0e688ff111a01ac0408d4ea5b30a1c50e52d38d7a4b541bd81cd1b9602049698d4ea5ab289c15089ae912326e41518890a59f3b7c29892cf257e3b341b286bd06ee289a967d2bf14663b7c36286bd0d3e4b3c1118d5925aa289c96bc28f054a141c28285b31106288405b8331019e07244b252d58d7a0dec0e68dd725a7030444252d18f861f5c2dd52cf8ac2191477f52cd95b204d41778920a5970a3450e52c9832a068406752c781da0b0a962c1c902ed4b0e02e83b0a58310dc2d9529188164a4295fd2bf04be09746eb52bf9b96098476f52b78a0e141495b52bd820a002c05252bb8392033a95cc0df22d94ade100801904752fce2938bf297c3171c5f0514d8382453215dc51b057509460448250a39700f48e551eb842647aa908c037242113c636b84f0a41f00b49075151837a454294ac5432529328601b8ca0a56300ec0f147bb839e1eea8cfc039072d403e292900e84a7094c8cf5167897e459a946c2552561499e08f928ca36f10dc9335187807e46da8aac60f230d0c2e195830aa257135c8aa5097837644aa491c4d512451d461c0909683a7074c3a847698dce1da295ac19503420352959c34b06a2051418f51ff8a5a119c8ff52b1811215b411652af87aa02e420b52ad8082043288fc617223d4aae2a185450da54aa60e792a78de21cc40ee507f899641fa8bac1cb22e94a960a384b2a54701c41728130a543144c2858558a533196c94c529f80ca0eba94ed29d077a0eec7dc529d9b1e0edc6c4529b833e065c0bc5299828e112426b84b2917722ec94c842508622d4a94cc8bb1172108c46352978afa0f7a94ac5750a5e147a45dc42f085a108445d529389ae1152948c54b07614a3e03081b0a51b07f416c528ba516031c0628d2aa517367c0608e16a51304340bc5287839202d40d8528581be40f2941c5d305894a0627580b7036149fe0dc81c3037e218293ec7b30f3949ee4bf8ad124f303fc48a52778686420a93ac5af0a3d49ce3628418a4e30ff421c526f8d7a1b1434e526d886e49ae05b9269839a0352933c1c91fa549960e58378a2db170415950eb8dbe0704875916ca4c7173c2f8503d807640f40f148d991b22672930c30f05ad487624e921d18dd1dee3bd8738a4bf1174678525d88422bfa92dc4630bc946668cc81e296e705d404149ab96e626aa128c25102c202925b9cb73097e2dd292cc0e9020d495e0ba84e7246544868908402a16713a427390b2a45b010410e922ca4ab01748555253808a494629b9022a49f31141da8cc2a49b1164925d1f7194949262bd85a2a48f00dc0f2524581d20b128f7c5cf23dd490e00880210df149060e086df21ca48fe8608626809f013c378523d8b82179a91dc11703821b6486f90e4a47315ac3ce86f70f121dbc1e680010fb942ce22890b30026142481147f584aa1fd24cfc4e7133e2d7c25f8b62a46f139c2759235812e16141ef52338d32136a081c1030ee547de274849092a313a42739074929b00fc8fb48d391a625444a484cb1299254625f84c512a148c616c82c095cb1f74572920aa45f060c27a522d80b601fa915c27703f148a627484e72449489e2e690b2a44b03ac2285075871e41d2911c05d075d48863b2899b8fda189a46cc99f097a266a278c4df098e178427890c10c45234e46988d911a9487e02a81f88f77099c3dd521d8a02111290dd0570857022c2b5842aa423098c90852198f1e1cec0f082070ab9485e39d9056a42b098c0f252138cae12ba908c15b207a0792907c0c3014d48361fe91cea417022c0505209828e12da8fdc4990c1612428f7c30f0589473e045856b0795427e2b68255213d040e38c8102a2c3185c8b0502d811615ac81683caa36f00dc0188d2097c3038c15a84ff03c92f5e8508396979b08240f04bc783c607ec399d0290e652f0e1af835d02ea47ba5dbc4a521692ece39c8771175b00fc296839697532e0413b8c54845308a45df473f8a5617040f182b309ff036439842af855e1cc40f184fb09ee0acc39f81f6855f1cf406c91fa84530abc5d68387170200fc2968bb71752037c1148bb3178e2ee4165820b03c61cc439e80d9056613fc2de85c703f62f34023805517862f441af8477076642b42878021047d2f1e8db846708d62f5c5e88bc717c146de296803f170246dc10481e28453037c1148b8106be0d8455b8ac5239e29fa114c0df0a5a00fc230846708d62f345eb8bd117c217341148bb9178f18f4846422997020b2c10581e30e621cf406c878d05660ac428084ff03ee07ec114804700aa2f0c23b83af089e0ff424d84a5079e2f1a8e7c2290a5a00fc1c081d103d207b48e751cd81c64732903c52d007e0792901c52d23ff00fc90151ef8d320d328e6c5c708890abe1578bba97bb473435b47af8a6a17da157cbad070e066c0d18bbf176e2ea40bb803f0a5a2f740f287310e72))) (q (q (ReplayFast.packedGroup 6 0x78439887350f1a1d3c13e888307fa1024447816b239e34bc1128da303ce1ef43a6849910e202bc15348719dce36620b5c88f08121af4697837720d6368c19081b303961efc1fc8723097212646b3886310e205ac69581290de5359e7738d2a9a5f16dc2dc8eee910710e413ec521040e14cc8c381e10e6a1d3c398878d0e8a1f142db85b90aae1af498383630a0e169495b83fd111e220c8e78eef044a41ac0f381b31a5e0a9c44584f50f7a1d34057c1e10e721c2c7ef80a1015e09f2697c5b905223b9c9468d671b2a0f5411d48839a4e38141dc8e0d1c211f162ab85330d7a4c1c2d287c504460884441841f087210244478da30dba4b42441c6cb0d7a41ac0cb82d9209a141c441888f0476221c7eb8f911e323d0417492ec9107376c70d93051bca09dc21888828f8b155c29986bd260e1694697841f0872102444786dd0b761f7c3e28eef1b471b7420f906b22e606cc1fc888b097213ba697c5331a5e368c7ebc0c51c2b10b44454da38a0e14146d18fc107723f5c2d98e0d881e0fda697cd2f1c1a0ef470d843908160ee470a530785322222981c03f03c52c365868730a5e3006c03d4eef85ba0be477752e591de457c50d5173852245cc50d52db885a10c444540058ada16343e787d50e8a1cec00281e0a43f04643d250278a82487a099c36f026607348138437256f141c28285b2a1df1f143cb84ed09ea12e40c290ee8267029c4db820902664b5451945df8bbe140a4dbc29325aa26da930c6e325a213d2825c2e125b53f7e01b8ecd23ad3f3601b80011d9b464c0f04dad9b5a3f341dc8fde943b19142b04181a0960f320b4c169030205aa099c25b202a096495b8dda825f04cc0c1812e93e706240b249bf84b60964701487988d6480a1b7c27f10f226dc44682891439029e35e86cb014e0dbc4f992f1137e4b948358a1f032e375c766926105b2155c98152618a0e1414365805b047249841025305a09a08ea981d301053a4bd2972c36f0a0e141498192c10a66375c28392e4a6070a641b752e58476025c1fb4dc3829217e24dfd2f113e60dbc35e92e51bae3b3495b8dc3041e26fa752c6e11d494c0609a886705d22282766d1631d9926fe4df89daa5f312e41fd52f5826a2af4174892085330a6414d829d050a225a979d2f305360a1453d4d498436083c6a449f386de4bc411189f29baf4bd46eb50278a0e141481380d4a1d3251c1cf89429d4b06fc8744dc39d4a09846e1427f84fe0a74142829710f54bc6283850525e24be297fc4d50d390a4e14989bf85360a1414b89be93e715843229012938f054418f4293852627cc14089c6a5fb019c10052fb965e10845a252f9a2a20dba97bcd5504223a8a8a8ceb1153940ce300903322a13ac614e82851125375e75882471bad4bd613082491b893be6910836c913b3be41308dd089e32ce487a8b60852b24ec778894e85071804278427f8506220413f889c85070a0c14a89c6953b2a7445552f395b20a045424a9d85062a1214cc299116e0a0444e4293852609fc54e52e5943e020288ec1c722394b6e0df911d884229d24dacdd10182354a4d8c6df11b7070427a436f94661af41b788db25aa155c86992e491b7287c538487990f20a2c151888286df4bcc16e836f00d2088c2b082fb0c8a3bfc2dc85b7136223bc14588da936326c41458a111ab2286a4d8c9b1136a356608a90928e0f26bc1458a0e86df029c979836f05ba447417c82ff0e0e04d436e8d590b723bbe44386010c4e1fcc38f8a73052245444774a7390c6222c0e08a729dcf0a4403688ee9ab33b9c6ac83bd07723be4777840b087144761b785610c8a1c1c29985070a0a4b6c9758eff223a16e46a99025881616ca0fcd02503f121e643c829113594476036911ca5e72224283850525aa088c978d2c101a54bbe431829111dd221e5088291110d4bb613b88eea26344c43c952eb9aaa3b941dc8eeca5cb3b342dc92e51d911e961cf90e708ea1e943bf52e988164b9e03390a8a5cb141c28285b3086e2222971c2e311e54b868739123a24613d296fc6df14e54b760df8a74a5b7218c15188daa5af437c27a52cf873e11d288ec07110f143d60e38a74a1a704d451382ef11e11c1e3839069834e033a813c0b70b653bc686990690ed129d637390f50ed1287e0e6906a911f223c1488a1e94e3283c1488884949f10dc06b49b9a1d628b2444c9b905220a3c44449b994260a9444140a7a57e4b3c51986bd014e0ddc36289b90a621a7c5388a4f051e2882539d23f09e929c629885b90a0e14143388ecf1df60d9453892c1111129c61488a129373029c4dc855709323b6a4dcc6bd06ee4b52053c531014d2246385920a8e0f141c28286d125924a042d9463d8e0e1d021b3c63d0931029e16e86c50d7a1a7c4dc825f1122029c539866d0cea19c481382230aae356c53883bd0c521fcc88e8a6a814f1b1435e869f1372224412f82dd0b7216dc05382ff06f60be40d981cd06ce29d45378a411dbb028c27a43678ce23bec81382231ab610e420583b91de1029e36286bd0d3e26e41b38671014d266e3008626814f097c51b40a38f8218044cd4001814e000405143678b6e16e4448825f05ba155c76e8a4f14ea0d9c31487f30f8a13d45374edd9122088c2ab85b90b6e097c16e867525ae3b72969c0e10de13b7652686290fe6) (ReplayFast.packedGroup 6 0x4d043b2871d1c1a04ba752d34322c5263e966932f15b2263c99f890a931f2b640348ea5022604544c7826f04ea0d34187821c90274c7c98d90c52642426c40982dd026a458c58f897f20c209d4190833d158604ec8638ad0a0c3458c98580770d9609d41a6826f04620c3c8305343864209d2862d0c5263d087616b821d05b54536049932ca18b4c6c09a916300d22c7c13a83210dba4314216927b2299431621690c497bb06d41ad813b0c9a18042728bdca247448c1e053418dc20db299fc8d7153a254a590c08301ed2a9e1478aa695630a3c5584b1f8f262b5a4c7cb151642263c54e8b1ea67b02dc20b533b8dbe1b845a24ef98dc23be2990d32102694ce602580491e294cde2ff860116354cd60e381bb03822342999cfcb1b560ee47ee4f4382ba3f3278ecf4304ee3c72998d09b0de54cbe4c38ad906622c1a996c57f047d4a7694e8d9f1f7e0ee47ea532b82523a2a994c53125b94c9e29992dca64b152c1d65069832e41a298fd31f12294c8e0dc81bf11ae0a3c466532185de4c7e490931d851e240a98dc0d3086e48ba485c94f12720a3c4854629a3c218a2409c83b026a0bbc40940d7832e035a98cc26f04ea0cec11f5315927206d44c8530b83b209ba967c52f25b948be36886c50d9e1af495592dd0a0e16ca3d4c6d10d8a1b3c35e93148f272bfc3c8c28f1505100e2ff839f08061e4c3c887a90f7a48bc96743138da21b3c98592890625018603083b0a62f024c0d853158aa20812984c2e926110b360cb82cc93e70bbc4f94eb189923ac2989d03705ad4c463f5899aa61f375c051530d85d229da985c57f04714c2636b81b501fe17840885163814e4b72534d16314d14c1612b825d1b91431e07f90c6852f0ba414b523f9dce17fc91f52ed9dea082478b47978d2e17da3b3c7970ecd357e6af82171d414886210839f244213d296cc5430ab948863ca8804a1bb00741d84da3816210846d150c183ae0892777c2171ac1286e28885170b6527ce2ff81bf0dc20cc491087e2825b03fc0df8331099a1f8c3b287670e3a1c9c0964111822a180408846fb82761bea3f9c967064a289208fc2d705aa047c1004623829a08ea06bc1a701ad0b360d380d4852f070477390c1052d028e0518a32852f1b7c4cd427b832a0dea051c8f101460e9a0c9d0dd21c9028e0518a1b22e20a5a098c1c9016e10dc06a40a3874e4b64051813514621b7435e9019068a169426f81c1085a13d43de8a23146e3bbc51240a3826a4b640518a30815315d42d140a38dba1af450d81cd06f6287c16e84df0382259c05183391446283c5128359022a1804098813b00d202a425c89f324de177431187f30fd6064c3ab827b0599028e4b38a3703821b742658a2301464392972c1d703b60b524f9c5a525c918968608624825b27cc09652e58b12221a85fc30b065604ec85f52dd8a86156296cca1b0d7a0a5c96983a692cb0a3c4b252d5942e0a3c52243a7874e289a969c2f9143d49d62d8927489df132407f84ef1d0343740954d439cf23a041dc8d42824312242428121076147861c7838b090942468f09090a597076c1c785d90a3d1946328813f09414ade29381e0884b10940568da294db29b44784629a03a122a312c6290d521892951c4d509690626245818909094a26048823aa30b39e41db8e80a2e712dc0cf848ca2bf0454951510781fe25d2876c1c1022a3ac286fc0b11b4704646d149dd93ba4612862c2ef25b9368e1cf86051b45405611d8091019d3f5e36c90929dbb06ec76e4f918472375e80a8dd69e83051c26b84b4822304443114f19861e08e2777c60123113b9e36f84f4905b20b409a4eb1a1be13ba708c0c11159048e09182da88e704642394e0d930e03fc5754a6d92ce03fc5154a3b94da0ba451d4de5a18a13ca50dceb114e11c1e4bd80ff156d0a5e3838297050a26ea38fc13522b62bfa14ec71f053a0a4450d471f91360a144454131822a1b74098871f0fe6266a6edc6d9098e43926d1d1070805359e12b825d1ba534be0e49280953b132c1988ef094e7109c525c1c124c1062608e8454828700840a1928882c706240b147698dce43b43b440a78a5e029a4dbc6e309e91d3614c8889111a4b2c5254281936e0a4c96a92d9149504ce47a88ef051e23fa057c0af050a0a6c48240af92760a0448640a7814e04cc111874c814f1af40578a1f25e6029a526c423165928fe30082e90c4d223e0e08887885a4982053c0a71465220e07881b0814f1d340998223014d21c6371842d2125218e08a86e3212520b68af8a22814f04cc2ab80a6874f0a3c50740a78d7a02bc50f81330e9a01dc05382210a6201a410386cb074e0a3c50d86e5051e088403486cb085a434c41689012126044c08a82d9147d20b60e3842d0dca1b1435e85a509ea29d43e087c306421fb43eb869f0c5216ec3388a20874f073c286850b0a4220b447a8a49149a0704371842d22be13d451c87c105b21c743c081130246406c09583c1148e021401d92b1074e43ac96987308e9b141c3a68505258202ba3e2c28f14351d3606980ae82d715041d440af814e04cc0578a9d02d509f609182d882d728cc057ceb10d7a4c1c36585570f8a16e42db80af00d2088c110906b032e0b6444788870c024b94148886305d229ca057c7c50aae14cc35e930706c6081c29085a5230e)) (q (ReplayFast.packedGroup 6 0x151c8df820708ee078467c87390e161dc43cc80a1072e10d404584590b72335c68883eb1a294d962e38446a6c70ef49b0d1ad19610ace2e382b2a5c71364971535f8dd60dda115c25d061209dc115535d88b2480a9adc56b07992f362968bcca2370224311827709f208b223ac9b7223611d29acc6e309e51da60e38768a6af0d8430686d2a00b4014102535590fa01b446f535380e201bc43353518c26122a9a7c50f0a0e157a8cec52b23394d362f08134a69717542e886d2a693183c36985d509194d1e2e585c90da531e631d908c98ef31e463b81b08c131824303851e8f9b165c3e653459f2a3e7c22f8f72a687482c81d91cea6831bb450f533f80e221c2241c48300ca0eca99dc60b09154cd6287851708aa006c1d8532f8af20f7a995c3ad264a4c8e2a786d29f0b4aac2ac4dafa6221582461c5490449226e7e7889b1b5d100e2018f849167230c4595321854a0a3c43d531ba326468a98ac5310ab214442fa5311844a4bf62a48558a1bb145486e52fb8a0a143c2d144258b4e1092971c3470b421a92969c34120f92f1e1708bc6a5a315dc2d147f7818209643fb8072a56f2bac56882a5114d4aa62a3855c8ab714bc287857720ee156a953c1cf041a01249534961843e28724acc217194125564aa8961051e2562936c54323c524ae17582df12552d2e37186d9169526464c88b47098a2d0a4f0cb6d16ea13144d348eb93c223aa8f5c02f23d515362bf854c9c37162470d4875837a21d2931c6dd267520162d688049943149c650427d8c2e09f22a9c55325f9455608e9154a257197c895523f80764aa290cc527243148e616682d89d0307047404edf8026006c03f425f84be3b7a6f1c5430a66157212fc25f1bc6372c1278dde9bc7099c6f1401d802a007403f51a98a8616ca8a2c54b081e4b0a7a2c05b23513896267876d8f661db2703c4631c0d374e0ae81050016027a5a2c03d007e38ba587c24d24052aa614382a115512abe6e98e2493cf045c58749e1968a0a1c1508aae91d745144f848e391d6238c14788dc937b27844de828f13cd3bfe37192d109e515362a685b29d6306ec07f8eb09bc709541348eaa9ba7378c75782551ba538967a28e25049a3bfa812c54b204947462328396a39b023c8e84a0388ca480a4e1c9c313da0a3c50147f78fee077272dce531cc6117c72d51a98a9a08027ccc483096d3dc67b8846b08c23e627b8cf7908c63dc28b9d2392399179e2df85e6a2cb150c8adc52f0ab945361458904968b2d141458a9aa28b282414789c49bc7093c6f150f9881e41b2865c26721fd373e6e683b91b9d36062ec8d80a18f022412691aaa0c314b43114e1b8a4a3ba244ec89d04b6386c12c889c9e5341847945091a12223d23cac79522892a660dc8a9892034244971890082230ba40884f29a66a4c5276fce031e52093476f4e93838e06fc40b4a4d9d26117c73d485ba5f610b4526481d903a12fc42d4fdf87a2105a311c24d1fbd0c6618c8623215d418699a81bf0372235281fc64b027a1314250475fa12e1d7c5794ef98a6a498a5c1c3b91c111b3e36886cf0afe08fc8a680910361200e1a182748eaf076413641fba06e4582098c05503f502ae35e9163015645d45c140ab8262458c12086bd0d9602ac5c182f906ee41ac19a83430366065c16b82ab10061d5c4ba8291130d1d5e09a8757160e2bfc5648841108a16ac219475785222a24463875714f1200e4398135114622bc454875786161d7c21946fb899a43e2219c6d7207d02ae0989163218e2e0c19a83430eae04d477c80ab157a0a4453b40ab886604541ac8987150a2b2458380ab02761b5c57f84cb100510ce17488c708661bea3abc867114222ac09a930110e61b74457889311464c443ab875b22ca09dc57946fb838a3b9c3de84df20c22af44c38a8515920d6408a80ab0df5431e8b192cf04e9431646388a890eb06fc0da8874a0c3071477387c10fda1b7c148899b14ed1f362ce851e8cef1f3433b4ef992060a444904edd8dbe48fa6c0c0f508a9100e6c083b91ef102c605884210dbe100a752c135114a0bbc4334b83918604c44594aad80c2123254cc60105c63be20b5c05502d5231e541829115fd22de831848c8dc31b8436e88b6916722cc44948c3a3520a941488a7a916722ac14788a491370ee47f04899918622cc44c486d90da226a461c8c305220a3459f486d90da0a9475248c395320a94556489b9136231a459c8b3051e230a436cb45051a2aba434c86d170621a414788649d4b0a4454d486d927621b4146890c9137226c14788b49b87065c16c4bdd9b3e4cac7c74a75915610bc57f49dd8d8a1b2c8b9498f806e4ada4a5cf8f10273dcc1db8f7e8e3f10b4211894082634b3c098429589962772098d31b22c61af4098907d039a4b4c19a826f10260b3420f829512421af450f82dd22c645d409a86dd123e233c76e8910852b07348b186bd20fa0cd41378813059a107c0898a1f05ba01a438f91630d7a41f419a826f039a204c166841f0226287c16e927722ea01a42d281350dba456c936898515062c0c5708abb17ba2b1a098d22f02620a52485c2310131204e36886cf265a45348654765829a370a14ad163263601a4365813510264b344c78ea50eca242c49d88d7052a4cd453a911d097e107c4a1894b256a248a3b2cad92646) (ReplayFast.packedGroup 6 0x107c155899c89074d1c2e685c903521222155c4a90056107c24185cd0d9647842d785b10556147a254c5310055120e36588b10912103c59342ab8d8a107c155819f07a23e6420b42ab802a1b4436584df083e122c244840f20462174218880d05564a0425483f4855714740158195124617da0a5c14b005100ae155848300562d8c1cd8cbd07762e62090c449024100ae2a3802a8243183c090402b80560aac24187a10762003c46084df09ca2d348118cef08be328a460c3b1001e0aac241843b204630041de8ca2805727749c188c108920e3c1558483083e00ac5b1902307a2005493a841496c7328c1db8cbc80574e0c1e888c1075627749c18449071e0aac24184e509c2107c5b19023002a00ac93a938b0a3e10642b281a1096a0fcc6678bd3184a34141e3826724312d8e20f88c10756277424082ab0906328c1de8b9916c610640cc80b709be15642ae916f10d92d8e35e92d925ba088c32348c1a7060aac1e888c116d2151c8df8b6296d34e0c1e888c10906151c5b448c189c6137c20f88c096d347e41d94b6399460ef45cc49dd89c6137c4ee8aee964f067c0d39273096d27769c182ab083e22c44ee86cb0d8a103c8bf848893bb107c9c189dd034e26724eec41f055622c49c184890d8610444cec3d1083110460d08411096d22c62438485034e1b2c20d476385d240ca1b6c76306d9215e88c836c88fb0f4c28f42ab89c2137c57b87f926f2120c27184df055611f41c788b110ae2dac42f939090af1fe49bc841f133a135442b499da37211f2458c4e309be107c20c8415034211dc4918b6a88fb0aac3fc93790906137c20f847d13ba0e2c4588419271a068442f8657096d22c69bc86c5096e107c3fc82ab08fa277442a848309be22c421884d51192217c5b448b1a6f21fe4155841f10aa137c26a8b7488fb107c42a84e309be13545b542ab89c6137c577937916c6107c24187f909be27741c582ab107e4e32155c48305561fe420f9379133a12e45b1867b13ba0e2c23e86c524122c9c25b84df086222c441f8b698296053c0ca838b1fa617e49544b278d8a061c26f885d164e269c93a8b69129d22c6362818709be203443b88b124ea21ac5b4c5db01fe42fa5b1c41f09064de43fc84df071e2c8c23b8449082a4cf493a880d08622172591c4e309be2bba460d33d118210c45b4499d89c6137c42a885708ee2bba42bc415082e1b147d94855895e12c436290fc8ff3139426f8ae08cf7054487942ab89ca137c5a684e309be2d6c33d82ab26f2120c26f841f10aa215c5b1938d0cae49d422484d5095d19ee27084df16b90aae27084df05562bda185c0b7118a10c45b642ab89ca137c570841f09064de49c784df055610541c5885527190aae36286cb083e120c9bc938f0d5e1aac26f885510ae2d8493a8431089222f42579209096e176c25c899d032a05441558b2306160cac3ad8fd30ff20e6c33d858907ed4e462249274a71f138c26f8b5aa17f0aac85f538d882a106423b83ab03424e2c25b49dd93ba10529c5c65b0cbe147a9c4c52b08b619cc2f35387a5f640d29c2c0b708354e0e27084df15ed4e0627084e309be2d9a9bfc4e509c6137c1e88b4ea6fb1cec650537ba5ba15642a3841aa6f3137c9bc84e115ed4de627284df07a22b829bbc015004a04229bac5450c1e147a9b9c04322754da66198511238133fe2328cfea6cf010489d52c382ba1e2c93ec7b509a149562bc851e985b1394270808f0ae60f3a241c5330905302e9b79369171d30061d692c3173211dc5ca477784ca1dda241c4830f412ede27284e118152e3e27084df26e52e1627084e30b7e10fa241c52f090632b45c287390f324d9c5e04b858a5e32b460b905717811be627084e30b7e116c37c927d087d1be627084df0cde116c26745218df20292241c50d0a161424290850509ba0ef41db8c2d170a2e6465e8b7b184a3b5402e803f17ea33bc2418b8f072e41242328c01216a33fc02080eb095200a405c81b102e640825c7c05d0a1a142c3b587730f1a1cec9b78ccf171e300402080eb07aa00a25c7c7bb17a52e162848505176e2e145c7803f17ea2e5423b83b32143006c8564bf589c2138c5fa4bb789c2138c92a8c1b007e2edc65c8bf588be16fc85087dc976f00fc2848521178a099c9039203085611942358cb519822edc5fa53738cde133a92ac505237e11dc9b98c2126ea11ac5fd92550aae12629bac03f0a0a46fc23b805d0fba1dcc39d8bcf19421eec10390ab17f54dce29084e109c6117c2df843f0dee1dbc1cb875126e300fc5d74c2d8a5e148428284e109c633146168ba31a0a46fc01f847719ee117c2df83972143428421f536f89ca13849b0c56b078d302e04583c88f434d8460587a1196200f41de83b7174e34246638547237e11dc67c846108821bdc3b783970a5a30ba3d0d361181613948c78ba7077600bc6638d090a66151c811800f07662f8c6178477018633e43d0844108ba34441f983e71a2a335c13393428f434d846058533185e2f8c3d0879d0e761e242ae82071942345495883f307d213e46888c6f19ad4d9e27284df26cd4db60ae84d08883138427180e108814dae1e493698f1a1ec29b1c0eb00514d869b19360a6cf16e40628434a6c74d9c9b18ba6a6cf2f8c0628c2f04b200fc29684e509be0edc6848cc724aa)))) (q (q (q (ReplayFast.packedGroup 6 0x3d1416c4a118aaa155c28f49b387ea4cbc1fd49298a2a14342ac48979202424204ec03703ca464c04e48959ee63e542308e5c912300dc133921a911324a47dc48838a563f32432c50f0a0e156242fc3610236220c3a3c60d05ad092636d86d705e907b62318c352339002612481ed001209ba157c4071da9092660a8bbf049203045c58747055e0d7c8e98c95001232ac5c08ca10e621cf43c69027239e32441fe8ed4849309243a3cb8104123052157cb8106c20d741578287051607a458a42af86be474c64a800919562efc2b581ed048209241488c150a4e2f946504249977e0d7c8e98c9503da09040048cab182a32840fbc03703eb224439c41ed801232ac0f68261177d07b60fb81ed18d647c40fa41f783da31ac0fa8361051e28f417088fe83eb2e041af836106ba284c51c8b27059608e411b8c5b0a2e30620f6c35f001232ac0f68bbf03ea0924143828f047209840fb424983ea00246558bbf04c22e040d6819b06c20d7451c81e9136609244448223019d09261ae8009195607b45df8261170207d41b08a3903d20d7c11c81f78aca2fcc60a41f5801232ac5df8261141d07b60048cab189a2c9c1248a0e801307dc0048c0f189a2c9c1228a0e801307dc1af8009164e15ec11f8bbf182a00dc0108b81041209040ee87310e721c2c42f8c5b03da490c0fa428d8042004408341f5982a00dc1af8b2723a646ec64a41ed86be2c9c8e98c9501160e141208321170207440cd836106ba2fb485c815b01be0274378828d03da2632004cc15048207dc1af84f7189a474c2bd8c95047e2efc1c2808b177e00dc0108b810412217c62d874703ba0abc39880090e7a07d242fc35f06c20afa3a3cbbf06be29e45c08209006e077415692a717161d1c05e904c8e8f1cd43a787390e160a9c192809c89ef0c84113826c83ef2e04640887b189a2c9c0fb8b8b0092084444b8241177e2df442f8c1483ef320443d8b27189a2e041b0835d03ee30541048243135a284c508822318d60b8447741f790f62c9c6268b8104822efc60a886523d200dc1048c95112a074c02a87470e8a324481487310a8e078427b852b206a07dc65791d90c760b2c6354897977e320443d8b27189a091c507487b84d6303a432d1d5182a2e9401b91e9170206b40cd8b270412225402a8c911daa21942038c6b1932035411180c510f522566268b81164e082442c4865a3aa2c9c1b08ed5080e32645a68897177e031444a82e110c9225e5c0836106ba2a3444b82cb018a0e1c62d4b4d9daa06b40cd8b4d080e03525a6c1ad1daa1b4421b8418964f2e0413b8c4c92030d8c48041c3837e070c4354b118b5a437a586c7cd0d3d2bee0d7819d15f5277631c848e876b0ed4615495189d213ac25443b5876a32a44a889dd24050ed61da8533040e15742a4820918892bee06a84eb11750ed61da8ba115f6463c6544afb97b600dc4ee852d03c21ce43b8839712a3254468991ed1a012546235845f180e48a467a43b597b60ed4689852b12a2334c10b8b11246e31641f08623018633924a8c3b51a2614ac5ed8217011600dc4ee81e10e721c2c241c0c101410ed65ed803713ba073c10b80c1076a330c1c185310906334c0458afb1952028458687030de225448cd8c06890748dc62c86230a5a149c65483e91a1d0ed610b8b0d006e277427484eb076a31142418cd3246e3164591c27710bd120e2418b1195f632a2241c08b070a13ac27483b5188a0e2c0608217161a00dc4ee81cf244e33d405087030e161d1437887392236038c4ac8c5918ce343c2bd85470b9e120a586c4e909d60124025924e95f713a427583b90952330a4eec25917b5179e22f919f21ae179a4cec52b2332179a4a8c0e101be319c4a88cf492533f8422f8fda9247038423185bf0889230601f803d1c5122c64588e4f08be3932458c46b08c23d6242fc08910b3216427c84f703f307e4116485983c2215439884fd0e8a08b242acb0d03c1213626581bb21151eb60cb906a8f4f182c24245c98f5a1e9a254c5470759053e26a8b508297053c0a5402b80561fe2208cc8d1906119c5f542aba716172425a402b8952107c1559383082200ac881868b0bed206e4d3843110ed205e0e68374901b14c42ac42e3901a0bbc1718928901b24dc1748b1088234e0c01585cd05561af435c841f07a21054208841885570aac3d0c4df15d11ca617d926487b74e2c28f83db096913762e585cd25490aae1558b228617151c8df42ab89ba0aac27084df061513763d082ab0342248c0d684dd00564d1c87087a1083e0f4420a83ab07160aac0d08923035a13740159347034e1abc0c581870d56137c30590650da6197c24187290912129c1fa472987560e2c24183d10bba11dc42a84d70e52147c29a83f68f430aac0d3802b0d96104c24586390d960aac0d3841315f50aae9c1841f133a0aac9c187a108ee00ac20f880d081e215426a85f2901b0aac31c802a8e53217c40b881b0e5221323d0c41f1fbd17be286851d0bdd1ca6266832b0e521bea241c5392046005428f447d82de0422155c02b09c2138c20f82ab08fa120c2de85cf0b9a22c42078ccf19de318c07184470f3a1e245db8bd289071b2c8f0802b0f4214c493a447d855600ac26e841f0832106c24183ab0f4214c41c6847c8f43138426f88588b930e3429a92548557) (ReplayFast.packedGroup 6 0x3c3c13b8f24845f170415a422b87ba1062114c73b240d07ee04591aa83e740dc82a41f1885a26dc3e08781085a0f020f7c1c51dcd07b61908257257d048e30b812283d712946c041e98466198418f41e5880e4b9a0d4c5110a1215620bbc4070761059e2e684a508a904ee09d832b02cd049e0fd9054815b141c28b85f680a30044887404d84463e3a006c00d17a100161278527041209dc2dc8004801b00346818c2304ce00dc0288b8106be082465087310e721d14385810f18aa474c8dd8ccc801b308c00680090a6e01346448b8106be0d740938697069608245e88037015a01241cd8b96824f0134644887b18aa014400680090da206b4683852b024e2a0c1f483ef17a2106466e824d011202742148a7c824f0134644887b175101460268c8906be0d740a9834d069201442d08d0280a32f44611852706ba0d7c0268c8902a60d3402886672201043e13b928c80a30d7c2b6856b18aa474c666404d8336068c190804d17fe05dc028815b17a1014602883210d920d7c360835d12fa25fc08783230d461684902410f80a2043c0268bff06420d7c34a8bd11a0600d41349205184609cc82b91d30e72333438591ba821f014436483210d821a7c350800d07e60022028c04d17fe0c841af819b03460d746218bd0809b308c1af8361225231840068009009a043c67e83f307ce340c5e88ccd0a4e00dc028410f801a0024026853906421b240cd81a30972049c2fb810f0b9a19d467684b31a060fa45e8817b199a058424e8982824f0c8436486c10336068c35185a1024e05ec902410f897217dc5768b030b9a12ec2598afc809b003400480450642066c0d181a919da03ac087817b001a0024683852b06be0d848948c610b820c8436486c107e6340c34f8bd10ce22b3401b8b7d009a21245608a89055a1cc439d872d18a906a6683835f06c20c840068009170206a436486c10d9a0d7421d848903d233f41f98d030d3e19c41328acd15ba2bb457a8a37064a10f40f2898b15fa474c90441e98a560c8425c867327121a8456e8ac115121f9c56681e90e760c8c0ef41e5801a00241f98272824f09941258d03181e3152056c241170221ec5918c54801b2f440068d03024e21ec62a80ad0d2e308c01f8b8106be0d74126834d02a64c6c5e64127815a308c0938c61007e14b40068d0306be32245e8826303d6079439c870b03da31542bd823f010a028406283f119b907b613181e50e6203643a28089061208bc5f090950a0233b466682b50b9a129406d845483d733f461180ad007e14b436481a304c607949ae91ff0e7233b45ff870b231a094425a91d518a902b60568d06827f11948cf40ad984604fc5e8800d1a060d7c1ae80ad08ca33f40f681eb191107b6056845f19da03ac0938c61007e0034681835f04c62df439887390e8a1c2c0f68c550af608fc00880850a4107b61158b80815b02b40068d0310f62c3c62a41eb82ea30e209fcc23024e3184296800d1a060e445c0835f06ba2ffc114846b01be1f6c9088cfd19121a6c1a68153041240f2093d1b119da128c68385bf08be0e441c3803f0a5a06a41af81ad0336068c1b0835d22520b0415f8bff0a2e036c0108ab715a208fc3f08c5518ee09340f640ad9912098c901400d86be0d840568d07001a469c6304101894a4632006c00d18aa14945e8803904aa308c080815323461c2c39c81e48203003462a8bd118460134644856d0a4a0d7c1ae91010cce0d32026c2530e8a1cc482b400d801a00fc611400d801a32241af91d3199a02b46838525009a2f446118051811609a42b5905722021cc439c878d0e160f34052849b065646345f08cec809b0034644835f23a633345ff852517a209a4045815b014a1c2c39c81e5184500361af91d3015a341c2c48391001a14f434c83f8801b02b4683835f23a633345c08bd103de2ffc006832116f606a40d683530336068c1ae815302f21a6463c8c77059614fc02682410695013616580df011600e42b585250702074405287030e121c3406c878d0a061bc438a87590faa0ac41e691cf0c9e170c028804d03d60404807813f0b5a049c124905c801b0d7c8e981ef17fe037c5e88321015a341c2c483911702150465d83f90d3214f40a9800d03e607c429f400d86be474c666808b007215ac29283811702074400686f10ee61e3c38191cb079a473c0528ced09360ff41209335047114fe25c835f06c20d745458a93151a193454881c7211514f61af835d069907be66680ad1a0e1b240d18bc3096a33f48c68ced093a11648b940ad8a4a0e045c081d116f60d7c1a98bbf08be33b48d88c610b82308c01f81ef18aa474c6668bd10ad6022c448905704ce440439887390cd219ac3c685030e16473c2a0853f0a7a0284056912083df308c01f8bbf08be33b48d88c610b8214941c08b8103a215b412781e50e621d1406c850303de45b40058277045907be5c081ef251a2f425dfcbd10ea22efc3b94bdb81b207442e080df0a061bc40f9916c977f1cec82b8c22974b0d0c1bd4ba189d2451a2afc5110a12157a5ccc5d3058d2e2e353810c96fb14ac90a4b698a5a467a5b1c04126c51cae1ac81150e552d361a1935e964f4bec8644b158a0a14442fb47298dda1ca211bc23701224c5a448c527112128e67b88e5a89ff36048b042b381c613fc1594a138d96)) (q (ReplayFast.packedGroup 6 0x1116070844498eb29ec5678ab516222b4a59cd2e704f9192e32584bd0e5e1ef459c4b7996f217925cbc045176117262a48b9688e7152c991429f8b9211ca00bc017053d0d2600b83488f9b005c3e64b63802e2d8a508c01714210aae00b82aa961b005c58643db802e0f6a635c0172715319e00b93748297005c0a54401802e1002304c0170c11318600b9116856f005c15b4765802e1d9262fc0172109316e00b927498b3005c94a4c55802e45e2543c017150d1fa600b87e898a7005c83c4c4d802e41ba3cfc0170f3d311600b901a9887005c80e45f9802e17e2014c0170051147e00b851e8bab17542538456978719bc2c74ba984de4c3a2f5c39f0bd5146e5e183f68347068c28d429583760a520fdc36303f510165d48404824314440904bcd807e2f3261dc53124d90aee28e82ba941b00fc506481f8dda207a5bec65725452d2e01b8b7c827f14a409f41c3838e070a2d7c6e7169508ae2d7822a97f300ac5fc4c398056326a5c9c02b172530d60158ce2985700ac61d4c238056317a60fc02b18e930660158c52982b00ac60f4bcb80562f2a603c02b19cd30060158cc897ff00ac66c4bf3805633a25f6c02b196d2fae0158cde97cb00d46e94be18376379214ac6d905292f4601b90c68df706d437d43138afe0c4a539c5a714e50aee30882ba97870fec26b83de977f02dc20c4ba990660a1c1458850974b076c0eb82fd011928160158c86904f3a4c42781c110291d5e3ab882710860a1441949ed85fe0bd24adc6bd033241aa40ec81d10b91fbe28681d70a2a157432282248b9317243f742479b96091c7554243848609646ef47ad85aa0b4c35d87ac886706ec2194847873e4452101c5490442080a316c477160101f631686370da5010e021807c9077130c26684c916e120d61958adc904337f47d6815d1cd5202e0dd81b9036e22d21bfcaed06622602013ca0112b627b454e8a04802f005c423880b052220d200bc847004e0a8410380171075009e950837f107645c4410401f85fe2d3200bd2a10dda4a8400f8017004e287a2d6c5ad1b45009e03f8645004d2e5e110855c88e71814239437f86fe20d2399c1310e66142a5bdc60d05b12ce636c90e496471b743b14473887a11ca587c1c125ad2bd63758a1e959b16b49104aa98842439a549c32b219919de33b87be951b1bac5d2494d84ea09bc19a823e8fb7109c2d38efe8ecf1834323451b834a1b4a131c2631c11144e10a820f1d45142e2969302811b183416a404f811a013a1c7c4e309c2111a1c6c1cf006e022c89b438b8a5a25321c4c6ed20f907ee3ed8766804f0e240138ee51c120e240138d8900620e2c103838d1f7a096406081fa8717142c289855c85eb1bb41bb4027804e0e2c1c492eb151a0bd4545838f07723584098873d0e622f3412c8d2a871f0bd454592a1071e0894410438f87120e2c97582f5071e3f6c5458a8d0c763f842df8aa885eb142c28982f5043e157217ac38907164bac2968a8d004e146c1dc821705ea3dfa28dcd7b07120e2c97582150a5a2a3401382f58a16144c0f18737106a1d642ac861b05ea0dfe1478846804f007c28982c9040a0e2c1c4851b0592009c16192eb152635bc2968a8d06fd2a4e1c7838b07723f6c28d82c9004e0b0c7a885c70066085c5668a93155314b41c58389071e078c95087370c3618ec3e58aa8959b0b2400f851304092aa644485e51fc10dfe1c78da701c60e346cc838b1b1e073c1bf8a8b1ac2078c02a87310de2022c6954a9387162a4c1dc8f511efe0b2c78a4a939ade35ec1658d60952312f491d4a8d806600fc6aa4a8ba5ee08247774a0d8a5a07824e4c6c30d72191a098c541026126f68688fcf1d3211847fc4983892247ec246490b839645ba448c64d09dd21262d5909684f71bac19c827b215d20967fb8fcb08be3ffa2f3c5290bcd208e7348e71093a39b240fc2fb06ed0df617d860d05ae065c1be48058c1a0b542a4811e8fc3359c76d47db866230f23b3d1a518791cb636984ad08a91c5634786830da51b4621b92e68d8307341be46738382071c49d405180a2020222ad34b08a919ae8e983f88c9f0cec86c45eba26220122e1c6bb143d05360a6890a8a7f3efc7f8846b1d1514f60dd84bf1bc9148674784611fd901462b08051086e3b52277c4cb03764432251c54f0c1646fa214c583062a08fa028c05d00a242ac2a98069073a3b5405b926921e218bc32286390a8e4aa491c91c10a6623ac79481f108520ac451c8252885301a447189bd12aa276c08a8871085a0b8427789ec80a301441ae81cd256a0b349408ed480a3154c02e8069050223ac21481b300fe010c2a392a9237e141c29785310c1601441378275061e048c18086470daa148497c84a28a4310b415886f289470e7489984f28853035405b8ed487bb0f744e74405904a207c147882287bb276c14789ba879b2724506828f13e90f0643f829113890d4e2ba85770da509961a98264870f14d42e685f684cb2b6413288aa86a70d4c45282a3139d0d4e15093208693167c2cc851e8613383449042c1894a136a15fcedb04b2380215ac76708090ac655e892105c22b62156c11d04a908ae05c822a853f17ac2f6851e84e70d048514265853e276a131ce1f08be389a12ac60b0911094e5548a9705162ce2054c0a70151092e13591408493) (ReplayFast.packedGroup 6 0x33ee97a813519f60ba41428a7699f70a144814cf598861232678c14b096533b6342885699d7066c0d680d4954b4d042b0492b92560b7c2168aa48b0f08cc2c34cdf98d612ba02cc05919bd3296652895699d300d438b870b2579339e66c805900f533962e78a111df1338e295885499c346d40ee4cdf859a01ea66ccb7b19b20b62552c421163121fe552887e99bb0d348f34cdb9d8e08247854cd98d761b0c3668c0299a7022c8274ccd8a564ac25c3c259170d330e12c8cc2970f330c27c8b869993149c2958e9c9987031401b8ecd19792e1e062808b170e32f255ccad312360b8455c4cbf9886121a5e1c5b917851f9e2bd87e6997b00dc90549fb84ce27ea0c0c56b030132ee633848c996f3b2c1048f0e996738c471d8dbf1c8a08245e84cab9d9208247864ca9841e08547504aa590b623ac14382a108422a92532c5d305852956211899694832904211925c94832b8c2168ae0944316041ef471394ca29545108a6f0b5a2902082cc6b0969040e070815d006a040c389810493f7022c4fd4457a06e43ec83a43d998aa00a422b814b07b20262652c9bb13a2277c3ca89d8871b0e0c02a838c890700b42414a099b060ee47d447958f2a425a4ffc61b269a131c7ff4881817202cc21c479f83921e7a43fc881085a108c43f938513f92206504888108424e144ff462998ce18a2090c3ad024248d264fc52f2551322e1879036990f10f4032929080c7018c02f81b08c1f16fc3074c7789164cec89a4a4d949a31dc74a84651ced31de22c845b1cf929365268e9a98cb196419c86a08fcf09ac78c47558a5600ec8ca87550fce1cec95847e98a5e1fa4968419d8a4e077a032c19d00c911ce0ce847298a70674643407d833a01f21a9c19d06a51cb60ce872c88ab067422a4715833a1c525c5c19d1715164e0ce8592846f067411b4b99833a2e6242fc19d10bd31060ce9348984f06749414c03833a3e125eac19d26952bee0ce9346957f06749954a87833a40122adc19d0ab527be0ce935692a306749434857833a4aaa2e9c19d0ba51e7e0ce915681e706740794733833a2a1a369c19d157d1b1e0ce907a8aa306742a846bf833a41da353c19d18a5180e0ce90388abf0674818453d833a1e7a275c19d205d13a60ce86a6887b067436941b1833a06c21dac0ff02210c960dc832510ae433a1bcc6090c8d06be0ce80650761000e0058003014106ae0ce81d70cfa1a242ca85510a3d055601b80351c55037606e8155020906962bd826b047231e487d419da3ee2bec0ce8d0b1952254457d9203184d067627584e90a7a488c65f81af035606740d2855f180601045ea8c7706f208846138c410c0631943994379834a06bc0d5819d0abe300c5ea8c77184e085435f819d0d8e0ed42af8c0324ae13ac274853d244632fc5ea8379034a06bc0d58c771916489c678843d073e0d944f74bd58a7a088c5cdcedf2559157e36383b5244e33c457d853117aa06bc0d5819d034a11840708c270a5a48446458699193e081c5cd8c770c76157c2f84b9b95f6489c6788461184e327c1058b9b1881327e4cf8afa97372bf429e473395f6082c3994afd80b608848854afba4962bf45cd8afa95fb492c8fb8b9b19c12b9e82f87d093f7415c4fcc03721a927de28885090ab9139e2a08502887b13a427384eb13f627dc21e89f88a7b13a4248853c92a3117c2358cf12452300a29ecafd12a22e6c5738cbe827b04f429e4c658596319257ec95115f910ce2d58432981b2b4c1cf8ace97371b1c1f683b495fb2e6c65f45c18a6a2bf211ec0210479040e3c6879b2439037e824876b01b2037c2e092b90a524124081876f05d2476a127c24f0b212ff613a826f04660d325cdcb9b077232925f8c041020d2ece2a4855c92bb12f44ae4afd8af61a5c13585a295cf2e6c1dd8ce093bb14ac91e4103a09200f4081499f9766142a4cac63b0ac11b1e57386c709d2265422e899f13ba14e48cd8c02933f49344cac6c7244e2bf44ca8c9f08ce020c5fe49958d8e489c29c899523362ff24cac6c7244e47dc92f46c78d7e1b1c25c899f132a1a724cfcafd17e232ac4cf4bf189ce20ec5f884bb098226a25f8c4e71076269426389a0932b2bf42738ae717e232cc4ca8c0d196e13245b64cb789ce10844d04c0d8976130c4d34995981a130c27384eb132a13245a84cb395ce2fc427384eb1966130c264842316a132ce5738bf115fa108c606c4e709d6265c25d899497e332ec65b9229181a11a45f84c0d981a33ac2338cb29977116c22c8ceb19670fbc6594cb799f6336c23283ef193d2b9e57e84e715d22b9c25f898099572ba427384bd15cd2fc6606845b08ca2ff48598bf095fb2bf48fb8ca997aa09646134afd95fa32a46558347146132ae65b8cab09822bf45814cab99562bf665b8ca909ce131c25d8afd068e28ba65bc4e715ce32dc5768ca9068e28aa65bc4bd15d132be32283049957139c57b4ca9897206740d2817a84c309842dd4b0f822e2c3a64dc5950b36182264cc04d1b3d183e070846108850476307811d090d325632b92fe9087075c31d822490132024419829110851e5e29a87969923135c0a3901e8bef14c42fb4c898a5e168a032c065251d321e5438178990310040bc4c79812e161411d40bb817600a20fac259018200c40fa89588c1f121488f860f0585))) (q (q (ReplayFast.packedGroup 6 0x1b647eb8d5913cd353606680cb0361341e6c1843c968328dc5a08a26852b0cac14a4cb7995635341088e9e9957082410b82151ab932a676282091e1126e66548caa8f3f28c409a89b911e1144e2898cb686970d443cf834a970335ec10b8eca96830cc44b34b3b8c72003430146a38d8a1a8a59bc617091d2cd610c820b1ac115465c085509663341c1a54b179cde3ec47d78e011f56040e22e81029317067c04c8c44865f25fc197898a86530ca44bf497d88a626f2191c323065a25f2550c361188a00a40d880f105b5049609281b093eb27d41728b168b5b2cc458b8b410b5a2a82493c92712712a465998b3712322cec5488b3499db23a44f882e113c9090e363824292c71324263896293ab31049a8851e85db04d417882ed1229269661385d301d236e225dc4bb1349274628290da812b02540a583de8ffb27544e589bb13b216b44e8425f8ffa097a30cc5450c3121de0de8876964f492489283390e9929a630a82d6926331e41fa407f80fe4542149d1131261029e543822480ff01fc1208a69014e2c9c149852f06ba4d04376863106a6168c34288570ab92c9e593869105020d7467640a78482375c70d8a6900fe0a4c6df835d014e4d0270dca690ac133b66768b26814f029c35f4e138a5e374a676cced2191029e05392d899f71b7c36b8b7494d34bcc8b8835d00fe090443289a314d24bcc12081cd044640546eb4a69848201fc979835d22e2268c4328a69066e3e42534d2f315ea090403f834f06ba45c44d18865039a375c5349289061e033c11087ad19f52bc65428abd15c62c445784e03a20e240a695c5290a5a386c7814b838a621a0460145f18a622bec2f84a878a922a1a4d5cd2b1706384a4d1c52f206a4bec3488685180512f64d584cb097a268a6ffc6cb0d7a191a6fec57f0b6537ee32e8661142137e693786a69bcb151c9a84d6b9ad63cbc1dc8f329bbf3ddc6bf83b91f05375677283b71dd9249e4938935120a16b44994dd386a6168a6dfc5831b7d271e33189c69b9f166c2ca86149b97146428685a2824b00640924dc5a0aa2c026dfc315047136f65ea90ac835b0f5420c419b833606b406741f383e641026dccc910cc936ce10d820f1ac11a4e361831105b51a1e34386929b4f11dc99249e985c227a208ed0630239368e2338a4c9b3329342358ffa9b1f15dc32e851e9b072e84309851e9ae7247c6b3c2e91575353e452886705c2228223cc479092d347e8fd84551379344e2529234982711842358e2097772f54589c0f321592b966dc8dc108be36f2349c69308790b0616083f695b72b6c23384691ef12b6e7ba846b1f452a7e2328e5e94cb11ac2348fca937f11cc1d847e19d0639ec1dc8d448c2b1854308851e8d2b31ac0a584b48c67160421e42e39d02236a15fc57b0a3d0496010812485371a6c1a8429987de034a142c6850d2210f213fc6330c8610f213dd0350abe15dc1234245848a360a12ecd731ec20ee47b1425b9a3a37ac1dc8dec84b317e462a809884af4b249624247815e168a122c1291cdd090e09281b083db0af428f40af8c121a9a03fc1ed00fe091c29782450486090405790832491091e0f692be848b091412e807f0526088c120874d03da090c0698d19228200641f784372152373a122c1ed00fe0a4c1118d4f04821d3412180d3228200641f784371da242a45724243848e091412e8dc483db095c12d82591c0607b403f82410a5e090c0e6908306f64bec3208558848707b403f825904ae0904121914100320a4c11180d31a3e0fbc21b8df921520ee46fd41ed84b2096c12b8e0300fe0a642978257048602be120857b04724504010827f24920bfc17c916306ba1bac532827a80ff02bc03f8285102e07b4120829b257d02be12081ed015e01fc60982850eae4afc6e591410af6024404982390a5e492417186670cb210dc1f780cd1da206c43f085e70b26300c24b868908f60afa2f3ca1b18b10b8e0f6824100fe4afc2978c79015e4924171918f1da10b8e3338ed71b964afc1c883b707ea3b4c3f086950a8e470415fcee10bce3b6203fc07f04b2096c142881703da02bc1208e0305370b8c112829280ff0a1412d80af04b2380c12081ed2282004400c807f15fa14bc2bd823901262eec56d92490cb242bc19f829b086e0afc24c85550b66164a14dc25b04b2380c2978817059a37f466c829b1bf6463c1db8df88537096c12c8e030a5e151c96582b124b2408c14d8dff15a10a160f680af048209fc142822505c64afc12082e3137d26361bb86ed0ab10b8e2a48757228215ec2978019012608e428f90090cba0c6a142c28503da09048269141257d0a1612080af03da096c12c904d2282380a0f6c0af048e090c057c257048a09746e28d13102e09040f6857b04724504010801104ba2b6c1b28257015e0a1419f810724f636ca142c2930482155c2d140af9a26205c0f68241228202bc2bd82390126303c63c825d15b60d9412b828505d214bc2d1833f0cb22df43f090351806125c2a4868f04fa37541718b13097e2632142ca9f050a2d22689c1ed0af6090414c935f19112b6e9828ada857f359c15f4d0f81d200a2685c8a710ce03fc4394d07839205140bc4d038dd2313434e43a7874e28ca680cc6b144123ee13e909a91ef04d4986890291e723cc47788f7162223ea67ecce90e71) (ReplayFast.packedGroup 6 0x107c03486c11dce080c4fb915d1dbe04b477786ed05ba0dec0fb89bd215a4cec089871f25a60cd44a6823f07e232cc7418e0308ce3c7238fc07f135e28c4478933f14651b062b0808100a21b0488f89f71dbe42b44de8252854f1d3c153428185023b9c11f85a104dd0f764e68f7113b10bc649288cf0ebe244a096c12d07b90b9e17882e68caf107c03485ad946220b447844ab868205f2202c53506a619f42d141f792322ba455b886315d5009e51388f105d626ba00ed18f0102009c552801d004e02040fb9269016621fc1fd80a324d60d7420283df09561afc2b04581a69a28da202c57d0b021afc9a7401d804e0204552802703ee49a4059926b265e0fac0e692b506ba1c7c1e289bb003a3b7c2b091650e66314c31d86311e661afc25689bd194a29fc1458aea825b2a14150828b14f5009e01382ed05ba1c7c04082cd15fa26e44e9402780fe1c7c01380810fe6158467592b5059a3dbc764863917e23d12013c71f1f1e0c1404082cd03ee0c041b086310c8218cc31d812d0e3e10148ae83df0a3632544fa8afd25da009a202c3d514420a02096c40500a21c7c0fb80690af214bc2b08609129e020431f87f322ba3b7c8b28f830aba33ac95a82cd265e164c832854917e212b48a5865713723244246812d0b5a249a4fac0830a7d253e38f8f8f03ee15e429784050ac218241808081059a0d84297915d1dbe45947c1855d0d7e4cbc2a4894e8e3f463c38f8f85137602041668051148202dc20d88eb15fa284c21682b113ea0f727c8c5a104de09d419e91d29f0b1c7c0408a4100a24e1436586bd25b2158429886469f0714bc8b292a927093e0600b84da9eeb09bc140487f84de16144a6471f810221fc38f4f1598f20cd48e949a794362bea319c57d0c651c7e1ee8305060218340fb8081003a457476f8ee7256a0b344d380510e3e4e14051916514432bf478a471f8fe60c04028918f060a02048ae864110b6108438f82a1192238348c2494fa08e0b6a38fca21252e27ba210c71f128610844a749a786c2269a213c4a508a107de0fb89bb084d3dc64ef829512ad373e6e78e7a937702042b086451549256e20b895b082921fe1ae82cd256a07349408a40884f07dc02880810fe6463c67592b5059a4cf45f8887f084e26ec2ae854919b226e48c54427859a0fdc297855d0a923364213487f8ac218e403f887f1ec73b247b78f459f2621e472c487fa67a02f41fb916510fd193e0e4864e97e33b7c5f88080832704bc0e08192950b2b641438a849cf71684495c0a30e29109e42d892b084d2fc6855895117e1274e5bd918a934f48b44d382da85db0bb446f89cf05de04d22eac33b13e107de8c783f701020b342b08051267601fc95a8ceb03ee0734376926926822bf4059863b0c620fd400e8edf22ca1ccc21e85d5137a39ec4e941f78102014499e807f017a3d148b2887f1e2e3efc77a8e171fca07dc3fb4f458a5e2eca79ec6a7050a1d5a4d3c041134e4962213c2b113c6109c676432d86660cb456e4f33850a420a4ddc52f07ed224e376917485130a244ed887d052226ea144c89305120a8c542489391560a2c4494f159cee0b6a789cb8905890b9e17389109e170d84306835293ab43dc4ea4f038dd21a824bccfad1c32056c746492f85d60b7c49749779c46056c74b495592f225dc15089549df342b44de48ed91da257a06fc46b01bd0b1e8e382c69ddf15849a080809dcf143c283855c924f249c47549c3885210f2129c2531385264e02e929092f325e44c94c5598aa49a2770c6cb1db71b142ed8c5a85830b041fd4ed98b0a0fe2689c3f71a260fea76bc6ef20c93b4e34386ee93d711647fc49e391ca278c17089ea924f43d44934a558a6e0e6a4d3c1c90e6526664cc8a55134d3b4628485a29d5705847f34e9598b6106a4bcc955050e25e24bbc955051625da749c61518c101e60098078995f3cf45e88e168e97074c3a591bc8243144409043b5836a0ed20d5c59b0355013e1c1804e8fdf085c3f747f3844632ba191c3230fe5037601a80dc849f149c12742a780fe0a9a154c07f055133ee36e8cfa98cb06ec8214bcd823644425e3c6eb18c91fde03f8bcc8aa3079c2a8420b84162f1a358c6dd0d611fbe01887f68ab71fbc49442b78aea156a0f6c1db056d028e03f80a2829305240f64e839f963f3c2348e789d03267c7df4e7ba5da375410492031e25367e10b8d9e94d30b5c9728c4485a729a40eb82d29cef09bc5c4823e9cb711746d18fc89af335e410b8ec8971309bc187827495df00dc5c449f3826a26145778b03123e27cc56b4e4d85a60b640ed861498c34b946304e3b9eea3e041dc8d7c9c633dcc6bd8e2787723dfa710cfd11fc60ee46d84cdb97aa1222654cad71577247c1708aba95330cf411f4a0b802e191a0f6c75703da0c72078c0f1036128060388d7a93eb26e465483b719b527c6059823e93d3276487a89ce92bf27d449f48ed93d223b2096cced025923a656b8abb026a2a644c246db85fe0d321b6c1b906d904b650588e9140227c4096895e86db1b6c1b64e1f8eca358270dd32d00321ea20f6c23303da0c6a41ac835158536e648a90ed15690af63ab823106360af42fc4d83988612226b0c093047d35767fd8d991f8e29322d6cc3d03f647942d649e7885209ba33bc6d90cee13ca493c5ad124e)) (q (ReplayFast.packedGroup 6 0xed609a8a3711e2259c5158a23269a0ed2410c82112f129c603f8a711465329696d8a32992339447b3815d1bd1314e06380c51a590396072848c97a323dc97a8291260121862bd8319224903b62bd9125251203b418c432983822182191c32315860ca45134b9b922a43ac5694b7591e228c48768a2295232a4409a48a5838a229256dc78d07911b7636e85ba952329ec177890294eb25fc17788ce8f530a3c540404380b6010a02fc415082e017c3d449a5934a00d401d8dd0934b38bc01b8dba90432dd441044639c5e3bcc2318efa853f2b0c56a8ab5053e2b4a4aace971ffe118c7fb4883a44a051c56d48359fde3fc422d8fe881e303c43fec22300391a4e0b8816d0d8d106e00992f0817702ec20d45e980aa20d2278c42d097910ce70c8ef717a23cfa218ca75086210b4454431b9d023bd20d6c029017606b20c9c433130d03c618d80d301e2107c2d0831b033616641f883e5032619142979069117e09ac21b86410bd24bac5f886312592090427891650d7e1a4c17d8a8b0ff91a4e180869305b626941a644f18c8218ec322852f117e02f416e82070aaa0bfc2d986bf09e2005401288331356226c78e88830a5605740a98623020e3912441c9ab1106226a278c3210a3e04146c78bd5069a0c5c0e4817901f22a4487a84f08bd3151c86e902513ea0eb20c9c31b04d614bc2ac849903250db61b886ee8327151c2b08207017a4bac4d589d1113614ac3118d6a81e31684629831b17364b241f8843722fa18c4320831b03360d4c96483890c8a14bc2c482dd06da255407888eb0b5e26ac4af816102b63f740c983b91f950db6320863b0c8a1d5c16e8555142216cc3ab85e917aa0c5c1b64c5397360c6c31886410c8a1d5c297819b20d20d4c21b84a9204a27d25cdc52f063615641f885110a8e0f9405e824109324bac4d5895f17361c2c39c8b4b22a6226a5cdccbd1d56000259ac28f14fd2a0e6b78f4d07723d4241ac27710a910ce4ba828f12fd0dee018807286370c6c1bd8b35106a0c6e18d88b305fe0a2218dc31b04820b744598343066a0d0420f858908651ac649088670522240a219c13508662e6414886b103de2a0a45fc21f17650c6e18d837b117e2cd617f88b2917f0c6c41ac52f0ab2151c24c929c86f720d42b0431b88720f9418d8561193e4594320841d03320dec132431b87ca16642d0843907e2107c297858905ba09b445982ff05f2156496785110a8e15144e8841d034206640d3809120160dec11f86d50d720c6c8319017091a0a0445f8b9b166a07bc5744c3d8186188a613cbd11c11304e1488a8297e3379499d903497371f043f686b1266e189a5ccc8a9115e21cc14a88a2970308441048d5296ef14bc4e8855896eb057c0b08dba96cb19f43448c029123255c4ec89df1122273259ac873115206ec27a4b219c3203046d04ab18b9a173c5904aa782f6429c6b044f1954e13c2372cab116e90c96372832495cb43d493d8db895b742c4912851102092ade56890f515d126a61f880d281d326a40868c4501d20b6a41ac645193e4a720fdc1fb106a30f236cccfb0db21b8c5bb45518aa210f205dc0b9017527062d485a713811b36366848893d73bf422f8f00836305cc0b781b0935300448d045518aa216ca412c09918850c5e41289a908ca0c5a4d4c9eb1f9d13064d484c113412aae1f291f4917f2aac45f829116c910ce57f8987108a2c1c5648841086526ce1fa840f13651b3636186cb0d9a341a18bc45b1f8908f62c18317047a2e62550cc6b096d2a7e5728c131c0e383a52fd12b2532147a369c0c1268504f6373813c8bd31b4c4e985e88d3f313434f45e98da617a24b5ca1714b225ac528879514bd2a560748c26950b41446f84a4d8182362a510c491137e1232509cd8901823822300c6012481282656d8e53153e398a4c5c1a71315280609a8ad705de247a435c1b710d521860e281bb10c12576265895c93eb379428f8c6719b5113e5ea844e93a708cc28f49cb93b2277c4ab875f1399257e5048fa68437085410d8d52925f006473b42df85be462a476c95f125e23b22a7d2e70a9d03b607682c281a30fc406849bb8a8e10724dcc1d90bed260621e88570b6516ae2d58c6492772e0449d821b170123fe47e916b11fd253e65b8cab1a91244642b851e8c2b14cc85e46038c2a0b622a7c27d075a4a7c2a782d88bd344e428f45e38c2a0b5227dc5331765047e08f81fe85d715fc2c1860285cb17a427d85e285bf0b9448a82df12210b9617582e5156917de31a862b0d4e2bec2fb4213898a2312013c56100fe26bc03f88f11402084c01382e5139237fc37689ef144524ee10a8d548427084c49d8b34842735541098ea3127714c45d94927886e4e12486c5a9111d238e29992a890ff1bb493244bb9076131c25d437f86fe2b42431c5a9152920b673c8e9108b23a5a3f9c5171da11cce0ae8ce886db2b445628aed15d226040fd864d09960db238fc60d15411b0663584b285cf03cc65f42a186c203b489f4287826a0b9c09a89cb05d2237a101c2c51436309a078c8e304062434143893a81db03b4078401d9736463c00e42819aba29342348e5a803b00744dd812c84070a848a6401d8102158400e863513ee18ec298915d143e17dc2ae8281001a196442b41f780fe26ba00ec561003a020406680bd00a2) (ReplayFast.packedGroup 6 0x8e4607833f134603b40d1807f21a503b6607849704fa03b212cc01d044621940a58c8915ea0f941f8852f019a24a4110807500ee336c36c807f1346225c659849903473e6c7b28df102c225920a5d0350a8a0f941f8801d019614bc2c484371daa463c066841f125206a4432822100ee088c2d081a30932454c006814b03122c4c18b84b119b6246447b92f50b52096409a44b184d6205c4b8414b819a032c00e807500ee052c25a84b10d722c4c50f88fa84b3292c6b341a38b4209041f8801d231e03340d488650446068c1358aa704b110067b9838b1d95096624c915301061b6a0d1c24107ca0fc48c780cd019624a400e80770446081c36c81a3033e209412c849701e63dcc76586a50715068e00e8929206a151436c85a104824b3c8c780cd019606a4432807500ee088c6a6814b08021d9433281a30dde1b5c27584990db73e7c7b98ecb10f2397236cc49900191b5e93b90e0854f150402a82a68d9311941c545d78d920c542eb808d012107e62a081f881ef009407b85d314211a968088f9a8d471af435146258102009a300c52f015e40d20bbc54702ed17563208560893f11645d644458bc218946ed43cf806e07821dacf2f133e3aba189c571093e11143a983ce85fb18e42f942578756122a11bd069046d06be069817b068e18c432083530aae15546a48c8901463cf20bdc0d3035e09d420f83b503920d1c17e825701f20b74964807f02f612e45ba41af868e0bf412b83b5039246dc0b685550c8a18c4320906901a606bc99d841f06264b8c19d86da86270c4c6eb8938868f034c12b83471a920fc44d192c922fa020a1a3c865035210dc20f825701f2081c16e80bd068e4b2483483b502a64aec4a89289235a12648548dd713ca17548be84d709b242d4243826314b223e452b86d9161d098e4f58fcd04c5175624c832102ea17541a28a3714564d3444d45d585ba0c0c522911f21620c5a1dac08304ad0d1e432827504de020c2ea92ba837f245448f81bf15ad0c761a0827484af0c741a391710aaa155c32286310c82034c12b83b50c0227146e946018eae1a7c03f832d0c0228d4515460187da31d21dacd4904e90d1e18e834701a635244328c8921060e9a1a3c31d05ba09d412b807f09321a9425c860105f20e9a19cc33912e625da19cce6f1c0205747d8431d85ba0c741a381cd22e20be41b883b50672034c83480cf083e10dc4d1892910ca08dc059922f192a375c1ef87c507f214cc24c86d6876b0d1c8b8831d13460d1c17c9171039a0c7416e92c9019e21949448dd7076a1f1625c8600876b45c417c8dd7203e0ed236bc9f512710ed609a83b50dae28da1a3c31d074d0c9603f8a490f8a29aa18ec0d31a9209bc18e917102fe0cd443289f0863b034c6a4930b086e107c964832105ba0c742aa855705fa18c432087410db60d1c6fc84b915b22adc5728ad7123e2b1c19289848e8309bc5c4823103d216cc4e146db84de41a436d81c925761b3c4f386be863b034c6a4821f05ba0c0c83480d3083e10dc432874113e60cf40d4826f25923e44917823f16fa0084789917705b61564299831d12e127ce794834d1712048c16d85fb13e51d0695d80b31abd0a9e9158277054e1d024f9c13525be27ca63accab1f612eee29b80f0862736fc189843c8a97152c87c49158382071c48a4af198ea2bc487a879095b32b643b48afe968f261407f891e864b03fc192496989262eec4de496580fe25944b446e58dca2d1a099c07f026507e613b805503f1180609a8a31144618044784a0780fe281a6afc64f221d27ae4f58ee497032e046af43a780fe0e9a6b7d26901662532695c52721963282239c4730765279e05989e6968311ac4b84b358b423e441fc4b05877a3d3a4b8cad1166a2baa27fc4ff20a925964b28970940f4b5452d49e59a563ba24b7c5b31e79198e331896e938b0fc43ab8c4d1e0525be582917a92db10dc1d6432d865a2d02202c6c30d72101249cca29145a288c5888a0e916b2a24583828f15b91a963528a3719563ff47ff86711f6122964e28a0713ca2c444fe486b87de09ba10ec96d12dd070e0e188a4837b070c10e81bd11690cbe0da886a843b070c4528938823b447c08e411b88a642b408d821c865b0cb41974d6b836605e4794492b92560a02522ca4521ea29626b0c38107063ed26aed27f11a12d3e26f84e309ca2d3a10dc21b1af1354e84c834c9a930fbc0784ced9b4a030470e41498042052411f4c53837a0322526c9d123662a82092c46b1499024611f8d6101220492590cdab0182388a53acd8f0cc9278e53a813492bb03046dd410d98a62c82072c10d176203923edcf2919da278c4ed895d0fb5165e2cb80ae9a3f0fac55084da91b307143ed447d93162dea073c0e708f9130646c84b90981343e2bf92889a0f076c68742bf83b20afa18ec6bb1a3d0af615e831c84b301dc12c464b89c2192a5c1c68d17052c9e1358b2699cb076c67242ab8a6a0aaa586c757161933ee6ea8ef491b30e446cc44c18722368a25dc8d9097613024b7ca6f14ce13144b74ce180ce08925e3d125178e4922441c8830a1242c266dc98b0c0532fe1bb83750d7a4602412c19f034e20920afcc9102c2057c6da4a4d949a382a116c089234642741164cb7806e3382659c40102f532ae51b8967099628c24bcc5791911))))) (q (q (q (q (ReplayFast.packedGroup 6 0x8c5208059003a088c11082cd16f63b548b8820701262bfc56b8ae115763e4c7be8f0d1d9237bc03f828f07460e8401b8ce28127008c520801d00b245c4034822304420b345bd8ed501d2024c07bcab5157a03b61478a76812745c4076891715c6024c56740e980b2008c1668a41003a45c40df822304422dec07b82b101d103de07b80fd8b52169c53e40f7a4c21624077c275074d03a60118a41003a088c110805901d233ac1668ed50aae45c42aa83a7009a09d4136863f09220afc2f38c4081db45c40df82cd16f60c840768f931ede2adc88e846b08ca36e2076c2cd22e20ac437185a701da448c930839f074e162448d826f0c16344c24640ed8dc633ac16682e1111e0454891858905c6303444e927b0c164cec51390a503920cec31f826f01661b3c4e140e9859a2dec8b88757064220f441c883f1022412c41b40b19b1e0af204ac60b19e900961b28c0c804702dc00e80590aae155411192b5059a33ac06a81c9004602540588dff004a316c3658021016e03540e48ceb256a007403a80770922455422591451db62a8468386cb13660fdc26d85a1125601fc51540b1803a016495a82cd19d602dc06a81c9004600949c2830b0162145c22582ad0c7e020c07b40b1977e0f4c5084095804a155c3158635012a2efc57d8633142102560128ab118b50246137827504620d32011c059003a088c11082cd16f645c403a807700d2008c01481d9012209bc6eb882f1052203c418882b0127045417088708123007403b8075004600a405b80d5039201641118221059a2dec8b8858901220f440588093012a2064170884a816320cc4278815121a214204ac7570642024c42e881d1de1024e14788328123007403b8075004600a43ab81db0a32076405b80d50392016495a917107ea2efc34d86c519120c7c66e4023816e03540e48ceb059a4ad400e80590aae155403a80770446008c11592af07aa06b4304830b07ee0fd404891c11cf6347a048c6bd0c8e311c2444059803a01d403b81a9125202448c780590042024c0d683d518b20fda049c0590166024406a81c9003a01dc494802118aa02148c782210446081c05e8ed509320424049824101de3efc77a8e171e2e3f5474583810a5a0e2c7e6805501fa48fa049c49901aa07240778e8b140e04cc07f896480b3463c24c8059003a01dc04882210446081c95a80952026219405e823b064a02c4074889715ea024a074cc610b86434a049c0bd04760c9480982cd112e24040749269039a41ac93580610d76146c160848d012502c605e886504760c9480982cd125214142a385431bca3a4c9c28897120203a428d8af501271c4c05e8093054e23fc8938999085a4c2451e4095801a24a4432852f206a4b3c4d18c891d26151440b807f0e2a225c8be81a280b30244675801d00ee24a403a802910ca088411180b1179a03b402c82751ade0cf418a86ef2136300c24c86f280b302c4494801d00ee01d401480ed0122016412080db10ca08841119035259e092c2d080950a8a151c9c28817092e463c377906507be03bc7df8ef51c2e3c5c7ea8fe50a5a0e32077c421224e216c177881281db00741118221179a024403b805900d209bc1369035259e025419a8547270a125c84d8a41193102c6048801d00ee01644328207017a08fc1379035259e151c9c28095092e29040494095a06a12646f24093995e3bd2048c92910ca007403a8077019a10dc07680b104de024c1f18095012e48d48ea8d4d0052310c62280ef22f60242049c01d01da02c41378275086e463c06680cb125206a4432822100ea01dc11183f90236125c006814b0042024c121922f031209640ba828c84b3287c78985e30a6225a44b841898d763c4c16a414b892e003413789290352219401482a10c3248bc4a68ed31385046e00e84371daa0334065892900ea01dc08d802909320034173411b803a0884111827d086e463c07683f9016209bc11382751daa032c20f807700d200840a68093245e12640068d4d0226477c24c800d035209044948865029612143438189252617cc25386db087a04d408d86d51ae60a5c38382e282971aec6338a1f2661046e178891e816300741108223016201fc24b827d0cad03a651d88fc816303b48098259231e107c49481a910ca0074110822300d202c429886f301d23c641da90d281d30334065841f003a01dc03490d320d61aec0a580690b5a03a413e811b1379052e83586bb15ea10dc20f85ad0f5a0a8416c82c513160cdc1e2896a816310dc9178259001a03b48c780cd019624a40d4801d044201d403b8223040e02f42ac85450162199c57a86871706052c1fc889718f209f415083d9067f0c5c50340b1803a088c110918f01da003412c833f083e219403480b11e320ed63d685ac8163033400e822300ee01d4110918f0196107c03480b10b590a9e1da82a70716309a153ceed054e3a8a058c437125206a4432827d0542336c1ec83e30be60c5c5288a57142e297452d8a590b4e02c219fc207017a1bbc6018dbf21a60c967ce8ecb1ee637c479285250c450966076918f003a088c1038069017a01fc40b90d31f3a3b2c2008f731eca37c40a58325026619b429288ad1f99052e7ce8ecb1ee637c42928d2b0c4615ac7928c791f1103b606681a910ca0074110822307e2052c6448af504b2) (ReplayFast.packedGroup 6 0x32e8d191490b2102c647881c1146602c42168edc816328cc2168a330c36434c4788a0f0b520d6c16e85ff08e2070436f84df13621e7c3de843b052222140e6837515ea28dc8c4864b144a28bc19b867b12ce0f143ca83d1145102768568316812b05f419c8966812700740134077803a034a011c023010501d61ae8b832105008e1ae8041008a0d1402c8077004601d203bc35d22e217cc1a34075808a016402081cd06ba01d43769019046e375c00640758932404c006405981e20c72026d2e505aa173c28f40298c662602011c2b7191100364d78a0f051628ca004d18f0012013400e805922e201fc513400980ea024c0268029001a002401180cd0196107c00e80590aae1554137930b04ea10dc05883e300ee0d7c18a814d046617e450880f301dd01de137822722e22b0c25c832105624d643de875b222601dc26a8ad480ef0d3426b8ad480eb00740068223044201640468ba50046032c03a8077019a1c7c04e826f046a28442e789e504fa09d42eb85550aae4b2c120809300d245c40148b7b0226013404a86e30c1a0d8410380bd086e286c35385930122054c1318a9716662b34595409d809a007402c91710442088c13e8023083e024c014806916f6044c04a89b70f821e0420f801d22e201a421b807f148e439c5214093809a0024011801d00b20884111801d22e210dc596841f00d22a6c04985eb167901360268aff0f2201360268029001a008c06680cb083e007402c85570aaa088403a8077044601a43738133174a023438f8b7b033e027446d87c10f7a1e043ad807f02360a3c0a5826f04ea07b41138097046a0c8450892cb0bae12dc540911314f1052e20f8437142a439c50c411b804601a408d841f14c610dc8738a528237016400e822304422dec0cf8ba50046032c03a8077019a1c7c046800d0aae1554137827503da089c04b82350642284496585d7096e2be48898ac8813b1b9c20f806902360a3c4849123073e027208dc41f023504ce02680290012008c20f8069086e04cc0a5892d1286251c302921e82971b9c1708b1925c22c6a099c023001200a40268437083e01a414789b70f821e04099814b155224220a5c2e114ed04ce48382e1151d03be02c86070a2e0074006827504de155473b8e1f047e176c1af86350e8102c603a807707f2025c85b92350bf234042268cf0809b016400e8221044609f40049171009a4c74158404d803a45c41708a77051e0ac2014c00906d20134011801d00b245c421b841f00d22cb401480b1167900a60c18185005102c6004801d00b245c402682210446024e13e8ca8809b008c00e805922e210dc4138f29001a107c2ab855500d219cc0e381c10dc602c4499804d14be24dc877875d00fe23d413782750676089c1908292809b060c0c289350053211c3bf90e6801b008c20f801d00b245c403b80690b1200a44138f2918be10dc1f88ed51ad6003433981c703821b8c05885bb12661f643c08aa9126a182c07240298b120024011841f00b20034014804d01de024a08ac26b249103f63748c9b0b2a282a049c01d22e20ac2026c0290012007402c91710562008c00e805922e216240068437009a008c0048589001a00a421b841f05c2024c9304029801a1624011801d00b245c4110822300d209f45bd811300521b9c08a81330b1210dc07e888e82672dec089841f05c603e45bd83f12536383208ad1710b1209f45bd811300521b9c20f8115023710dc8749122822b162420f80efa4c202c62d485a7013b10dc4834029883e025493080290b52241204ac41f167e10dc59787a5073e1aa48914029886e0132006c023019a032c00e80590442088c0068361174a023442f80290c7e3c2c50882b9086e080a014c01d0442088c13e8059011a2e9401185570aaa01d403b83f107ca1a5423e9075057e173c18b8ae8801b002400e805922e232a2004c023086e0074111822100b201fc10380bd1daa002431c80291d9618e42ab8555040e3dcc31c80bd141a1ce43858df1001a32f44dc906d1f1100a67658f2501de13e42968deb1e123dac04481f88013008c76a801d0446088403f8207017a00240148085012a372474f8ec71d8a3aa401c809c812b02540778aef1bb900a605e801d040e00a406680cb016202540778c4b1bba13a47e685f902a64dda077c6231bd637646f6803f0a8217a2058c0cd019600746088e9f1d5213a413b88330bf100a60148dc91d3e3b1c7548155013b475c2a080550c7a48aa014c029012a188c07740958a5614b47bc40299e4e38fc43c8f20801302c4190801d001227940ec80231daa088c11080590aaa155c03f80cd0196107c8b8807500ee02f41d380950052021411a80970b660fe4057809102a605d404e8ecf1d8a2d04715409d813a03be6f58df710f236d204acbb9182231f48ea89fb18e100a6014871f22e203cc04a8af08163002400e805922e203ba004c023003a088c03f83f1016200246088c7f140631ea058c01d044601642aa855700460fc42bd82bf03b203348b8807500ee03a413585a11966387c05891e7051a07ec648819281d3028c123409394e616a4547404d911e29cc431402380b200741118221059a2dec0118ed50aae45c4049863918ee013467d8a4115723efc78b8fd50a5a00fc1cf854100aa30341058916809b0074409804c8127)) (q (ReplayFast.packedGroup 6 0x215c2aa854901f637943248603114a0a9c4b182df08010a9e7cd867711d90a8629a82a705424922153c63b0cfa1a240cd885720690a866a480d2853315d42d9426384ea2a6413741f78b624422052ce99058238cc1318e871b8207dc74e80a5054d098e0528d4703ee3a7415b8e7d07723a142a381e5080e38f41d6820d07c611dc6e084c104ce0e2a0fbc2b71cfa0a640528d47056e07dc07882631c6601fc73e8e9907723a1464f82250c5a0fc4260838a852731342af41f784c60a4c0fb42639c66085c1314293856e39f4719852d007e01fc10381e10e721c2c14980bd1b8238cc03f81e7197a0a82149c2b71cfa38cc01f852d00fe081c0f087310f1a0a4c7478dc107160fc41f28e9b1d0e022c06684c324e20f22149c2b7052639f215bce3305820f8474383ed1d360fbc74e8dc1056e33240c042c19d1e02940698430857f473481d81e6857b104c3f389891dc2006461842b7814a351c2998207041a2ecc71e42a783ea351a0c0c08b194206042b58267019a131469542a19c8e31e474342999d1e0a4e1de8263814a351a12cc20700390296719801d231e39f40528e8f04b23b541db8e8484b3370412c8e9d04420ff48c78e7d1c7a1fdc39c8771040e02947478b871d0e0edc5d68e991d0a47f41f584c084b308841fe918f1cfa38f43fb87350f0a1ce43cc807f040e14b40528e8f0b1216e40c492010b1e16347438e470ad231e46e08275018a0c847e6884d08690296052918f1cf90296004801d040e08841118e331c7a398c3fb87310e7a106c82680a51d0a01542a0813124560b241658e47000e0b1c1878bd104870bd445940a5803a38cc1108e3d0fee1ce43b8870b0e621e3403f852d007e0abc76a8e8707fa370404591cf233e0f240528e9d09860fc474d42378c7217c211ac4bd13c1084e265821284674b744dd85588017002c39f4231898e0e2a115c53516c907b629792fb03da156210cca29110a288c5198425145901e603c82c284171054687841683db18fc3178e1282f705ec18241e7806e09348eb40b1826a28c40588a2c83bb1bb417d8766830b16fc92d40fb8a92253a039c0731d5903d61f8827080e703d478280fb1e5601cc10f84fa80e73c8c0c28e4300123594094821901ea3c142a480fb1e5614cc01d80bd0ab2186c03f81dd0e721cdc380875900e60bdc02582c923923cc20c2c0fb235a3caa07dc0fb1e6a0ef40c240fb81f63cc41dc81858012359207dc0f50da23c1207ac00903ce02f46b2818501f63c8c07a8f3b03da3cac79b83b91e62151c0fcc53123c507b60f687390e0247ac5658e4283db08340fc40fb83da03ea0fccde119420fbc79c40fb98a206bc07d41ed86ce3cda0c2cd6503ce3cd41de83bb1e563cdc79885330a8e156431c864501ea3cea07dca1d1e6d03d679180bd013e1ce43808f0523d6390c03491ad1e560ee47988225154a327c7ba409f8a5600c410c81e2809303d42ec84772159001e04f8d71000e3d5c58291ad0091027e04f918f1e9d027e02480090082001c7ab83b722763d4a024c0071eae07b40248d71231e3d3c4588f5b23fa0edc7a94049800e3d5c58281851e0e3b041068e4f000e3d5c0fc8f5500923d741f98de71ebe030c133820a8093393c0fc8f55070a061478380491d8208340f6803b000e3d5c0e78de70186022c0ae809f0e061c1437886ff01f60dea0fcc1851e0e3b0410680071eae0fa41f38de71ebe3d74061852704ce3d0a0f6c1851e0e3b0403f820903da0e2c7a741ed83f2393c0f6800926e507b60c28f071d82082403f80071eae35c406381ed1eaa379c105ccbd0e161ce48c141ed830a3c1c760820900fe379c1f48f5f194207b439c41f9800e3d5c7a983b71e9e0eec8c78d7083db0f9c6f387331eb9068e2a380eb186611dc22885090cb612a4205855e8313149c03f8ae70fed001e0c28f071d82082403f81a31e9e14b43fb838b0e721c2c3b880071ebe0f941f88de703123d547ae80cd0182127c23381531ae23d6472781db80824082003cec1030a3c1c0d18f4f0fee1cd43c287390ee21c2c3988745041201fc1c581db07c6379c7ae810f093e119c78f8f591c9e076404b81ed0b1e34ac27e800702c213247a58f1518f22cd437240078fee1ce4385803f0a5a082403f8001227a0a44003885483db01fc6348675099a3d2c00080c11ae201045b186932041076e0d18f4f1d82061478387f70e6a1e1403f852d1eaa1f4439c870b0e621e3439e82091bce06240fa91cf052235c41fe90271daa3d4a0d1c1851e0e3b04104807f07de0f841f68de71ebe3d547ae8ca10a4e15ac04580cd0e6234ac3c69158830b379c57e81851ae106266f381a31d810616760807f042e03040c48f5f030a3d3c50683bd0e723d5c38583e5034732f47aa4185830a06247af80c100d20a64433418583123d7c0608ec1042e01fc2a481851e9e46b472781291e923d6c10f864521910616760852d07163f3407f8153030906260608ec1042e01fc018852712b23f3439c81530e021c2c050800700e606247a489611eb5062609481858106393a0c1c9570662273a0aac64d065613ba08dc5310c72046c870414d8116403c8a4913c8297246409a82ef15a104ce3ab86e90aaa155c34f411b8d1619fc57d891082271a74079c6550ca62842077c76d072d033601b91c3079d) (ReplayFast.packedGroup 6 0x2ba123c19b048d018e0cd8062882f066c64340658336019203ec19b00f90d4e0cd83528827066c39643dd833611521ecc19b17150f4e0cd8592879b066c5d043b5833631021d1c19b18050e860cd8afa873f066c55f439b83364a021c6c19b12a10dfe0cd885686f7066c2e9436983361b1a1b2c19b0d7d0d860cd86a686bf066c29e435d833610f21a3c33f09b64cca19fc4bb22ce20ec5af84cb16b9093e233824e85ab066c50d8bd484f304d44428a3314462c8c478423d834e2ab2014c19b0c7e00a20dac1b51611084e3de875b042508d644a84008427416457941f787a2107203cc19b0a5e18d4315855506a6005c6e9400380f239946db8003231e34e2001ce2d03ee39cc4ac87390e1607dc73982131cd61f1c7208e2d04ce149c01b842b1cd2030c001920f0e621e6c03c8e650a6639bc1dd8e670a8e42dc2de91f900f239945f48c3108e239b4221844709860f9c73842139c5a085c03c8e6505aa01e473281f71ce638b40c083e11cd101e603c823515fa34e203cc2351a721ff471b82351a72084c728820f1c5a1fdc398873d04f2399c09882c90596392419f823d0a120d1c03c433f83ee38b43fb87311cce01542a08e6f1ca2083c39e922b1c8204c416482cb1c9215141ae8275067d0d7617a8375092e065c45b423d833607dc71687f70e6201542a08e6f1ca2083c39e8131059639249158e41059209d4051823d0abd0cfe10981f706ba39ca13cc2351a7238dc7288e2d042607dc739830b00a2151c13e833f04ee39041a3898d04f20d769838c79031239a21a3c55717a10cfe11a8d3900a2394419f855711ed0cfe2a3898d042609e43a641498eae147c11f865d029108d6716807f077a085c7358a0d0e621e3419f82351ce10cfe0cd807f042e39bc13c80a30eae0e2c23280a5077214c417e8e670a8e0a4a13cc1f704e9093e23280a4846b084c0fb8e7307c610e4734920d1b6d084e105819b03ee39cc1098e6b046a399403f8e2d001234e410b8a0d077239bc39a8e670f0a1b4471b82791c82093c13b8667135a0bf40d7822484f307dc7398c791cd207d46db4235842639ac0fb8e73001234e46db83e11cd207d47164213883e092a0d5c3f1035507de0d581f707e239aa0fbc1f71cca0cfc0d58db703ee39941f58e69076e399c76a827900a107de1f981ab8356084c0d58db7231e107c06988bb07fa0fa473481f722b6081c11a4279840e0ff411acb871c59084e1f78e6a83a70ff45c341ab9ce201fc0d581d31cd622ec11a83d11b6e05f406282790b4213c440d8213119109e670a888c846b0fd40e9c1ab1cca39c403f83e5087236dc0be8e6907fa022c0e98967046a0f2425f84c3111629ac151807f071638b211ac07f0f1e1cec1b78207141a38b20e9ce691cca0ff473880f11ca238b4045807f0a5a08540668a0d07161cc42618ada8357066c7328e7100fe162405e80191c820d1c1f28db702fa39a401c91d70e061c343a2878d0ee6074c8de813f04ee09e424d8823014a38dc2e681ab046a0874469828f01e2205c4478990868f39940048e6b067f0ef469c427b833609ea15fc3ff057d0cde1b1832d0642082a197c63b26510c9639b87cb03090c7e40588751ab9066e0cd835d1165066e004819a823f152408f41838306407a180d2c9203d0bde6338d8285e311c4307403d818e33b201ac0c7111900be01a802f007a3482177c95508d211747fc42e79d0629942338ffe85b30e0c27342d587da39c2166c019164d0606293818084af14943e8423d8d7208f20e1c61304ad06f60e181bc858f06ec19742c1870a358215ed1fb14410a8629885f685370024673423d8d8a08f2136c531137108ee1b08dce841709d40d2c01904d9060e62f92c882ab0554861875e81fb011481040d18b36300c42b80fc8033002406881830af64a24105817f181e0a840ec80cf032e07241a5829b0b361a14348823b034a034c00c8021086e0fbc4df89d508a20cfa146c1af0601082e0c1857b2512060c068857b019e072406983f104760a3404ac07f0129060e06882a10af609ac2d0859f0012034c9649069086e0fbc1f883e51a9245f440b81830a9e447c1698457062e020c1bf8b16830709ac00480d31a920fc40688182832708942a482048307205c0968817259245f41128549040a400419c819281a315ec1058c89054e09ac120820b01a20a842bd81d90b120af440b82c1003a01dc83483ef058e14bc2b08bb325b2182421b863f129e336483283cd0fb60b340c189de859b3d9c7b08f690d923b0a163c20b0582034415e801d0b1214bc5d9894f07b90b0615e857b04960b0411f8019004200240cd9069044a14bc2a49311086e081431f82030e8d0b0615e824b00120d7c2bd81d9044a14bc2a49311086e363c8d48592857b2eec07883ef0736034a105c5a104150ade410807f12cd082e892865918f215ec60782a70542076424c86e91e0614bc2c9862f10ae25bc21b82bd0415057e0af8c911be6056c72f42a7801226a2125c00901a503460e4857b001203444d48aa681a300240e4857b03b209ac125887b2512004400c80d117163202150c00905421a2433e857b03b216846078857002e08aa150c2a10b82205c29a857b03b21624924824101a641a4964819b083e10dc1f783f122fa2ddc30486350a7a18d431c8f290bba))) (q (q (ReplayFast.packedGroup 6 0xf8428d454f89ca0f848cd85091866306c13d8cb48a77011c64984f707f113f633785230a762fbc60b866f006e099c8c88b8d12b21dec1d4c4e509c6012c10b83a909fa0bba29dc3e109ca46b428ecbe70a372fdc13dc2672059039e023806f01ce32b413d83ed1a1a11a48d68c0889f3022c27284e126d6146a13dc04701ce32b41f08cd50a66022c02380e7195a139427083c90f161ed48cd8c090a360fb468640e7808e341402380e7198a09ec8dc8cf689ef11dc2038b4e84f7011c037852908be06445c28cd50dee0f8c3b7813f1a19039e01c806f0a52011c0738cf708be2f5c5c240e7808e0ee45d1800900de14a413d8d0d09ee11ac60481db22860104073817306d113de27084df03222d742528cd484f7011c03784e109be04fc232876f0f6a13440a9815d03b6302212cc3e119a1079e1f18ca681930f945db8c96808f13e427b8c3900de03242a7855f178209645f783f1194e2edc3c7878b0f0e1c3437b86f501d2011c64e845b1709011e297804681d307644048c4f182e02f40f340479872147464980e9008e147c2ba827a808f1394271853b0752011c0258b8d0a7b00248a140e98a12145c28880e90351147661984770a7a144428b85090a3a0eb420580af091d13de2af854f09ee01bc294857b0322117c2328593034633cc075859b198230cc23b85110a3a0ecc44190008b370ee42cbd2ad173d164e12c859307e22fe22c9c4e509c2153c2bd808b07921e3c386806f0a52064422f803907e22ffc03f820f23762e4c0a981da8af703240378bcb0af611941f88bd88af7137c03f8a588abf153c27c806f0abe328c2948cff03222f4a2afc3f117d5153e12c84f909ee03240378bc91802325c5fb854f07e233422a7c4e109be04fc232876b0ede1e6c3da8b8509a2332c0a9854f0aa332d41dc81db1721153e2778465027e1dac3cd8b851996199c667853d8fe630ca12cc06f019213dc27c82588a37138426f936c84b313fc29e851b17822f2429783f120922f643b5876f0f1a1ed46168259176a199c924451b8a7a138426f851b192e0fc48248cd10a3314643b7453d88d611a41f88ca68a37146c29481908a37138426f83f1176e4b0c653451982ba49f227fcbcb180230e4294846b032113e627b806f07de14dc5e58c0109f20fcc61a44f989c2137c5db878b0f6a466c5fc846926d913de064806f07ca2f2c27b83e9187113de2bc8c890cce13bc1f58c3489df138426f813f08ca3892064c0c907de09045e583e918022954267cb93041f022c5db903b0905032626780f1019230e460f852f09de081c1078bb3185513be120838b182906465db9053233d032606480f100de0644636824107ca325c5db84f90f1d064606480f1099e0904037852900720f941cb876b0f1a2edc63980390a520f941cb876b0ee61e3439d8bb709ee3072064c4cf178209040648c9f040e13ba064c4cf17822f142c4802b0d6a061c0c886ab09be2d841dc85bb16fe1f7c0048711019222f2277c38b175d133e03784cf18720fc403784cf1782329c234845b17de13bc64e44f98e76305c27bc52b09e308541e744ef81d630e412083e5192e022c5db878f0e1a120c9568b8c899f0904232845f099e068c61a8bd919e600e41f28cd109de2edc62b878f04d61cec6148b4b191913be2728089239a1e3c38691bb0906054c0ed8b9e899f133c1f88bca899f13bc27884cf07e230545a587310f1a2edc1f58c0089e309ac1f88c1889df11ac27b84cf07e22dcc5fc44cf87e2281224fc73b0f71096627084df099d095e5d68c14834711942358c0480df30bc0378d1517e6095c5d383ef19620f9466b8be3176e1e343b583b9198e0fc46888b69093e093c67c81a31a11095e0378d1517e60fbc6588257185e096466b83f11a222f8c5db878d0ed62da424f824f19f24da4684425980de34541f28bf284af331c0378d1517e6139427183e517c6335c5db87870dea14bc2e4816b189108a603f86d2841b473c815825680df30bc1148259196201bc1dc8cc680df2f8c1338229006213941068cd7239e4d0c3c7806f26f9083611482591962151c6848be304ce2fcc20381e507c60eb46248d1108ee08341c5845919f113ae03f821703c109665f1822917e60f840fa8cd684532e9c5f1826717e613948c78cb104b20f8c66b91cf04521e3a12cd18f0b122fcc1fc82af198e096427284e315fa312402a854107521df439d8ca117c513a616f874705d901ce044808b00e5139e26b84ff09210a1e9a08286864f2b44562832715d9019603290a8899b06bc11244c38b12084a1ecc3d90082033a260c009035e158225fc65906b90bbe29390ff03c10a361778955014a116c748419b83360a32068c19b01a112f60cd8d2e846f066c11b41ed833607b20bdc19b02f50a4e0cd82928457066c11541a38336068a25dc19b0d25046e0cd811a81d3066c07441af833606ba25bc19b0c0111ce0cd8472814f066c05344b18336165a254c19b0aa106c60cd81b08913066c54a447d833627d2227c19b089d0af60cd82bc8543066c1504471833636f2136c19b04d90bae0cd82ea88af066c6e9440583361012101c19b040511560cd89a688a3066c4e1428583360a12226c19b0d0d111e0cd8b828887066c2f8443d83362a1a212c19b134510860cd89be84ff066c13f40af8336) (ReplayFast.packedGroup 6 0x409c148800082e7011c0b7c63917d504ae023853909c2137c0b784d109a61174095416f808e14e43d887b50f361f4c0b7858f02572ffc33391b281fb032402d80fd180204ac1f78cd48257011c5658bf718020fb4668815d00fe04ac5c880c100021c2c39c8959183904ae8cb804681fb04ac02383ed1596465c1f780fd02e62e8a095c04700fe465c267410f80fe042a07ec04709ca138426f91cf029e1e2c5f38c290f6a0574269866701d30bf461240e782563002064c0fd00b6039c0648c3718720f9465680e9171a305c61b8211018230e41f28cad12b2149c39887390c461dd4385810f189d03a603f8c39055e324c0b5877d0e76305c104898e8193039c61b805b01fa03243da80470a62329c61c8c97176e05cc3c78787171a0fe438686f5031e03a40b58c930a8e264c81a8b3b0b9615dc6358a7481cf016c023853101ce325c0b981a281cf011c2988bb3008e30e41f28cad03ca324c03f8221171a305c016819119461cc431c87750be6199c1d440c98e121cdc3bc878b176e325c0738c4f021e06c40648cac8363011c2988191034717245c6419192b2305a087c585012e01fc0238531194e30e461b816b192605dc1578547080e003c00d8b8d216e0f7c06084dd0ff604245f740e78f162edc64b87491872064461b810f01cd0646044870900fe2bf42418b8c831f011c27084df0cce1a5c2698161190505ce03f820e82df117422040c9819230e207ecc3901fa016c0b9816f182d05ce1f18c3882df053c64b407d87b6316c28781c3083a32ec24c84ad00f9042e5db903b237503f61f88cac81df01fc27840e787ca32b2037c5c701c60e3a02dc04723da2f4a023c05b01ce03bc02383ed17b1011e02d80fd1756011c5ef80ef01ce01bc2348c0b07c22f2207ec05b01fa2f3c0238bdf01de039c03783ed0df22f6207ecb9701df016c5e0806f01fa016c5ec846526e201bc294805b008e2f7c5ec80ef171d03f6073805b008e01bc1f18bdf17822f242b5936f0f1a1dac3e790491756016c5d7805b008e2f7c037877716e62ef2073c05b179501c63da876f04ad016e023806f00e2301c02d8c35182a099c0738bf908d2057467e87ba81cf19bc27791ad1871016e038806f008e301c0738bff17d6305407e8c3902162fe4075814f1802109c23b8bed20ae1cc41dc8775172605ac125914300b630aa0a7c4e5029d03f61f380fd1801042e0738bff17d6148c27084e30722412423584ff0ed61dbc25281eb0eea03643e58b59184611dc95c919517da042c4a240fd89ca473c3c7873b0e1a039c5ff803704ce1eec8dd80fd17f1039e0738c390256300437c83e7186904ae272814f1829039e01c8bf480e301bc073852300e204ac01c8bf5072e06443b787b5171e05bc66583e319e505be038812b00de039c291819109c2138c26f816f02e60f8c5fb8ccf16ba2d6c26b84770aa105ce01c8523072e1dbc3da8b8f0ee61cec82b8c2882df01bc0738071025600e429183970ee61cec3dd876f0f6a2e3c0b783e3185105be01c8523072e1dcc39d87bb03223072095c07101ce01bc095816f07c20fb40b980f9031d05ce095816f07da0f84668817309fa333a0c7cc1d19a22fdc5c7849f0f7505ce0b7812b00e2039c037817319962e143ce87b3171e0fb4668417387c205ba085c6ab02d6042a0b7c12b192e01c4073806f182e05bc64e86f903cd05be1f18ca70cde2e3c3dc87b50f6e1cec3e987e516961fd44ee8c83189e322c62e412b80e201bc073852309ca15ac8e7878f0f1a1c3439d87cf0256305c1338cbd19420a8c2c6412b87da13948e7878b0f6a2e3c37b8b8519e630a427291cf0f1e1cec386803704ce1eec8dd8c0501fb054c07e407181ce01bc272827b00e204ac67f8259194d04ae03880e702560fb40b783e3192d05be2728c17029f473c90b878e8257139401c812b07c6333c8e79343041a1e3c151873b141a3092095c267184901c603780e70a46146c038812b029e13941f18c9700fe40b20a7c0710256053c03780e70a46139401c8bf508d605cc0c781a307c605bc28e41a3829e32e45fd81a309b2139427084df07c610dc26a8ccb118a268404d902c8347053c27084df16e20ee426b8437100e2e520c7c477081a11fc5fd81b1010505ce27084e309be2dac26a8b6682d71394271816a82df01c4095814f092211dc23d818f03b601040b9816f097a0da403d418f81ce0f8c037852309ca01fc8168b91077232d20a7c4e509c2137c0a78b568257146c13d806f01ce329c0d1803917ea33cc0758597007213941dc8cc109ee08a466840718a3609ec03780e7008e17840388ca7034600e45fa8cf301d6329c1fc84e109be04ac1e8840916de18fc1ee412b89ee330427284e109be2d3c5aa885316a211241dc83d7173e284400e407180de039c338827b09ca13840c58187031e137c24c853b12822d4426b899701fe0594392871d025601b403888b913fa45c45a98b2d051e2a8a29dc06f01ce138426f84370a76135c57b453b8ce2062c0c3818f09be247c45489850df601b407f871a8a3709ec07383ed09ca096661490570e621e348e7825884f701bc073852309ca19bc232845b08d2146c27e8c9d07c2308413d8cca8a371194337852309ca328c1f08c2504f6333a27ec0e700de19bc25c852309ca13f429d854f17ce)) (q (ReplayFast.packedGroup 6 0x37d4294811b011600a47c5411b80fe35fc6fa84831bbe1c346d3877302363e5a0e1c4370a860a620a1cca924c20ac207ac009002e37fc0d78ee70a864b0200bc017036215d42be83f9015a15fc34c80f50145005e00486c50d7a050c99488430a62150c365851f0b9a070c0ed801707c64aec96481e795423e020edc08303920f620e1c0b706bd005e2a180090d8a1af40a19329108614c461d81b10a3e173400b86bd0d8a4b24834901f09661b340a083468363150c35e86cb00124c9c6f185330362210c21b835f0afe0fbc5d441b187de10dc99380091bc60fb493791ad2592407c8b880a30a862ff42d9405780ae10720d5c21d1fdd068e7df8ef50a7e0e2a0cec27504de0cec0ba866a83230d345c48350831f010431482f700ba2d8a0c5d1c90449061e1c083831f7105ce127838a818b34940628d94818f031c4ae416f8076333439c87170e621e6c4ce8923098a4112083c041228612ec083416b8566067208dcf771bea00e41cb845f08b23e947d08639211a1d5c31c8c3b10ca06a408d41678a5247420a3c1472106082c1d341658b42028a0b1c2cf05a208920a3c697088e1a34340814713de2ea418791ef00424cb20a3c4470bda036c340869723da173c3468743258e469c161906304aa0cf41878013003611cc811814708362abc5368d42828f2abc53680091a8505167658f9b1f3a37c40c08f88828714c41bf855c8283102c1d6412b8022050a015c02b20b9044e015872a822300ac35b410f80561cba085c68d0d020d7206dc56301b504066838a6881fb1ba408940e98b2a151c25b40e786fe456a06dc345074d035615e82d52169032e06a80b71481032674182e7049e3a5a03ec6e302c63ac2038c07f090501be29883a10a3d016e6e291c8808f08ac33e8b3a805701bc03880c900b6011c27284e109be00ac03e8b5113421e841c98437118a026c9bc80cb07e248cc26d866701b6056c5fb902d1811036e2728c8f205a3212065d37909be138403e802b1342016c03884e516a203243d08437118a026c5338b6d00de0e4406583f908221684135883b18ae3344148874a80fb01f426a807107e20f8c06d805b008e0bf407e40db81d2011a03ec07f00fa01c427284df086e2b8203ec02b00e203241c8804709c6137c03e843907a20fe429a80e712ce298420280cb095e036c2e6869722a6168c30586ed06a5039e038843901920e441e883f90b42011c3d783870b9612ba06dc06f00e203241c8805b190a06ac20884f91919032e037805b02b60584602407d89be21b2015c06f00e2137c3fc843700560fc403e814702f2072c436407d805601bc03883f10ff210dc27084df16da23141528b43095601fc533402b80e2054c02384e109be00ac1f184d709b22db45b882fd00b6032401c8d05199e162c085402b80e21fe421b806f01920e4427086ab09be4a6c1fc840707a2036c462802b2676447c5b78b1d0ec62522015c4e100e21fe421b84df07a223145b680db080e1024037817d06424a6c0a9805b019200e402385dd00561ad435986af03161aac03e8141028a2c940658b6f0c421fac3f8875b0fae0c3436e829104c215b411640cb8c1618dc209848c80fb138403887f9086e137c4628b6d00de05e40e582a5168501be03780e7019603241c880470b9a42c43fc8071086e202404185cd09ae051c1fc8535029e0aac806900b075601f2073c0cb00de03241c8804701ce484c25783f90b961eba073c06f019619ec02d80c900721354073810f008e032c17e8cce81cf01bc26a84b901f201c402d80470bba1abc272818b030e1aac26f80e702ca1c84393875b0ffe19e45ab8b29086e0c344648227013629bc1f8826e81cf137c563806f09be13541958b0280df138426f84e316ce011c8c680cb00b6039c8208ccf19de1d0c03740e789c2137c2728b5100e2011c1b38437118a2db403f82a514ce2d0c071c273010501be6318bb70ea601ba065c7f901b601c402384e109be101c06583d1231a458458e40cb808e032c1e8918c819701c420380cb01b603e407191ed008d038e02385dd09c2061c35584df090a1e9c24386c3033e12cc5b781111291036e9bf938081970f8c038c173008e01c461185cf0be901c602d812b180e01c402380cb01b6038c5ff816701cd032e02d812b180e01c402380cb17f2423450282690192149460a92470e62039c3cd816b02022ffa0b5c4e109c64d920a6c00926cd04ae038804717d641cc31c804680e3032402384e109c604ac603814d00e2281434b814f182a2ffc5d6876b0f3610fc2de87ae80e3053461a80c900b6138426f816100e1053e2e68796829b30d4064845917fe2fac0658bf9008e17346198bed01d60ee49568b92825703241c891048197016c064803909c2137c0a78c07019630d423385190fb9032e023812b17fe016c064814f180e14942e680390a622fac31c91b30cce19fc345869906fe1d5c502851f02b609a4065814d18321614600414f808e04ac5ff85cd029e05bc8ee414f80b6032427084df186a119c0ae807180e21342095c05b01921184220879d0dee1e243d9876f0ea2301c27084df176e30041f5936d186903f6667814f1a09032602380c901fa0fa429c8acb00b60f841f38bf9186a301c03f815d02e604ac2ac85610a8e15241038bed185605ac3be86fd0e1a) (ReplayFast.packedGroup 6 0xfc47b984011be23e247cd86a50a5a00d40664043800a009c6bd80890442090476580431ee61bcc0138d7b00a22834398878d1f3a03d47bf82af1daa3e241fe91cf1be103d60448f0f04823b2c0218f730de6014450687350f0a1cc439e8401007e3e742938809039e1504813824902363e242b5900f01ea0b643338f9f0b7a05cc2f9411b8de601441208ecb00863dcc50687310e7a3c3c813824901d3161404b894d11650226013801d1af501461038bb30a25010e0138d7b000a051410380430a2500d623281611f3e053c7b24005804e35ec002918f1ee500160138d7b00123e3c03f8ca5004e35ec0028f9d1f1e00741038ecb00fe0e440048809076e3dfc2a3830b1daa017481a8349080200d47cf8dff268a21e42258081008206b201ac0271af617340a68234800b009c6bd86f30b923e3c2dc8391004e35ec00488090de63c3c765894b000a06242a3830b1daa01447928f890ab2103c8e990b71bf60f3437688b2804f00d47658df100d22a1449d80271e4a02247c783ef20c23dca044c069006a02248ad822512763b2c6f883bd1ee603a47bf83e925ce074c7c440e9804e3c947658df1077a3dcc01a8069150a0afc08d40899be2009c792808900d224ec03f8ecb005a151c2a493391e1e092442c4027806a01a40138061842240d2013c035004e00641358242806b01fc7658df1005a01a43798f9d0a4e00d412782071942051439a8f8f0f0a30f421583bb1e4a3e247bf81d90b0a151c28f85590242103c1368f9f00c20f9c7cd40359f3a3dcc7658df100d207d41de83b91f12093c7c78f7f19c205da013cecb1be201a40138207044a03a47ce803503ea05147c48f7303ca389a074c069150a009c103807f1d9637c407483ef07d23e3c1258f89111a108c5c340e980d2009c05190c1150a081c7658df10de63dcc29683b90c463dfc07492491e4900d67c7824b0069093e6bd824f04ae3e3c1dd88e31efd095e12783ef1f3a0f847c48d7b1be207d4765424f9af63dcc37983b925523dfa116ce0d0106000a0edc22d0e9a18fc32290810c8a0bd41a783e1045a202431f864520d6076c0cc80a30302238c20e422d8c7e191450f83a6845342241bf421d87a60e8a10bcb3102f908464618560841f4d4c9aa420993f232820fcc64306d9070e6ce83ff1b2506e62999327221215620c0cdfb07a5057e5808224806b01fc2dc8034828b0fb41f0814482830d641aa83571615021e47288dd11ce2c4447040818102021c72c814107da394a0a0c0810282398404383f11cb105066da815f1a6e00e41c88081010e39641dc8e551cba151c1f181f91cae05043a8876b0ee61e3438691cf07fa10e405e807f2415057e004801d044238d471587f70e621e340af417385d628420afc081010e396421c83fd07c6473c72b4081810e39640af8e6107de02041078d3682bf020469b8e2b1b6a021c72c81f503860f8472b4081801202040dc8e551b6a397c0af8e611c56149c03f80871cb2081c11083cf030238d43988e5700aa150439e83e12456394c71f817318f23e4417e8e5c8373057c7308e2b1b6a397c0438e5900a20abc10381811cad021e0438db4818749bc85d83610ab1021e0438d370412463c72940879c5601a41048e53042e021c2938e6107d2395c5c383fd07fe3954973822511c5021e10b807f018600b41048e5309d60eec66187390e6a395c38587990e9e1e141f48e610b72416c907858d0b1e0aa4043856703720cc454e87e3056a10d2107c1c31c55082610483bd1a6d082603f839104120edc10380511ca9057e8c7807f003a081c1048e5907e20f9472b8e2b00fe36d4729852d07160334504815f1cba1a5c17e42099ca60edc72e8e550a8e47f40fc8e2b14720e2a0e1c07f1ca6085c1c58e5d077a0ee472c8e550a8e07e40a0c547147211dc0a081c2801b01fc006407d81fe132403e42018502070c06441eb9b3e3bd20f0c42d136d02de0f58207016e0dbc00e81e1129d07de2a3837f03ee42220f0cee70a9207fc100915b041102de0f08207003a02dc0e68a4e806700e4019803f1a310836451887311521d7c4574209925e0df20f0c1e103d7081c50e82fb003a07fc54541e1840e00743768a1f03b622ec10d41db943e10e20e1cc3108ee006c238863f091d06c65bd82de82370fa47c440f58ad60e140f082ef0bbe1cc206ac5110409018603f8bc280531224922863f0351005e00b80ab0ac1005e00490690d7a03d43228a1f086e070c00b80a300522dec11282de805315341374017823610dc07a8645002e06c42a186c50d7a002405e807f00523de46fb803903b63e34905870d08061dcc03084211b4e1d4495d9001147100a605181c3086e03d432280170362150c004802903b60fe42d9857f04b609c46ee92e91b4e2dcc6ec8a9f04ee29fa014c11b086e03d432281b10d8a1b2c06a8029001235d47b681f51d89035603f811b038610dc35e80f50c8a002483492c903621b1436580bd007207ac1e2808b24160fe4381870d0f1a1dcc3ea935b2092403c24d866709b607241c6841701aa39541dc8d3683d700e408d807f086e03d43228009017a07ac050870d0ee61d4422f81db1aee3e1c1dc8da71ef507ae21b854303b637f403941db886e03d436286cb0051046e0e1843701ea191400b81b10d8a1b2c0048f771f4a)))) (q (q (q (ReplayFast.packedGroup 6 0x66450f852f2182032c03780a90aea3c2c0c58aaa819714bc98840a9a0d6066429790c100de143c2bc857506a6106430583ad253901be02680a880c701bc021806307e20fac06593410dda00748358199040e20243f98c5908320162065c06f00864e1a037c01d009a007410383f100de092c1208431034502a6376837881133224054857706ca2192037c06f04760222031c06300de08ec0318089810605d4851406f81e2038a031c3f107d6018c34d806f0b32167c078834109b602248b493410dda06544048379188e2c5455040898d3617cc4de84a707460dcc29f80cb086101be03780630d360fc41f58dcb084a4d04376906b2102066426d826900fe028c4b38ca513de10641ae8e8b0c1603fc479406f80c61a6c1f880750fe601e4847807f194a14fa031c063047601ba03cc2ff001901be031804305ea4e1a031c3f107d616842cf80f1102e09cc17a837502ce32fc0ca88bb03ea14fa02fc3ff0791016645d831a809b09b42c4853100f217cc2aa862b0c6a18e41a98457036e045414a8809142201bc2e685a500b2463c110804d00be0f941f88cdf00c609cc0de92b701121a92031c221231e0cfc0198083105a3c7409d405f8aaa064c459906b032e066412a815f0532256c7ef83eb067e08da02cc0790be618d42aa862b06a60a544048a110b9a172c31c826d0a62115c0db8ce5044a016c15181e704e6017c0cf816d00b1017e298826d00f217cc31c862b0c6a115c0db82950aaa0d4c404822519ca016c50885cd0546172c0f382ab04e6018c0cb817100b30b4c06a88bb00be0fa402c40d597ba21a2031c17900c604ac01182bb01a90aae1f9929c83cf202408a82af069a41ac0ca82ab07d6079a155c08309660cfc15542af9012271c7c0833f01060aae0868d0b1d2d0a8e03c85f30c5618d41a982950c723394136853108ae089402d83ef00b2020c6a183091a160a86148813a80b3016445942958a6201e42f9862b0c6a0d4c2aa800901a6210c21b8210836f01e42f9862b0c6a0d4c2aa875700de06dc004822b802e034a0dbc0790be627b4459415f8616057a03cc22b0b421a5c3ab8078813706dc6329071013509ee62686eb20cd09e628b82b9047d09b631d880d04562742134c62504cf196c32f8a10820f106c083407b95fe2b244c388ab160e2114897405780f6015c21c4245848a3d92130c2df000900ce0198a7e84bf0eb41d78511214109662a3903484af426c002424f8a8a40d20dac2e9036904ee7018a7e8137132c2d5809b0275092662c83d2836306c41764239923e233c2658924846f10c47f7404780fe19140238123098215845198885054a289c17c82788247111c2f940478c8a048c11c8c3b008e07b2091c2370c8a048c11cc4c1028f08ec3a6412382461914432823b04721d340a383188247092411b89610c8a15843fe823b260e06bc0a38497024630fa124c25f146508de32285610ffa028c11d86ef0e9a08dc0d7423b80ea29c211ac6610b0d05be22d816e842700c4275421188aa147a0a8c1510cc507d62f78a4c83cb171418941e18b3a12c20e9c1d3100e450c25d90a31165074e52a80f114e10676199880083133714046414f8afe160c1b24041886e0992011c023010500a621b92348047008c020804500b200a40c492c90392067407880a7025900a601481d280b3016413940298046053c01441d3804601140e980f10339074e011819384e622ca014c12d002a008c020804501a6082c834833b02ea0674078852f1b5e005c3a38165248a1764014831712e106261328023008a0674011804501e2003c02081928047008c1d3411d8c1a155c1b040b1843e06bc31d880d060627440a391768047008c058881714e102c6051818903a612640208023014606240e981a900fe07841b986bb14e241a4964839b05ae047405841e18046287c53841d38dda207c1be89ef062212220c4c041001a008c1128549001e0812011c02314e100ce453829115d500b601991871aa200b46e641778dd2326c1ae417382ca27220b3c3f507ee010c26d41658aaa0a820b0d06916f500d624b803482ab043c3de411da02e2ce408e414d80ea4d020a2c81700eb01d4105814522e2053405b89d8829f0d04105414d80ea0534105814586e20512065c41f0195053603a8389066a224c17d917124ee05344908925119e244c2168154829b07040a681e10f821c740a7816102ca084c2c4829482cb277c8af8ac082c325ec8af8956829f27348af8ab2829b261c5648b07052a130c632407580fe01d48b880b7135d01d60d484c100ea43820a2c4c1088e0cbc22141438b0228aa090c17d056d01761928ccc80af017402b411b88720f5420e40f58c8a1852021c69b0eae08ec34d935f0d361d5c347868301a21a0c15384d9063e010c2c4849907a61694044c2b1195210b40a14051810649ec0404043800a12640b2868307a6001201fc5f3269a0292013c81705ea2f42002c0271af62bf40138d7b000a00240218f9d1d963c3c289807f028a3dcc01f87f70e621ce43c6877108720ff420080511f361a940b384671f3e02048c6849b07a24d847c44051800a0f8c6f891cf1f11010e01a800d101200141f88f9b040e00141f78f73006a01fc051840108ca3e7c03c80470be500d60138d7b00123b2c12086f3008600141f7805107ca) (ReplayFast.packedGroup 6 0x10e006809d043e03142979249008624c2062cc7907ed027e109809f0a4e02967e1804d1f8102760068a710117002408f84cc80ef0b84076405f8f522be2029c91f1236240c5668916809f008c5d84049a31e00ae1f983e907de02749299003029e00ac027852b03c61ce402980491aca093402f4049a00614ac0f187390e161cc43c68077011609346b6815d08d2040c9428d690092358a03bcd451a6a47342b983fd18de01dc6a0408b819a32f4086815d02d9017e6cd8d3d08d21cca029d2532006053c04e804f0a56078c39c870b07e60fa41f78053048209ac6c280cd018a0002029c01907e614dc5e388b2809f0fcc1f48db1014a059c6ce402b829e02741f483ef028e053c929809d07e60fa41f7802b009e366c2348d3c809f14ac027846919863682027c52b02d900ae9299003029e14ac0f187310f1a02741f983e907de04440b7808b005635146a08d3f1a76127402f402b81160e1429581e30e721c5c398878d039e018c06e81711afa2e746c88da11b520ffc070904500ba07941e586f1009e056430e861f0ade014c015417182ba01fc674416f9b3634f40b78d968223494c801814f0a56078c39c870b0e2e02741f983e907de04446cd8d3d018a2f92088c52b00c604446618d8c8223022c21d90030a56078c39b87cb0e721c5c398878d02e235f45ce8d451b4203741ff83cb079214042b78571094217943b0861d0c3e04420b8c52b02ce05b66618d3e82cf022c0ae807f196d053e92983f307de34cc6ad8d5708d2034c01941479b4a070c5c38d9c813b14dc8cd92511a62346429580631a3a400c0f187370f961cc43c683f31a5a027468b846907d234941f78d27001e30c469183ff028e186c967841515bd051e29587550bca346c2808d8109360f1a0a2c00d04de053c31886e9016209d419e88030186099413180090336034c83484370042080c16d412b84521572091c5f3088e15840268274823f02c4112411d8d76370a087c351065a020c1224105823a0a3c082810f11dd047649f88f5033a234208bc667047224741338f40821f0674466410592a60a3c48740f1868221fa06bc8650caa2cea058c0f101ae18ec29885590a8e02c42a18927028d035e03182748163041405880f100c609d40a340b18ffa01d44ca80d7016104163fe8995087203fe03a9069016103c631d812281a3361c0948e74816f2d3409680b701a200245a6812d218208ac0b240b78dd2191c303855501a2002486082250f9a02da068cb4d1165006e2a4801b0ab1030e2a4855d003714bc00d821f01860d0c1828645016d006e00d8557018603c4299852f0a0e152413780ff23a602ac1fc80d1016d006e00d856081ff471413140f1867a030e2978274803714242a486e90aae442c0ff880500360b1432c833d161902de05b821f0ac207fc0ee812c816f02dc57e81d70a9203c4061841f0ac609045a6811701fe158408f820703fa041408e8dad1c62043c2db926306d62d2208bcb4d15fa075c2a480f10186107c2b182410daa1ba42b08207023e043c5809055171207ca087c2c913ca38c488f8dad25d6073c0c3889b026a077c30e87310e6e3ca45008a91259a1d6427a835b0b520a3c17987bd15a6045c875810f08ea16fc2b483a50a05047e8e4909b1c6104765809291097e07ca082cafd0c2e2c0471880831522278c966814b1a860a3c93c40ff8aae191c30681fe816f15242ae855902660cf437481d71a0609ec62680f10186158c26a826f016e081470d801b200208741ee80fb937a25c205bc1d70a921564078855d02660cf445f811d25d202dc6ff40c38a660fb406140f18a92075c078853309f609ec11080fa81e303c4110821f169a03ee06988b281e300742a982752216006c94e85610c5e28744fb833d058a047a068cb370899032e0318042816f049c24840a980fe212204ecd171a5234c40b78d1880ef11dc12f4063813a22cc03b82ff0932018a04ec24b1a9201d41d3408986420224350407780ee22cc50e805881130c8c32c832c80ef022403b4093819229fa044c3ef143a01042b0403f8cce00fa043c2c7065221da03cc1af257602b4037c0b3263101060378041001a167c00e8c9f176636cc718404180b201bc006859f0082107c21c801d20d2276c2c48c9f17662fc45bd808711d62704525406f81e2003202cc05900c700dc03180f100f1018e01b80b700b201d401b82ff07de0074945887c806f016403a80370b4229c201bc56100b2018c07883e91a92090403a82dd040e09b40dc88bb1dea3f9470b8c991fe2022c01b80710a563b32031c08900b301649af8af50dd61a1440480d080b3018c28285110a2a01640378c5b0126027417a86ed22d20cd40cc81f6813b158402cc05925f501be031806f00ee16242b080b713b6237c1e089c1111d01be04982730b12107c21c8145003a0c8419a80fb1121018e8ad90350aae45bc0cc934110121bb402c80a900de15e42ba8f0b06a6128c305841d00fe086202cc5990b3e01649a0880900dd0166054918f00b202a4004804d00c6041c064803280b3167c05482070eae205c1ba8377032e066435e841b009a06a481a82591bca2aac74a918f00c6027402c40a9819614bc8609341121645bc03781950332143c2bc85750b2a166405483ef07e6106408288bb00fe06aa054c6ed20d6)) (q (ReplayFast.packedGroup 6 0x44105826f0aae005c1a68ed70051004e0238029012e004c01d801b0032011411f854320ca15543774047808e00c2009c03b002200c498580092592006c00c851f0026173436080291aa609c2009c03b001241a400d8031003200440078083041609bc0c8807b069a10a4009819b02f606bc16d80510192094a028c1f904fe10242544013802200c4985800920d2006400782d700a22824064909b00260b7a028c01912e1011e008826e80770044018800f1db209ba00dc03b0162006a020c035006100ee022801b00124304020803a802b0054245403b8062048c00dc01b041600c200dc03b01b6020c16e8031003200440078009067a011c84d814b20d2006c85d93130501006e01d8019008e00c484d82dd05da052c06d8083001e0144308861709263be44be801b227d0146055844c808f011c01d82dd0062005c22691fb016d011e374803b05ba00c400c8011001242ec3238491008e0b7c86080fc808f42ec972827d01fa030a01dc03b008b0064096403b808a00c400481af0ac600ec00c8011001e107c1fc805109721da4190800502661262022cf91006100ee06d803b00320024008817b035e051201dc08300760202020c01702c900ee5a38ae880630e9c00cc14d0ac20734008800f001203fc50f8af500321aec28382250a62126421b92e7019e404c01880b3113639dc0a1403181fe41a496482d70879006600480752621005600490688023002400891fb09220fc421b92c9002a072418080650046039200ac015002200242ad801707a600c401d906907e2018c9a08019001e0d341888dfb138e13a464f833f1c7500c6004801123f6005431f849123da156c00b83d3034a00c201dc015002247ec24891ed0c7e00242ad801707a61684018c353002e14bc0319341001e002464487e9048e0a9c06d828501e609f42a3808905be0972008c063001200ec86080150aaa14bc00b8041048e15e400c8173259200440bb83f12682107c018917d0106043c19c88d7020a2352018c00920d200641a58071256602d4018404180c6002401d8015002e43042aa81e107ca0064964801120d201340b993410b12003c20f83f10b3212d4020833f01063ca404980c915d60a3c2d48eff15ad01060318009218214bc0e48183071a00c416980a6807700540078040802b126401b931500c612640028589259a052c5008a91002a00ec0e081c7127e24f41f889fe807716a44434015a62a126400780db054e020c0644013802e0602008c8810131003e008804517620024834800f002212448fd919b0a0a10dc4c1823d07624aec80040118022003c023800f07da0fbc004800d2182005c2998daf010a076a008c20b10d6003c0048011040e13ec50e894e802300241f68301044e0f8420f8011002a004c4e590fb13ad005600492c907c20fbc4018b7d00be2b52008c00920d20c840ec800f07de00444018015002e14cc14985490115005620f89e905ba13ec0d840118936003c00980170ac2004418a83d2802700241f6830103b2003c00b808b00aa05340c0834c802314cc2b0863f0255003e004800f0022005c29980b1035e3b9c2ea801320d211f2009c00f00ea02c400481af0baa438c00991ad002e0fb4238828d04a5004600a850d2045003e002800900760044871800f07324c440458555040900ee008828705bd00460048087002213ec0b04011810e438c0098011235a005c1f783ed0c1a4b9429980850aaa00249a0808f20d209bc01d8746811f01c404a4087801214cc494886500aa41a430140858aaa03f406b80ae80f702cc0bf809080e3085c1a840558a664bf2025d1ad004d010e0138207231e086c5c080f503d500ee13c89d3058900c60118d06804f00ec125828900e200c4771805505ba09cc5a681cf004e0e74125807f008601a457e804b066a0214043807b03e2304a042c24b0d61010e7718055042a01fc02181df0e6e1d64038836305ba009c6c3822500da472416482f280e300c402a82dd04e62d34013839d049622bc43988a9212e1f043c083be80ab092c35880551ede092c013839d040e088c6c3821f1e223b8c03180b11fea084c398873d1f7e191403883630e6a1d3c7e0806d077e0aa43c185b70f86236c454407190d244b403683bf0dc21e0c3f88a3f0c4e17f48a740559ede28747df404b85ba27b41bb8375023a2f42013c24b0512009c01dc24b1165009e025802704463dba013c2dd00963edc57e8f110a82015401d837706ea0474013403b9dc6010c57e8f1105ba00c41398b4d040e092c19a803b020e39d201dc1d100fe00ec03d8855052209dc106404b8096092c01883f701d209ba025cfb71b0e012c10380630a5e3dbc77182251b5e027c02185490e721c2c7df863f0c5e0d4c70280631ede361c018807f01821fbc03886231f9a03440428f2d02a6008c08482cd0291010e293852b014900c604783fb001a010c796809d1dc6087c7b782211b0e027c39c870b006201fc062815323463812062c4b900fe0034519824b013a087c14e8ee3011e3f042938f6f0442361c04f87350f0a010c79685910e621d144b381bb212e1efc391807f12ce4bbc6c381291526427c702408f813a15240eb808f018a25e41fa40c58146165425b408f80863cb4006809d1dc6087c7b782211b0e027c39c870b07d63eec702808f00e1) (ReplayFast.packedGroup 6 0x11ac72540198026007411082070132463c0138b451df638bc75085292092037c3b587730ede3aec39e87190f96026c77581310592418c779801905d2061204dd18f004e41243b5879b23fa0c2c1788ef28027463c013853f00263bd204cd18f00fe3d8a000c00101a900ce0008032804b009407940978002431204ac0250421024e00081d280af000402b4091804a05da047c02502c90236000811a811700941bc40898002083a043c025031d02160008aaa810300940f0407b800210c203cc0010d6101de0008b9880eb009405d4073804a06b2038c025154101be000828880cb00046a740618002342a02fc025142101760128c6a80ab0004459405380023a92028c0011131013e000904c8093000421c40478002228a022c001115d010e00088a080830004454403d8002219a01cc00110f900d6000888480630004455402f8002227a016c00110e500ae000886e8053000446540258002202200dc987108a2b2404d8b068033118c8f98ef2802f148422f846b1d11004e03f92028017007410380690015000e1f983ef0002018c29b8391000605f48c784311042010c4ab801313da4c42009c873130e0a944bf40038002463c2188391008600540008537022a202412083e900c6004c001861b002e1554112805b003201241a485bd003622bc21988a7098e22a200dc9a5007a04344da80c708d2467200cc80900c616246ff8bdd082a2494490891f122e219c08b88d8802f0e440218063041e237c0158bdc802b00045384013802601344fb87968027000403180130b42090c2f9401387de00041f98431024100460008011002607b475e4011802a004435c880913ee15841248ebc802b00442978063002a01a400b8dae802b081c0088015002f18fc75e401584820052008c2410032081c2cc80170022005612c8eb71d7a352c00a80070092074c75a8e2911820edc8248ebb0ee60f941f8870d1d72371c6698ebe8023352c1038015000e202429780630c360de4508804903a616f475a8e290a5200445bc40178032018c0348017044a016c75b4019993e3adc00e8d4b002f0ee41dd8eb507de3aea00ad1ed1d79004e009867d0d1201340734013800e199c00983ef1d6a16840658ebf08ca371c01c813f0ee61dbc38687cb05ca186c2128eb304a22184753401388623aea008c46b08d23ad41f98ebe801f3a347f98ef71fd614ac02e400ba32e0122004c27d08a60232000c0090001000e03180608003034c000800b0c1615144b68001001618c4317800f001238c4000800b0c1a181c0019017002200c49858009259218bc31585fb00360064007841f05be0ac46548a110b5e36b444d81e90b6a05040df88b5136e19a40aa40038002002c317862b0006006400780fa8017000436586bb0bf6006c01880190022002420f844302f6158400584970c2e089484d92c9041610f419081b3039204d496f88e880170044004801900021b2c00d86bb088605ec018800b006a00c400086bb0022002400c86cb0036110c0bd85610016057c1038241001e107c84d8a01259a0b240b18a91051e2a0c6d692eb02d62e6c09a400b8022002400c80010d96006c35d844302f6185c12b400380020064001860d0c5e18c4130800100061834831862f0c160044018930b00124b242e886c30d76006c00c800f142207a4005834d03f6257c21b839e8017000436586bb2256113a001c00108f2004400180090032158410380010a8a00c4120800f017a004c84d82c90c2e00b4045816303fa0ecc5418dad1356226c975800b0411004e0088003001200640bd8001001e002471884810081000e00085d1003618ac8704001802e000c00981c90012135c018801509320f4c24880290c9e006c83492c9097a019431f83b50cca159496292bb01661914273843d08a2260c6c0843b23da0f8c0a984b9004a003c16080310482004400480bd0102377c12d8403005e000403985230e061c343b990491e8e2f6c78440258032006c65485af083e13b43de87ab0562009414780771205009656a86511585005600180130012135c01880112616006c00a835d0052193c11490870aba156403c8172802b000c0e48009259241a425e8065002a004c95d80b3071a006c00c800f0dde18d432080450046341c0ba804f200e257c1938005004a2222022c00920d2006c00c86ef0c82011416b80310006193c36a81c9259212f403280150026135c25c800f1c620ac44b881bf00a601dc14f404580124b2400181c900360064377863520d212f40328015001e25f44b8403b8a22152491840298006004c018801102ea09d2001c01307c6000c3c98044800701140018987051e25d2001c045002612e420f801b066e1da404180290006006479485af09e61efc39187c10f4600ec18380110062090405e813d17c205a409c813700be19ec4b8843b08de11b41ca839301421c0c38580d90e7208bc077826f061e38a2022c01915ae00644b88013010600a400880191e52006c26d803b02a210dc018930b15ba2b3c01f812d0032006c2d780310022005c11a8a7b159a2b4c2248a1080770d340fd80028053006493d8309051e04ea009c011001e0fe401d801100620024009806f2575004e0098029001241a400d803100320044105826f00f610a40c88561002e0d941e984e9000900a600d80310032))) (q (q (ReplayFast.packedGroup 5 0x2cea001c31d0003000c00081ed00b20e9a001c00300c60004212935f074d000e0018001004a028c0484003801a000600091ed000a167c1f783e507e2012420f806300aa2d3413980030482162481a824f1b5e08cc0348093034206640d3837520d60c8419a86b90076025c25a813500ee07bc0e287c10f7a1e043d583c3001200440ea801b110e0a443568a8920fe25d2004c1cf2406006c140829108762a244ba903f1501001603d859f0006018c0048dae800701bc2d0800100c61624026863f0c5e0d4c02f800500aa0bd41399169066a06cc0cb81990066038c2488983024e11248d784db067e000c03b800f0442002a007c7e1024a3882005c06304e600042c482250016024c03d80770012005c1f285a50582231c9308b071082001e4c380a91591001600280550b42000431f862f06a601342aa852f040e186c031827322d206540af854b204a11dc0418071067e136c03d800e800b0004317863f06a6017c02685550a5e168403183d306f6017402a827300b6089400580930066136c1004001800201641f783e507e20064031806f009a37fc00280570046009a002c00100b20fbc1f8801900de1554031804d1bfe02041038241263e2c7c45a800500262c84509806d04623552000c06300de001c112807b000e0064037855500c601346ff80810a5e166400092e7003a4a745ee83f300064b2c41a89188003016403d8007003201bc031804d1bfe0004011804b07224a74580806700e603ac156400780b200840098007085e2c7a003c52f003201bc02680630b32022c36a8059009e1724034800701f2008c043829b00a203dc58f931f02320b8a010c0630009006601b806304ae018c29790350ac2093c12c8865259e00dc2a492671c9a00840d38019083e4dec520401980c6005c00c83ef0001005e0428006802701042c48017002600ac014888f0b5200ba009c01300b20192009c06f0c1a14bc031855524ce014c0c480130765014e031804d1bfe077430692670042014c5208049263e001c5ee405380c637fc029841507d60fa4013405387e20fbc013c0c912e1008603180230a7a0404010801d0172023403a401d94820124025839125390066042929c802f186c01b8052802741042cc92ca8013024c003c01d000e4c54004804d231e023c8a283f68013001c8f680b1262a023c00480b70145002698a86350aaa0134298808f015a028c04a8055255e2532003c7fd231e009c04c8013003a081c1108019133e142c00b873123fa1cf404d8009013a001c813409d9fb211ac73f400984fa002424a4007802e418c00382cb157a0a44021409b9e3611ac71c4007800e) (ReplayFast.packedGroup 4 0x54c00580448023001c09a800900aa000403f8011006a0cd44f6828b00710046004800f85220002005c04700c22a4a004c007026a01fc507800b1512000403d8097037613249ac8007026a1efc391807f141e0154037815313da0cd409d8a9314f1001e00a800705ba00040a98055169a003c0044007802a025c0dd8007002211140224011812e000403d815300260044000400780aa000403d8097169a001c03c80138dc6384403e4007800e025c00086e3008600f417c80891159001e04b81bb000201ec26493590f821fb40a986e300aa001c4cd82dd000201ec04b8b4d052e00460078924800f025c0dd800100f613249ac87c10fda025c00086e300fe28fc478400180f6015403f8a33012e004458380011082211419a8341000d000603f8a33000209d2008c055012e00c40e2807f14662d3400280db05ba04d449089870dbe26c43e087c30f921c7438780110026424c097818d02b6314a009c031017e01ac4ed82f9157a06d40ab81128023036c03f8a3300aa24841a1822c800b0d0c002400f8106186c01f82a100c10026544804505222c1a002c06f000a00040994005800a000400486a3011e01ba004c009016247b405b83a6801318ac085800900dd0036148802c801701bc00f8054800b001403780550013007c05140058cfe)) (q (ReplayFast.packedGroup 2 0xc4ba800180aa00540008005001a00040038135012e0a2c14881cb007200f41398a8d03820b7417c80450506010a003c001000a025c371807b00fe003c01a802d068203c401e89ed0e520b7402180891ab10016003813500aa002400280148013002400082910022025c26481bb000201ec9ac87bf0e46) (ReplayFast.packedGroup 0 0x3300fe00045078055000a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28174 : (runProg 6 (evenMask 217) (s28174,get4 s28174 0) p28174).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.H1 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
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
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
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
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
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
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z923 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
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
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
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
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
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
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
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
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2533 := (m.upC 48 1 [50, 16] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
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
  have Z2594 := (m.sepC 50 (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2647 := (m.sepC 51 (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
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
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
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
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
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
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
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
  have Z3084 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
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
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3192 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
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
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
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
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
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
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4271 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4409 := (m.poolC true [25, 55] [16] 0 0 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4411 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4419 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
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
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [30, 46] 1 0 (by decide))
  have Z5935 := (m.poolC false [43] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6013 := (m.poolC false [3, 45] [30] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6127 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6267 := (m.poolC false [18, 39] [46] 0 0 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6335 := (m.poolC false [20, 45] [46] 0 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6431 := (m.poolC false [24, 43] [46] 0 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6463 := (m.poolC false [27, 36] [46] 0 0 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 43] [30] 1 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6582 := (m.poolC false [34, 43] [30] 1 0 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6634 := (m.poolC false [39, 43] [30] 1 0 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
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
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [24, 34, 43] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [27, 36, 40] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  intro h24 h26 h36 h44 h70 h76 h82 h87 h88 h90 h100 h102 h106 h112 h116 h120
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u38 := (R u102 Z1924 102)
  have u49 := Z2507
  have u113 := Z2508
  have u52 := (R u116 Z2647 116)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s28174 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3879,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z966 u87 87),(R (R Z5294 u106 106) u112 112),(R Z966 u87 87),(R Z966 u87 87)⟩,⟨Z2001,(R Z6151 u44 44),Z2001,Z2001⟩,⟨(R u63 Z3025 63),(R (R Z6987 u44 44) u70 70),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R (R Z192 u76 76) u100 100),(R Z4781 u120 120),(R (R Z192 u76 76) u100 100),(R (R Z192 u76 76) u100 100)⟩,⟨(R u24 Z1184 24),(R (R (R Z5426 u26 26) u87 87) u90 90),(R u24 Z1184 24),(R u24 Z1184 24)⟩,⟨Z2229,Z6494,Z2229,Z2229⟩,⟨Z3210,(R Z7140 u44 44),Z3210,Z3210⟩⟩,⟨⟨(R Z480 u26 26),(R Z4950 u76 76),(R Z480 u26 26),(R Z480 u26 26)⟩,⟨(R (R Z1441 u76 76) u90 90),(R (R (R Z5582 u26 26) u90 90) u112 112),(R (R Z1441 u76 76) u90 90),(R (R Z1441 u76 76) u90 90)⟩,⟨(R u49 Z2518 49),(R Z6676 u44 44),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3357,(R (R Z7286 u44 44) u82 82),Z3357,Z3357⟩⟩,⟨⟨(R u15 Z726 15),(R (R (R Z5108 u26 26) u90 90) u106 106),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5958,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2743 113),Z6828,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3654,Z7656,Z3654,Z3654⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z4200 u26 26) u90 90),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u116 Z1006 116),(R Z5326 u87 87),(R u116 Z1006 116),(R u116 Z1006 116)⟩,⟨(R u36 Z2035 36),(R Z6211 u82 82),(R u36 Z2035 36),(R u36 Z2035 36)⟩,⟨(R (R Z3092 u44 44) u52 52),(R Z7026 u70 70),(R (R Z3092 u44 44) u52 52),(R (R Z3092 u44 44) u52 52)⟩⟩,⟨⟨(R Z270 u38 38),(R (R Z4813 u26 26) u90 90),(R Z270 u38 38),(R Z270 u38 38)⟩,⟨(R u24 Z1200 24),(R Z5463 u87 87),(R u24 Z1200 24),(R u24 Z1200 24)⟩,⟨Z2318,(R Z6550 u44 44),Z2318,Z2318⟩,⟨Z3226,(R Z7181 u82 82),Z3226,Z3226⟩⟩,⟨⟨(R u79 Z556 79),(R (R (R (R Z4976 u26 26) u76 76) u90 90) u120 120),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1500,(R Z5651 u120 120),Z1500,Z1500⟩,⟨Z2541,(R Z6721 u70 70),Z2541,Z2541⟩,⟨Z3451,Z7424,Z3451,Z3451⟩⟩,⟨⟨(R u79 Z748 79),(R Z5183 u112 112),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u36 Z1771 36),Z6016,(R u36 Z1771 36),(R u36 Z1771 36)⟩,⟨(R u102 Z2799 102),Z6865,(R u102 Z2799 102),(R u102 Z2799 102)⟩,⟨Z3706,Z7683,Z3706,Z3706⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R (R Z4409 u26 26) u90 90) u120 120),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1076,Z5351,Z1076,Z1076⟩,⟨Z2105,(R Z6276 u44 44),Z2105,Z2105⟩,⟨(R u116 Z3115 116),Z7071,(R u116 Z3115 116),(R u116 Z3115 116)⟩⟩,⟨⟨(R u24 Z365 24),(R Z4890 u112 112),(R u24 Z365 24),(R u24 Z365 24)⟩,⟨(R Z1283 u90 90),(R (R Z5520 u26 26) u90 90),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2354,Z6587,Z2354,Z2354⟩,⟨(R u127 Z3252 127),(R Z7226 u82 82),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u79 Z645 79),(R (R Z5032 u76 76) u112 112),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1540,Z5742,Z1540,Z1540⟩,⟨(R u49 Z2610 49),Z6742,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3501,Z7472,Z3501,Z3501⟩⟩,⟨⟨(R u15 Z765 15),(R Z5214 u87 87),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R (R (R u36 Z1843 36) u44 44) u52 52),(R Z6063 u70 70),(R (R (R u36 Z1843 36) u44 44) u52 52),(R (R (R u36 Z1843 36) u44 44) u52 52)⟩,⟨(R u49 Z2921 49),(R Z6900 u70 70),(R u49 Z2921 49),(R u49 Z2921 49)⟩,⟨Z3760,Z7752,Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4733 u76 76),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u24 Z1092 24),(R Z5404 u112 112),(R u24 Z1092 24),(R u24 Z1092 24)⟩,⟨Z2145,(R Z6430 u44 44),Z2145,Z2145⟩,⟨(R u127 Z3165 127),Z7116,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u1 Z415 1),(R Z4924 u76 76),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1400,(R (R (R Z5562 u26 26) u90 90) u112 112),Z1400,Z1400⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6636 u44 44),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u63 Z3271 63),(R Z7247 u82 82),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨Z691,(R Z5070 u120 120),Z691,Z691⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R (R Z5847 u106 106) u112 112) u120 120),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R (R u116 (R Z2698 u100 100) 116) u120 120),(R Z6774 u44 44),(R (R u116 (R Z2698 u100 100) 116) u120 120),(R (R u116 (R Z2698 u100 100) 116) u120 120)⟩,⟨Z3613,Z7633,Z3613,Z3613⟩⟩,⟨⟨Z887,Z5236,Z887,Z887⟩,⟨(R u102 Z1951 102),(R Z6098 u70 70),(R u102 Z1951 102),(R u102 Z1951 102)⟩,⟨Z2977,(R Z6938 u70 70),Z2977,Z2977⟩,⟨Z3842,(R Z7790 u44 44),Z3842,Z3842⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R (R Z3994 u26 26) u90 90),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u24 Z971 24),(R (R Z5307 u112 112) u120 120),(R u24 Z971 24),(R u24 Z971 24)⟩,⟨Z2006,Z6163,Z2006,Z2006⟩,⟨(R u127 Z3049 127),(R (R Z6996 u44 44) u70 70),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u1 Z200 1),Z4788,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u24 Z1188 24),(R (R (R Z5430 u26 26) u87 87) u90 90),(R u24 Z1188 24),(R u24 Z1188 24)⟩,⟨Z2238,(R Z6514 u44 44),Z2238,Z2238⟩,⟨Z3214,Z7152,Z3214,Z3214⟩⟩,⟨⟨(R (R Z507 u76 76) u106 106),(R (R Z4960 u76 76) u87 87),(R (R Z507 u76 76) u106 106),(R (R Z507 u76 76) u106 106)⟩,⟨Z1452,(R (R Z5586 u26 26) u90 90),Z1452,Z1452⟩,⟨(R u113 Z2527 113),(R Z6687 u44 44),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3376,Z7333,Z3376,Z3376⟩⟩,⟨⟨(R u15 Z731 15),(R (R Z5113 u26 26) u90 90),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5982,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2753,(R Z6843 u44 44),Z2753,Z2753⟩,⟨Z3665,(R Z7662 u44 44),Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4262,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1037,(R (R Z5332 u26 26) u90 90),Z1037,Z1037⟩,⟨Z2039,(R Z6219 u82 82),Z2039,Z2039⟩,⟨(R (R Z3097 u44 44) u52 52),(R Z7040 u82 82),(R (R Z3097 u44 44) u52 52),(R (R Z3097 u44 44) u52 52)⟩⟩,⟨⟨Z300,(R (R (R Z4822 u26 26) u90 90) u112 112),Z300,Z300⟩,⟨(R u24 Z1208 24),(R (R (R Z5491 u87 87) u106 106) u120 120),(R u24 Z1208 24),(R u24 Z1208 24)⟩,⟨Z2328,Z6556,Z2328,Z2328⟩,⟨(R u63 Z3233 63),(R Z7190 u82 82),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨Z579,(R Z4986 u76 76),Z579,Z579⟩,⟨Z1508,(R Z5704 u112 112),Z1508,Z1508⟩,⟨(R u49 Z2549 49),(R Z6725 u70 70),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3458,Z7442,Z3458,Z3458⟩⟩,⟨⟨(R u79 Z752 79),(R Z5189 u112 112),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1791,(R Z6030 u70 70),Z1791,Z1791⟩,⟨(R u63 Z2815 63),Z6870,(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3719,(R Z7700 u44 44),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4419 u26 26) u90 90),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u24 Z1080 24),(R Z5369 u112 112),(R u24 Z1080 24),(R u24 Z1080 24)⟩,⟨Z2121,Z6291,Z2121,Z2121⟩,⟨Z3124,Z7096,Z3124,Z3124⟩⟩,⟨⟨Z375,(R Z4900 u112 112),Z375,Z375⟩,⟨Z1341,(R (R (R Z5529 u26 26) u90 90) u120 120),Z1341,Z1341⟩,⟨Z2361,Z6603,Z2361,Z2361⟩,⟨(R u127 Z3256 127),(R Z7231 u82 82),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u79 Z656 79),(R (R Z5047 u76 76) u112 112),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R Z1547 u90 90),(R Z5750 u120 120),(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨(R u116 (R u113 Z2624 113) 116),(R Z6748 u82 82),(R u116 (R u113 Z2624 113) 116),(R u116 (R u113 Z2624 113) 116)⟩,⟨Z3522,Z7577,Z3522,Z3522⟩⟩,⟨⟨(R u79 Z786 79),(R Z5221 u87 87),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R Z1893 u38 38),(R Z6071 u70 70),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u113 Z2940 113),(R (R Z6905 u70 70) u82 82),(R u113 Z2940 113),(R u113 Z2940 113)⟩,⟨Z3764,Z7758,Z3764,Z3764⟩⟩⟩,⟨⟨⟨Z141,(R Z4740 u76 76),Z141,Z141⟩,⟨Z1096,Z5411,Z1096,Z1096⟩,⟨Z2155,Z6446,Z2155,Z2155⟩,⟨Z3182,Z7120,Z3182,Z3182⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4933 u76 76) u112 112),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1404,(R (R (R (R Z5568 u26 26) u90 90) u106 106) u112 112),Z1404,Z1404⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6651,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3291 127),(R Z7256 u82 82),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨Z696,Z5077,Z696,Z696⟩,⟨(R u24 Z1623 24),(R (R Z5857 u112 112) u120 120),(R u24 Z1623 24),(R u24 Z1623 24)⟩,⟨(R u49 Z2705 49),Z6787,(R u49 Z2705 49),(R u49 Z2705 49)⟩,⟨Z3620,Z7642,Z3620,Z3620⟩⟩,⟨⟨Z922,Z5246,Z922,Z922⟩,⟨(R u102 Z1956 102),Z6106,(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨(R Z2991 u26 26),(R Z6971 u70 70),(R Z2991 u26 26),(R Z2991 u26 26)⟩,⟨Z3854,(R Z7818 u44 44),Z3854,Z3854⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R (R Z4066 u26 26) u76 76) u90 90),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u24 Z976 24),(R Z5314 u87 87),(R u24 Z976 24),(R u24 Z976 24)⟩,⟨Z2016,(R Z6186 u82 82),Z2016,Z2016⟩,⟨(R u127 Z3057 127),(R Z7002 u70 70),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u65 Z232 65),Z4798,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u24 Z1192 24),(R (R Z5439 u87 87) u112 112),(R u24 Z1192 24),(R u24 Z1192 24)⟩,⟨(R (R (R (R Z2290 u76 76) u100 100) u106 106) u112 112),Z6534,(R (R (R (R Z2290 u76 76) u100 100) u106 106) u112 112),(R (R (R (R Z2290 u76 76) u100 100) u106 106) u112 112)⟩,⟨Z3218,(R Z7158 u44 44),Z3218,Z3218⟩⟩,⟨⟨(R (R (R Z511 u76 76) u90 90) u106 106),(R (R (R Z4966 u26 26) u76 76) u90 90),(R (R (R Z511 u76 76) u90 90) u106 106),(R (R (R Z511 u76 76) u90 90) u106 106)⟩,⟨Z1480,Z5603,Z1480,Z1480⟩,⟨(R u113 Z2531 113),Z6699,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3397,Z7355,Z3397,Z3397⟩⟩,⟨⟨(R u15 Z739 15),(R Z5144 u112 112),(R u15 Z739 15),(R u15 Z739 15)⟩,⟨Z1712,Z5999,Z1712,Z1712⟩,⟨(R Z2778 u38 38),Z6852,(R Z2778 u38 38),(R Z2778 u38 38)⟩,⟨Z3680,Z7671,Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4302 u120 120),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1057,(R (R (R Z5336 u26 26) u90 90) u112 112),Z1057,Z1057⟩,⟨(R u36 Z2049 36),Z6242,(R u36 Z2049 36),(R u36 Z2049 36)⟩,⟨(R u116 Z3106 116),(R (R Z7048 u44 44) u82 82),(R u116 Z3106 116),(R u116 Z3106 116)⟩⟩,⟨⟨(R u15 Z320 15),(R Z4845 u112 112),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R Z1256 u26 26),(R (R Z5505 u87 87) u112 112),(R Z1256 u26 26),(R Z1256 u26 26)⟩,⟨Z2343,Z6567,Z2343,Z2343⟩,⟨(R u63 Z3241 63),(R Z7200 u82 82),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R Z590 u44 44),(R Z4991 u76 76),(R Z590 u44 44),(R Z590 u44 44)⟩,⟨Z1516,Z5731,Z1516,Z1516⟩,⟨(R u116 (R u113 Z2569 113) 116),(R Z6730 u70 70),(R u116 (R u113 Z2569 113) 116),(R u116 (R u113 Z2569 113) 116)⟩,⟨Z3488,Z7453,Z3488,Z3488⟩⟩,⟨⟨(R u79 Z757 79),Z5195,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R Z1814 u100 100),(R Z6038 u70 70),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u127 Z2849 127),Z6880,(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3742,(R Z7723 u44 44),Z3742,Z3742⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z4542 u120 120),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1084,(R Z5390 u106 106),Z1084,Z1084⟩,⟨(R Z2131 u106 106),Z6318,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u63 Z3140 63),Z7107,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R Z401 u70 70),(R Z4910 u76 76),(R Z401 u70 70),(R Z401 u70 70)⟩,⟨Z1382,(R (R (R Z5535 u26 26) u90 90) u106 106),Z1382,Z1382⟩,⟨(R Z2370 u38 38),Z6615,(R Z2370 u38 38),(R Z2370 u38 38)⟩,⟨(R u127 Z3261 127),(R Z7238 u82 82),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u79 Z660 79),(R (R Z5053 u76 76) u112 112),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R Z1552 u90 90),(R Z5828 u112 112),(R Z1552 u90 90),(R Z1552 u90 90)⟩,⟨(R u113 Z2635 113),(R Z6754 u82 82),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3553,(R Z7600 u44 44),Z3553,Z3553⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R (R Z5227 u26 26) u90 90),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u102 Z1899 102),(R (R Z6082 u44 44) u70 70),(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u113 Z2952 113),(R (R Z6910 u70 70) u82 82),(R u113 Z2952 113),(R u113 Z2952 113)⟩,⟨Z3813,Z7765,Z3813,Z3813⟩⟩⟩,⟨⟨⟨(R u36 Z161 36),Z4752,(R u36 Z161 36),(R u36 Z161 36)⟩,⟨(R (R Z1126 u70 70) u88 88),(R Z5415 u120 120),(R (R Z1126 u70 70) u88 88),(R (R Z1126 u70 70) u88 88)⟩,⟨Z2189,Z6462,Z2189,Z2189⟩,⟨Z3195,Z7124,Z3195,Z3195⟩⟩,⟨⟨(R u65 Z449 65),(R (R (R Z4938 u26 26) u76 76) u90 90),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1414,(R (R (R Z5574 u26 26) u90 90) u120 120),Z1414,Z1414⟩,⟨(R Z2477 u44 44),(R Z6656 u44 44),(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨Z3317,(R Z7264 u82 82),Z3317,Z3317⟩⟩,⟨⟨Z709,(R Z5085 u120 120),Z709,Z709⟩,⟨Z1645,(R Z5865 u112 112),Z1645,Z1645⟩,⟨(R u49 Z2717 49),Z6817,(R u49 Z2717 49),(R u49 Z2717 49)⟩,⟨Z3639,Z7646,Z3639,Z3639⟩⟩,⟨⟨Z936,(R Z5264 u112 112),Z936,Z936⟩,⟨(R u102 Z1964 102),Z6132,(R u102 Z1964 102),(R u102 Z1964 102)⟩,⟨(R Z3013 u90 90),(R (R Z6977 u44 44) u70 70),(R Z3013 u90 90),(R Z3013 u90 90)⟩,⟨Z3862,(R Z7826 u44 44),Z3862,Z3862⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4110 u76 76) u120 120),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z984,(R Z5321 u87 87),Z984,Z984⟩,⟨Z2027,(R Z6198 u82 82),Z2027,Z2027⟩,⟨Z3068,(R Z7018 u70 70),Z3068,Z3068⟩⟩,⟨⟨(R Z244 u70 70),(R Z4807 u87 87),(R Z244 u70 70),(R Z244 u70 70)⟩,⟨(R u24 Z1196 24),(R Z5458 u87 87),(R u24 Z1196 24),(R u24 Z1196 24)⟩,⟨(R (R (R (R Z2294 u76 76) u100 100) u106 106) u112 112),Z6542,(R (R (R (R Z2294 u76 76) u100 100) u106 106) u112 112),(R (R (R (R Z2294 u76 76) u100 100) u106 106) u112 112)⟩,⟨Z3222,(R Z7166 u44 44),Z3222,Z3222⟩⟩,⟨⟨(R u15 Z531 15),(R (R (R (R Z4972 u26 26) u76 76) u90 90) u106 106),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1495,(R Z5629 u120 120),Z1495,Z1495⟩,⟨(R u113 Z2536 113),(R (R Z6714 u70 70) u82 82),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3420,Z7381,Z3420,Z3420⟩⟩,⟨⟨(R u79 Z744 79),(R Z5169 u120 120),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u102 Z1757 102),(R Z6011 u44 44),(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨(R u102 Z2789 102),(R Z6858 u44 44),(R u102 Z2789 102),(R u102 Z2789 102)⟩,⟨Z3694,Z7677,Z3694,Z3694⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4378 u26 26) u90 90),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1071 u87 87),Z5341,(R Z1071 u87 87),(R Z1071 u87 87)⟩,⟨(R (R (R Z2081 u100 100) u112 112) u120 120),Z6266,(R (R (R Z2081 u100 100) u112 112) u120 120),(R (R (R Z2081 u100 100) u112 112) u120 120)⟩,⟨(R u116 Z3111 116),Z7061,(R u116 Z3111 116),(R u116 Z3111 116)⟩⟩,⟨⟨(R u79 Z341 79),(R Z4879 u112 112),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1274,(R (R Z5515 u26 26) u90 90),Z1274,Z1274⟩,⟨Z2348,Z6579,Z2348,Z2348⟩,⟨(R u127 Z3248 127),(R Z7219 u82 82),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u15 Z620 15),(R (R Z5008 u76 76) u112 112),(R u15 Z620 15),(R u15 Z620 15)⟩,⟨Z1530,(R (R Z5735 u106 106) u120 120),Z1530,Z1530⟩,⟨(R u113 Z2575 113),Z6737,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3495,Z7466,Z3495,Z3495⟩⟩,⟨⟨(R u15 Z761 15),Z5207,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u36 Z1822 36),(R Z6054 u70 70),(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R u24 Z2875 24),(R Z6891 u70 70),(R u24 Z2875 24),(R u24 Z2875 24)⟩,⟨Z3749,(R Z7736 u44 44),Z3749,Z3749⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4694 u112 112),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u24 Z1088 24),(R (R Z5399 u106 106) u112 112),(R u24 Z1088 24),(R u24 Z1088 24)⟩,⟨Z2141,Z6336,Z2141,Z2141⟩,⟨(R u127 Z3154 127),Z7111,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R (R Z405 u70 70) u88 88),(R Z4920 u76 76),(R (R Z405 u70 70) u88 88),(R (R Z405 u70 70) u88 88)⟩,⟨Z1392,(R (R (R Z5539 u26 26) u90 90) u120 120),Z1392,Z1392⟩,⟨(R u102 Z2394 102),Z6631,(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨(R u63 Z3267 63),(R Z7242 u82 82),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨Z682,Z5062,Z682,Z682⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5838 u106 106),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R (R u116 (R Z2694 u100 100) 116) u120 120),(R Z6762 u82 82),(R (R u116 (R Z2694 u100 100) 116) u120 120),(R (R u116 (R Z2694 u100 100) 116) u120 120)⟩,⟨Z3585,Z7622,Z3585,Z3585⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R (R (R Z5231 u26 26) u90 90) u112 112),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u102 Z1906 102),(R Z6087 u70 70),(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R u113 Z2958 113),(R Z6920 u70 70),(R u113 Z2958 113),(R u113 Z2958 113)⟩,⟨Z3828,Z7781,Z3828,Z3828⟩⟩⟩,⟨⟨⟨(R Z188 u76 76),Z4768,(R Z188 u76 76),(R Z188 u76 76)⟩,⟨(R u24 Z1133 24),(R (R (R Z5419 u26 26) u87 87) u90 90),(R u24 Z1133 24),(R u24 Z1133 24)⟩,⟨Z2218,(R Z6476 u44 44),Z2218,Z2218⟩,⟨Z3200,(R Z7132 u44 44),Z3200,Z3200⟩⟩,⟨⟨Z459,(R (R Z4945 u76 76) u106 106),Z459,Z459⟩,⟨Z1425,(R (R (R Z5578 u26 26) u90 90) u120 120),Z1425,Z1425⟩,⟨(R u49 Z2510 49),Z6671,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3326,(R Z7276 u82 82),Z3326,Z3326⟩⟩,⟨⟨(R Z719 u70 70),(R (R Z5099 u87 87) u120 120),(R Z719 u70 70),(R Z719 u70 70)⟩,⟨Z1655,(R Z5879 u70 70),Z1655,Z1655⟩,⟨(R u113 Z2732 113),Z6822,(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3647,Z7651,Z3647,Z3647⟩⟩,⟨⟨Z940,Z5286,Z940,Z940⟩,⟨(R u102 (R Z1975 u70 70) 102),Z6143,(R u102 (R Z1975 u70 70) 102),(R u102 (R Z1975 u70 70) 102)⟩,⟨(R (R Z3017 u90 90) u106 106),(R Z6982 u70 70),(R (R Z3017 u90 90) u106 106),(R (R Z3017 u90 90) u106 106)⟩,⟨Z3873,(R Z7836 u44 44),Z3873,Z3873⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3880,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z967,(R (R Z5295 u106 106) u120 120),Z967,Z967⟩,⟨Z2002,(R Z6152 u44 44),Z2002,Z2002⟩,⟨(R u63 Z3036 63),(R Z6990 u70 70),(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R (R Z193 u76 76) u100 100),(R Z4784 u87 87),(R (R Z193 u76 76) u100 100),(R (R Z193 u76 76) u100 100)⟩,⟨(R u24 Z1185 24),(R (R (R (R Z5427 u26 26) u87 87) u90 90) u112 112),(R u24 Z1185 24),(R u24 Z1185 24)⟩,⟨Z2230,Z6495,Z2230,Z2230⟩,⟨Z3211,Z7141,Z3211,Z3211⟩⟩,⟨⟨(R Z483 u26 26),(R (R (R (R Z4952 u26 26) u76 76) u87 87) u90 90),(R Z483 u26 26),(R Z483 u26 26)⟩,⟨(R (R Z1443 u76 76) u90 90),(R (R (R Z5583 u26 26) u90 90) u112 112),(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨(R u49 Z2524 49),(R Z6682 u44 44),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3372,(R Z7292 u82 82),Z3372,Z3372⟩⟩,⟨⟨(R u15 Z727 15),(R (R Z5110 u26 26) u90 90),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5962 u82 82),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2744 113),(R Z6834 u44 44),(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3656,Z7658,Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4210,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u116 Z1016 116),(R (R Z5327 u26 26) u90 90),(R u116 Z1016 116),(R u116 Z1016 116)⟩,⟨(R u36 Z2036 36),(R (R Z6214 u44 44) u82 82),(R u36 Z2036 36),(R u36 Z2036 36)⟩,⟨(R Z3094 u44 44),(R (R Z7027 u44 44) u70 70),(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨(R Z271 u38 38),(R (R Z4814 u26 26) u90 90),(R Z271 u38 38),(R Z271 u38 38)⟩,⟨(R u24 Z1201 24),(R (R Z5484 u87 87) u112 112),(R u24 Z1201 24),(R u24 Z1201 24)⟩,⟨Z2319,(R Z6551 u44 44),Z2319,Z2319⟩,⟨Z3227,(R (R Z7183 u44 44) u82 82),Z3227,Z3227⟩⟩,⟨⟨(R u79 Z557 79),(R (R (R Z4977 u26 26) u76 76) u90 90),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1502,(R (R Z5689 u106 106) u112 112),Z1502,Z1502⟩,⟨(R u49 Z2546 49),(R Z6722 u70 70),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3452,Z7426,Z3452,Z3452⟩⟩,⟨⟨(R u79 Z749 79),(R Z5184 u120 120),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u36 Z1772 36),Z6023,(R u36 Z1772 36),(R u36 Z1772 36)⟩,⟨(R Z2801 u120 120),Z6867,(R Z2801 u120 120),(R Z2801 u120 120)⟩,⟨Z3710,Z7684,Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R (R Z4410 u26 26) u90 90) u120 120),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u24 Z1077 24),Z5365,(R u24 Z1077 24),(R u24 Z1077 24)⟩,⟨Z2107,Z6278,Z2107,Z2107⟩,⟨Z3116,Z7074,Z3116,Z3116⟩⟩,⟨⟨Z366,(R Z4891 u120 120),Z366,Z366⟩,⟨(R Z1285 u90 90),(R (R Z5521 u26 26) u90 90),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2355,Z6588,Z2355,Z2355⟩,⟨(R u127 Z3253 127),(R Z7227 u82 82),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u79 Z646 79),(R (R Z5033 u76 76) u120 120),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1541,(R Z5743 u112 112),Z1541,Z1541⟩,⟨(R u116 (R u113 Z2621 113) 116),(R Z6743 u44 44),(R u116 (R u113 Z2621 113) 116),(R u116 (R u113 Z2621 113) 116)⟩,⟨Z3506,(R Z7479 u44 44),Z3506,Z3506⟩⟩,⟨⟨(R u15 Z766 15),(R (R Z5215 u87 87) u106 106),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R (R (R u36 Z1844 36) u44 44) u52 52),(R Z6066 u70 70),(R (R (R u36 Z1844 36) u44 44) u52 52),(R (R (R u36 Z1844 36) u44 44) u52 52)⟩,⟨(R u49 Z2927 49),(R (R Z6901 u70 70) u82 82),(R u49 Z2927 49),(R u49 Z2927 49)⟩,⟨Z3761,Z7753,Z3761,Z3761⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4735 u76 76),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1093,(R Z5405 u120 120),Z1093,Z1093⟩,⟨Z2146,(R Z6431 u44 44),Z2146,Z2146⟩,⟨(R u127 Z3166 127),Z7117,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u1 Z426 1),(R Z4926 u76 76),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1401,(R (R (R Z5563 u26 26) u90 90) u120 120),Z1401,Z1401⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6639,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u63 Z3272 63),(R Z7250 u82 82),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨Z693,Z5072,Z693,Z693⟩,⟨Z1606,(R (R Z5849 u106 106) u112 112),Z1606,Z1606⟩,⟨(R (R u116 (R Z2699 u100 100) 116) u120 120),Z6780,(R (R u116 (R Z2699 u100 100) 116) u120 120),(R (R u116 (R Z2699 u100 100) 116) u120 120)⟩,⟨Z3615,Z7634,Z3615,Z3615⟩⟩,⟨⟨(R Z888 u26 26),Z5239,(R Z888 u26 26),(R Z888 u26 26)⟩,⟨(R u102 Z1952 102),(R Z6099 u70 70),(R u102 Z1952 102),(R u102 Z1952 102)⟩,⟨(R Z2988 u26 26),(R (R Z6941 u44 44) u70 70),(R Z2988 u26 26),(R Z2988 u26 26)⟩,⟨Z3847,Z7793,Z3847,Z3847⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z3996 u26 26) u90 90),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z972,(R Z5309 u112 112),Z972,Z972⟩,⟨Z2009,Z6167,Z2009,Z2009⟩,⟨(R u127 Z3050 127),(R Z6997 u70 70),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u1 Z201 1),(R Z4795 u112 112),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u24 Z1189 24),(R Z5431 u87 87),(R u24 Z1189 24),(R u24 Z1189 24)⟩,⟨Z2240,(R Z6516 u44 44),Z2240,Z2240⟩,⟨Z3215,(R Z7153 u44 44),Z3215,Z3215⟩⟩,⟨⟨(R (R (R Z508 u76 76) u90 90) u106 106),(R (R (R Z4962 u76 76) u87 87) u112 112),(R (R (R Z508 u76 76) u90 90) u106 106),(R (R (R Z508 u76 76) u90 90) u106 106)⟩,⟨Z1470,Z5587,Z1470,Z1470⟩,⟨(R u113 Z2528 113),(R Z6688 u44 44),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3378,Z7334,Z3378,Z3378⟩⟩,⟨⟨(R u15 Z734 15),(R (R Z5114 u26 26) u90 90),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5990,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2768,Z6844,Z2768,Z2768⟩,⟨Z3666,Z7665,Z3666,Z3666⟩⟩⟩,⟨⟨⟨Z35,Z4270,Z35,Z35⟩,⟨Z1044,(R (R (R Z5333 u26 26) u90 90) u106 106),Z1044,Z1044⟩,⟨Z2040,(R Z6220 u82 82),Z2040,Z2040⟩,⟨(R u116 Z3099 116),(R Z7041 u82 82),(R u116 Z3099 116),(R u116 Z3099 116)⟩⟩,⟨⟨(R u15 Z308 15),(R (R (R Z4823 u26 26) u90 90) u120 120),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1235,(R (R Z5492 u87 87) u106 106),Z1235,Z1235⟩,⟨Z2329,Z6562,Z2329,Z2329⟩,⟨(R u63 Z3235 63),(R Z7191 u82 82),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R Z587 u44 44),(R (R Z4987 u76 76) u112 112),(R Z587 u44 44),(R Z587 u44 44)⟩,⟨Z1510,(R Z5725 u106 106),Z1510,Z1510⟩,⟨(R u49 Z2550 49),(R (R Z6726 u44 44) u70 70),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3460,Z7445,Z3460,Z3460⟩⟩,⟨⟨(R u79 Z753 79),(R Z5191 u120 120),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1808,(R Z6031 u70 70),Z1808,Z1808⟩,⟨(R u63 Z2824 63),(R Z6874 u44 44),(R u63 Z2824 63),(R u63 Z2824 63)⟩,⟨Z3733,(R Z7707 u44 44),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4458 u120 120),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1081,(R Z5370 u120 120),Z1081,Z1081⟩,⟨Z2125,Z6302,Z2125,Z2125⟩,⟨(R u63 Z3127 63),Z7100,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z386,(R Z4901 u120 120),Z386,Z386⟩,⟨Z1343,(R (R Z5530 u26 26) u90 90),Z1343,Z1343⟩,⟨Z2364,Z6607,Z2364,Z2364⟩,⟨(R u127 Z3257 127),(R (R Z7233 u44 44) u82 82),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u79 Z657 79),(R (R Z5048 u76 76) u120 120),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R Z1548 u90 90),(R Z5751 u120 120),(R Z1548 u90 90),(R Z1548 u90 90)⟩,⟨(R u113 Z2632 113),(R Z6751 u82 82),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3524,Z7587,Z3524,Z3524⟩⟩,⟨⟨(R u79 Z787 79),(R (R Z5222 u26 26) u90 90),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R Z1894 u38 38),(R Z6075 u70 70),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u113 Z2943 113),(R (R Z6906 u70 70) u82 82),(R u113 Z2943 113),(R u113 Z2943 113)⟩,⟨Z3765,(R Z7759 u44 44),Z3765,Z3765⟩⟩⟩,⟨⟨⟨Z158,(R (R Z4747 u76 76) u112 112),Z158,Z158⟩,⟨Z1111,(R (R Z5412 u112 112) u120 120),Z1111,Z1111⟩,⟨Z2156,Z6454,Z2156,Z2156⟩,⟨Z3188,Z7121,Z3188,Z3188⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4934 u76 76) u120 120),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1411,(R (R (R (R Z5569 u26 26) u90 90) u106 106) u120 120),Z1411,Z1411⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6652,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3294 127),(R Z7258 u82 82),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨Z697,(R Z5081 u106 106),Z697,Z697⟩,⟨(R u24 Z1624 24),(R Z5859 u112 112),(R u24 Z1624 24),(R u24 Z1624 24)⟩,⟨(R u49 Z2706 49),(R Z6788 u44 44),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3632,Z7643,Z3632,Z3632⟩⟩,⟨⟨Z923,Z5260,Z923,Z923⟩,⟨(R u102 Z1958 102),Z6127,(R u102 Z1958 102),(R u102 Z1958 102)⟩,⟨Z2992,(R Z6972 u70 70),Z2992,Z2992⟩,⟨Z3858,Z7819,Z3858,Z3858⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R Z4068 u26 26) u76 76) u90 90),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z978,(R Z5316 u87 87),Z978,Z978⟩,⟨Z2022,(R Z6190 u82 82),Z2022,Z2022⟩,⟨(R u127 Z3061 127),(R (R Z7004 u44 44) u70 70),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u65 Z237 65),(R (R (R Z4799 u26 26) u87 87) u90 90),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u24 Z1193 24),(R Z5442 u87 87),(R u24 Z1193 24),(R u24 Z1193 24)⟩,⟨(R (R (R Z2291 u76 76) u106 106) u112 112),Z6535,(R (R (R Z2291 u76 76) u106 106) u112 112),(R (R (R Z2291 u76 76) u106 106) u112 112)⟩,⟨Z3219,Z7159,Z3219,Z3219⟩⟩,⟨⟨Z512,(R (R (R Z4967 u26 26) u76 76) u90 90),Z512,Z512⟩,⟨Z1481,(R Z5604 u112 112),Z1481,Z1481⟩,⟨(R u113 Z2532 113),Z6700,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3412,(R Z7357 u44 44),Z3412,Z3412⟩⟩,⟨⟨(R u15 Z741 15),(R Z5145 u120 120),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u36 Z1726 36),Z6003,(R u36 Z1726 36),(R u36 Z1726 36)⟩,⟨(R Z2779 u38 38),Z6855,(R Z2779 u38 38),(R Z2779 u38 38)⟩,⟨Z3683,Z7672,Z3683,Z3683⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R (R Z4314 u26 26) u87 87) u90 90),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1058,(R (R (R Z5337 u26 26) u90 90) u120 120),Z1058,Z1058⟩,⟨Z2050,Z6246,Z2050,Z2050⟩,⟨Z3107,(R Z7052 u82 82),Z3107,Z3107⟩⟩,⟨⟨(R u79 Z328 79),Z4853,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R Z1259 u26 26),(R (R Z5509 u26 26) u90 90),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨Z2344,Z6568,Z2344,Z2344⟩,⟨(R u63 Z3242 63),(R Z7216 u82 82),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R Z591 u44 44),(R Z5004 u76 76),(R Z591 u44 44),(R Z591 u44 44)⟩,⟨Z1520,(R Z5732 u106 106),Z1520,Z1520⟩,⟨(R u116 (R u113 Z2570 113) 116),(R Z6731 u82 82),(R u116 (R u113 Z2570 113) 116),(R u116 (R u113 Z2570 113) 116)⟩,⟨Z3489,(R Z7456 u44 44),Z3489,Z3489⟩⟩,⟨⟨Z758,Z5197,Z758,Z758⟩,⟨(R Z1815 u100 100),(R Z6042 u70 70),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R (R Z2855 u87 87) u120 120),(R (R Z6884 u70 70) u82 82),(R (R Z2855 u87 87) u120 120),(R (R Z2855 u87 87) u120 120)⟩,⟨Z3745,(R Z7726 u44 44),Z3745,Z3745⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z4634 u112 112),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1085,(R Z5394 u120 120),Z1085,Z1085⟩,⟨(R Z2133 u106 106),Z6323,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u127 Z3151 127),Z7108,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R (R Z402 u70 70) u88 88),(R Z4916 u76 76),(R (R Z402 u70 70) u88 88),(R (R Z402 u70 70) u88 88)⟩,⟨Z1388,(R (R Z5536 u26 26) u90 90),Z1388,Z1388⟩,⟨(R Z2372 u38 38),Z6616,(R Z2372 u38 38),(R Z2372 u38 38)⟩,⟨(R u127 Z3263 127),(R Z7239 u82 82),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨Z671,(R (R Z5055 u76 76) u120 120),Z671,Z671⟩,⟨Z1553,(R (R Z5832 u112 112) u120 120),Z1553,Z1553⟩,⟨(R u113 Z2636 113),(R Z6757 u82 82),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3555,Z7604,Z3555,Z3555⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R (R (R Z5228 u26 26) u90 90) u106 106),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u102 Z1900 102),(R (R Z6083 u44 44) u70 70),(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R u113 Z2953 113),(R (R (R Z6912 u44 44) u70 70) u82 82),(R u113 Z2953 113),(R u113 Z2953 113)⟩,⟨Z3814,Z7768,Z3814,Z3814⟩⟩⟩,⟨⟨⟨Z162,(R (R Z4754 u26 26) u90 90),Z162,Z162⟩,⟨(R (R Z1127 u70 70) u82 82),(R Z5416 u120 120),(R (R Z1127 u70 70) u82 82),(R (R Z1127 u70 70) u82 82)⟩,⟨(R Z2212 u44 44),Z6463,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3196,Z7126,Z3196,Z3196⟩⟩,⟨⟨(R u65 Z450 65),(R Z4939 u76 76),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R Z1415 u26 26),(R (R Z5575 u26 26) u90 90),(R Z1415 u26 26),(R Z1415 u26 26)⟩,⟨Z2478,Z6659,Z2478,Z2478⟩,⟨Z3318,(R Z7272 u82 82),Z3318,Z3318⟩⟩,⟨⟨Z710,Z5087,Z710,Z710⟩,⟨Z1648,(R Z5867 u120 120),Z1648,Z1648⟩,⟨(R u49 Z2719 49),Z6818,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3641,(R Z7647 u44 44),Z3641,Z3641⟩⟩,⟨⟨Z937,(R Z5265 u120 120),Z937,Z937⟩,⟨(R u102 Z1967 102),Z6134,(R u102 Z1967 102),(R u102 Z1967 102)⟩,⟨(R (R Z3014 u90 90) u106 106),(R Z6978 u70 70),(R (R Z3014 u90 90) u106 106),(R (R Z3014 u90 90) u106 106)⟩,⟨Z3863,Z7829,Z3863,Z3863⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4174 u112 112),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u24 Z987 24),(R (R Z5323 u87 87) u112 112),(R u24 Z987 24),(R u24 Z987 24)⟩,⟨Z2028,(R Z6199 u82 82),Z2028,Z2028⟩,⟨Z3071,(R Z7020 u70 70),Z3071,Z3071⟩⟩,⟨⟨Z261,(R (R Z4809 u87 87) u112 112),Z261,Z261⟩,⟨(R u24 Z1197 24),(R (R Z5460 u87 87) u112 112),(R u24 Z1197 24),(R u24 Z1197 24)⟩,⟨Z2295,Z6543,Z2295,Z2295⟩,⟨Z3223,Z7169,Z3223,Z3223⟩⟩,⟨⟨(R u79 Z550 79),(R (R (R Z4973 u26 26) u76 76) u90 90),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1496,(R Z5640 u120 120),Z1496,Z1496⟩,⟨(R u113 Z2537 113),(R Z6718 u70 70),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3433,Z7382,Z3433,Z3433⟩⟩,⟨⟨(R u79 Z745 79),(R Z5173 u106 106),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R (R Z1762 u100 100) u106 106),(R Z6012 u44 44),(R (R Z1762 u100 100) u106 106),(R (R Z1762 u100 100) u106 106)⟩,⟨(R u102 Z2796 102),Z6859,(R u102 Z2796 102),(R u102 Z2796 102)⟩,⟨Z3697,(R Z7678 u44 44),Z3697,Z3697⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4380 u26 26) u90 90),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z1072 u87 87),(R Z5348 u112 112),(R Z1072 u87 87),(R Z1072 u87 87)⟩,⟨Z2083,Z6267,Z2083,Z2083⟩,⟨(R u116 Z3112 116),(R Z7063 u44 44),(R u116 Z3112 116),(R u116 Z3112 116)⟩⟩,⟨⟨(R u79 Z344 79),(R Z4880 u120 120),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1277,(R (R (R Z5517 u26 26) u90 90) u112 112),Z1277,Z1277⟩,⟨Z2349,(R Z6582 u44 44),Z2349,Z2349⟩,⟨(R u127 Z3249 127),(R Z7220 u82 82),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u15 Z621 15),(R (R Z5009 u76 76) u120 120),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1534,(R Z5737 u106 106),Z1534,Z1534⟩,⟨Z2594,Z6739,Z2594,Z2594⟩,⟨Z3496,Z7467,Z3496,Z3496⟩⟩,⟨⟨(R u15 Z762 15),(R (R (R Z5208 u26 26) u87 87) u90 90),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u36 Z1825 36),(R Z6058 u70 70),(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨(R Z2880 u52 52),(R Z6894 u70 70),(R Z2880 u52 52),(R Z2880 u52 52)⟩,⟨Z3756,Z7741,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4698 u120 120),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u24 Z1089 24),(R (R Z5400 u106 106) u120 120),(R u24 Z1089 24),(R u24 Z1089 24)⟩,⟨Z2142,Z6410,Z2142,Z2142⟩,⟨(R u127 Z3162 127),Z7112,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z406,(R Z4921 u76 76),Z406,Z406⟩,⟨Z1393,(R (R Z5540 u26 26) u90 90),Z1393,Z1393⟩,⟨(R (R Z2397 u106 106) u112 112),Z6632,(R (R Z2397 u106 106) u112 112),(R (R Z2397 u106 106) u112 112)⟩,⟨(R u63 Z3268 63),(R (R Z7243 u44 44) u82 82),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨Z688,(R Z5066 u106 106),Z688,Z688⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z5839 u106 106) u112 112),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R (R u116 Z2695 116) u120 120),(R Z6763 u82 82),(R (R u116 Z2695 116) u120 120),(R (R u116 Z2695 116) u120 120)⟩,⟨Z3589,(R Z7626 u44 44),Z3589,Z3589⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R (R (R Z5232 u26 26) u90 90) u120 120),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1911,(R Z6088 u70 70),Z1911,Z1911⟩,⟨Z2961,(R Z6930 u70 70),Z2961,Z2961⟩,⟨Z3829,(R Z7782 u44 44),Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),(R Z4769 u87 87),(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,⟨(R u24 Z1135 24),(R (R (R Z5420 u26 26) u87 87) u90 90),(R u24 Z1135 24),(R u24 Z1135 24)⟩,⟨Z2219,Z6478,Z2219,Z2219⟩,⟨Z3201,Z7133,Z3201,Z3201⟩⟩,⟨⟨Z463,(R Z4946 u76 76),Z463,Z463⟩,⟨Z1427,(R (R Z5579 u26 26) u90 90),Z1427,Z1427⟩,⟨(R u49 Z2511 49),Z6672,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3327,(R Z7277 u82 82),Z3327,Z3327⟩⟩,⟨⟨(R Z721 u70 70),(R (R Z5102 u26 26) u90 90),(R Z721 u70 70),(R Z721 u70 70)⟩,⟨(R Z1656 u88 88),(R Z5935 u44 44),(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R u113 Z2733 113),(R Z6824 u44 44),(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3649,Z7652,Z3649,Z3649⟩⟩,⟨⟨Z941,Z5287,Z941,Z941⟩,⟨(R u102 (R Z1976 u70 70) 102),Z6147,(R u102 (R Z1976 u70 70) 102),(R u102 (R Z1976 u70 70) 102)⟩,⟨Z3018,(R Z6983 u70 70),Z3018,Z3018⟩,⟨Z3874,Z7839,Z3874,Z3874⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3881,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z969 u87 87),(R Z5297 u106 106),(R Z969 u87 87),(R Z969 u87 87)⟩,⟨Z2003,Z6155,Z2003,Z2003⟩,⟨(R u63 Z3037 63),(R Z6994 u70 70),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z194,(R (R Z4785 u26 26) u90 90),Z194,Z194⟩,⟨(R u24 Z1186 24),(R (R (R (R Z5428 u26 26) u87 87) u90 90) u120 120),(R u24 Z1186 24),(R u24 Z1186 24)⟩,⟨Z2236,Z6503,Z2236,Z2236⟩,⟨Z3212,Z7144,Z3212,Z3212⟩⟩,⟨⟨(R Z484 u26 26),(R (R Z4955 u76 76) u87 87),(R Z484 u26 26),(R Z484 u26 26)⟩,⟨(R (R Z1446 u76 76) u90 90),(R (R (R Z5584 u26 26) u90 90) u120 120),(R (R Z1446 u76 76) u90 90),(R (R Z1446 u76 76) u90 90)⟩,⟨(R u113 Z2525 113),(R Z6683 u44 44),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3373,Z7299,Z3373,Z3373⟩⟩,⟨⟨(R u15 Z728 15),(R (R (R Z5111 u26 26) u90 90) u112 112),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5963 u82 82),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2745 113),Z6835,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3661,Z7659,Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4242 u120 120),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R Z1017 u82 82) u88 88),(R (R Z5328 u26 26) u90 90),(R (R Z1017 u82 82) u88 88),(R (R Z1017 u82 82) u88 88)⟩,⟨(R u36 Z2037 36),(R (R Z6215 u44 44) u82 82),(R u36 Z2037 36),(R u36 Z2037 36)⟩,⟨(R (R Z3095 u44 44) u52 52),(R (R Z7029 u44 44) u70 70),(R (R Z3095 u44 44) u52 52),(R (R Z3095 u44 44) u52 52)⟩⟩,⟨⟨(R Z272 u38 38),(R (R Z4815 u26 26) u90 90),(R Z272 u38 38),(R Z272 u38 38)⟩,⟨(R u24 Z1202 24),(R (R Z5485 u87 87) u120 120),(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨Z2326,(R Z6552 u44 44),Z2326,Z2326⟩,⟨Z3228,(R Z7186 u82 82),Z3228,Z3228⟩⟩,⟨⟨(R Z562 u76 76),(R (R (R Z4978 u26 26) u76 76) u90 90),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1503,(R Z5698 u112 112),Z1503,Z1503⟩,⟨(R u49 Z2547 49),(R Z6723 u70 70),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3454,(R Z7429 u44 44),Z3454,Z3454⟩⟩,⟨⟨(R u79 Z750 79),Z5186,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u36 Z1773 36),Z6026,(R u36 Z1773 36),(R u36 Z1773 36)⟩,⟨Z2806,Z6868,Z2806,Z2806⟩,⟨Z3716,Z7687,Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R (R Z4411 u26 26) u90 90) u120 120),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u24 Z1078 24),(R Z5366 u106 106),(R u24 Z1078 24),(R u24 Z1078 24)⟩,⟨Z2108,Z6280,Z2108,Z2108⟩,⟨(R u116 Z3117 116),(R Z7077 u44 44),(R u116 Z3117 116),(R u116 Z3117 116)⟩⟩,⟨⟨(R u24 Z369 24),(R Z4894 u112 112),(R u24 Z369 24),(R u24 Z369 24)⟩,⟨(R Z1286 u90 90),(R (R (R Z5525 u26 26) u90 90) u106 106),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2358,Z6595,Z2358,Z2358⟩,⟨(R u127 Z3254 127),(R Z7228 u82 82),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u79 Z647 79),(R (R Z5037 u76 76) u106 106),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1542,(R (R Z5747 u112 112) u120 120),Z1542,Z1542⟩,⟨(R u116 (R u113 Z2622 113) 116),Z6744,(R u116 (R u113 Z2622 113) 116),(R u116 (R u113 Z2622 113) 116)⟩,⟨Z3517,(R Z7481 u44 44),Z3517,Z3517⟩⟩,⟨⟨(R u15 Z767 15),(R (R Z5218 u87 87) u112 112),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1871,(R Z6067 u70 70),Z1871,Z1871⟩,⟨(R u49 Z2929 49),(R (R Z6902 u70 70) u82 82),(R u49 Z2929 49),(R u49 Z2929 49)⟩,⟨Z3762,(R Z7754 u44 44),Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z4736 u76 76) u87 87),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1094,Z5407,Z1094,Z1094⟩,⟨Z2153,(R Z6432 u44 44),Z2153,Z2153⟩,⟨Z3175,Z7118,Z3175,Z3175⟩⟩,⟨⟨(R u65 Z434 65),(R Z4929 u76 76),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1402,(R (R Z5564 u26 26) u90 90),Z1402,Z1402⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6640,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u63 Z3273 63),(R (R Z7252 u44 44) u82 82),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨Z694,(R Z5073 u87 87),Z694,Z694⟩,⟨(R u24 Z1617 24),(R (R Z5850 u106 106) u120 120),(R u24 Z1617 24),(R u24 Z1617 24)⟩,⟨Z2700,Z6785,Z2700,Z2700⟩,⟨Z3616,(R Z7638 u44 44),Z3616,Z3616⟩⟩,⟨⟨(R Z889 u26 26),(R Z5243 u112 112),(R Z889 u26 26),(R Z889 u26 26)⟩,⟨(R u102 Z1953 102),(R Z6102 u82 82),(R u102 Z1953 102),(R u102 Z1953 102)⟩,⟨(R Z2989 u26 26),(R Z6944 u70 70),(R Z2989 u26 26),(R Z2989 u26 26)⟩,⟨Z3848,(R Z7798 u44 44),Z3848,Z3848⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4034 u112 112),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z973,(R Z5311 u120 120),Z973,Z973⟩,⟨Z2010,Z6168,Z2010,Z2010⟩,⟨(R u127 Z3051 127),(R Z6999 u70 70),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u1 Z207 1),(R Z4796 u120 120),(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R u24 Z1190 24),(R Z5432 u87 87),(R u24 Z1190 24),(R u24 Z1190 24)⟩,⟨Z2241,Z6519,Z2241,Z2241⟩,⟨Z3216,Z7154,Z3216,Z3216⟩⟩,⟨⟨(R (R (R Z509 u76 76) u90 90) u106 106),(R (R (R Z4963 u76 76) u87 87) u120 120),(R (R (R Z509 u76 76) u90 90) u106 106),(R (R (R Z509 u76 76) u90 90) u106 106)⟩,⟨Z1471,(R Z5601 u106 106),Z1471,Z1471⟩,⟨(R u113 Z2529 113),Z6695,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3380,Z7336,Z3380,Z3380⟩⟩,⟨⟨(R u15 Z735 15),Z5116,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5991,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R Z2776 u38 38),Z6849,(R Z2776 u38 38),(R Z2776 u38 38)⟩,⟨Z3668,Z7666,Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4271,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1046,(R (R Z5334 u26 26) u90 90),Z1046,Z1046⟩,⟨(R u36 Z2047 36),(R Z6227 u82 82),(R u36 Z2047 36),(R u36 Z2047 36)⟩,⟨Z3100,(R Z7042 u82 82),Z3100,Z3100⟩⟩,⟨⟨(R u15 Z309 15),(R (R Z4824 u26 26) u90 90),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1247,(R (R Z5496 u87 87) u120 120),Z1247,Z1247⟩,⟨Z2338,Z6563,Z2338,Z2338⟩,⟨(R u63 Z3238 63),(R Z7194 u82 82),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R Z588 u44 44),(R (R Z4988 u76 76) u120 120),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨Z1514,(R Z5728 u112 112),Z1514,Z1514⟩,⟨(R u49 Z2551 49),(R Z6727 u70 70),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3465,Z7446,Z3465,Z3465⟩⟩,⟨⟨(R u79 Z754 79),(R Z5193 u87 87),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R Z1812 u100 100),(R (R Z6034 u70 70) u82 82),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u63 Z2826 63),(R Z6876 u44 44),(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3735,Z7714,Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4498 u112 112),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1082,Z5371,Z1082,Z1082⟩,⟨Z2128,Z6310,Z2128,Z2128⟩,⟨(R u63 Z3128 63),Z7101,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z397,(R (R Z4906 u76 76) u87 87),Z397,Z397⟩,⟨Z1366,(R (R Z5531 u26 26) u90 90),Z1366,Z1366⟩,⟨Z2367,(R Z6610 u44 44),Z2367,Z2367⟩,⟨(R u127 Z3259 127),(R Z7236 u82 82),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u79 Z658 79),(R Z5050 u76 76),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R Z1549 u90 90),(R (R Z5819 u106 106) u112 112),(R Z1549 u90 90),(R Z1549 u90 90)⟩,⟨(R u113 Z2633 113),(R Z6752 u82 82),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3536,(R Z7592 u44 44),Z3536,Z3536⟩⟩,⟨⟨(R u79 Z792 79),(R (R Z5223 u26 26) u90 90),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R Z1896 u38 38),(R Z6078 u70 70),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u113 Z2946 113),(R (R Z6907 u70 70) u82 82),(R u113 Z2946 113),(R u113 Z2946 113)⟩,⟨Z3774,(R Z7761 u44 44),Z3774,Z3774⟩⟩⟩,⟨⟨⟨(R u36 Z159 36),(R (R Z4748 u76 76) u120 120),(R u36 Z159 36),(R u36 Z159 36)⟩,⟨(R (R (R Z1123 u70 70) u82 82) u88 88),(R Z5413 u112 112),(R (R (R Z1123 u70 70) u82 82) u88 88),(R (R (R Z1123 u70 70) u82 82) u88 88)⟩,⟨(R Z2158 u44 44),Z6455,(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨Z3192,Z7122,Z3192,Z3192⟩⟩,⟨⟨(R u65 Z446 65),(R Z4936 u76 76),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1412,(R (R (R Z5571 u26 26) u90 90) u106 106),Z1412,Z1412⟩,⟨(R Z2475 u44 44),(R Z6654 u44 44),(R Z2475 u44 44),(R Z2475 u44 44)⟩,⟨(R u127 Z3297 127),(R (R Z7260 u44 44) u82 82),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨Z703,Z5083,Z703,Z703⟩,⟨Z1629,(R (R Z5863 u112 112) u120 120),Z1629,Z1629⟩,⟨(R u49 Z2707 49),Z6789,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3635,Z7644,Z3635,Z3635⟩⟩,⟨⟨Z934,(R Z5261 u106 106),Z934,Z934⟩,⟨(R u102 Z1961 102),Z6130,(R u102 Z1961 102),(R u102 Z1961 102)⟩,⟨Z3002,(R Z6973 u70 70),Z3002,Z3002⟩,⟨Z3860,Z7822,Z3860,Z3860⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4078 u76 76),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u24 Z981 24),(R Z5319 u87 87),(R u24 Z981 24),(R u24 Z981 24)⟩,⟨Z2024,(R Z6194 u82 82),Z2024,Z2024⟩,⟨(R u127 Z3062 127),(R Z7007 u70 70),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u65 Z238 65),(R Z4800 u87 87),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u24 Z1194 24),(R Z5456 u87 87),(R u24 Z1194 24),(R u24 Z1194 24)⟩,⟨(R (R (R Z2292 u76 76) u100 100) u106 106),Z6538,(R (R (R Z2292 u76 76) u100 100) u106 106),(R (R (R Z2292 u76 76) u100 100) u106 106)⟩,⟨Z3220,Z7162,Z3220,Z3220⟩⟩,⟨⟨(R u15 Z518 15),(R (R (R Z4968 u26 26) u76 76) u90 90),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1482,(R Z5605 u120 120),Z1482,Z1482⟩,⟨(R u113 Z2533 113),Z6711,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3417,(R Z7365 u44 44),Z3417,Z3417⟩⟩,⟨⟨(R u79 Z742 79),Z5167,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u36 Z1727 36),Z6007,(R u36 Z1727 36),(R u36 Z1727 36)⟩,⟨(R u102 Z2787 102),Z6856,(R u102 Z2787 102),(R u102 Z2787 102)⟩,⟨Z3684,(R Z7673 u44 44),Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R (R Z4316 u26 26) u87 87) u90 90),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1059,(R (R Z5338 u26 26) u90 90),Z1059,Z1059⟩,⟨(R Z2054 u38 38),Z6254,(R Z2054 u38 38),(R Z2054 u38 38)⟩,⟨(R u116 Z3108 116),Z7056,(R u116 Z3108 116),(R u116 Z3108 116)⟩⟩,⟨⟨(R u79 Z331 79),(R Z4855 u112 112),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R Z1260 u26 26),(R (R Z5510 u26 26) u90 90),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨Z2345,Z6571,Z2345,Z2345⟩,⟨(R u63 Z3244 63),(R Z7217 u82 82),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨Z618,(R Z5006 u76 76),Z618,Z618⟩,⟨Z1528,(R Z5733 u106 106),Z1528,Z1528⟩,⟨(R u113 Z2572 113),Z6733,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3491,Z7461,Z3491,Z3491⟩⟩,⟨⟨(R u15 Z759 15),(R Z5204 u112 112),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1817,(R Z6043 u70 70),Z1817,Z1817⟩,⟨(R u24 Z2863 24),(R Z6889 u70 70),(R u24 Z2863 24),(R u24 Z2863 24)⟩,⟨Z3746,Z7733,Z3746,Z3746⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z4658 u106 106) u112 112),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1086,Z5396,Z1086,Z1086⟩,⟨(R Z2134 u106 106),(R Z6330 u44 44),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u127 Z3152 127),Z7109,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R (R Z403 u70 70) u88 88),(R (R Z4917 u76 76) u112 112),(R (R Z403 u70 70) u88 88),(R (R Z403 u70 70) u88 88)⟩,⟨Z1389,(R (R Z5537 u26 26) u90 90),Z1389,Z1389⟩,⟨(R u102 Z2382 102),Z6623,(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨Z3264,(R Z7240 u82 82),Z3264,Z3264⟩⟩,⟨⟨Z676,(R Z5058 u87 87),Z676,Z676⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5833 u112 112),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u116 Z2682 116),(R (R Z6759 u44 44) u82 82),(R u116 Z2682 116),(R u116 Z2682 116)⟩,⟨Z3560,Z7611,Z3560,Z3560⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R (R Z5229 u26 26) u90 90),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u102 Z1901 102),(R (R Z6084 u44 44) u70 70),(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨(R u113 Z2955 113),(R (R Z6913 u70 70) u82 82),(R u113 Z2955 113),(R u113 Z2955 113)⟩,⟨Z3817,(R Z7777 u44 44),Z3817,Z3817⟩⟩⟩,⟨⟨⟨Z173,Z4757,Z173,Z173⟩,⟨(R (R (R Z1128 u70 70) u82 82) u88 88),Z5417,(R (R (R Z1128 u70 70) u82 82) u88 88),(R (R (R Z1128 u70 70) u82 82) u88 88)⟩,⟨(R Z2214 u44 44),Z6467,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3197,Z7130,Z3197,Z3197⟩⟩,⟨⟨(R u65 Z452 65),(R Z4941 u76 76),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R Z1416 u26 26),(R (R Z5576 u26 26) u90 90),(R Z1416 u26 26),(R Z1416 u26 26)⟩,⟨(R Z2479 u44 44),Z6660,(R Z2479 u44 44),(R Z2479 u44 44)⟩,⟨Z3320,(R (R Z7273 u44 44) u82 82),Z3320,Z3320⟩⟩,⟨⟨Z716,(R (R (R Z5088 u26 26) u87 87) u90 90),Z716,Z716⟩,⟨(R Z1653 u88 88),(R (R Z5870 u112 112) u120 120),(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨(R u113 Z2727 113),Z6819,(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3642,Z7648,Z3642,Z3642⟩⟩,⟨⟨Z938,Z5267,Z938,Z938⟩,⟨(R u102 (R Z1972 u70 70) 102),Z6135,(R u102 (R Z1972 u70 70) 102),(R u102 (R Z1972 u70 70) 102)⟩,⟨(R (R Z3015 u90 90) u106 106),(R Z6980 u70 70),(R (R Z3015 u90 90) u106 106),(R (R Z3015 u90 90) u106 106)⟩,⟨Z3866,Z7832,Z3866,Z3866⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4178 u120 120),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1004,(R (R Z5324 u87 87) u120 120),Z1004,Z1004⟩,⟨Z2029,(R Z6203 u82 82),Z2029,Z2029⟩,⟨Z3075,(R Z7021 u70 70),Z3075,Z3075⟩⟩,⟨⟨Z268,(R (R Z4810 u87 87) u120 120),Z268,Z268⟩,⟨(R u24 Z1198 24),(R (R Z5461 u87 87) u120 120),(R u24 Z1198 24),(R u24 Z1198 24)⟩,⟨Z2300,Z6547,Z2300,Z2300⟩,⟨Z3224,Z7172,Z3224,Z3224⟩⟩,⟨⟨(R u79 Z551 79),(R (R (R Z4974 u26 26) u76 76) u90 90),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1497,(R Z5643 u112 112),Z1497,Z1497⟩,⟨(R u113 Z2538 113),(R Z6719 u70 70),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3434,(R Z7388 u44 44),Z3434,Z3434⟩⟩,⟨⟨(R u79 Z746 79),(R (R Z5174 u106 106) u112 112),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1765,Z6013,Z1765,Z1765⟩,⟨Z2797,Z6862,Z2797,Z2797⟩,⟨Z3701,(R Z7680 u44 44),Z3701,Z3701⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4390 u26 26) u90 90),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1074,(R Z5349 u120 120),Z1074,Z1074⟩,⟨Z2084,Z6270,Z2084,Z2084⟩,⟨Z3113,Z7067,Z3113,Z3113⟩⟩,⟨⟨Z353,(R (R Z4885 u106 106) u112 112),Z353,Z353⟩,⟨Z1280,(R (R (R Z5518 u26 26) u90 90) u120 120),Z1280,Z1280⟩,⟨Z2351,(R Z6583 u44 44),Z2351,Z2351⟩,⟨(R u127 Z3250 127),(R (R Z7222 u44 44) u82 82),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u15 Z622 15),(R Z5010 u76 76),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1535,(R Z5739 u112 112),Z1535,Z1535⟩,⟨(R u49 Z2607 49),Z6740,(R u49 Z2607 49),(R u49 Z2607 49)⟩,⟨Z3498,(R Z7469 u44 44),Z3498,Z3498⟩⟩,⟨⟨(R u15 Z763 15),(R Z5209 u87 87),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u36 Z1831 36),(R Z6059 u70 70),(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨Z2912,(R Z6895 u70 70),Z2912,Z2912⟩,⟨Z3758,(R Z7743 u44 44),Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4710 u112 112) u120 120),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u24 Z1090 24),(R Z5401 u106 106),(R u24 Z1090 24),(R u24 Z1090 24)⟩,⟨Z2143,Z6411,Z2143,Z2143⟩,⟨(R u127 Z3163 127),(R Z7113 u44 44),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u1 Z411 1),(R (R Z4922 u76 76) u87 87),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1394,(R (R Z5541 u26 26) u90 90),Z1394,Z1394⟩,⟨Z2401,(R Z6634 u44 44),Z2401,Z2401⟩,⟨(R u63 Z3269 63),(R Z7244 u82 82),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨Z689,Z5068,Z689,Z689⟩,⟨(R u127 (R u79 Z1589 79) 127),(R (R Z5843 u106 106) u112 112),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R (R u116 (R Z2696 u100 100) 116) u120 120),Z6767,(R (R u116 (R Z2696 u100 100) 116) u120 120),(R (R u116 (R Z2696 u100 100) 116) u120 120)⟩,⟨Z3595,Z7629,Z3595,Z3595⟩⟩,⟨⟨(R Z885 u26 26),(R (R Z5233 u26 26) u90 90),(R Z885 u26 26),(R Z885 u26 26)⟩,⟨Z1913,(R Z6094 u70 70),Z1913,Z1913⟩,⟨Z2965,(R Z6934 u70 70),Z2965,Z2965⟩,⟨Z3830,(R Z7787 u44 44),Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R Z190 u100 100),(R (R Z4770 u26 26) u90 90),(R Z190 u100 100),(R Z190 u100 100)⟩,⟨Z1155,(R (R (R Z5423 u26 26) u87 87) u90 90),Z1155,Z1155⟩,⟨Z2223,Z6486,Z2223,Z2223⟩,⟨Z3208,Z7136,Z3208,Z3208⟩⟩,⟨⟨Z466,(R (R Z4948 u76 76) u112 112),Z466,Z466⟩,⟨Z1429,(R (R Z5580 u26 26) u90 90),Z1429,Z1429⟩,⟨(R u49 Z2514 49),(R Z6674 u44 44),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3328,(R (R Z7278 u44 44) u82 82),Z3328,Z3328⟩⟩,⟨⟨(R Z722 u70 70),(R (R Z5103 u26 26) u90 90),(R Z722 u70 70),(R Z722 u70 70)⟩,⟨(R Z1657 u88 88),(R Z5954 u70 70),(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R u113 Z2738 113),Z6825,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3651,Z7653,Z3651,Z3651⟩⟩,⟨⟨Z951,(R Z5288 u112 112),Z951,Z951⟩,⟨Z1977,Z6148,Z1977,Z1977⟩,⟨(R u63 Z3023 63),(R Z6985 u70 70),(R u63 Z3023 63),(R u63 Z3023 63)⟩,⟨Z3875,(R Z7844 u44 44),Z3875,Z3875⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3885,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z970,(R Z5299 u112 112),Z970,Z970⟩,⟨Z2004,Z6156,Z2004,Z2004⟩,⟨(R u127 Z3045 127),(R Z6995 u70 70),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u1 Z195 1),Z4786,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u24 Z1187 24),(R (R (R Z5429 u26 26) u87 87) u90 90),(R u24 Z1187 24),(R u24 Z1187 24)⟩,⟨Z2237,Z6507,Z2237,Z2237⟩,⟨Z3213,Z7151,Z3213,Z3213⟩⟩,⟨⟨(R (R Z506 u76 76) u90 90),(R (R Z4958 u76 76) u87 87),(R (R Z506 u76 76) u90 90),(R (R Z506 u76 76) u90 90)⟩,⟨Z1447,(R (R (R Z5585 u26 26) u90 90) u120 120),Z1447,Z1447⟩,⟨(R u113 Z2526 113),(R Z6686 u44 44),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3375,Z7331,Z3375,Z3375⟩⟩,⟨⟨(R u15 Z730 15),(R (R (R Z5112 u26 26) u90 90) u120 120),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5966,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2750,Z6841,Z2750,Z2750⟩,⟨Z3663,Z7661,Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4258 u26 26) u90 90),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1023,(R (R Z5329 u26 26) u90 90),Z1023,Z1023⟩,⟨Z2038,(R (R Z6216 u44 44) u82 82),Z2038,Z2038⟩,⟨(R (R Z3096 u44 44) u52 52),(R (R Z7030 u44 44) u70 70),(R (R Z3096 u44 44) u52 52),(R (R Z3096 u44 44) u52 52)⟩⟩,⟨⟨(R Z273 u38 38),(R (R (R Z4819 u26 26) u90 90) u106 106),(R Z273 u38 38),(R Z273 u38 38)⟩,⟨(R u24 Z1203 24),(R (R (R Z5490 u87 87) u106 106) u112 112),(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨Z2327,Z6555,Z2327,Z2327⟩,⟨Z3229,(R Z7189 u82 82),Z3229,Z3229⟩⟩,⟨⟨Z577,(R Z4980 u76 76),Z577,Z577⟩,⟨Z1504,(R (R Z5702 u112 112) u120 120),Z1504,Z1504⟩,⟨(R u49 Z2548 49),(R Z6724 u70 70),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3456,Z7433,Z3456,Z3456⟩⟩,⟨⟨(R u79 Z751 79),(R (R Z5187 u112 112) u120 120),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u36 Z1774 36),Z6027,(R u36 Z1774 36),(R u36 Z1774 36)⟩,⟨(R u63 Z2814 63),(R Z6869 u44 44),(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3718,(R Z7692 u44 44),Z3718,Z3718⟩⟩⟩,⟨⟨⟨Z88,(R (R (R Z4412 u26 26) u90 90) u120 120),Z88,Z88⟩,⟨(R u24 Z1079 24),Z5367,(R u24 Z1079 24),(R u24 Z1079 24)⟩,⟨Z2109,Z6290,Z2109,Z2109⟩,⟨Z3120,Z7081,Z3120,Z3120⟩⟩,⟨⟨(R u24 Z372 24),(R (R Z4898 u112 112) u120 120),(R u24 Z372 24),(R u24 Z372 24)⟩,⟨Z1287,(R (R (R Z5528 u26 26) u90 90) u112 112),Z1287,Z1287⟩,⟨Z2360,Z6599,Z2360,Z2360⟩,⟨(R u127 Z3255 127),(R Z7229 u82 82),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u79 Z648 79),(R (R Z5044 u76 76) u120 120),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1546,(R Z5749 u112 112),Z1546,Z1546⟩,⟨(R u116 (R u113 Z2623 113) 116),Z6747,(R u116 (R u113 Z2623 113) 116),(R u116 (R u113 Z2623 113) 116)⟩,⟨Z3519,Z7568,Z3519,Z3519⟩⟩,⟨⟨(R u15 Z768 15),(R (R Z5219 u87 87) u120 120),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R Z1892 u38 38),(R Z6070 u70 70),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u49 Z2932 49),(R (R Z6904 u70 70) u82 82),(R u49 Z2932 49),(R u49 Z2932 49)⟩,⟨Z3763,Z7755,Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R (R Z4737 u26 26) u76 76) u90 90),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1095,(R Z5408 u112 112),Z1095,Z1095⟩,⟨Z2154,Z6436,Z2154,Z2154⟩,⟨Z3177,Z7119,Z3177,Z3177⟩⟩,⟨⟨(R u65 Z437 65),(R Z4931 u76 76),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1403,(R (R (R Z5567 u26 26) u90 90) u106 106),Z1403,Z1403⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6647,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u63 Z3274 63),(R Z7255 u82 82),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨Z695,(R (R Z5074 u26 26) u90 90),Z695,Z695⟩,⟨(R u24 Z1620 24),(R Z5853 u112 112),(R u24 Z1620 24),(R u24 Z1620 24)⟩,⟨(R u49 Z2701 49),Z6786,(R u49 Z2701 49),(R u49 Z2701 49)⟩,⟨Z3618,Z7639,Z3618,Z3618⟩⟩,⟨⟨Z917,(R Z5244 u120 120),Z917,Z917⟩,⟨(R u102 Z1955 102),(R Z6103 u82 82),(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨(R Z2990 u26 26),(R Z6970 u70 70),(R Z2990 u26 26),(R Z2990 u26 26)⟩,⟨Z3849,(R Z7808 u44 44),Z3849,Z3849⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4058 u76 76),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u24 Z975 24),(R (R (R Z5313 u26 26) u87 87) u90 90),(R u24 Z975 24),(R u24 Z975 24)⟩,⟨Z2015,(R Z6170 u82 82),Z2015,Z2015⟩,⟨(R u127 Z3056 127),(R Z7000 u70 70),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u1 Z213 1),Z4797,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u24 Z1191 24),(R Z5435 u87 87),(R u24 Z1191 24),(R u24 Z1191 24)⟩,⟨(R (R (R Z2289 u100 100) u106 106) u112 112),Z6527,(R (R (R Z2289 u100 100) u106 106) u112 112),(R (R (R Z2289 u100 100) u106 106) u112 112)⟩,⟨Z3217,Z7157,Z3217,Z3217⟩⟩,⟨⟨(R (R Z510 u90 90) u106 106),(R (R Z4965 u76 76) u87 87),(R (R Z510 u90 90) u106 106),(R (R Z510 u90 90) u106 106)⟩,⟨Z1478,Z5602,Z1478,Z1478⟩,⟨(R u113 Z2530 113),Z6696,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3395,(R Z7338 u44 44),Z3395,Z3395⟩⟩,⟨⟨(R u15 Z737 15),(R Z5124 u120 120),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5995,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R Z2777 u38 38),(R Z6851 u44 44),(R Z2777 u38 38),(R Z2777 u38 38)⟩,⟨Z3670,(R Z7668 u44 44),Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4298 u112 112),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1048,(R (R Z5335 u26 26) u90 90),Z1048,Z1048⟩,⟨(R u36 Z2048 36),(R Z6231 u82 82),(R u36 Z2048 36),(R u36 Z2048 36)⟩,⟨(R u116 Z3105 116),(R Z7046 u82 82),(R u116 Z3105 116),(R u116 Z3105 116)⟩⟩,⟨⟨(R u15 Z314 15),(R (R Z4825 u26 26) u90 90),(R u15 Z314 15),(R u15 Z314 15)⟩,⟨Z1248,(R (R (R Z5503 u87 87) u112 112) u120 120),Z1248,Z1248⟩,⟨Z2342,Z6566,Z2342,Z2342⟩,⟨(R u63 Z3239 63),(R (R Z7197 u44 44) u82 82),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R Z589 u44 44),(R Z4990 u76 76),(R Z589 u44 44),(R Z589 u44 44)⟩,⟨Z1515,(R Z5729 u120 120),Z1515,Z1515⟩,⟨(R u116 (R u113 Z2568 113) 116),(R Z6729 u70 70),(R u116 (R u113 Z2568 113) 116),(R u116 (R u113 Z2568 113) 116)⟩,⟨Z3467,(R Z7448 u44 44),Z3467,Z3467⟩⟩,⟨⟨(R u79 Z755 79),(R (R Z5194 u26 26) u90 90),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R Z1813 u100 100),(R (R Z6035 u70 70) u82 82),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u127 Z2846 127),(R Z6877 u44 44),(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3739,(R Z7718 u44 44),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z4538 u112 112),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1083,Z5372,Z1083,Z1083⟩,⟨(R Z2130 u106 106),Z6311,(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u63 Z3136 63),Z7106,(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨(R (R Z400 u70 70) u88 88),(R (R (R Z4907 u26 26) u76 76) u90 90),(R (R Z400 u70 70) u88 88),(R (R Z400 u70 70) u88 88)⟩,⟨Z1371,(R (R Z5534 u26 26) u90 90),Z1371,Z1371⟩,⟨(R Z2369 u38 38),(R Z6611 u44 44),(R Z2369 u38 38),(R Z2369 u38 38)⟩,⟨(R u127 Z3260 127),(R Z7237 u82 82),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u79 Z659 79),(R (R (R Z5051 u76 76) u112 112) u120 120),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R Z1551 u90 90),(R Z5824 u112 112),(R Z1551 u90 90),(R Z1551 u90 90)⟩,⟨(R u113 Z2634 113),(R Z6753 u82 82),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3547,Z7596,Z3547,Z3547⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R (R Z5224 u26 26) u90 90),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1897,(R Z6079 u70 70),Z1897,Z1897⟩,⟨(R u113 Z2947 113),(R (R Z6908 u70 70) u82 82),(R u113 Z2947 113),(R u113 Z2947 113)⟩,⟨Z3810,(R Z7762 u44 44),Z3810,Z3810⟩⟩⟩,⟨⟨⟨(R u36 Z160 36),(R Z4749 u76 76),(R u36 Z160 36),(R u36 Z160 36)⟩,⟨(R (R (R Z1125 u70 70) u82 82) u88 88),(R Z5414 u112 112),(R (R (R Z1125 u70 70) u82 82) u88 88),(R (R (R Z1125 u70 70) u82 82) u88 88)⟩,⟨(R Z2159 u44 44),Z6458,(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨Z3194,(R Z7123 u44 44),Z3194,Z3194⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4937 u76 76) u87 87),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1413,(R (R (R Z5573 u26 26) u90 90) u112 112),Z1413,Z1413⟩,⟨(R Z2476 u44 44),(R Z6655 u44 44),(R Z2476 u44 44),(R Z2476 u44 44)⟩,⟨(R (R Z3316 u112 112) u120 120),(R Z7263 u82 82),(R (R Z3316 u112 112) u120 120),(R (R Z3316 u112 112) u120 120)⟩⟩,⟨⟨Z704,(R Z5084 u112 112),Z704,Z704⟩,⟨Z1644,(R Z5864 u112 112),Z1644,Z1644⟩,⟨(R u49 Z2712 49),(R Z6813 u44 44),(R u49 Z2712 49),(R u49 Z2712 49)⟩,⟨Z3637,Z7645,Z3637,Z3637⟩⟩,⟨⟨Z935,Z5262,Z935,Z935⟩,⟨(R u102 Z1962 102),Z6131,(R u102 Z1962 102),(R u102 Z1962 102)⟩,⟨(R Z3012 u106 106),(R Z6975 u70 70),(R Z3012 u106 106),(R Z3012 u106 106)⟩,⟨Z3861,(R Z7823 u44 44),Z3861,Z3861⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4106 u76 76) u112 112),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u24 Z982 24),(R (R Z5320 u87 87) u106 106),(R u24 Z982 24),(R u24 Z982 24)⟩,⟨Z2025,(R Z6195 u82 82),Z2025,Z2025⟩,⟨(R u127 Z3063 127),(R (R Z7017 u44 44) u70 70),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u65 Z239 65),(R Z4802 u87 87),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u24 Z1195 24),(R (R Z5457 u87 87) u106 106),(R u24 Z1195 24),(R u24 Z1195 24)⟩,⟨(R (R (R Z2293 u76 76) u100 100) u112 112),Z6539,(R (R (R Z2293 u76 76) u100 100) u112 112),(R (R (R Z2293 u76 76) u100 100) u112 112)⟩,⟨Z3221,(R Z7163 u44 44),Z3221,Z3221⟩⟩,⟨⟨(R u15 Z519 15),(R (R (R Z4971 u26 26) u76 76) u90 90),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1491,Z5607,Z1491,Z1491⟩,⟨(R u113 Z2534 113),(R Z6713 u70 70),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3418,(R Z7378 u44 44),Z3418,Z3418⟩⟩,⟨⟨(R u79 Z743 79),(R Z5168 u112 112),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R Z1737 u38 38),(R Z6010 u44 44),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨Z2788,Z6857,Z2788,Z2788⟩,⟨Z3686,Z7676,Z3686,Z3686⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4370 u26 26) u90 90),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1070 u87 87),(R (R Z5339 u26 26) u90 90),(R Z1070 u87 87),(R Z1070 u87 87)⟩,⟨(R u102 Z2060 102),Z6255,(R u102 Z2060 102),(R u102 Z2060 102)⟩,⟨Z3109,Z7057,Z3109,Z3109⟩⟩,⟨⟨(R u79 Z335 79),(R Z4856 u120 120),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1273,(R (R (R Z5514 u26 26) u90 90) u106 106),Z1273,Z1273⟩,⟨Z2347,Z6575,Z2347,Z2347⟩,⟨(R u63 Z3247 63),(R Z7218 u82 82),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u15 Z619 15),(R Z5007 u76 76),(R u15 Z619 15),(R u15 Z619 15)⟩,⟨Z1529,(R (R Z5734 u106 106) u112 112),Z1529,Z1529⟩,⟨(R u113 Z2573 113),Z6736,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3493,(R Z7463 u44 44),Z3493,Z3493⟩⟩,⟨⟨(R u15 Z760 15),(R Z5205 u120 120),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u36 Z1819 36),(R Z6050 u70 70),(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨(R u24 Z2874 24),(R Z6890 u70 70),(R u24 Z2874 24),(R u24 Z2874 24)⟩,⟨Z3747,Z7734,Z3747,Z3747⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4660 u106 106) u112 112),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u24 Z1087 24),(R Z5397 u106 106),(R u24 Z1087 24),(R u24 Z1087 24)⟩,⟨Z2135,Z6335,Z2135,Z2135⟩,⟨(R u127 Z3153 127),Z7110,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R Z404 u88 88),(R (R Z4918 u76 76) u120 120),(R Z404 u88 88),(R Z404 u88 88)⟩,⟨Z1390,(R (R (R Z5538 u26 26) u90 90) u112 112),Z1390,Z1390⟩,⟨(R u102 Z2383 102),Z6627,(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨(R u63 Z3265 63),(R Z7241 u82 82),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨Z677,(R (R Z5059 u26 26) u90 90),Z677,Z677⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5834 u112 112),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u116 Z2688 116),(R Z6760 u82 82),(R u116 Z2688 116),(R u116 Z2688 116)⟩,⟨Z3572,Z7617,Z3572,Z3572⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R (R Z5230 u26 26) u90 90),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u102 Z1905 102),(R Z6086 u70 70),(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u113 Z2956 113),(R (R Z6915 u70 70) u82 82),(R u113 Z2956 113),(R u113 Z2956 113)⟩,⟨Z3823,Z7780,Z3823,Z3823⟩⟩⟩,⟨⟨⟨Z179,(R Z4764 u112 112),Z179,Z179⟩,⟨(R u24 Z1130 24),(R (R (R Z5418 u26 26) u87 87) u90 90),(R u24 Z1130 24),(R u24 Z1130 24)⟩,⟨Z2217,(R Z6474 u44 44),Z2217,Z2217⟩,⟨Z3198,Z7131,Z3198,Z3198⟩⟩,⟨⟨Z455,(R Z4944 u76 76),Z455,Z455⟩,⟨(R Z1418 u26 26),(R (R (R Z5577 u26 26) u90 90) u112 112),(R Z1418 u26 26),(R Z1418 u26 26)⟩,⟨(R u49 Z2509 49),Z6667,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3324,(R Z7274 u82 82),Z3324,Z3324⟩⟩,⟨⟨(R Z718 u70 70),(R Z5091 u87 87),(R Z718 u70 70),(R Z718 u70 70)⟩,⟨(R Z1654 u88 88),(R Z5872 u120 120),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u113 Z2731 113),Z6821,(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3644,Z7650,Z3644,Z3644⟩⟩,⟨⟨Z939,(R Z5285 u106 106),Z939,Z939⟩,⟨(R u102 (R Z1973 u70 70) 102),Z6139,(R u102 (R Z1973 u70 70) 102),(R u102 (R Z1973 u70 70) 102)⟩,⟨(R (R Z3016 u90 90) u106 106),(R Z6981 u70 70),(R (R Z3016 u90 90) u106 106),(R (R Z3016 u90 90) u106 106)⟩,⟨Z3868,(R Z7833 u44 44),Z3868,Z3868⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4194 u87 87),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u116 Z1005 116),(R Z5325 u87 87),(R u116 Z1005 116),(R u116 Z1005 116)⟩,⟨Z2030,(R Z6207 u82 82),Z2030,Z2030⟩,⟨Z3084,(R (R Z7022 u44 44) u70 70),Z3084,Z3084⟩⟩,⟨⟨(R Z269 u38 38),(R Z4811 u87 87),(R Z269 u38 38),(R Z269 u38 38)⟩,⟨(R u24 Z1199 24),(R Z5462 u87 87),(R u24 Z1199 24),(R u24 Z1199 24)⟩,⟨Z2312,Z6548,Z2312,Z2312⟩,⟨Z3225,(R Z7176 u82 82),Z3225,Z3225⟩⟩,⟨⟨(R u79 Z555 79),(R (R (R (R Z4975 u26 26) u76 76) u90 90) u112 112),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1499,(R (R Z5647 u112 112) u120 120),Z1499,Z1499⟩,⟨(R u113 Z2540 113),(R Z6720 u70 70),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3437,Z7422,Z3437,Z3437⟩⟩,⟨⟨(R u79 Z747 79),(R Z5177 u106 106),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u36 Z1770 36),Z6015,(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨(R u102 Z2798 102),(R Z6864 u44 44),(R u102 Z2798 102),(R u102 Z2798 102)⟩,⟨Z3703,(R Z7681 u44 44),Z3703,Z3703⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R (R Z4406 u26 26) u90 90) u112 112),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1075 u87 87),Z5350,(R Z1075 u87 87),(R Z1075 u87 87)⟩,⟨Z2104,(R Z6274 u44 44),Z2104,Z2104⟩,⟨(R u116 Z3114 116),Z7070,(R u116 Z3114 116),(R u116 Z3114 116)⟩⟩,⟨⟨(R u24 Z359 24),(R Z4887 u106 106),(R u24 Z359 24),(R u24 Z359 24)⟩,⟨(R Z1282 u90 90),(R (R Z5519 u26 26) u90 90),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2352,(R Z6584 u44 44),Z2352,Z2352⟩,⟨(R u127 Z3251 127),(R Z7223 u82 82),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u15 Z634 15),(R Z5011 u76 76),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1536,(R Z5740 u120 120),Z1536,Z1536⟩,⟨(R u49 Z2609 49),Z6741,(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3500,Z7470,Z3500,Z3500⟩⟩,⟨⟨(R u15 Z764 15),(R Z5211 u87 87),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R (R (R u36 Z1839 36) u44 44) u52 52),(R Z6062 u70 70),(R (R (R u36 Z1839 36) u44 44) u52 52),(R (R (R u36 Z1839 36) u44 44) u52 52)⟩,⟨(R u49 Z2920 49),(R (R Z6896 u44 44) u70 70),(R u49 Z2920 49),(R u49 Z2920 49)⟩,⟨Z3759,(R Z7749 u44 44),Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4718 u112 112),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u24 Z1091 24),(R Z5402 u106 106),(R u24 Z1091 24),(R u24 Z1091 24)⟩,⟨Z2144,Z6423,Z2144,Z2144⟩,⟨(R u127 Z3164 127),Z7114,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u1 Z414 1),(R (R (R Z4923 u26 26) u76 76) u90 90),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1399,(R (R (R Z5559 u26 26) u90 90) u106 106),Z1399,Z1399⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z6635 u44 44),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u63 Z3270 63),(R Z7246 u82 82),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨Z690,(R Z5069 u112 112),Z690,Z690⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5846 u106 106),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u116 (R Z2697 u100 100) 116),Z6772,(R u116 (R Z2697 u100 100) 116),(R u116 (R Z2697 u100 100) 116)⟩,⟨Z3596,Z7632,Z3596,Z3596⟩⟩,⟨⟨(R Z886 u26 26),(R (R Z5234 u26 26) u90 90),(R Z886 u26 26),(R Z886 u26 26)⟩,⟨Z1923,(R Z6095 u70 70),Z1923,Z1923⟩,⟨Z2971,(R Z6935 u70 70),Z2971,Z2971⟩,⟨Z3831,(R Z7789 u44 44),Z3831,Z3831⟩⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u100 100),(R Z4780 u112 112),(R (R Z191 u76 76) u100 100),(R (R Z191 u76 76) u100 100)⟩,⟨(R u24 Z1183 24),(R (R (R (R Z5424 u26 26) u87 87) u90 90) u106 106),(R u24 Z1183 24),(R u24 Z1183 24)⟩,⟨Z2224,Z6490,Z2224,Z2224⟩,⟨Z3209,Z7138,Z3209,Z3209⟩⟩,⟨⟨Z472,(R (R Z4949 u76 76) u120 120),Z472,Z472⟩,⟨Z1438,(R (R (R (R Z5581 u26 26) u90 90) u112 112) u120 120),Z1438,Z1438⟩,⟨(R u49 Z2515 49),(R Z6675 u44 44),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3352,(R (R Z7285 u44 44) u82 82),Z3352,Z3352⟩⟩,⟨⟨(R Z723 u70 70),(R (R Z5104 u26 26) u90 90),(R Z723 u70 70),(R Z723 u70 70)⟩,⟨Z1659,(R Z5955 u70 70),Z1659,Z1659⟩,⟨(R u113 Z2739 113),Z6827,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3652,(R Z7655 u44 44),Z3652,Z3652⟩⟩,⟨⟨(R Z965 u87 87),(R Z5289 u120 120),(R Z965 u87 87),(R Z965 u87 87)⟩,⟨Z1978,(R Z6150 u44 44),Z1978,Z1978⟩,⟨(R u63 Z3024 63),(R Z6986 u70 70),(R u63 Z3024 63),(R u63 Z3024 63)⟩,⟨Z3878,(R Z7845 u44 44),Z3878,Z3878⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28174 ok28174)
