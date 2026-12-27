import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1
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
private def s27594 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3260771) (lf 57349) (lf 57349)) (node (lf 22542605918217) (lf 113261241024556) (lf 22542605918217) (lf 22542605918217)) (node (lf 15772278987) (lf 122609640030288) (lf 15772278987) (lf 15772278987)) (node (lf 13577380161132323242064) (lf 16375513176) (lf 13577380161132323242064) (lf 13577380161132323242064))) (node (node (lf 1384585) (lf 927848736091652124) (lf 1384585) (lf 1384585)) (node (lf 11142328850567594852366) (lf 1080981565829988436) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 64327135158341) (lf 101164465455116) (lf 64327135158341) (lf 64327135158341)) (node (lf 113643491687329514818043960) (lf 9002956972751445442630) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 1204243) (lf 113260637093966) (lf 1204243) (lf 1204243)) (node (lf 8120705081) (lf 122607492284452) (lf 8120705081) (lf 8120705081)) (node (lf 106994141370981130044981282) (lf 107758045659172) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 2105473)) (node (node (lf 778273) (lf 6346436651858344083484) (lf 778273) (lf 778273)) (node (lf 516151) (lf 15838576735) (lf 516151) (lf 516151)) (node (lf 136904835915945) (lf 9002857878166480322602) (lf 136904835915945) (lf 136904835915945)) (lf 3391797))) (node (node (node (lf 1335435) (lf 3457393) (lf 1335435) (lf 1335435)) (node (lf 101166412513416) (lf 113261375242286) (lf 101166412513416) (lf 101166412513416)) (node (lf 15906611341) (lf 1062970465587028060) (lf 15906611341) (lf 15906611341)) (node (lf 16577896691) (lf 846774591849726002) (lf 16577896691) (lf 16577896691))) (node (node (lf 1155085) (lf 1116985074618228776) (lf 1155085) (lf 1155085)) (node (lf 133603213631667) (lf 105015977697340) (lf 133603213631667) (lf 133603213631667)) (node (lf 999917328870719638) (lf 1044912086343942156) (lf 999917328870719638) (lf 999917328870719638)) (lf 2056315)) (node (node (lf 5838921751) (lf 13087244372) (lf 5838921751) (lf 5838921751)) (node (lf 67623924949035) (lf 134155384815652) (lf 67623924949035) (lf 67623924949035)) (node (lf 8929278100447367282850) (lf 1099005860212703268) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3293443)) (node (node (lf 1237135) (lf 10469670940) (lf 1237135) (lf 1237135)) (node (lf 9445602264933595545760) (lf 1004418177973239864) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 7315742795) (lf 108863999754296) (lf 7315742795) (lf 7315742795)) (lf 3506497))) (node (node (node (lf 1613957) (lf 3391869) (lf 1613957) (lf 1613957)) (node (lf 102816082649227) (lf 136351656640566) (lf 102816082649227) (lf 102816082649227)) (node (lf 131405532717199) (lf 93467615510536) (lf 131405532717199) (lf 131405532717199)) (node (lf 8389566549) (lf 8707755016679445807160) (lf 8389566549) (lf 8389566549))) (node (node (lf 11611119757) (lf 11678277678) (lf 11611119757) (lf 11611119757)) (node (lf 7852204069) (lf 909801897895477256) (lf 7852204069) (lf 7852204069)) (node (lf 104576584825608357357961242) (lf 12616957988) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 68727329366109)) (node (node (lf 12416458889) (lf 1335420) (lf 12416458889) (lf 12416458889)) (node (lf 4362575931) (lf 14966669354) (lf 4362575931) (lf 4362575931)) (node (lf 15906676933) (lf 6936777503711955402790) (lf 15906676933) (lf 15906676933)) (lf 3457297)) (node (node (lf 303139) (lf 819747496795750440) (lf 303139) (lf 303139)) (node (lf 11953940565910645915652) (lf 1004413780731969604) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 68727060930661) (lf 127555966140476) (lf 68727060930661) (lf 68727060930661)) (lf 3244363))) (node (node (node (lf 22541129293831) (lf 864780748316999696) (lf 22541129293831) (lf 22541129293831)) (node (lf 59926403915789) (lf 117660629778496) (lf 59926403915789) (lf 59926403915789)) (node (lf 102158438002440724053245970) (lf 8117414143935113560072) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16712130743) (lf 7305793462074738245692) (lf 16712130743) (lf 16712130743))) (node (node (lf 1187857) (lf 963877535123947578) (lf 1187857) (lf 1187857)) (node (lf 101717107859607) (lf 1004400582834143244) (lf 101717107859607) (lf 101717107859607)) (node (lf 68725718556701) (lf 990889780730806308) (lf 68725718556701) (lf 68725718556701)) (lf 115457138689183988937637950)) (node (node (lf 14698373275) (lf 756683910557270032) (lf 14698373275) (lf 14698373275)) (node (lf 4094009373) (lf 14966898758) (lf 4094009373) (lf 4094009373)) (node (lf 16577781959) (lf 9003056034351061729318) (lf 16577781959) (lf 16577781959)) (lf 3309861)) (node (node (lf 88859811120685952419553314) (lf 9150566937645734903848) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 15637995717) (lf 1004423676470984774) (lf 15637995717) (lf 15637995717)) (node (lf 7584210991) (lf 120959835799626) (lf 7584210991) (lf 7584210991)) (lf 3342675)))) (node (node (node (node (lf 155659) (lf 3506535) (lf 155659) (lf 155659)) (node (lf 57727112241161) (lf 94566322176044) (lf 57727112241161) (lf 57727112241161)) (node (lf 15772246155) (lf 115455096979538) (lf 15772246155) (lf 15772246155)) (node (lf 1153054011731837160) (lf 129757942218856) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 5033517067) (lf 1116982328255512604) (lf 5033517067) (lf 5033517067)) (node (lf 131403384971407) (lf 16643981396) (lf 131403384971407) (lf 131403384971407)) (node (lf 64327672045637) (lf 9395896332) (lf 64327672045637) (lf 64327672045637)) (node (lf 136905775554745) (lf 120952453791824) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 1269907) (lf 13825761358) (lf 1269907) (lf 1269907)) (node (lf 12953526455) (lf 122608834625572) (lf 12953526455) (lf 12953526455)) (node (lf 1876163) (lf 1098987168514752548) (lf 1876163) (lf 1876163)) (lf 8658034801)) (node (node (lf 778263) (lf 7084324429206577840156) (lf 778263) (lf 778263)) (node (lf 1564855) (lf 16376389748) (lf 1564855) (lf 1564855)) (node (lf 132506789388457) (lf 107764085456946) (lf 132506789388457) (lf 132506789388457)) (lf 3473719))) (node (node (node (lf 7158066364012550996100) (lf 3277173) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 127555698237576) (lf 131953073193006) (lf 127555698237576) (lf 127555698237576)) (node (lf 129757137682572) (lf 76974940848136) (lf 129757137682572) (lf 129757137682572)) (node (lf 16577880275) (lf 97862441107506) (lf 16577880275) (lf 16577880275))) (node (node (lf 9887580933094851559428) (lf 878301994438541356) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 1089973376620322978) (lf 105012487553032) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 66526426882133) (lf 828753594659684388) (lf 66526426882133) (lf 66526426882133)) (lf 8389615675)) (node (node (lf 1761431) (lf 1080981571400237142) (lf 1761431) (lf 1761431)) (node (lf 103916399648939) (lf 14966636582) (lf 103916399648939) (lf 103916399648939)) (node (lf 7047258181) (lf 97867675353126) (lf 7047258181) (lf 7047258181)) (lf 3211529)) (node (node (lf 1826959) (lf 131951865233436) (lf 1826959) (lf 1826959)) (node (lf 565315) (lf 1062972119954849848) (lf 565315) (lf 565315)) (node (lf 16846266603) (lf 12348751928) (lf 16846266603) (lf 16846266603)) (lf 3195205))) (node (node (node (lf 4765048839) (lf 3359103) (lf 4765048839) (lf 4765048839)) (node (lf 8633859947400709554314) (lf 864793391358541882) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1071978770998050958) (lf 107761266884616) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 16645005554) (lf 9002920936257845018680) (lf 16645005554) (lf 16645005554))) (node (node (lf 5301739535) (lf 107214598209590) (lf 5301739535) (lf 5301739535)) (node (lf 1387172460931514418) (lf 74773166751752) (lf 1387172460931514418) (lf 1387172460931514418)) (node (lf 138003542139083) (lf 655396) (lf 138003542139083) (lf 138003542139083)) (lf 114852675792889672658419804)) (node (node (lf 1946378251) (lf 6198808649475800924176) (lf 1946378251) (lf 1946378251)) (node (lf 4094124077) (lf 1062972119015325738) (lf 4094124077) (lf 4094124077)) (node (lf 7986815079) (lf 8117396146029278461990) (lf 7986815079) (lf 7986815079)) (lf 3490067)) (node (node (lf 1368227) (lf 102265856147496) (lf 1368227) (lf 1368227)) (node (lf 1630279) (lf 122608700555332) (lf 1630279) (lf 1630279)) (node (lf 13429788193594314407980) (lf 115461874925636) (lf 13429788193594314407980) (lf 13429788193594314407980)) (lf 3440975))) (node (node (node (lf 1188972292932182022) (lf 13087408144) (lf 1188972292932182022) (lf 1188972292932182022)) (node (lf 103915460059277) (lf 12885917760) (lf 103915460059277) (lf 103915460059277)) (node (lf 133605092909203) (lf 9002956938666584981512) (lf 133605092909203) (lf 133605092909203)) (node (lf 16577781943) (lf 1098981670956695612) (lf 16577781943) (lf 16577781943))) (node (node (lf 44531361882121) (lf 1080971125435793466) (lf 44531361882121) (lf 44531361882121)) (node (lf 9076653869361651925158) (lf 909804096918732812) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1826911) (lf 101160975794212) (lf 1826911) (lf 1826911)) (lf 2105567)) (node (node (lf 85837127663781805736280076) (lf 102264245534736) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 106115557187757) (lf 1564752) (lf 106115557187757) (lf 106115557187757)) (node (lf 1908841) (lf 108863060230186) (lf 1908841) (lf 1908841)) (lf 3424553)) (node (node (lf 96218610196615) (lf 1116985074887098408) (lf 96218610196615) (lf 96218610196615)) (node (lf 15570878660) (lf 1098987168514752575) (lf 15570878660) (lf 15570878660)) (node (lf 16175194319) (lf 720976) (lf 16175194319) (lf 16175194319)) (lf 3227993)))) (node (node (node (node (lf 1204357) (lf 3342697) (lf 1204357) (lf 1204357)) (node (lf 57728185999369) (lf 8855419034664868462636) (lf 57728185999369) (lf 57728185999369)) (node (lf 15906463941) (lf 1062964968028889170) (lf 15906463941) (lf 15906463941)) (node (lf 140753663541480) (lf 7305739413381651562546) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 11476770955) (lf 878296496611885096) (lf 11476770955) (lf 11476770955)) (node (lf 1071961176664260750) (lf 136353804124246) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 65426915254343) (lf 129751768203276) (lf 65426915254343) (lf 65426915254343)) (node (lf 136905641238713) (lf 9003002015344788996178) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 14161207443) (lf 113262784905294) (lf 14161207443) (lf 14161207443)) (node (lf 16711622839) (lf 122609640030244) (lf 16711622839) (lf 16711622839)) (node (lf 1892547) (lf 134148203872292) (lf 1892547) (lf 1892547)) (lf 17249018049)) (node (node (lf 1319063) (lf 100066027552796) (lf 1319063) (lf 1319063)) (node (lf 11806492703664705601592) (lf 1004411580500721714) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 16712081641) (lf 115460666966066) (lf 16712081641) (lf 16712081641)) (lf 3391803))) (node (node (node (lf 2483134469) (lf 3408249) (lf 2483134469) (lf 2483134469)) (node (lf 90068884532267570048622626) (lf 864791189650931766) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 44535523139655) (lf 846751500763168776) (lf 44535523139655) (lf 44535523139655)) (node (lf 16309182643) (lf 846777890384609336) (lf 16309182643) (lf 16309182643))) (node (node (lf 9731940491) (lf 94568939421740) (lf 9731940491) (lf 9731940491)) (node (lf 4094107699) (lf 1004396184519131144) (lf 4094107699) (lf 4094107699)) (node (lf 189124053770326) (lf 1044926379994693668) (lf 189124053770326) (lf 189124053770326)) (lf 16846315707)) (node (node (lf 14429642887) (lf 1080983770423492698) (lf 14429642887) (lf 14429642887)) (node (lf 138001394393259) (lf 1004411579695415334) (lf 138001394393259) (lf 138001394393259)) (node (lf 7315693605) (lf 11140726822) (lf 7315693605) (lf 7315693605)) (lf 3440907)) (node (node (lf 4362346513) (lf 6862963506918730334248) (lf 4362346513) (lf 4362346513)) (node (lf 1614019) (lf 1004413780195098684) (lf 1614019) (lf 1614019)) (node (lf 16040943787) (lf 134152767569976) (lf 16040943787) (lf 16040943787)) (lf 3342661))) (node (node (node (lf 13355786375) (lf 3473791) (lf 13355786375) (lf 13355786375)) (node (lf 33538124898341) (lf 119859250413626) (lf 33538124898341) (lf 33538124898341)) (node (lf 184725470322766) (lf 115457848393736) (lf 184725470322766) (lf 184725470322766)) (node (lf 2023543) (lf 8707809059874974351416) (lf 2023543) (lf 2023543))) (node (node (lf 11745239183) (lf 1080963977066709046) (lf 11745239183) (lf 11745239183)) (node (lf 31339772796967) (lf 1062924286098661384) (lf 31339772796967) (lf 31339772796967)) (node (lf 8191345281055680184474) (lf 15570108452) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 114852565098911132447113276)) (node (node (lf 10537361555) (lf 8855139796094808195088) (lf 10537361555) (lf 10537361555)) (node (lf 68723570860077) (lf 12819300408) (lf 68723570860077) (lf 68723570860077)) (node (lf 6912794663) (lf 8560136018197622521894) (lf 6912794663) (lf 6912794663)) (lf 3490077)) (node (node (lf 2751766533) (lf 864783495753891880) (lf 2751766533) (lf 2751766533)) (node (lf 12027736550504384708614) (lf 1062972120760156228) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 15906726061) (lf 134153572876356) (lf 15906726061) (lf 15906726061)) (lf 3244369))) (node (node (node (lf 1122439) (lf 756694358065217564) (lf 1122439) (lf 1122439)) (node (lf 103365704237196) (lf 119860592590926) (lf 103365704237196) (lf 103365704237196)) (node (lf 1089988771729391762) (lf 801717702841630732) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 66528440393817) (lf 8707854098070271393852) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 79724190736521) (lf 105564055699520) (lf 79724190736521) (lf 79724190736521)) (node (lf 1515577) (lf 76972190007308) (lf 1515577) (lf 1515577)) (node (lf 1827035) (lf 1098979471933243428) (lf 1827035) (lf 1827035)) (lf 2056415)) (node (node (lf 10805813389) (lf 981863889644453904) (lf 10805813389) (lf 10805813389)) (node (lf 864795044787617948) (lf 1564760) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 13282160193960349040680) (lf 120957688315946) (lf 13282160193960349040680) (lf 13282160193960349040680)) (lf 3391789)) (node (node (lf 127005875364007) (lf 9150404810258172526636) (lf 127005875364007) (lf 127005875364007)) (node (lf 15570878600) (lf 111057050468426) (lf 15570878600) (lf 15570878600)) (node (lf 16040911055) (lf 16375513168) (lf 16040911055) (lf 16040911055)) (lf 3391835)))) (node (node (node (node (lf 1204359) (lf 3342701) (lf 1204359) (lf 1204359)) (node (lf 101716168335497) (lf 1116987273910353964) (lf 101716168335497) (lf 101716168335497)) (node (lf 15906463885) (lf 122610311200856) (lf 15906463885) (lf 15906463885)) (node (lf 7852679251) (lf 8117396152626348228658) (lf 7852679251) (lf 7852679251))) (node (node (lf 11476885643) (lf 981877088682983464) (lf 11476885643) (lf 11476885643)) (node (lf 3959873587) (lf 14630748250) (lf 3959873587) (lf 3959873587)) (node (lf 103367511432038939215151174) (lf 8560117989505461846028) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 1153058410315284664) (lf 9003074085033454960744) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 1286291) (lf 1597524) (lf 1286291) (lf 1286291)) (node (lf 16711622825) (lf 122610311200804) (lf 16711622825) (lf 16711622825)) (node (lf 1925283) (lf 134148203937828) (lf 1925283) (lf 1925283)) (lf 3187075)) (node (node (lf 1269911) (lf 864776895999770652) (lf 1269911) (lf 1269911)) (node (lf 106115557171361) (lf 1099000916571226162) (lf 106115557171361) (lf 106115557171361)) (node (lf 9150666052579048063144) (lf 129754318340146) (lf 9150666052579048063144) (lf 9150666052579048063144)) (lf 3375425))) (node (node (node (lf 1122437) (lf 3539321) (lf 1122437) (lf 1122437)) (node (lf 129204361732267) (lf 1116992771199762486) (lf 129204361732267) (lf 129204361732267)) (node (lf 100949364644900102929465358) (lf 6789149491433807593480) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 68727597867093) (lf 7748515317645549535288) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 9731940485) (lf 1116987276527599660) (lf 9731940485) (lf 9731940485)) (node (lf 7852236851) (lf 860288693024784392) (lf 7852236851) (lf 7852236851)) (node (lf 51133398278171) (lf 846770192460890148) (lf 51133398278171) (lf 51133398278171)) (lf 1130536563082215610)) (node (node (lf 12416376969) (lf 16107462768) (lf 12416376969) (lf 12416376969)) (node (lf 9224227824150620029082) (lf 1044926379995160614) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 15906709733) (lf 127554489745446) (lf 15906709733) (lf 15906709733)) (lf 3326221)) (node (node (lf 1319057) (lf 9150359772062875484200) (lf 1319057) (lf 1319057)) (node (lf 1613893) (lf 1062952873400983612) (lf 1613893) (lf 1613893)) (node (lf 9224444023324234301610) (lf 12617121852) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3260743))) (node (node (node (lf 13355901063) (lf 113260637044803) (lf 13355901063) (lf 13355901063)) (node (lf 59927477723179) (lf 113262583201856) (lf 59927477723179) (lf 59927477723179)) (node (lf 1728595) (lf 129751499767816) (lf 1728595) (lf 1728595)) (node (lf 7986667575) (lf 9003002001051137835064) (lf 7986667575) (lf 7986667575))) (node (node (lf 11745222791) (lf 107214598537270) (lf 11745222791) (lf 11745222791)) (node (lf 93696104730989123407855638) (lf 122604942032908) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1810525) (lf 846774590507466788) (lf 1810525) (lf 1810525)) (lf 1056863)) (node (node (lf 12550627475) (lf 7895963147455695224848) (lf 12550627475) (lf 12550627475)) (node (lf 8389140541) (lf 13154902084) (lf 8389140541) (lf 8389140541)) (node (lf 15638257863) (lf 9002956955159259398182) (lf 15638257863) (lf 15638257863)) (lf 3178789)) (node (node (lf 30239724216359) (lf 92367298920488) (lf 30239724216359) (lf 30239724216359)) (node (lf 15503909063) (lf 1004418178912763974) (lf 15503909063) (lf 15503909063)) (node (lf 1080994218402152620) (lf 129755660517446) (lf 1080994218402152620) (lf 1080994218402152620)) (lf 3162451))) (node (node (node (lf 11342520453) (lf 819744752848519196) (lf 11342520453) (lf 11342520453)) (node (lf 129754989961356) (lf 13825441870) (lf 129754989961356) (lf 129754989961356)) (node (lf 48933972369477) (lf 91268860657676) (lf 48933972369477) (lf 48933972369477)) (node (lf 66528305946681) (lf 990899676335767620) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 79724123619464) (lf 12885450816) (lf 79724123619464) (lf 79724123619464)) (node (lf 35737953558569) (lf 122606686879780) (lf 35737953558569) (lf 35737953558569)) (node (lf 876645) (lf 1044938474622779428) (lf 876645) (lf 876645)) (lf 2023615)) (node (node (lf 14832345229) (lf 119856431841296) (lf 14832345229) (lf 14832345229)) (node (lf 103916332482716) (lf 14967079004) (lf 103916332482716) (lf 103916332482716)) (node (lf 136905372803303) (lf 6936777505910978658346) (lf 136905372803303) (lf 136905372803303)) (lf 3457327)) (node (node (lf 8486322021408760414342) (lf 864785692092792876) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 12175256455500754599946) (lf 1044946171204460618) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 1974385) (lf 134154512400466) (lf 1974385) (lf 1974385)) (lf 3514795))))) (node (node (node (node (node (lf 90117) (lf 3309923) (lf 90117) (lf 90117)) (node (lf 57727112241189) (lf 963864884029325356) (lf 57727112241189) (lf 57727112241189)) (node (lf 13893197963) (lf 14965997648) (lf 13893197963) (lf 13893197963)) (node (lf 13577380161132323209296) (lf 127558113624156) (lf 13577380161132323209296) (lf 13577380161132323209296))) (node (node (lf 1138699) (lf 10940022812) (lf 1138699) (lf 1138699)) (node (lf 11142328850567594819598) (lf 14630469716) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 51133264076869) (lf 103363488743436) (lf 51133264076869) (lf 51133264076869)) (node (lf 113643749955258445145505848) (lf 9002956974950468698186) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 5570453523) (lf 963883583041880142) (lf 5570453523) (lf 5570453523)) (node (lf 8120639529) (lf 105015708942372) (lf 8120639529) (lf 8120639529)) (node (lf 1892581) (lf 1044942872669356068) (lf 1892581) (lf 1892581)) (lf 8658067577)) (node (node (lf 221207) (lf 7084306414808068325404) (lf 221207) (lf 221207)) (node (lf 516143) (lf 15839518828) (lf 516143) (lf 516143)) (node (lf 15638257833) (lf 1098971775352111146) (lf 15638257833) (lf 15638257833)) (lf 3424565))) (node (node (node (lf 1597579) (lf 3482023) (lf 1597579) (lf 1597579)) (node (lf 127555698237606) (lf 11677630510) (lf 127555698237606) (lf 127555698237606)) (node (lf 129757137682628) (lf 1062972122370768988) (lf 129757137682628) (lf 129757137682628)) (node (lf 16846332147) (lf 846774592386596914) (lf 16846332147) (lf 16846332147))) (node (node (lf 15944059559947) (lf 92369916493864) (lf 15944059559947) (lf 15944059559947)) (node (lf 133602945163411) (lf 127556167467103) (lf 133602945163411) (lf 133602945163411)) (node (lf 1108007568553951382) (lf 1098955282677694476) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 8389615731)) (node (node (lf 1237139) (lf 981902379597906006) (lf 1237139) (lf 1237139)) (node (lf 94905178124558541550665770) (lf 1004396186532397094) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1876069) (lf 1099008059235991588) (lf 1876069) (lf 1876069)) (lf 3318163)) (node (node (lf 1564823) (lf 85770229153820) (lf 1564823) (lf 1564823)) (node (lf 1153027620231151776) (lf 105015709204536) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 7315742763) (lf 111063023042616) (lf 7315742763) (lf 7315742763)) (lf 3522881))) (node (node (node (lf 1105927) (lf 3416479) (lf 1105927) (lf 1105927)) (node (lf 129204361715851) (lf 12214829110) (lf 129204361715851) (lf 129204361715851)) (node (lf 131405532684431) (lf 97865662087176) (lf 131405532684431) (lf 131405532684431)) (node (lf 112434676557187077582389332) (lf 9002902921859335503928) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 6346382602072256233604) (lf 13087653934) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 7852236837) (lf 1004413776705437704) (lf 7852236837) (lf 7852236837)) (node (lf 104576584825608357357895706) (lf 13153894436) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 68727329366077)) (node (node (lf 101165808402568) (lf 1597564) (lf 101165808402568) (lf 101165808402568)) (node (lf 35738222026797) (lf 909820589593149482) (lf 35738222026797) (lf 35738222026797)) (node (lf 16443547845) (lf 9002812839971183280166) (lf 16443547845) (lf 16443547845)) (lf 3490065)) (node (node (lf 319523) (lf 100066832859176) (lf 319523) (lf 319523)) (node (lf 11953940565910645915652) (lf 945863680263340100) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 68727060930605) (lf 129754989428796) (lf 68727060930605) (lf 68727060930605)) (lf 3293515))) (node (node (node (lf 1188959098322862084) (lf 927831143100301328) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 59927477723149) (lf 119859653066816) (lf 59927477723149) (lf 59927477723149)) (node (lf 102158438020455122562727954) (lf 8560136001704948105224) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 16577880279) (lf 7748515319844572790844) (lf 16577880279) (lf 16577880279))) (node (node (lf 44531361898509) (lf 981891933633462330) (lf 44531361898509) (lf 44531361898509)) (node (lf 135802102669479) (lf 846753702135431180) (lf 135802102669479) (lf 135802102669479)) (node (lf 1567320846287716436) (lf 1098976173398310948) (lf 1567320846287716436) (lf 1567320846287716436)) (lf 2105595)) (node (node (lf 1286173) (lf 94567664025616) (lf 1286173) (lf 1286173)) (node (lf 8389107757) (lf 13557555274) (lf 8389107757) (lf 8389107757)) (node (lf 16577781927) (lf 101166478721066) (lf 16577781927) (lf 16577781927)) (lf 3326245)) (node (node (lf 88859811084653856798556166) (lf 131952670539816) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 13356277897) (lf 1044943972181205062) (lf 13356277897) (lf 13356277897)) (node (lf 7449731119) (lf 129755928952906) (lf 7449731119) (lf 7449731119)) (lf 3359063)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3178857) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 31338833158153) (lf 117659287601196) (lf 31338833158153) (lf 31338833158153)) (node (lf 129207314800843) (lf 122609640079442) (lf 129207314800843) (lf 129207314800843)) (node (lf 1153054011731837160) (lf 134155988795496) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 80396297311661228071944203) (lf 89620667662364) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 131403384938639) (lf 1015892) (lf 131403384938639) (lf 131403384938639)) (node (lf 1761367) (lf 9395961868) (lf 1761367) (lf 1761367)) (node (lf 136905775456441) (lf 134148203937872) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 1466515) (lf 13826023502) (lf 1466515) (lf 1466515)) (node (lf 136902151184567) (lf 111057050353700) (lf 136902151184567) (lf 136902151184567)) (node (lf 1876131) (lf 1098989367538040868) (lf 1876131) (lf 1876131)) (lf 8658034753)) (node (node (lf 778255) (lf 94568469331996) (lf 778255) (lf 778255)) (node (lf 1564847) (lf 1004403883919212594) (lf 1564847) (lf 1564847)) (node (lf 16712016101) (lf 108863597101106) (lf 16712016101) (lf 16712016101)) (lf 3506487))) (node (node (node (lf 872488965) (lf 3309941) (lf 872488965) (lf 872488965)) (node (lf 1400875) (lf 136351119769646) (lf 1400875) (lf 1400875)) (node (lf 1062970471896088716) (lf 747672307484622856) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 16577880243) (lf 9002956961756329164850) (lf 16577880243) (lf 16577880243))) (node (node (lf 9887652990688889487364) (lf 837764099630121004) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 1089971177395601554) (lf 74773166325768) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 1549304248486510676) (lf 846767993437601828) (lf 1549304248486510676) (lf 1549304248486510676)) (lf 8255332443)) (node (node (lf 12282159251) (lf 117660831416406) (lf 12282159251) (lf 12282159251)) (node (lf 103916399648923) (lf 1004400584578973734) (lf 103916399648923) (lf 103916399648923)) (node (lf 7047258149) (lf 101166210285606) (lf 7047258149) (lf 7047258149)) (lf 3227913)) (node (node (lf 8191210140627507527822) (lf 136349911810076) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 581699) (lf 1098983324787834936) (lf 581699) (lf 581699)) (node (lf 15906726091) (lf 120958627840056) (lf 15906726091) (lf 15906726091)) (lf 3227973))) (node (node (node (lf 9597689991) (lf 3383707) (lf 9597689991) (lf 9597689991)) (node (lf 8633913990596238000266) (lf 12482936890) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 1071978770998018190) (lf 108860778528776) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 136355885498596) (lf 1098979471933440056) (lf 136355885498596) (lf 136355885498596))) (node (node (lf 5301985295) (lf 981884785264377910) (lf 5301985295) (lf 5301985295)) (node (lf 1387172460931465252) (lf 122604674023432) (lf 1387172460931465252) (lf 1387172460931465252)) (node (lf 121510733373595) (lf 14093533220) (lf 121510733373595) (lf 121510733373595)) (lf 114852675792889672658419772)) (node (node (lf 3959660571) (lf 7084252365015470014480) (lf 3959660571) (lf 3959660571)) (node (lf 4094124061) (lf 1099000916034355242) (lf 4094124061) (lf 4094124061)) (node (lf 7047274567) (lf 8560118003799113007142) (lf 7047274567) (lf 7047274567)) (lf 3375389)) (node (node (lf 1400995) (lf 864783493069537320) (lf 1400995) (lf 1400995)) (node (lf 12027736550504854511682) (lf 990899676537126980) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 13429788191944845590572) (lf 13154058308) (lf 13429788191944845590572) (lf 13429788191944845590572)) (lf 3490127))) (node (node (node (lf 1188972292932182020) (lf 1080953530431176720) (lf 1188972292932182020) (lf 1188972292932182020)) (node (lf 130304812884139) (lf 13825114190) (lf 130304812884139) (lf 130304812884139)) (node (lf 133605361344659) (lf 8560280116893024223240) (lf 133605361344659) (lf 133605361344659)) (node (lf 16577650871) (lf 9002956967253887303740) (lf 16577650871) (lf 16577650871))) (node (node (lf 10035389081661512728588) (lf 1116999922454822970) (lf 10035389081661512728588) (lf 10035389081661512728588)) (node (lf 9076653869361651925142) (lf 122604942393356) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 778331) (lf 990893079265738788) (lf 778331) (lf 778331)) (lf 2105535)) (node (node (lf 10537361549) (lf 105562780467216) (lf 10537361549) (lf 10537361549)) (node (lf 106115557187741) (lf 778320) (lf 106115557187741) (lf 106115557187741)) (node (lf 62129454243881) (lf 111062083518506) (lf 62129454243881) (lf 62129454243881)) (lf 3162411)) (node (node (lf 127005338443943) (lf 95669054717996) (lf 127005338443943) (lf 127005338443943)) (node (lf 13289160840) (lf 1099000917913403462) (lf 13289160840) (lf 13289160840)) (node (lf 16175194287) (lf 14764703824) (lf 16175194287) (lf 16175194287)) (lf 3277145)))) (node (node (node (node (lf 1335429) (lf 3178861) (lf 1335429) (lf 1335429)) (node (lf 10920724715757726105608) (lf 131952938975276) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 13624713357) (lf 1062972121699680338) (lf 13624713357) (lf 13624713357)) (node (lf 140753663525096) (lf 828760193340211250) (lf 140753663525096) (lf 140753663525096))) (node (node (lf 13624254603) (lf 837761900606865448) (lf 13624254603) (lf 13624254603)) (node (lf 1071961176664227982) (lf 14362312790) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 48934106488855) (lf 134149814779916) (lf 48934106488855) (lf 48934106488855)) (node (lf 141303956185273) (lf 1098999263142838360) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 12013756563) (lf 688163) (lf 12013756563) (lf 12013756563)) (node (lf 12953526441) (lf 6376063012) (lf 12953526441) (lf 12953526441)) (node (lf 1892515) (lf 115454627168292) (lf 1892515) (lf 1892515)) (lf 17248952513)) (node (node (lf 1319055) (lf 7084387479601361141788) (lf 1319055) (lf 1319055)) (node (lf 96718788228421268288241696) (lf 1004418177570586674) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 136905372803241) (lf 11946098738) (lf 136905372803241) (lf 136905372803241)) (lf 3440955))) (node (node (node (lf 4630618117) (lf 3424633) (lf 4630618117) (lf 4630618117)) (node (lf 90068884532266470469812234) (lf 105565330604086) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 61028331806795) (lf 990866690986508296) (lf 61028331806795) (lf 61028331806795)) (node (lf 9224480056519836713138) (lf 846777890921480248) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 10537246859) (lf 981879287706239020) (lf 10537246859) (lf 10537246859)) (node (lf 3825623077) (lf 12818907144) (lf 3825623077) (lf 3825623077)) (node (lf 189124053770324) (lf 1062940778772611108) (lf 189124053770324) (lf 189124053770324)) (lf 16846250203)) (node (node (lf 14429905047) (lf 1117012567442522202) (lf 14429905047) (lf 14429905047)) (node (lf 138001394393243) (lf 1004413778718703654) (lf 138001394393243) (lf 138001394393243)) (node (lf 7852564549) (lf 115459861659686) (lf 7852564549) (lf 7852564549)) (lf 3178765)) (node (node (lf 1319069) (lf 7084324435803647606824) (lf 1319069) (lf 1319069)) (node (lf 1630403) (lf 122608163618876) (lf 1630403) (lf 1630403)) (node (lf 16846250187) (lf 107764756545596) (lf 16846250187) (lf 16846250187)) (lf 3162439))) (node (node (node (lf 11208351879) (lf 3506559) (lf 11208351879) (lf 11208351879)) (node (lf 24741897609229) (lf 131953878499386) (lf 24741897609229) (lf 24741897609229)) (node (lf 184723389923344) (lf 9127526408) (lf 184723389923344) (lf 184723389923344)) (node (lf 8121147479) (lf 9002956965054864048184) (lf 8121147479) (lf 8121147479))) (node (node (lf 13892722831) (lf 1116992774085738550) (lf 13892722831) (lf 13892722831)) (node (lf 30239992635415) (lf 1062972116733624328) (lf 30239992635415) (lf 30239992635415)) (node (lf 9224371956933029675162) (lf 15838576676) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 114852675792886373586534460)) (node (node (lf 10537361547) (lf 702640715028725776) (lf 10537361547) (lf 10537361547)) (node (lf 68723570860061) (lf 14966784056) (lf 68723570860061) (lf 68723570860061)) (node (lf 108203214782563847118569510) (lf 9002857875967457067046) (lf 108203214782563847118569510) (lf 108203214782563847118569510)) (lf 3522845)) (node (node (lf 6778331173) (lf 113260972589096) (lf 6778331173) (lf 6778331173)) (node (lf 14430101703) (lf 909835982755938374) (lf 14430101703) (lf 14430101703)) (node (lf 16175177957) (lf 13288210502) (lf 16175177957) (lf 16175177957)) (lf 3260753))) (node (node (node (lf 11342520455) (lf 878294296783290396) (lf 11342520455) (lf 11342520455)) (node (lf 129754989961386) (lf 8855419053356566134862) (lf 129754989961386) (lf 129754989961386)) (node (lf 1089990970752647314) (lf 828739301008506892) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 70926621122649) (lf 9003002003250161090620) (lf 70926621122649) (lf 70926621122649))) (node (node (lf 88520417976457) (lf 981890282822516800) (lf 88520417976457) (lf 88520417976457)) (node (lf 4362543159) (lf 122604942458892) (lf 4362543159) (lf 4362543159)) (node (lf 1827031) (lf 103359462211620) (lf 1827031) (lf 1827031)) (lf 2056383)) (node (node (lf 12684894365) (lf 9664364560) (lf 12684894365) (lf 12684894365)) (node (lf 105565801365676) (lf 778328) (lf 105565801365676) (lf 105565801365676)) (node (lf 13282196222757368004648) (lf 127554758180906) (lf 13282196222757368004648) (lf 13282196222757368004648)) (lf 3359023)) (node (node (lf 6715398561535624495238) (lf 7084387488397454164012) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 15570862216) (lf 122609103208522) (lf 15570862216) (lf 15570862216)) (node (lf 16040911023) (lf 14093582418) (lf 16040911023) (lf 16040911023)) (lf 3490139)))) (node (node (node (node (lf 1335431) (lf 3285391) (lf 1335431) (lf 1335431)) (node (lf 128105521160359) (lf 100067235512366) (lf 128105521160359) (lf 128105521160359)) (node (lf 15906611397) (lf 127550328922200) (lf 15906611397) (lf 15906611397)) (node (lf 7852679219) (lf 8560118010396182773810) (lf 7852679219) (lf 7852679219))) (node (node (lf 13624369291) (lf 11275624488) (lf 13624369291) (lf 13624369291)) (node (lf 3691405331) (lf 136355548954736) (lf 3691405331) (lf 3691405331)) (node (lf 135804116164807) (lf 9002839847275296391180) (lf 135804116164807) (lf 135804116164807)) (lf 1121531563521933496)) (node (node (lf 1286277) (lf 131954482479188) (lf 1286277) (lf 1286277)) (node (lf 1116998273120780456) (lf 127550328922148) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 1990851) (lf 1044956066809085988) (lf 1990851) (lf 1990851)) (lf 3219847)) (node (node (lf 1269903) (lf 105563585773596) (lf 1269903) (lf 1269903)) (node (lf 141300197728441) (lf 1004406083345154104) (lf 141300197728441) (lf 141300197728441)) (node (lf 1925227) (lf 134152364916786) (lf 1925227) (lf 1925227)) (lf 3408193))) (node (node (node (lf 13221568645) (lf 3187075) (lf 13221568645) (lf 13221568645)) (node (lf 102815948431499) (lf 117659958689846) (lf 102815948431499) (lf 102815948431499)) (node (lf 100949364644900102929432590) (lf 6936723444023752441864) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 8389599349) (lf 882806687940509752) (lf 8389599349) (lf 8389599349))) (node (node (lf 10537279629) (lf 1116999921515298860) (lf 10537279629) (lf 10537279629)) (node (lf 7852154917) (lf 846751503112175624) (lf 7852154917) (lf 7852154917)) (node (lf 51133398212635) (lf 909820588183601188) (lf 51133398212635) (lf 51133398212635)) (lf 68727732084845)) (node (node (lf 1319049) (lf 16107724912) (lf 1319049) (lf 1319049)) (node (lf 9224227824150619963546) (lf 1062972118746890278) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 16443580645) (lf 129753513033766) (lf 16443580645) (lf 16443580645)) (lf 3375377)) (node (node (lf 1581217) (lf 774711503206318120) (lf 1581217) (lf 1581217)) (node (lf 1459221260487139394) (lf 1062972120223285308) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 1941613) (lf 115461338054716) (lf 1941613) (lf 1941613)) (lf 3293511))) (node (node (node (lf 13356032135) (lf 756694357259911184) (lf 13356032135) (lf 13356032135)) (node (lf 59926403964941) (lf 12885590080) (lf 59926403964941) (lf 59926403964941)) (node (lf 50033618231379) (lf 134149546344456) (lf 50033618231379) (lf 50033618231379)) (node (lf 16712130803) (lf 8707908139066776682552) (lf 16712130803) (lf 16712130803))) (node (node (lf 13892706439) (lf 864793393975787578) (lf 13892706439) (lf 13892706439)) (node (lf 93696104730989123407757334) (lf 1004393985764278284) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 68725718605909) (lf 97861903990820) (lf 68725718605909) (lf 68725718605909)) (lf 1007711)) (node (node (lf 14698111123) (lf 8043537100045640073232) (lf 14698111123) (lf 14698111123)) (node (lf 35738221912093) (lf 13154115652) (lf 35738221912093) (lf 35738221912093)) (node (lf 15638257831) (lf 8560280133385698639910) (lf 15638257831) (lf 15638257831)) (lf 3195173)) (node (node (lf 56628003282983) (lf 117659019165736) (lf 56628003282983) (lf 56628003282983)) (node (lf 14430036103) (lf 108858027212870) (lf 14430036103) (lf 14430036103)) (node (lf 7584211051) (lf 134153707094086) (lf 7584211051) (lf 7584211051)) (lf 3195219))) (node (node (node (lf 11342585993) (lf 878301993364799516) (lf 11342585993) (lf 11342585993)) (node (lf 1433647) (lf 9150666037728258162766) (lf 1433647) (lf 1433647)) (node (lf 64327403610195) (lf 93467883945996) (lf 64327403610195) (lf 64327403610195)) (node (lf 66527500640313) (lf 1098986069003272260) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 87970662170764) (lf 13087801408) (lf 87970662170764) (lf 87970662170764)) (node (lf 66524816023607) (lf 1564708) (lf 66524816023607) (lf 66524816023607)) (node (lf 876647) (lf 1062952873400696868) (lf 876647) (lf 876647)) (lf 1958111)) (node (node (lf 14832607389) (lf 131951059927056) (lf 14832607389) (lf 14832607389)) (node (lf 105565801250972) (lf 15570821224) (lf 105565801250972) (lf 105565801250972)) (node (lf 16175145191) (lf 6936804527508742930474) (lf 16175145191) (lf 16175145191)) (lf 3506479)) (node (node (lf 8486322024707295297670) (lf 105564659515436) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 12175328513094792527882) (lf 1062960569982378058) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 62129856946257) (lf 14764703832) (lf 62129856946257) (lf 62129856946257)) (lf 3162467))))) (node (node (node (node (node (lf 548869) (lf 3342691) (lf 548869) (lf 548869)) (node (lf 31338833174537) (lf 11543412780) (lf 31338833174537) (lf 31338833174537)) (node (lf 15772377291) (lf 122610311200848) (lf 15772377291) (lf 15772377291)) (node (lf 132507192107241) (lf 129757136912476) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 2885787659) (lf 13087506460) (lf 2885787659) (lf 2885787659)) (node (lf 96218744414351) (lf 1117012562409111636) (lf 96218744414351) (lf 96218744414351)) (node (lf 64327672078421) (lf 107761535320076) (lf 64327672078421) (lf 64327672078421)) (node (lf 113643749955257345633878072) (lf 1098989367538155594) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 10109185075051814371347) (lf 981897979403911246) (lf 10109185075051814371347) (lf 10109185075051814371347)) (node (lf 66524816023593) (lf 122608163455012) (lf 66524816023593) (lf 66524816023593)) (node (lf 1925349) (lf 1062957271447273508) (lf 1925349) (lf 1925349)) (lf 8658067569)) (node (node (lf 221199) (lf 92369446043676) (lf 221199) (lf 221199)) (node (lf 1581247) (lf 16376127604) (lf 1581247) (lf 1581247)) (node (lf 136905372803301) (lf 101167015591986) (lf 136905372803301) (lf 136905372803301)) (lf 3359031))) (node (node (node (lf 1335443) (lf 3506545) (lf 1335443) (lf 1335443)) (node (lf 127554691580040) (lf 117659421818926) (lf 127554691580040) (lf 127554691580040)) (node (lf 120959836651660) (lf 1099000919389798492) (lf 120959836651660) (lf 120959836651660)) (node (lf 16443662547) (lf 8117414167024857743410) (lf 16443662547) (lf 16443662547))) (node (node (lf 15944059559941) (lf 107213659013160) (lf 15944059559941) (lf 15944059559941)) (node (lf 133603213598867) (lf 129755190755423) (lf 133603213598867) (lf 133603213598867)) (node (lf 1108007568553853078) (lf 9003056020057410568204) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 8389615723)) (node (node (lf 1237127) (lf 14362632278) (lf 1237127) (lf 1237127)) (node (lf 94905178124558541550665754) (lf 12819152934) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 7315726437) (lf 93469628776486) (lf 7315726437) (lf 7315726437)) (lf 3326211)) (node (node (lf 1826967) (lf 117658213859356) (lf 1826967) (lf 1826967)) (node (lf 1153027620231119008) (lf 122607895248952) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 7181262891) (lf 12348686392) (lf 7181262891) (lf 7181262891)) (lf 3547567))) (node (node (node (lf 2617319431) (lf 3441021) (lf 2617319431) (lf 2617319431)) (node (lf 6862972516324592599178) (lf 864793388674187322) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 1071978770998051014) (lf 101164197019656) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 136355885498596) (lf 909828285704781880) (lf 136355885498596) (lf 136355885498596))) (node (node (lf 1171471) (lf 878304194132918326) (lf 1171471) (lf 1171471)) (node (lf 1387141674337452068) (lf 945830694914506760) (lf 1387141674337452068) (lf 1387141674337452068)) (node (lf 104576584825607806998102042) (lf 13288128548) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (lf 68727329235005)) (node (node (lf 1269787) (lf 136350381604984) (lf 1269787) (lf 1269787)) (node (lf 35738222026781) (lf 1004418177033715754) (lf 35738222026781) (lf 35738222026781)) (node (lf 1892455) (lf 6936804525309719674918) (lf 1892455) (lf 1892455)) (lf 3522833)) (node (node (lf 352291) (lf 9150404808059149271080) (lf 352291) (lf 352291)) (node (lf 1876165) (lf 1004418178778546244) (lf 1876165) (lf 1876165)) (node (lf 13429788193594314408036) (lf 134153036005436) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3359055))) (node (node (node (lf 9740061023700435124228) (lf 981874338628845584) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 11068532865973856059404) (lf 131954281152576) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 133605361377491) (lf 7748515291257270468616) (lf 133605361377491) (lf 133605361377491)) (node (lf 16577880247) (lf 9002893916859104002108) (lf 16577880247) (lf 16577880247))) (node (node (lf 44531361898505) (lf 12483584058) (lf 44531361898505) (lf 44531361898505)) (node (lf 135801968418983) (lf 1004406080392364044) (lf 135801968418983) (lf 135801968418983)) (node (lf 14832853149) (lf 846777889042399268) (lf 14832853149) (lf 14832853149)) (lf 2105591)) (node (node (lf 10478020867438799962124) (lf 95667175669776) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 8389107741) (lf 14966931530) (lf 8389107741) (lf 8389107741)) (node (lf 15503777959) (lf 103365502009386) (lf 15503777959) (lf 15503777959)) (lf 3162407)) (node (node (lf 88859811120682653817520134) (lf 136350717116456) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 15637995657) (lf 1062958370959122502) (lf 15637995657) (lf 15637995657)) (node (lf 16175194347) (lf 134153975529546) (lf 16175194347) (lf 16175194347)) (lf 3178841)))) (node (node (node (node (lf 1106053) (lf 3211625) (lf 1106053) (lf 1106053)) (node (lf 57728185999397) (lf 8855401020266358947884) (lf 57728185999397) (lf 57728185999397)) (node (lf 8634058124478159274122) (lf 1004423677276291154) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 132507124990184) (lf 134156257230956) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 9597722763) (lf 107212853706780) (lf 9597722763) (lf 9597722763)) (node (lf 855780147877691534) (lf 119861129461846) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 48934106587207) (lf 120955675049996) (lf 48934106587207) (lf 48934106587207)) (node (lf 141303956283625) (lf 990907372917162066) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 1728659) (lf 1117005970372755534) (lf 1728659) (lf 1728659)) (node (lf 12416639145) (lf 122609103093796) (lf 12416639145) (lf 12416639145)) (node (lf 1925351) (lf 5906235428) (lf 1925351) (lf 1925351)) (lf 8657969217)) (node (node (lf 86441664369572614215221262) (lf 774704906136551452) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 1581121) (lf 846774592856358962) (lf 1581121) (lf 1581121)) (node (lf 136904835899561) (lf 111062620389426) (lf 136904835899561) (lf 136904835899561)) (lf 3522871))) (node (node (node (lf 2483101701) (lf 3252619) (lf 2483101701) (lf 2483101701)) (node (lf 32438747504683) (lf 11677958190) (lf 32438747504683) (lf 32438747504683)) (node (lf 129757137633420) (lf 9127100424) (lf 129757137633420) (lf 129757137633420)) (node (lf 16846315731) (lf 1098976173398622258) (lf 16846315731) (lf 16846315731))) (node (node (lf 9887652997285959254020) (lf 878304193461829676) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 1089973376418857106) (lf 122604673597448) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 189121973370964) (lf 891803990382395428) (lf 189121973370964) (lf 189121973370964)) (lf 8255135803)) (node (node (lf 14429642899) (lf 14631067738) (lf 14429642899) (lf 14429642899)) (node (lf 138001394393267) (lf 1004403883113906214) (lf 138001394393267) (lf 138001394393267)) (node (lf 7852630117) (lf 103365233573926) (lf 7852630117) (lf 7852630117)) (lf 3293449)) (node (node (lf 2214830097) (lf 10469998620) (lf 2214830097) (lf 2214830097)) (node (lf 614467) (lf 1004410481660166204) (lf 614467) (lf 614467)) (node (lf 15906726059) (lf 127555697705016) (lf 15906726059) (lf 15906726059)) (lf 3260741))) (node (node (node (lf 10134560903) (lf 3408255) (lf 10134560903) (lf 10134560903)) (node (lf 8633913991695749628042) (lf 102262903570490) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 8781650092016033906830) (lf 111059801817096) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16443654372) (lf 945857082723811384) (lf 16443654372) (lf 16443654372))) (node (node (lf 9731956875) (lf 12215148598) (lf 9731956875) (lf 9731956875)) (node (lf 1387172460931514404) (lf 990866691188293640) (lf 1387172460931514404) (lf 1387172460931514404)) (node (lf 138003407855819) (lf 720932) (lf 138003407855819) (lf 138003407855819)) (lf 114852675792889672658288700)) (node (node (lf 6107144219) (lf 702640712344371216) (lf 6107144219) (lf 6107144219)) (node (lf 8389107771) (lf 12819251250) (lf 8389107771) (lf 8389107771)) (node (lf 7047274535) (lf 8707691956389057855526) (lf 7047274535) (lf 7047274535)) (lf 3391773)) (node (node (lf 1466531) (lf 105564391079976) (lf 1466531) (lf 1466531)) (node (lf 12027664488512300269574) (lf 1044942872669577284) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 13429788193594314358828) (lf 120959433146436) (lf 13429788193594314358828) (lf 13429788193594314358828)) (lf 3178833))) (node (node (node (lf 9731907719) (lf 1116982327450206224) (lf 9731907719) (lf 9731907719)) (node (lf 130303739125901) (lf 117661569302606) (lf 130303739125901) (lf 130303739125901)) (node (lf 1089990970954113218) (lf 9003001974662858768392) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 9150697582724241866934) (lf 1098981670956761148) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 10035389081661512728584) (lf 102265521143866) (lf 10035389081661512728584) (lf 10035389081661512728584)) (node (lf 9076653869361651826838) (lf 945832893937762316) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 778327) (lf 1044936275599491108) (lf 778327) (lf 778327)) (lf 2056439)) (node (node (lf 12684861595) (lf 864770301614358544) (lf 12684861595) (lf 12684861595)) (node (lf 103916399599773) (lf 1826896) (lf 103916399599773) (lf 103916399599773)) (node (lf 66528037642281) (lf 11409162282) (lf 66528037642281) (lf 66528037642281)) (lf 3309867)) (node (node (lf 100616656707719) (lf 7084369473998944649260) (lf 100616656707719) (lf 100616656707719)) (node (lf 127556637982856) (lf 122609103142986) (lf 127556637982856) (lf 127556637982856)) (node (lf 16040943823) (lf 15570108496) (lf 16040943823) (lf 16040943823)) (lf 3293529)))) (node (node (node (node (lf 1597573) (lf 3195245) (lf 1597573) (lf 1597573)) (node (lf 10920940896786378440740) (lf 136350985551916) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 15906611403) (lf 1099000918718709842) (lf 15906611403) (lf 15906611403)) (node (lf 1990771) (lf 7748461271151486107698) (lf 1990771) (lf 1990771))) (node (node (lf 11476787339) (lf 878304193193394216) (lf 11476787339) (lf 11476787339)) (node (lf 8781505959233624260750) (lf 131956025983066) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 65426781003847) (lf 6789203536828359393292) (lf 65426781003847) (lf 65426781003847)) (node (lf 1153058410315284712) (lf 1062977062656868440) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 14161240211) (lf 1335380) (lf 14161240211) (lf 14161240211)) (node (lf 136902151184553) (lf 14965997604) (lf 136902151184553) (lf 136902151184553)) (node (lf 1990891) (lf 990907372917112868) (lf 1990891) (lf 1990891)) (lf 141303889133760)) (node (node (lf 1564833) (lf 102265050841116) (lf 1564833) (lf 1564833)) (node (lf 11806492703664705601568) (lf 122607492595762) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 16175145129) (lf 120958225186866) (lf 16175145129) (lf 16175145129)) (lf 3506491))) (node (node (node (lf 4630814725) (lf 3449251) (lf 4630814725) (lf 4630814725)) (node (lf 102816082665643) (lf 9150449851752004452406) (lf 102816082665643) (lf 102816082665643)) (node (lf 61028331806791) (lf 1044909887320260616) (lf 61028331806791) (lf 61028331806791)) (node (lf 2007157) (lf 8117414170323392626744) (lf 2007157) (lf 2007157))) (node (node (lf 11610988683) (lf 11544059948) (lf 11610988683) (lf 11610988683)) (node (lf 7852204083) (lf 14966390792) (lf 7852204083) (lf 7852204083)) (node (lf 1794139) (lf 1098969576328445988) (lf 1794139) (lf 1794139)) (lf 16846250171)) (node (node (lf 1237129) (lf 119857707188314) (lf 1237129) (lf 1237129)) (node (lf 7010609527555859234970) (lf 1004418176765280294) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 7852564517) (lf 11140792358) (lf 7852564517) (lf 7852564517)) (lf 3244301)) (node (node (lf 10805813393) (lf 774711500521963560) (lf 10805813393) (lf 10805813393)) (node (lf 1663171) (lf 1004418178241675324) (lf 1663171) (lf 1663171)) (node (lf 16846250155) (lf 108864268189756) (lf 16846250155) (lf 16846250155)) (lf 3211591))) (node (node (node (lf 13355835527) (lf 3539327) (lf 13355835527) (lf 13355835527)) (node (lf 59926403964965) (lf 136351925076026) (lf 59926403964965) (lf 59926403964965)) (node (lf 1513271052884099088) (lf 120955406614536) (lf 1513271052884099088) (lf 1513271052884099088)) (node (lf 8121147447) (lf 1098979471933505592) (lf 8121147447) (lf 8121147447))) (node (node (lf 11745222795) (lf 1116999922186387510) (lf 11745222795) (lf 11745222795)) (node (lf 65424633258023) (lf 1099000913752653832) (lf 65424633258023) (lf 65424633258023)) (node (lf 9224371956933029609626) (lf 16375513124) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 1056891)) (node (node (lf 12550643867) (lf 6346436645261274316816) (lf 12550643867) (lf 12550643867)) (node (lf 4362575917) (lf 12819333180) (lf 4362575917) (lf 4362575917)) (node (lf 16040927463) (lf 7748515307749944885286) (lf 16040927463) (lf 16040927463)) (lf 3359007)) (node (node (lf 88255274378863047984037892) (lf 11274977320) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 15503843527) (lf 1004413780866187334) (lf 15503843527) (lf 15503843527)) (node (lf 16175177901) (lf 115462009143366) (lf 16175177901) (lf 16175177901)) (lf 3293521))) (node (node (node (lf 9731907717) (lf 774708756574732316) (lf 9731907717) (lf 9731907717)) (node (lf 129753983303820) (lf 131955220676686) (lf 129753983303820) (lf 129753983303820)) (node (lf 8929206034056095482002) (lf 846753699786424332) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 66528306077785) (lf 945863679793578052) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 720655664502898824) (lf 12885426211) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 3825655849) (lf 990868890211549196) (lf 3825655849) (lf 3825655849)) (node (lf 1827023) (lf 103359999082532) (lf 1827023) (lf 1827023)) (lf 2023663)) (node (node (lf 14832378013) (lf 79173159387152) (lf 14832378013) (lf 14832378013)) (node (lf 105565801365660) (lf 1826904) (lf 105565801365660) (lf 105565801365660)) (node (lf 13282196226605860044840) (lf 129753781469226) (lf 13282196226605860044840) (lf 13282196226605860044840)) (lf 3408175)) (node (node (lf 8486322024707362447522) (lf 837764094328520748) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 1663051) (lf 990902975072010314) (lf 1663051) (lf 1663051)) (node (lf 16040714415) (lf 120960372670546) (lf 16040714415) (lf 16040714415)) (lf 3277149)))) (node (node (node (node (lf 1597575) (lf 3375473) (lf 1597575) (lf 1597575)) (node (lf 128104447402121) (lf 102266258800686) (lf 128104447402121) (lf 128104447402121)) (node (lf 14832672909) (lf 129757338239064) (lf 14832672909) (lf 14832672909)) (node (lf 7986896979) (lf 8707691962986127622194) (lf 7986896979) (lf 7986896979))) (node (node (lf 13624500363) (lf 13087604776) (lf 13624500363) (lf 13624500363)) (node (lf 7717969971) (lf 16107143280) (lf 7717969971) (lf 7717969971)) (node (lf 118211661586583) (lf 8117414146134136815628) (lf 118211661586583) (lf 118211661586583)) (lf 1153058410315186360)) (node (node (lf 10470178948) (lf 136352529055828) (lf 10470178948) (lf 10470178948)) (node (lf 1531963) (lf 129749620613156) (lf 1531963) (lf 1531963)) (node (lf 1990819) (lf 1098999263142838308) (lf 1990819) (lf 1990819)) (lf 3260675)) (node (node (lf 1564827) (lf 864776898684125212) (lf 1564827) (lf 1564827)) (node (lf 869299194305118368) (lf 1004411580903374904) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 7449976939) (lf 103366441533496) (lf 7449976939) (lf 7449976939)) (lf 3440961))) (node (node (node (lf 1155205) (lf 3219847) (lf 1155205) (lf 1155205)) (node (lf 129205167038635) (lf 119858981978166) (lf 129205167038635) (lf 129205167038635)) (node (lf 131405532717255) (lf 8117315064743311228936) (lf 131405532717255) (lf 131405532717255)) (node (lf 8121131109) (lf 9002893914660080746552) (lf 8121131109) (lf 8121131109))) (node (node (lf 11611021453) (lf 94568939749420) (lf 11611021453) (lf 11611021453)) (node (lf 4094107685) (lf 1004406080123928584) (lf 4094107685) (lf 4094107685)) (node (lf 67626072694859) (lf 11945787428) (lf 67626072694859) (lf 67626072694859)) (lf 68727732084829)) (node (node (lf 1515681) (lf 16644333688) (lf 1515681) (lf 1515681)) (node (lf 9224227823600260169882) (lf 1099000915765919782) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 15638241477) (lf 134151559610406) (lf 15638241477) (lf 15638241477)) (lf 3408145)) (node (node (lf 12953329809) (lf 95668786282536) (lf 12953329809) (lf 12953329809)) (node (lf 1459212463387459588) (lf 1099000917242314812) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 68727060930667) (lf 12617187388) (lf 68727060930667) (lf 68727060930667)) (lf 3162443))) (node (node (node (lf 7305658333200028598407) (lf 774708755769425936) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 33538124849165) (lf 1116998268757901376) (lf 33538124849165) (lf 33538124849165)) (node (lf 63228026216531) (lf 7231952413996934955016) (lf 63228026216531) (lf 63228026216531)) (node (lf 16712130791) (lf 9003056044246666379320) (lf 16712130791) (lf 16712130791))) (node (node (lf 13892968591) (lf 927843788759089210) (lf 13892968591) (lf 13892968591)) (node (lf 101717107957927) (lf 9396019212) (lf 101717107957927) (lf 101717107957927)) (node (lf 51133398294557) (lf 945853783786012708) (lf 51133398294557) (lf 51133398294557)) (lf 974943)) (node (node (lf 12550627467) (lf 92368640737296) (lf 12550627467) (lf 12550627467)) (node (lf 68723839311917) (lf 14966882372) (lf 68723839311917) (lf 68723839311917)) (node (lf 16040911047) (lf 9003001991155533185062) (lf 16040911047) (lf 16040911047)) (lf 3227941)) (node (node (lf 30239724199943) (lf 9150548923247225389096) (lf 30239724199943) (lf 30239724199943)) (node (lf 127008023109831) (lf 122608834773062) (lf 127008023109831) (lf 127008023109831)) (node (lf 7584211047) (lf 13556645962) (lf 7584211047) (lf 7584211047)) (lf 3277139))) (node (node (node (lf 1187977) (lf 837759151358033948) (lf 1187977) (lf 1187977)) (node (lf 25841409253391) (lf 981902372551442516) (lf 25841409253391) (lf 25841409253391)) (node (lf 51132995625029) (lf 6936741460621285212172) (lf 51132995625029) (lf 51132995625029)) (node (lf 113643749955258445950943288) (lf 8707908145663846449220) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 87970662170760) (lf 1116998271643877440) (lf 87970662170760) (lf 87970662170760)) (node (lf 66524279136297) (lf 1826852) (lf 66524279136297) (lf 66524279136297)) (node (lf 942183) (lf 1098981670956531748) (lf 942183) (lf 942183)) (lf 1958079)) (node (node (lf 121508719730829) (lf 136349106503696) (lf 121508719730829) (lf 121508719730829)) (node (lf 532543) (lf 15570108511) (lf 532543) (lf 532543)) (node (lf 132506789404841) (lf 828755795830571050) (lf 132506789404841) (lf 132506789404841)) (lf 3522863)) (node (node (lf 1384489) (lf 9150449846254446313516) (lf 1384489) (lf 1384489)) (node (lf 12175328519691862294538) (lf 1062972121162809418) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 62129722695761) (lf 15570108504) (lf 62129722695761) (lf 62129722695761)) (lf 3195235))))) (node (node (node (node (node (lf 90119) (lf 3424615) (lf 90119) (lf 90119)) (node (lf 57728185999399) (lf 1116987273641623596) (lf 57728185999399) (lf 57728185999399)) (node (lf 14698504331) (lf 129757338239056) (lf 14698504331) (lf 14698504331)) (node (lf 141303419347177) (lf 134155183489116) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 5033271307) (lf 1080971123422527516) (lf 5033271307) (lf 5033271307)) (node (lf 131403384971431) (lf 16107044948) (lf 131403384971431) (lf 131403384971431)) (node (lf 64327403610181) (lf 108861046964236) (lf 64327403610181) (lf 64327403610181)) (node (lf 136905775554793) (lf 115454627168336) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 1237139) (lf 981897981551394894) (lf 1237139) (lf 1237139)) (node (lf 106115288719529) (lf 122608700391460) (lf 106115288719529) (lf 106115288719529)) (node (lf 1990885) (lf 1098986069003108388) (lf 1990885) (lf 1990885)) (lf 8658067521)) (node (node (lf 778267) (lf 756690507627036700) (lf 778267) (lf 778267)) (node (lf 1564859) (lf 16375513183) (lf 1564859) (lf 1564859)) (node (lf 16175145189) (lf 103366038880306) (lf 16175145189) (lf 16175145189)) (lf 3424567))) (node (node (node (lf 1597587) (lf 3539313) (lf 1597587) (lf 1597587)) (node (lf 1044936279962468488) (lf 119858445107246) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 129755929673868) (lf 1099008066416705644) (lf 129755929673868) (lf 129755929673868)) (node (lf 16443662515) (lf 9002857882564526833714) (lf 16443662515) (lf 16443662515))) (node (node (lf 24740957921293) (lf 819749701120606252) (lf 24740957921293) (lf 24740957921293)) (node (lf 837769598262853778) (lf 1004379691844468744) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 9076798001593970114710) (lf 11140382756) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 8389615707)) (node (node (lf 1499287) (lf 14362894422) (lf 1499287) (lf 1499287)) (node (lf 94905178124558541550600218) (lf 11140849702) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 7852597349) (lf 6936741474914936373286) (lf 7852597349) (lf 7852597349)) (lf 3178761)) (node (node (lf 1564815) (lf 119857237147676) (lf 1564815) (lf 1564815)) (node (lf 1597507) (lf 1044936275599810616) (lf 1597507) (lf 1597507)) (node (lf 16040960235) (lf 115461069619256) (lf 16040960235) (lf 16040960235)) (lf 3178821))) (node (node (node (lf 4764803079) (lf 3539325) (lf 4764803079) (lf 4764803079)) (node (lf 8633913991695816810658) (lf 105565599039546) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 999912930287337614) (lf 103363220307976) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 136355885498596) (lf 8560199078488010473528) (lf 136355885498596) (lf 136355885498596))) (node (node (lf 3154255887) (lf 864791194952532022) (lf 3154255887) (lf 3154255887)) (node (lf 11363716799950966112292) (lf 1004418174752014344) (lf 11363716799950966112292) (lf 11363716799950966112292)) (node (lf 121510733439179) (lf 13556596772) (lf 121510733439179) (lf 121510733439179)) (lf 68726792364093)) (node (node (lf 1946378259) (lf 136352529088632) (lf 1946378259) (lf 1946378259)) (node (lf 68723839311931) (lf 122606955724842) (lf 68723839311931) (lf 68723839311931)) (node (lf 7449944167) (lf 7231952430489609371686) (lf 7449944167) (lf 7449944167)) (lf 3424531)) (node (node (lf 417827) (lf 7084387486198430908456) (lf 417827) (lf 417827)) (node (lf 1613957) (lf 107758515585092) (lf 1613957) (lf 1613957)) (node (lf 13429734148749317144620) (lf 13153992772) (lf 13429734148749317144620) (lf 13429734148749317144620)) (lf 3408207))) (node (node (node (lf 1188972292462395396) (lf 10939924496) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 11068532865973856010252) (lf 136352327729216) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 120410953375891) (lf 8117513223126915891208) (lf 120410953375891) (lf 120410953375891)) (node (lf 16577781975) (lf 990895278289190972) (lf 16577781975) (lf 16577781975))) (node (node (lf 18143082815497) (lf 13087752250) (lf 18143082815497) (lf 18143082815497)) (node (lf 7010591510958326464662) (lf 1004411577950584844) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 14832844956) (lf 101160438923300) (lf 14832844956) (lf 14832844956)) (lf 2105583)) (node (node (lf 10478164998020239958042) (lf 100065222246416) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 68723570745373) (lf 655423) (lf 68723570745373) (lf 68723570745373)) (node (lf 9076870068535266164902) (lf 107763548586026) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3309863)) (node (node (lf 100617059377319) (lf 11275305000) (lf 100617059377319) (lf 100617059377319)) (node (lf 15637979273) (lf 1062972120894373958) (lf 15637979273) (lf 15637979273)) (node (lf 16175194343) (lf 14093533264) (lf 16175194343) (lf 16175194343)) (lf 3211609)))) (node (node (node (node (lf 1138821) (lf 3309929) (lf 1138821) (lf 1138821)) (node (lf 57727112224777) (lf 119858310889516) (lf 57727112224777) (lf 57727112224777)) (node (lf 14832722117) (lf 1044950569250971730) (lf 14832722117) (lf 14832722117)) (node (lf 140753663541484) (lf 6936804531906789441586) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 10403029131) (lf 774711505823563816) (lf 10403029131) (lf 10403029131)) (node (lf 1071961176664260774) (lf 131955757547606) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 48934106587159) (lf 127552744914956) (lf 48934106587159) (lf 48934106587159)) (node (lf 141303956283577) (lf 1098993765584666706) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 12013723795) (lf 113260637421646) (lf 12013723795) (lf 12013723795)) (node (lf 136901614297257) (lf 14965932068) (lf 136901614297257) (lf 136901614297257)) (node (lf 1990887) (lf 129749620490276) (lf 1990887) (lf 1990887)) (lf 17249018097)) (node (node (lf 1319067) (lf 95667980976156) (lf 1319067) (lf 1319067)) (node (lf 11806208975238779568160) (lf 1004406082942500914) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 15638241449) (lf 11946033202) (lf 15638241449) (lf 15638241449)) (lf 3359035))) (node (node (node (lf 4630585349) (lf 3375481) (lf 4630585349) (lf 4630585349)) (node (lf 58827026571307) (lf 102266795671606) (lf 58827026571307) (lf 58827026571307)) (node (lf 1695823) (lf 828737101985251336) (lf 1695823) (lf 1695823)) (node (lf 16846315699) (lf 9003001997752602951730) (lf 16846315699) (lf 16846315699))) (node (node (lf 86321394720907) (lf 864785697394393132) (lf 86321394720907) (lf 86321394720907)) (node (lf 8929061901273685835922) (lf 1004393985495842824) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1549304248486510676) (lf 990883183660941348) (lf 1549304248486510676) (lf 1549304248486510676)) (lf 16846315739)) (node (node (lf 12282159239) (lf 14631329882) (lf 12282159239) (lf 12282159239)) (node (lf 103916399583387) (lf 1004406082137194534) (lf 103916399583387) (lf 103916399583387)) (node (lf 7315693637) (lf 107763280150566) (lf 7315693637) (lf 7315693637)) (lf 3326217)) (node (node (lf 4362346525) (lf 6715389554328785485864) (lf 4362346525) (lf 4362346525)) (node (lf 680003) (lf 1004411581171810364) (lf 680003) (lf 680003)) (node (lf 16040943819) (lf 129754720993336) (lf 16040943819) (lf 16040943819)) (lf 3293509))) (node (node (node (lf 11208302727) (lf 3441023) (lf 11208302727) (lf 11208302727)) (node (lf 1417261) (lf 117660227125306) (lf 1417261) (lf 1417261)) (node (lf 62127843434513) (lf 9127460872) (lf 62127843434513) (lf 62127843434513)) (node (lf 16645005540) (lf 8117513249515194957880) (lf 16645005540) (lf 16645005540))) (node (node (lf 9731956871) (lf 13087719478) (lf 9731956871) (lf 9731956871)) (node (lf 1499191) (lf 1004423672310235144) (lf 1499191) (lf 1499191)) (node (lf 9224371956933029675210) (lf 14764703780) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 114852675792889672121417788)) (node (node (lf 6107389979) (lf 85771570872336) (lf 6107389979) (lf 6107389979)) (node (lf 33539064438813) (lf 14966734898) (lf 33539064438813) (lf 33539064438813)) (node (lf 7986798663) (lf 9002839861568947552294) (lf 7986798663) (lf 7986798663)) (lf 3473693)) (node (node (lf 3020234789) (lf 9150449844055423057960) (lf 3020234789) (lf 3020234789)) (node (lf 12027736546106338197510) (lf 1062957271447494724) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 16175177963) (lf 129755526299716) (lf 16175177963) (lf 16175177963)) (lf 3211601))) (node (node (node (lf 9731907719) (lf 89619862355984) (lf 9731907719) (lf 9731907719)) (node (lf 130304812884109) (lf 8855401038958056620110) (lf 130304812884109) (lf 130304812884109)) (node (lf 981902380672499858) (lf 9395535884) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 2039929) (lf 8560280145480326545468) (lf 2039929) (lf 2039929))) (node (node (lf 10035389081661512712200) (lf 107214866972730) (lf 10035389081661512712200) (lf 10035389081661512712200)) (node (lf 9076653868811560468630) (lf 1004418175020449804) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 778319) (lf 1062950674377408548) (lf 778319) (lf 778319)) (lf 2056431)) (node (node (lf 14832345243) (lf 927820693713305616) (lf 14832345243) (lf 14832345243)) (node (lf 106115557073053) (lf 14966997074) (lf 106115557073053) (lf 106115557073053)) (node (lf 13282196226605860044900) (lf 11409227818) (lf 13282196226605860044900) (lf 13282196226605860044900)) (lf 3326251)) (node (node (lf 100617059360903) (lf 100067101294636) (lf 100617059360903) (lf 100617059360903)) (node (lf 127556637982856) (lf 1004418179181199434) (lf 127556637982856) (lf 127556637982856)) (node (lf 16040943791) (lf 15838576720) (lf 16040943791) (lf 16040943791)) (lf 3359067)))) (node (node (node (node (lf 1138823) (lf 3244397) (lf 1138823) (lf 1138823)) (node (lf 10920940896786378424328) (lf 11543740460) (lf 10920940896786378424328) (lf 10920940896786378424328)) (node (lf 14832722061) (lf 120952655151192) (lf 14832722061) (lf 14832722061)) (node (lf 8255348851) (lf 828760193877082162) (lf 8255348851) (lf 8255348851))) (node (node (lf 13624270987) (lf 864783498371137576) (lf 13624270987) (lf 13624270987)) (node (lf 1466419) (lf 136354072559706) (lf 1466419) (lf 1466419)) (node (lf 65426781003799) (lf 828739303156154380) (lf 65426781003799) (lf 65426781003799)) (node (lf 9445854497302812360888) (lf 1099008059235991640) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 14161436819) (lf 688195) (lf 14161436819) (lf 14161436819)) (node (lf 16711688377) (lf 120952655151140) (lf 16711688377) (lf 16711688377)) (node (lf 1925315) (lf 1098993765584617508) (lf 1925315) (lf 1925315)) (lf 3162371)) (node (node (lf 1826977) (lf 837755300919853084) (lf 1826977) (lf 1826977)) (node (lf 11806492703664705568800) (lf 1062972119552196658) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 16712016041) (lf 127555295051826) (lf 16712016041) (lf 16712016041)) (lf 3350935))) (node (node (node (lf 9463472261) (lf 3506553) (lf 9463472261) (lf 9463472261)) (node (lf 96218878664843) (lf 12214501430) (lf 96218878664843) (lf 96218878664843)) (node (lf 61028197556295) (lf 91268592222216) (lf 61028197556295) (lf 61028197556295)) (node (lf 8389566579) (lf 9002857885863061717048) (lf 8389566579) (lf 8389566579))) (node (node (lf 86321394720901) (lf 13087637548) (lf 86321394720901) (lf 86321394720901)) (node (lf 4094058533) (lf 1004400582565707784) (lf 4094058533) (lf 4094058533)) (node (lf 51133398278219) (lf 11408850980) (lf 51133398278219) (lf 51133398278219)) (lf 16846119099)) (node (node (lf 1515671) (lf 119859854671962) (lf 1515671) (lf 1515671)) (node (lf 9224227824150620029098) (lf 122606687289382) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 6778560549) (lf 120957419880486) (lf 6778560549) (lf 6778560549)) (lf 3293453)) (node (node (lf 12953329821) (lf 94569274638376) (lf 12953329821) (lf 12953329821)) (node (lf 1728707) (lf 122608163684412) (lf 1728707) (lf 1728707)) (node (lf 15772246187) (lf 111063291478076) (lf 15772246187) (lf 15772246187)) (lf 3227975))) (node (node (node (lf 11208417415) (lf 89619861889040) (lf 11208417415) (lf 11208417415)) (node (lf 33538124898317) (lf 12483264570) (lf 33538124898317) (lf 33538124898317)) (node (lf 184725470322704) (lf 127552476479496) (lf 184725470322704) (lf 184725470322704)) (node (lf 7986896951) (lf 8560280143281303289912) (lf 7986896951) (lf 7986896951))) (node (node (lf 13892706443) (lf 100066497888310) (lf 13892706443) (lf 13892706443)) (node (lf 65424633159703) (lf 76972189581324) (lf 65424633159703) (lf 65424633159703)) (node (lf 9224371956382669815962) (lf 828760191729549348) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 1056887)) (node (node (lf 14698127515) (lf 756683907872915472) (lf 14698127515) (lf 14698127515)) (node (lf 4362575901) (lf 14966816828) (lf 4362575901) (lf 4362575901)) (node (lf 16577798375) (lf 8117513239619590307878) (lf 16577798375) (lf 16577798375)) (lf 3490079)) (node (node (lf 1368103) (lf 1116985074618368040) (lf 1368103) (lf 1368103)) (node (lf 13893165191) (lf 122608834707526) (lf 13893165191) (lf 13893165191)) (node (lf 15906676909) (lf 13288276038) (lf 15906676909) (lf 15906676909)) (lf 3342673))) (node (node (node (lf 1122437) (lf 878296495806578716) (lf 1122437) (lf 1122437)) (node (lf 1062952877763674252) (lf 136353267253326) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 51133264076883) (lf 1098955282677268492) (lf 51133264076883) (lf 51133264076883)) (node (lf 66528306077753) (lf 9002956971651933814852) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 720655664502898824) (lf 12886237248) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 8120639543) (lf 1099000914021089292) (lf 8120639543) (lf 8120639543)) (node (lf 843877) (lf 990895278289027108) (lf 843877) (lf 843877)) (lf 2023647)) (node (node (lf 12684861581) (lf 117657408552976) (lf 12684861581) (lf 12684861581)) (node (lf 864795044787617948) (lf 14764728412) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 13282196226605860028456) (lf 134151828045866) (lf 13282196226605860028456) (lf 13282196226605860028456)) (lf 3440943)) (node (node (lf 8486285992611741450374) (lf 837764097012875308) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 12175328519692063694914) (lf 1004423676739420234) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 8855513644349823500462) (lf 129756465823826) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3318163)))) (node (node (node (node (lf 1204363) (lf 3408241) (lf 1204363) (lf 1204363)) (node (lf 128105521160329) (lf 105564793733166) (lf 128105521160329) (lf 128105521160329)) (node (lf 15906414733) (lf 134155384815704) (lf 15906414733) (lf 15906414733)) (node (lf 7718199347) (lf 9002839868166017318962) (lf 7718199347) (lf 7718199347))) (node (node (lf 7453250302387237781643) (lf 1116985077504344104) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 102816619585683) (lf 16644014200) (lf 102816619585683) (lf 102816619585683)) (node (lf 1108007568553951430) (lf 8707709956493916209164) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 1153058410180968632)) (node (node (lf 1237015) (lf 10939760724) (lf 1237015) (lf 1237015)) (node (lf 32439015923739) (lf 129757338239012) (lf 32439015923739) (lf 32439015923739)) (node (lf 1597603) (lf 1062977062656868388) (lf 1597603) (lf 1597603)) (lf 3285391)) (node (node (lf 1826971) (lf 113260167282716) (lf 1826971) (lf 1826971)) (node (lf 1153027620231151800) (lf 122607895183416) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 8255283307) (lf 107764488110136) (lf 8255283307) (lf 8255283307)) (lf 3473729))) (node (node (node (lf 13221601413) (lf 3375485) (lf 13221601413) (lf 13221601413)) (node (lf 129204227498123) (lf 131953610063926) (lf 129204227498123) (lf 129204227498123)) (node (lf 113813078204559) (lf 8560036922513145774088) (lf 113813078204559) (lf 113813078204559)) (node (lf 8121131093) (lf 8560181064089500958776) (lf 8121131093) (lf 8121131093))) (node (node (lf 11610988677) (lf 107213927448620) (lf 11610988677) (lf 11610988677)) (node (lf 7852236857) (lf 1004411577682149384) (lf 7852236857) (lf 7852236857)) (node (lf 104575551798932480008470554) (lf 12348489764) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (lf 70926889558109)) (node (node (lf 1515657) (lf 16644595832) (lf 1515657) (lf 1515657)) (node (lf 1548349) (lf 12819185706) (lf 1548349) (lf 1548349)) (node (lf 16443613413) (lf 6789203551122010554406) (lf 16443613413) (lf 16443613413)) (lf 3440913)) (node (node (lf 1335331) (lf 7084369471799921393704) (lf 1335331) (lf 1335331)) (node (lf 1459221259480481796) (lf 891820484734795844) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 62129722712109) (lf 120958896275516) (lf 62129722712109) (lf 62129722712109)) (lf 3195211))) (node (node (node (lf 1122313) (lf 819744752043212816) (lf 1122313) (lf 1122313)) (node (lf 59927477723173) (lf 105561438453824) (lf 59927477723173) (lf 59927477723173)) (node (lf 102158438020456222141603906) (lf 8560117987306438590472) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 16712130775) (lf 9003074058645175894072) (lf 16712130775) (lf 16712130775))) (node (node (lf 7600842263877932630150) (lf 927848738104918074) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 135802102669491) (lf 14966423564) (lf 135802102669491) (lf 135802102669491)) (node (lf 68725718605853) (lf 97862440861732) (lf 68725718605853) (lf 68725718605853)) (lf 909407)) (node (node (lf 14698111115) (lf 9150341744470226436112) (lf 14698111115) (lf 14698111115)) (node (lf 68723839311901) (lf 13289119814) (lf 68723839311901) (lf 68723839311901)) (node (lf 16040911015) (lf 8707908129171172032550) (lf 16040911015) (lf 16040911015)) (lf 3260709)) (node (node (lf 56628540203047) (lf 119858042454056) (lf 56628540203047) (lf 56628540203047)) (node (lf 8486466157489704943750) (lf 990900776048754758) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7584211023) (lf 13556711498) (lf 7584211023) (lf 7584211023)) (lf 3293523))) (node (node (node (lf 11342585993) (lf 864780749122306076) (lf 11342585993) (lf 11342585993)) (node (lf 61026049810471) (lf 14362001492) (lf 61026049810471) (lf 61026049810471)) (node (lf 64327672045651) (lf 97865930522636) (lf 64327672045651) (lf 64327672045651)) (node (lf 113643749955258445950812216) (lf 9003074065242245660740) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 87970662154376) (lf 105564056027200) (lf 87970662154376) (lf 87970662154376)) (node (lf 4362543145) (lf 105015306240036) (lf 4362543145) (lf 4362543145)) (node (lf 942187) (lf 945863679390810148) (lf 942187) (lf 942187)) (lf 9445859000902036996286)) (node (node (lf 8117414157133615939724) (lf 9664692240) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 516155) (lf 15571083368) (lf 516155) (lf 516155)) (node (lf 16712016103) (lf 8707709972986590625834) (lf 16712016103) (lf 16712016103)) (lf 3375413)) (node (node (lf 31338833174565) (lf 864785694777147436) (lf 31338833174565) (lf 31338833174565)) (node (lf 14698537163) (lf 1099000918181838922) (lf 14698537163) (lf 14698537163)) (node (lf 13577380161132323242088) (lf 15838576728) (lf 13577380161132323242088) (lf 13577380161132323242088)) (lf 3228003))))))
set_option maxRecDepth 524288 in
private def p27594 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xe24175464f81aa193a4e7c387139d0abe0e682ae8553073415442ad839a0ab2126c1cb04990f7e1d983de88e70edc239449f89e6127a250c4f309410e7e1c2839e87430e141d0439d870a0e7226bc4f109ad134e27884d289a313c426844d589e213527d1c3b31f513e361888fa29f130edc7c44f6f83963dba28fc51f1f193b7e2798ede9e1f07347874ee587123b922e6c1c90b993f1e29d86469f8b17ac3084fc381fa3f0602981f6852307cc0fc855f05213efe75981f90ab60fba7dec10d1d963d7479a4fbb8a7616647dcc50f0c8d1da641a87688f0f20d43c34fb78bd6182a7dac0d11f6706e407e4fb1836e0e8a7d7c1bb07453eb60298fa703ed1a7e027869e9f571bfc14581aa9f53016c2b283de9f4f036406a802887830ea41e04fa58a2200740fb4fa38712198409382ea88e30edc2384fa18716034476c4f9f82523e4a3a9c7a50ea51ab60a786ad08b613027cec4a914c13e6e25489da9f33179c2f285209f2f0e2409382e6906720d44194f958ab61662238c63108e13e4e279866707b212927c8c4f31d663e2c33384a488e3045c23844bf829a116c25f4f8f876a16dc2904f8d8a2200740fc4339870e0ce23b7c7970edd344e08684729a033e1c7c54cff99fe11f423b8d0099ff344c2418cfe96332c64588847716293e2e02781f89f1313c4279846c9f0f158c2af86fe9f0b08d419b4f8384c631ba7c0c3b7021a11c27bfc3b708e13df62a580471ef715cc0338f79901e1cb63fb872c9eef06e40a14f759bb637942188df09d9b07242ad81f48ee73b343b94f73818e0a0a19dc38706753dc60aa817e9edf16dc04e824a9edb1c0c31d86cc85270e2c1494f6b870a06dc1ce4f6998f6320c12c8c909ecf14a42b94f65851e17ce2f985ef0a410ef61d483bc9ec7071404282329ec331140748c809ebf1bb4371869c9ebb04a42514f5b870e188c313833c9eb300cc1e14f57870e188c31383369eab07140448232878714bc1e147af8fee1eba7a9c18f0332050a7a8c1cd024a043c0fc850f05553d3e29f86469e9b143428786b89d6715947594f4b8bc20e0c0638280903f2104421881e9e93034407d4f478bc2170c30043938e0e0e4a7a2c1bd07453d0e1d4852f077d3d060428ef89e7f0ecc27a84f307bd03fe34586930dfd03e607f819301f139fe79f85350a6239fa79fcd050a5a341a79eccc3040234ba23ac11708e90b661c082d89e7700bc1df80631e731ca43d44f37805e0efa79ac3b300aa03741ef4f3385ba3aca798c02902560a8c1754f2f8f323cb642587728e9b210c3a64f2b83763ca609481429e4f180c792cecd0f893c8e0de8f2181a203f278fccc91a62080462741f7839207da759c1c91d650e961c283a49e3b14ec34885989e370534261444989ea03742244f19807a3b2c0144f17824e06ec18481429e2b1ab40a783249e270e1c35a85e50dfd3c4627883870d6e1bfa787c631022e0aaa786c6210a4219743254ef58a023bd42e54f0b8aa201241e84f0984023c1e0ea80651e0b1d6c394c83d0e513c0e2f5860e9e03042c77fc03d02ee047234fc05b07dd1a6e34f86e50d351d7640b875c9dfb083c0ea4efb8d82172a77cc02b01d202aa77bc5011deb204c41d87fa9de717f42d085c69de3168c12d85c69ddf030c0b5817103553bb619781aa9dd70efc2e58ee98f56205e41688169dcf0aec72a4ee58cd604cc17547bd8f7a20ec3ac4ee3827604d40d54ee18c5e1adc1564edf8cd604cc25146878d0e1a3437f4edd8bd2183a76dc19303220a4c37a82ec9db317ac1494ed78122030a2e6c55b04360b8402b81f88b93173427c85c89dab04f4309c1370355183630686e70c253b4e27d85709d97042408381aa8ecb15cc7658764889317d42244ec787160a42713c1cd1c4d001600280031d8d3b4627a84488f771fdc3dd4ecf8dc2180c4248ecd909620723d9c83b0f791c6638c87b29d9720ec4054cbb8b46168465d476b90761daa406c7b50f7d1f7609481aa8e3f1c7c3ee471b8e362032764c57309fa190a3dac71b0f693b1e2d083fa9d8b172c3de883b10251f0e3828602851b0e2c14647238e461f0a761c83b0ec93b062a685729d7f043408e4ebd8c8612b4341474190461d0275dc12d026200a2095c12f025600a275cc125024600a21d1c38507453ade06380ec9d6b183c29c86109d67016c0fc4a3589e20ffc22449cf86d606dc1d1439586fa0e524e2c10b0555193e37586e7046e0a42324c64f0a0e19224dfc9bf06020bcc17f89c4937f26fc51a82f5139d26fe17b8303137d3ac663d82611ae93abe6378cd304b632da756c1c9050a0912755c261192527e64fc8349148938c67188477090638e2718ce3b08fa3932713c10b0c4e0aaa710c191033205fa67ec1b3024e050a672c193033605fa0eac1c103a933660e4850f054207ea66bccd719b23392679ce3119e60ac415e8cda99e738841598cf299b3336467e82b31c4d335e66b82bf05620af46714e379c6e0afc15e8cd49d531bac37181550671336615a82c119b1387e66082bb1b0d33966728cd79c3e0ae41618cd69c3f33c415b8e1e9c6f32fc1618db099cb339470782bb1c6d3a9e6e185fd1b813a966cc85fd1b2d38c67098ce7056e38c2751c05300ae06aa750ca9709522a3274fc03d02393a76131825918f53a6e12c825f196d) (ReplayFast.packedGroup 6 0x42063a98168a0ff1d443ca507d8f221dd283dc03d1dad41e601e80c2a0ef08dc763507582523cea839c29705d51d5e0cd84d48e471c6c3ab4439887610e42a5872307f941c60f3829303420bb2815c369205541be11a8fcb81ba3f2a836c0ab20d71ce43d850698e361ea282cd0590441419e1e9844aa0830e1c820404d80720134014506587a61112831c19b01f941861eb8446a0bf3acc1f8505d8a0a416e28a864aa0b303f411480cf0afa07ec29086651d91415e1e983e8a0ab0e540b487510f41414e06480eaa05b37bc12f8cc8a05740b411a83a3031e064c81550518dde3ff2827c1ef053e00a2826c7131e8905460a881530051412e0ac81aa8f8f1fc43e35049903a180240cc7391031411e1168d64a08b198c37f50438bc610e2820c6b1067240fe31586fea07b06dc81dc713074540e62f18280a06f06dc7b850358ae61d1e38d875a8e471c8c3a350338d6a0cea818c35f0e0e0e52817c0c701d540b611a86e30dce0cec0cd8ffca0573ff4377833a8fbb13cc3ee50298e0e4092813c7130c2140961ca86cf2047206c3cd502182360464014500f8bd6403a7f4c1571fd1407e1fa8438a03b075c11245ef851a0a4c2f7824aa0371d8c3d850199e5a1cea80bc2390b71405609582eca027032c21d50118d6e135a807c5950c2140360dd83130749051e0a38166a0171754306500980f603d60dc80f4a00f049c1755005818e400e1ca8fd701d53ffe3588ffea003033c07e4fff82b20a9419e4ffb8bc23fea7fec2351d8d3fee7ed88270c01211e2ca860c8ea71d4c4234ff9824e0bb27fbc07d1f653fd602781f69fe7091c1228f6f0b9e02cc2144ff18ab607da7f7cfd707293fb60ab84d49fd7177c21c44c3829a137c35384c29fd30ffc26a4fe78806027a7f2c3ff08910c9e35488430bc208b440e8f2d0f1e0c9c14040fb817603ea7f1c3ff1fc3058435b84d49fbf0f4c2258fdd8dea12927edc1af1fb31c341ca4fd78e861e827eac0d11d8d3f4e0688fcc9fa3208430148278f46209a193c185064d3f3e0a686a708b613023e2c7c50e753f362f58ec69f9717d47634fc98bc60a0a7dfcc531892121c62d474581da1d143014fbd8e3e1eb27d6c6a70981207e40f86ce9f5706840a14fa9841233423b7c76f0e913e460db83a4809b012c02681aa9f0b1c843a34f838a7216627b9c1bb07493d960c688029ea303ac30087458e8a209a7a3c5391f293d062f486089e770f4c2524f37819203b2798ccc30a66335278dc5eb051d3c2608b863105593bee006801902393bbe1c58fbc9dd70e2c7d54edb807a3bba764c3891e613ade1d48eea9a03149c764429183920a4242ac1c91f7d214e1c58f6490a30724680484f87523cea426c02d1e11212e0e48fac909307247c844bf89d612fa421c7051e8d21062968efa8d5b13ac356483d84be3e0a41dc3831ee520d61c58f84905b049c7a8439386fa0e4a1e1c3a9078520a61d48f369047096c7a047f98e26183a3fbc4eb1e351fce0ca8eda872f0df41cb428187060a02118c1c5046108ce0e282328f4b06c475b43cb87560f2a1e8c3ab07a10b6e1c082da83cb070c0f241e1838607820f1c1c303c50a0e1c1828287f70eb41fd432386fe0c8a1c8c37d07210e3e1be838e877f0ea41df43bb87520eea230c3af08c10f361d583cc879f0eac1e7445f875e117a261c4eb098510e627784388f471e943d1478d8f4a1e323bec7a50ef91d163d28744831b1fe40c641058ff204123a8c7f90ea11f2e3fc87ca8f2f1fe43f947438ff21d0a005c79700151d8e3cb87628e731e5c39c472f8f2e1cba390c7f70e411fb63fb87ec8fab1fdc3ea47378fee1cda3efc7f70fbd208641188208ef3208c3bc4553906a154a392c8350e491e0e41a87829037210c42047f190861fc23c8c8430f211e0642187808ee3210c3b847ff90961ffa398c84b0e611fbe42587ee8fc7212c3f147c590961f123c7c84b0f1d1e1642587849013206c41447f590361fd23f5c81b0fd51f4641687d08f8320b43e04735905a1cd23f3c83d0fcd1f3e41e87ce8eab20ec3aa471790761c5a3ecc83b0fb11b8642886e0900f21543704805909a1b82401c8530dc1200642786e08fff21243704553900e154a3fec8090aa5140640085008ff71ffc28047578ffa14023aac7fb0a011d2640285008e8f200c280418d8eae0632398c755031904163a481048e4b1d1c082408b8e62022a005c72500151c86390800a8e3b1c7400547178e2e002a192c37f06490c9e1bf8326898b13ac26244c189d6130224cc4ed093110ee277843a87f30eb41fc43fd875a0ff21fbc3ad07ed118e1d784629f1707247c54f5d89e63d727c7c1cb1f1d344e1db8d129e6715947994f558b4a3d527a4c1bd1e9111d631884749dc307347704f1586fe3c52785c3ab1e153b661c58ed8851f0e2c147429587160a52226c4f5089909160e582448493072c12442478396091a267c4f1099d10361da840c938b07344e2444789ea111a222c4f50889112e27a844a85d30e2417442ed87120bb2177c38905dd11b61db846c867b0e1c19e4337870e0cda19ac387066907e60e481f883eb07240fa41fb839207ea125c1cb04953ab604a8eac854f073415342ab839a0aaa237c3b708dd07ce0e481f2894f13cc25344a589e61292251c4f309450b9e1c482e685d7)) (q (ReplayFast.packedGroup 6 0x2a439a4acf8b5a176239ac0a1084902a67c484f309ea2b0c0548c19181a301439a8acf07c62f84246843114d92b3e60280a1035213cc0cb84f101ee2b3c074897908b625da39acc05014206a4279819714fe12345f083e301ee472456740a99f1202845bf81a9032e13d48eb8c01015229ac2188bd907c603dc8e48ac68153300404380a1035213cc0cb84f523b210c45ec8fa307c62cd407b8ac7008a082401580e900ca474c39584dd0e6a02a28ecc4f109ea29c426d8a78a3af13c427a84b717aa11dc60191d901d2475c56551d9980602840d4819709e213d48e980f723af0f8c5ee843114e12f5625b84f115052b0e05081a909e6065c5f78bf317ee2fb423b8a7f091a2f541f180f723922b0a8eac4e11531474e2788978a2df12dc8b751d182160ab28e7ce27172d473616e8e26a307189c8c151cb88ba1d528e4c0e912e5471e0248551079d1c7638f871ca38b1f048c0513580a23cfa3a4d1350e91470e09f83f29083096c4204eb78a5e3ada8e0c4f109ea46fe04e85b7081946f608591bb8c4e0ab28dcc017018546de404864288eb13cc2788474a36b0ca41b851b3840243ba8d8c6270c9940e60659038a35f1f9c3d451ad8df61ba430551ab8e1a177c0d8844f1fa20e5a8d4c1a909e6065c27a8a6d151e113c4bb807d01ed469e022884ea34b1c341c84fd19fa21e7a8d1d0230d99468627984f1233d3e263128f88a33f04342374475876e11d28cec17b09cd466e5738fa315b5466635b81610675409638386a72049465e0dd8317074946560e48222a3271c3c34e5191861a0bb28c7c67b040e15ca66cc2dd19b20aaa8c6c55b22f925be218896ea3170ca47b7512586520b741534ef79dee44928c4c6750955461e3a381d4a30b055c26b518386520ab28c0c0870b420fea8abc54b22ad45fe2d1825b1ec545f616e81f8a15f1534857517b8a9615ca8bcc2dd0555434633590d0a2ef0f7c02883f29d8b021c2d08ec507f545d62638d12a1bb00d486e5173a06245c63988798a0ab06bc82a516f8206187c231516d8a7e19328b5c537006a0efa2e5c5a30b9545a629f911490731e8c41c51679ece203c3d783baa2cb1c2c1cb516386be27da8b0c5bb04e5457e2d185c6a2870e1c1c4909a975709840ea48418b462102592cbab169a450c592515d8eba171a8abc04722b945360328f790ae144b6396914497572bec8ab8b25225a0acc15d83f122ae2c9437583890df20e2c027914d03f62eac281850f0d3a192a8aec431079d456e2a58570901b20341fd5159834606540a1515787122c941c58ecd043a065410d81a3028545563128520a2a73ce41e05151805e0f0479c8064a23344640ea476f8b4a1dbc7aa51298ed608ca881c38707120e2c123912904891dce88187731075453e3128f80a29b0864883514ba26e0efa8a4c66f0c9144261c483852211451e15d8b4ca28b011c0335143870e0e241c5914185520a9c287913f803207ea89ec091049944ee04280aaa27316dc04e824ca26f1ec489ac72f00cd1c8e3918572a26716941fd47b98e3e1ee2782cf0503a944c629386751ef944be27780cb031944b61c4838b2257159402d81faa253143400b81faa247021c89151278a960f2a892c5fd0b8d448e3b087370159448631286448efb1df4403511f870e0e2c889511d810a02b288dc6251f8d44663b087af077d445e0bc8e9ea22b1894326511381220912888c0810285443e30f810308c14426884831aa21b1894689510b87ca1292884c6eb0df21a52883c3890716441602781f2a2071784300510186fe1aa43ff50ff8e1a400e0d89002a03700d41dd901b03a943f60e581c9051d43ee23484a6a1f31c4c806503f8c5e40fa83bc0291f4e41da821c0cb208543de37286f50c1543d604b808d084d43ce05d81b502fd43c60dd839ca1df011401780671e720ef2876c1610d6e134a03ac0cd019e00a2036c07500da00a27ebcfd7072d43ae0a586a9064943a633482eea1cf0dbc1d150e58cb2048416d50db862a436a871c7870f2543863c88804a1bf082c66850dd8a6e0f0286dc71107494366669820d1c11435e6228dad041e32fa78cc09103963c6286acc8f04c2334274ccc8104c232fa72fce5f1cb619e474c4e5f8cea19ec72f50d3999a37fc1308c8aa1a304cc253467f8ca619fa088c115022206aa867c17f1ee2054c12550cd870e05540d550cb82aa0cea864c6e30d621ad475a8520a18f02ec07c4a77953625f42278a76a18b17d406e844aa187094c6164fe781ae3f9a860ccc11906094c6b2508d8242423285fc0910b5a092285ec0c104f142ee313864aa17306c47a5870d1e5a1e641cb50b7814e31ba85ac14d09ba059a824c7ff209142ce0908659031a1e2c16c41ef81b207bc14950b1806e030a857c04503c9423e2fa908ea15b0a340d082eea15716d412550a98c823832367c6a70d9d41fe83f8166a14f0aec62d50a58dda19943358f8109a5428e3768ee105d54286060836d1ee1427e17386650559427614c8f14a137042c15350998266129284bc12909491e3616c878d100d42567d38292a1270edc1da84d0a1230a646c3508f81ba0a4a846c65905b1422e2248f6f1f954226203815f09a93d4638281ad0b86029c7a85087824219647b247c58f8a03b2842c4d52107066c7685071860e0e9437286e720e1) (ReplayFast.packedGroup 6 0x2c941008ab295873e1c75181f8957f40fc1564ab189da2a42540c299059129f62f685208877032422785df087529ce048824a94df1c448cb49e1836e0e82450c569114227840548af293c322847c4856913c21c8c4508569091a02a455a91ad23522baa4f0c0a915dd22864f08f890e46107453984130df61ba427984f50ad2107c30488a1180a30345fb8c230bfa10c42468a6e91431bec37485690c1213d453e8ad315022fbc4508c00950313cc2468477096e2a042fe8bec94fb29f437d86e90ad218242788c13180217f454a4a7d89e613c4246847714f929ce4f0841d08263e2439184f109ea15a45f98c19181612dc20f91ad183a300c2fe843114e52abe246910e950b05dc048826920f1278639183c90ad20fa2450c5fd086229d2426c4f309ea2a123a4c10b02391c8e5b084f509e63e8c59446f182ee41e223ac54d0a9611d43a486f113c21c8c09f86148de315142a6854b08ea1d2489a86f115621852378d135155d11d655f85450a9a152c4268b311e7e006423a89e10ad202a40f18ac3056e1bc2426c54b09e613d47d18b608e470acc561447580be06940cb81430a96153427b8569015211d40f18ac302162134016872317d6389c16e8b3111421d840ea825f0de122862a2872d11411c8e2b48ac30a9a152c161872293c313cc27a89e0957f083c5614ab18a9615342b480a903c62b0c15982bd17223c045d74aaf96620864027917c93c32e447d18b2a91433cfc02180668e9313cc27a8abf1f462aba391c10b0152078c5b086f189e613d47d18eff165d185627984f5173a3e8c596447583c22ad45bf854d0a962b0c5f5847505762caa23acb7f0a9613cc27a8fa305762e420f1c4f309ea466a0f0c0a916fe13cc27a81e10a9a152c8cd8b7f03c2153455a854b17d62bf408581e31dfe1bc40cf833b21360b745c541e396fe15342a58beb0b5a1d24136809104960ca45c541e196fe2bf455a80a903c22bdc3918b3d040610645ff8475182a0ebc29581c1027e2b54016804500ce1c9c3948ec30eb6078c85781d504f60b3c12789c5217e18545ea8b4a8e4710645ff8475182a0ebc5bf852b0382075c16e874917d627145a5850f0c2a1694450875515aa1c9c107802d2289078657e8ab503c20b744e2850f0e46228610c8f8a8e470b7484d84f509e63e8c08586f1033e1c8c19d8eff01522dfc55388a115cd1c8e16e909b09ea13cc7d180a916fe0ca43a48ae70e462286107802d22622bca3a4c2dd138a14541368b83217d078657e8ab501522dfc37486f7027e1a5456d8b8f045e07842d690bf012209ec125832917161c8c016804500ce078c76187268e470b0c55e422f8406083c55741e188322dfc29581c108ea078459a8b3316462cdc1d786190b4a1c8a0f0c419027e2dfc29581c108ea078433a8b4717e6302c56583ad0b4a186401680450e91078609f847516fe13cc278857310163b0c56f82cf061a42bc0f089b913ba27844508ab1158e08bc8e54adf82161bc40cf909b1dfe0cea56dc52b15b62bcc55382030cea2b7a5c7c26f05862d5a5c5c2c3165d2e0e048824b065200f408581cd0dd2065c37b82dd138a0e8c28d802903d21a5418d4ac389e613d45614ab5956a2bf25b2c09104912b7e01680451ef52ad60548b6515be13cc27a83e907e63e8c8bb8b83156a04fc5b64ab58a1a14fc37d86e904de2ad25c1c1a50dee389c09f82ec96db2db415982bd171d2db65cd82b717152d96054841f15bd15be405856e96931c647854b41984e30943638bbc96770aac19e4ad397fa12dc6094ab58c221762054c0a915f9283626f8a82908341a47b346438d82190a3d7c3a9091221047748f588f03007c08e445d8f020b32054c0a916fe2ad45a0845d109a1ebc8d08c12909b13cc27a854d0a962cea3d7d1c1169200c43d78ad323a6083c77e87610e5a01940748c068f5f13c427a852b23822d245068719006221340ea87610eb61cdc3d7871b22760efc2b88bd107c6301c5f3844f079629c4508c45b14d52136106884c941b47045a480310a561d640ea8efd041a2b4c426c13f17511c76022884c88bb2d0405491c1156a2d245bf80a10df61ba430582750e3a070429585a309e613d45068b611f462ca42a6845c941b168c2a5845d96da0ebc27984f10bfa3bdc506845d14212d763d8873922752d0605491c116812d26130825316912ad605491c1156a094c5a04ab580622dfc2958b5d0f620efc55a4b5d89e202a427a85ab081a007c041800f00621ce4056816302392ad6054841116b902a60548afd23be00c45bf852b16ca2e0c1308ab5010e476255acbab1dfa083455a813f16a5477e8e48b5705862e2415b8735169d40d681a81d4a3bb10c48e351db8862204c3d99180a3b313c43b08737015a058c2734efd8a563bf28ebc52b03a9474e27984f5008e011459dcbe71f462cea8e4c17b09e2139a5f0c5ad04952f562d28754958715342a58a8595f23e8c58447358c4e45b2391c6750e4502a60548b790e6a2b0c5ea91a10dd21bdc278869517c2472425b84771509472660a848515112f862788c1f181611fc5f04bd596f202a439a8ac3234213c45ea8c1f182a11dc8e44bd596fe19d4605847f17a92b0e8d08ac28e3b46845b74103875a45bc081871ca39312dc5414beb89e613d459e8fa317d52f8625b8a848153))) (q (q (ReplayFast.packedGroup 6 0x14dc73e528b8abe07da61cc20318713cc679885350a6e374224ec49d09ad4a26023884ea50f1cbc03152858bfa31627d4cd6f04aa37fa61dcfa918ae30ec6164fa9a50a3ea46535285841e080469c4cf998ae08346164c638f4e1ecc1fe4c3b841e080c61b4c3199f2318c6188203187533e69428cf9041232aa942c201041e3542941cc59185a0954620528198a634d41008ccca4ff37bc12a8d6ca4fb35cc6e0825119a148be143922ea4f73ae40a14c6988f2121c6344f39905200bc79c52798a5e39fa7e8ccc904c232226bace01199a0b046d44cfb9aea33ea74dcd6704aa330a6b4ccc504aa35a26bace9b1aea09446694d7f84ae3a746ba4cfb9aca370c12a8cc0993f1c347e88fda88df327c6bf825319f50446088846ea4ef14dc89a52758e1a0e5a939cdcb249a3332938c70d0c0137f66d48dfd0cee38022ffc70d0bfd49be38685ff24db209c7ec44998ca61262935c3b307620fba934c3b307620faa260c6a7029a137c2605267821a18ca80ec081203949961ba8278a4c706640d0809f1d710b6637e86fb0b62093491d80950355060e16c81830649498613a832904f1497e0408220a4bb0a841ba525b8baa48da92cc1cb04e125b61b2896ca4af3c2486841e58092079292ac59520153e4e7c98520a48b1c2c922525386ca295a33fc8390cfd49460408224a49f0cec8e8524d8a6e4462925c63b0c7e25d24a9c35906ae254a924c41f07d53c167828066a48f0f5c02e51f18dde1bd48f852458e0629a28ecc6fd0df6043c8ec523b813248ea921c99b148e0d4c53452418aba0f7a91fc627055548f606984469e0f00b4783523b8b62093291ccaeb1d911b5e3f986d6a41b0d041ab8359132d06460c8920ca46f072c13a5235817a03e2919c27706720932918c10b246201d284cc52f213148c628d82aaa4531bf437786fb0dce48a2910c33d06e9023e047808d03553bb637e86fb244247cc776432b82260cac153522f8b620922916c46b09a548ae04c81aaa4533e1c0fd5227810216541145063831e418a7ccc027004a3ffc7cc5225826618c4177522383960734479917711b548862d882468bdf005c06c85eea43f0dec19c50ad839607240e690aca43b0d5c85a521b83b2439290cc7cb0f41485e0859116a42b072411052138a1e14542fb52118c8e335a907c2eb05d204bc0fb4fcf866e3f3c19c520d834203f23a9c4e10ea5482e2d385d8a41307240e682e8a40f16c45b25205907e1b323f8c7f1100941fe2aa8598a0e32f9c1a9814b20fd29f62f88a7c93130d944c447f3876e0ecc24f4631839a0edc3188520860f0c1c83881e70fe522de45a88b70a41480e37386f502521a5431284a2a4030a8419c51ff8396072483b46d79d761292342c2970c651a0634286d70d0147f618681faa3f7055c23951f9810208a28f6c58700fa47b48fbc54107e547d603e80f893b318fc31d89d8a3c712948f1849ea3e7025412451f189ae066425351ef8d4e05343a9c6cd0ea6059a191c6a9064547b62c3860c9f873fd47e151eb803e006406f51e98ba618328f3c13305dd432603e90c8a3cb1d5439351e3825a11ca8f0c47109ad477e0cc82eea2b71354267815b1efd42fe02390bf22b5476608981aaa3a70f141f651cb82660bb288cc03522310e4e0d7835f072546e63f8879aa103053484086ce8f7b1ef41fe51ad862e19228d4cfa31e6a0a328cdc05703f1465e78482eea323054c0ae8378a2ef058419e513b80b607da79ccf3900d543ee02b90faa26b011484c513182c2055c1bc512f85320b62163c635058d344600691b899b7344415a8cda9d8b18ec76250dfa1be27c417989fca20f1d9c3dd8f0aa1f70b840fc50eb805e3ada1e8c71907a1439e197824aa1bf0bdc18089eca193034c7d950bf9ef2019274bc1bd0749282633b8e96940f282431d8a06a167007c06150af81760dea5ffc1e717fd426601780651e7220a283bc0d10519413e1ac89baa0630a1c2fb49f7a0620d641a089f6a06327cc1a689fea03703440da80fc8207021c0814a198c8218fc50c5005821e0aaa7fdc54d0ae13fa64e88367130526064dd898106be26ca7e7c0990491071e14382468207071c081476f875a1dba7bdd0fd20ed3d6627690b29e7f1bbc8644f2f839a413a764c51b1d912d863318b60959706c456546438a5a190a77ec033077d3bde29b901a8ee717843b94ef38e1a3fea193c351064d309e0d8900490a3441c4284c25890e2e2a595c55516552eae0188baa984714947794c1d870644ba60cc4dd1f9d12fe26e84be981b1c4c1d24aeb825e2baa603c35b1fb530160168efc980708248574bff824e46425fbc5e908952fb633190fa97cf0d4c8754bd5835e40c25e8c4e51fd12ef613690be90fb2ef443e88ed068a222a43ec34706be21f25dec8db11fe0d4c43f4baf839a072c5d4c373173b0dec5cdc15506792e3e2948828971714cc1e04b8382f604725b0c51d0a363aec01483db09492d2e765811c968f100c06b8446967b19ac84c4b378aaa155c37f4b35836e439a16cc65505b12cce048808d1d8d2cc6306841f01f12cbe0ab84d2965b1bd437786331f3116be2d7840c9657169c29c852096531bf437a84f302621294591c05503552bae0f682ec95cf017c86b8adf8422437a56dcde915a7314c0748c8a95970e3c797883a958f) (ReplayFast.packedGroup 6 0x121457a8bf500c21efc3da87cf224e114c5ef80e907c62b320c5cb8709de062c3f287e90e321ecc3e8912708a62b7403080e917a60f8c56045bf8b5614822b8c7d10f6d15be074845289ff13bc27584ed151a0f4c53844fd841e17f427784510f9e1f5440a880f0aee15c431d84fb0b890fde27783f708a212b63e787be87f313bc2768a6d156217a438786088787449c5ed418b89da4622045c54b224e19d438c856e80170f145ad8b870116002a0c4c4ef258104168b583bb09122c5a045c52316e6020e27684870cea0eec8d784aa80c313bc27592c280172e1c28383f916fa14e455287a7095a1ecc0058ad115560fdc01a83c3158245d4562400b8f521f3c3d387b309de2e041fb845308a203a40058ad7082e2c2a005c0e10f4e1ecc1fb8523005e2c74283800b00c2446412782550b7d002e27687a70e3213bc1e681c101c21ecc1fb8523005e2c743d687eb10121ec439783a90a0e061c0c4818b01060b040338201001613f430d8b7701161c5c08284ff049e16fe5748aa3012602445a1400b85761ddc0c586df05061e4c276871909de0f3416181c10f660fdc2918b1d0ed60ea436d818703120c942df84ff020a002c04585a3046113fe36f86dd106e1ff427f45bf83821b7c36e81870312062c12a85bf01161d5438b81050ff9020e070883309da1c6427783cd03821ecc1fb8523005e2c7439783a90a0e1b7c36e818703120b0403382010aa613fc12785bf0eaa186c392800b01062a8c574caed22ea2ba2551c17920f113fe0e087b307ee148c58e83a90a0e13fc3aa85bd15461b7436c84ed1d7913fe27f8b1a96ef07043d383a90b4609543aa8b1b8c6e3ada552c52310522b4455580351e8512b625684870912305a256c7ad0fea2e042718b7687f32e1c29183f90f4e45ac1dd848716250fe63ec83f909024b1a1fcc3f90f660fdc283852315460eec25687ac9547121c2448aa2895b1fd43f584ed095a138c551cc17181245d45f844e389d6138a1fcc523163600d458e916b0f4e1ecc38c8aa30a7230445f28aa50a16142427784eb09d200e4086802901060fe49648bfa97cb13bc276804300a20f345f24aa3963645ac3d3871909de13b4551804300a20f345f14aa38a4600d458e8c0f021a00e4551916b0f4e1ecc285850909de13ac274802901060fe45fc92c98136025c7714b1d89024b2258dcb1d16354b261e08fbd258f13ac276861908bd2c7629c8b1ca58b024c01443c389d613b42408619258a0f0a271c6c109c54b167de845e87ef13bc27585a107ed449e27784ed224d4b0e04383f8a58317f422852bf821a00a27c9c3b1078a3e4a395c72b0fa2114a95ec5a107f90196015806492630f8449852bba2723b422c2c5850af21482751cea303f54ad633384a4a1570cc485549218bd63b6495a828e923b2474490863f128d2476320863b123918b600b80d503f23b62314c62d0c521bfa95cc6630dfe18b425352b78d223f1a95ac0d504954ace2ad81f888af115c958c7d10f554abe31186210dfd4ab634886488cff06c4385867f072d4aae0d68367014e05a2364c6a709b61b22954c1b1254f0d741ca52a58b2218227e4c70f1e052e960658fc897472e945d181aaa547178c0ec883aa543197432d85208c03177c22786009faf06c47eb4e4d9c9a39542408e3a8e8b06c4064870d0bbe113c3a2529f86223fe294ec3d31e760684225529b8b22464a7ebcfd701d94a663308bfea52f0f4c8624267839e099a235c65f094901ae23584d680d301ac00080689a97380470384831ba135266a48d4b041a081c65352958b561032949c5610dfd275e4ec89d6a52303a4649528f823604641c58fa70356054c81049e9a1fa00a47d3804f0525275e4eb864113d10a560e48294a51b06c461f5279861a33f2522c34d06b22912938c1b10729416e26d845b1d211df627783830bc61df414149f98a7e416c2ec49f593f20d541a089f49fdf14544e240ef9fde03ba921c5030a1a17626a4cdad1a9232fa912c5a90bb1465e0998b3d1dbe395c8cb4277814209da753cea71b71472e37786e30c1d44ee09382ee914322845bf51338e1e18424e3c5390a1a16a407f85989307260c4e88353138d40c69069242a0272a5454e84df135135ce4ef89e709be2612647cc8f04a635ca77ec52f1df932a62d88ca89f0b14dc9464eb18b7649e2757c5e32025071e2d881c6984b00bc6124bab8a622eaa74ec66b2395395e2b2913a97db04b45f64d4b9a7207fc6684d49840634aa5aec03316ba0efa657c207041a32ba63ecd4f040633c263acd491cae080c675446f9bfa19e433d8e0a84c7098c2374c6b9d5e31ac7588253192124c6207923c92531da43ce491b925224c422d891a84c73a741318c7504aa31f2131c26104c532c69128ede995b0f4c59e4b4996921e9a61bccc91bda080c6984c33986630dc10782011ab5157e2af81f49953157c8184c6b9d5e09547584c5f98be3822131c25b04c632e262fcc59041e334a61fcfd9104e49c261ec089226530ce61e8c33040631aa61cc0491f0930de68d8209195d30d6022804719590bf618282fd13d930be1058c36985732a461c8c351856081c6174c39987208340ff8c3e987330e462f4ca999520844102820b196132a66a58ca9041233b26a5c20f0402352a946c52f0a52347a73ec52b0a62)) (q (ReplayFast.packedGroup 6 0x19a56bc1f91d9a014c7634ad18a861932566c661253d2b26254868281df06c41ad80a701dd2b1618990f095830d147ed4abb82960d4c0b44ab189be420227ec71109f92aae92b8ee4954b141428a864c9547131c8864aa18f421f2c22785df0192407c064844f0f421e7c3a1882101d6180405085bb08512a0645092ae94eb13cc8224a4f836a03ea51dc44f187d0f760db83dc946b0ce4358864c93c300e495f49318e0e053426f90548f8b03243e2843a906f1c4c1cf47fda4863e0a3fac7131d2d1fce2af8ecd0c211f9e281850f0c991f6e1a681808fab091404a922a8fa7076406385e11076406407647d183fe080462247bf985e34aa3dac30b0cc21a722c6c5810b1a14823c2c425252a10b23bfc7f3094606ac08680748eaf05ec13c47258a1a14142cc46dd8a2214242cc46db8a26142c2cc429583960a5236ccedf1d651ace59e8e571d391ab618083590c760b22342c53122ba2eaa2e2c039169605bc77145bf9032447227fc1c31871118e83688288817186423141838a56083c602874722f5060617b82990d5218ec0c0877f150106063c2878f0305022e26d86ac801713b4277808b14da102c32f800b030212763128f5c893700e408e418183021934005440b8c92002a0afc15f0f7d0fe601b92c487bb0dbc81d4181801614fc5c0800b0a761274045800b0a7e14ec277860d14e9022e04583cb07ba022c37386e300160ffc8a7818087bb0f7427584ed1519062e8118394830311143598ed08117002c1fc808b0c4a06041e984a68303060427583ff1505022e1fc800b0116150c29d905681170fe427f818b030213a448a808a83170edc1da83b30315022e53e808b0e4a0624290840b1da2069c24d86fe89ff06042758a8288830ffc84243f989da29fc0c0c00b229206020c3c161078611c427f418187ba002c31a86db030e060436c84ed07f22694220833f0ea62a4a271c37507fe0f0a220c4ed07ba0fe44d28ab109d62a3400584e909c62a848a785bf1f1a110408581b902763a7c4bb8abb01d22b8a2dfc4eb09da2a3451d8e27171a0a64527856f82c213fe35b8338888319847c681270c4e47440b083c31e2211040d544fd862e0e7a271c36515250fe61ee84ed001613ac5468ab11526055c27184fd0c9a0fe41ac8a61062e278227ec4ed0c4e188c7c683391476293c1a682991719138e1ee800b067e0fe4326862309da0f742758bd115190fe600584ed0a8614fc29d83f9151e12745e78bb9229e05ec608847d184112762fe8b7c87bb12741ee81a1001613ac497892d07a617142a1853b07d1126e376849b0d65127624e83ff20c912761ee81a10dea110c25243dd80160f74833849d0c4a12ae1e986de893b1bd41e991e288a70ed42b743f7876a14fc2df43dd946a1bbc1ee819907fe127422343dd8dea3cea1e5c6e70dca4a72045c50f0a260f7439240618b221842005c4ff00c22e1c276808b0796114c36e800b07ee0f4c23884ab0c7e2a42255c3d30eae11242cb8e570b2e13b451289db1f1a28ec0ec8b2687ef022c5c384ff0796114c3ab84ed088a111c37a81a11e76138a005cb8709fe0f2c2298757011613f45c384ff0796114c3ab808b07ee136400584ed07660f4c1ea892503121acc8c289a50d0a2a4a229c08b09da12ac229468589da24940c083c31da2293c37a8a7d0d0a41c2229c453011613b43e84453811613fc00584ed076e1ed404584ed09550f2e04584ff001613b422983cb09560ec427687b594fe119448a8724879713b4045806108a62e1c1e587b507c21f4636f8a7e8f6b13b41f884ab87a629fa1e5c4ef09da0f8c1f390c518362f8c60792c70fb61ed43f383cb1e1612ac2a28b390cf23fd410c8ba688a701845c384530faa0f9c3e84453801613fc04587d307fe0ec42768041021a1fd422983d307ae2494014818921111fd6086804109ca04723f4c3d320ea1bd422247d5970e13fc04583ff00c213b41fb841d0faa1fd423d8c0f0fd22b123fac08b00c213b460d8ac90fd30f8449880e90dbe25da3eacaed08f62bc23e9c08b09fe0f542f883ff08891f4660d847b181d1efe0ad80288eaf1d5c243848508f62f2c2638bc28eaf2f1c24084891812131c60b408b89de2e1c0458a6a8dbb1b7460d472594fa1114225840b03424ad429046b3833610fc26b44ff89de13ac27686b3151a29c427f86df8942127c0d086f508951b762438bcc8d67002c27584ef14e213fc2768a8d125a0edc5a385c51d760f1c01c83ea8b8b4ad479d86f50cc611142b7c4010a41129e22284470dea068425344fd888a111c377819b09ad138e3208a9288a7111422386ef0ead0fde26784d10dde420a1e1c1612021062e8f8844483131abc3598520820b17a4768408b8c8229e2041c5570cc61482030cb8700c2020c2fe84ef020a0fdc0c5808b0786449c0c487b687872efc2078bd2831717f427784510f9a1f4c38c87f5224e138c2428bda8117149c60b808b17bd06263e88450820b2e1c03085fd020a13bc22887d30fd619d427684b0820b2e1c0308083178e149c1f18ac909fa2c4a041c5fd0a4e06241fb80830f9e1ea47a1803315e22fc420b810480c32dcc0308b870a4e020c5ad406183162e0420f841115e22fc403087bf0f6a1f3c2298ac907c60f0a229c4ef0add062e5c0841f083610445c384ef0316) (ReplayFast.packedGroup 6 0xacc7168e851cf60ab48b5831d06521e9c1d18d828a3f146c01383b1076a15ac71d82ad22d60c7419487a70ed6147a2b5cee71c2d147e7228f551af9145e66685170fee49a473682c1027e38ca00ac027002a047228bcccd057a0b0c934851b0a12193409f8e5487bb009c00a8b82873f1c441cf43a38ed63d52183c2bb1c010a6e37686e30d3107962a881e4836b02242d28c6283030ecc1da8cf082cf052c1a986a90ea503ee05e82708047059c07d88fb0a36009c011902b055a034400e85110e9606040fc907705261b9c7a282691e910606068900d158a402437382691fa9008e011807b1e45008e0c08fd501a20a4c01181bd003a14440fc83090e960ca41ce41818dce17ac806818114de1b720c0c3b107660fa2011c1bd0046145c1bc824b171a0e8a07dc167036a034407d416791f61ae40b38181060e221414d83dd20560dbc59a87110a3e2b14452451f927e1f6c562889487bb0a6c0db851b059e009c15583dd1122436c45f88bb0fb622b427fc36b19610f76284851b0a2e176449d864d02f206dc1ee88a521b620f448e817b1b890f762e190a912310a6e00e82cf0a2207f40fc829b039e39f45dc8b350e221b741d3c13f18750a6e0bc85090a36193414d8b350e22247466a429b8a36142432684e5003a0b3c28881fd03f2009c1558517074e0ec41d983b5076e17641ee8d7f0dba24745df8d231a2e342c6848ce31a42341c63b8cb51236168414e829b0ad600cc04384fe87bb05ec27e4307859e0c1c1ee90f910e50f7638985eb0a2e06dc1ee89cf181a248428f821b0c210c1e389801d0a2e14440fe81f9157622120c0c16711f61ae44348181060e0c244674307836e142428b8c0d1772176428d80270046145c7b5817d06d6092c1568c6b0e9622a20c0c44d0a36009c440887b03760c1c1848c0d10e6221c227818120560ab43a54181910e2234284851710ee17640e785c31a1d059e47d86b91cf240ac434844d02ce032448888df14de06043ed890c82cf39e4815886909b2059c0c0c1ad0a36009c53782ad03021d2c46a88d9118a1c0c35483530ea623223a5c1bb0612049c5f282ea8303009c1da83b7028a05340a588e3118a135c18481272145059e22681812056007428883b5076e0b3c1c08167028a05340a588e311de237c26b8a6f0d421b8c37788eb201a3ebc1b287030caa3db417b863b03f2211441f828f10661ffc135867d0bbe15a47db88e883030ecc1db84ed09de34144814167a05606b45378167023e04843a5892b14de0d4c0c0893e8e970ecc1db84a111c1059e1c08731031a1d2c3c587951d2e23bc1b281669d2f3af44a382f7225d24ae6bf892a9cf339e473ec51b0a12145c28888b69cf3058c0118015018621a473e8e79113939f673e8713201d39f60b18023002a030c284851707620ed42ec8426987f233c868892695770f744e789208d731ae443447418e263eba35cc8fb0d721d023a7c7db119d1ae655d874f19da06dc28d801d0046145c2888c3f0bd61c4c4e783a504961ae449090fb1d8e07e40cd81a91cf930fe3a78abb036e00742848517076214441da85d9187e07e4215817706120e7261fc74f036e008c28b8e97074a0e74373836b187d3a5e3a785090a2e176455d83b1076a3a5c0bb842a9d2f0ec41d98fb10e2204fc36e83ee987f092c1474abb957606dc189817707392aee676844d00460ec43c2474f86de2b140608b350dce06dc1b7839d003a14446728293061207e23a0c8fb089a008c00a8c3f0142030c81588851d6e1d3c3a089428fef146c284864c8e831fdc3a0474f9d2e09a47544741835a1d0455d88e68e8306b43a7874120a6242a75ec29917cd3ade1d883b50846175449d844f12153aa61da83b72126133c0cd86ef1d8d3a5e1da83b72126133c0c786e307453a5668e8ce1056a33aa6cacd951c0e0aec6674e8d992631fc15d8c6e9cfb0b8c7754e79814e073c63747f7910a137c49747c79fd61f1c3fb4e3d8e1e4a923a9c6410ea538e62cb926a9aff0ecc1db8d0582521282226c5f507660ed406e844c9a070ec41db8e8d1cf212047494cf18bd21112676c157212532c67548fb0987f0ec41da842498730b0c66f4c198d4e306438186390fde4812617ceb3211d30860d990cc983706ec38983090749133637f84cd08e5305e958845488e718a42394333a2620ccc7a64c1186123e5a607c09b081930261d983d922aa2c6a2d4c5a70b521bfa5fdc3d90cd632c25fcc2c1057a39b25fac5d70ba214825f8c28520962f825f2c6e507492f8e2f985210b5a3b1a5efc6e30c652f6e26384e697a7169c2d68fd497a3112436c4bcfa1560e6c37f4bcd95e2045e08b8ede9797020472b4bc78c4a11ca5e1c6f50dce1a725dfce7d1f0a34142928d0297730dbc7b54a0994123a523dac7110f69294e3ed8a52974f06cc9474b8d8dce3f525c3ce3908f638f25c0c5b5067111a61d983d9025a128c234852096fb33b433a8cf096ef115c1dd4b738c4a0fda5adc279012209ca5a1c6e50dea184259cc5e924812c9e6f88de9090e371a069c0d302092c760948b1b8cbe128a58bc5ad04da29ca589c70f0b223f12585c12723352bd619f8d7f1ed120f641e8cd304ba3242578c66b23cd2bb635a833c95d30d3414c909d21c64232571c54d231d2b760228adc8db31b647d14add840a)))) (q (q (q (ReplayFast.packedGroup 6 0x3ee01080fb02c621f44a088f7116a23945ea879b10362f9c3548707073e09dc365439f83920a6431d88cd159a24f2190c0bd23e903ee07d88a31182235c0e681cb066a055444580c503b2008447f81c906ae34b207dc1cd03960cd40aa802101f60c841ac887e86430d9407d42778396458207dc021018a09dc07d81d90642223a13bc1cd03960cd40aa83370d42230428d88c7114e232c43c81af09be09da07dc1c9195607346a081cb066a055419b86a11182146c01080fb06420bd415d8d451aa60c6c34886d2864307340e5833502aa146c44b889910e21c1c0d788e684ef24c413b902881f722bc44788b310ea0be426f82bb0fed00860e681cb004203ec56288bf111e0c8419b86e308650c8601080fb117e03141cf8ac5111e07640e681c911560c8414c8d40873f142c28c8021209a03ec2ec8745073d22fe28585190042413407d85d9117d23060e681c903960cdc19a86ed23bd22fe0e58cfa873f072c67d88a680430084189839f117314740e6850b24210e7e18a839e84ef16ec13b4745839a07246084433818a14740e6850b039222f40dd84fd074222e432383090c76229c0ec8d431aa60adc65a4021928200840e681cb069a0d9447288bf1105008644d81c9004222d421989390e8a13f449e86db0ada35423a2c89b018a07340e481d918222332226c201188d10ce0e5844c804325042198939049e0084009903d018623a2219c24f0a1614642fc85c30bb2370a190c321069a0d8c4554321917a0d24476431f825211aa16ac1c908650a560e4925e818b230414a89090e8a226c48689390bbe13bc0e681c9039647fc87e828d10ce241c37a86e70dde03140cd90ad067a233447282d5201a23da16ac381039a07240e5870d0362363c6b68d31063e0c8416982d51ec924360e481cb1e351d1646081c903963c6c3a2490b8e0e4aa23a2c8c123fe07f414a81c9121224e443389071e3e33246988c3700be080c36d8a6f0e8a23da483c86711820a54481c44f1211209e6a68e5b040633ba2ffc5ff104e469247dc1cd03962e6a1a3c3471155236e45788ff06a2236a456c1b111590a5606e85f5052923be1f0842291d7055c3c248e983964302473c1cb04e609c42dd80a11561238e2c88f4091c339cc67b82bb1c49237e060925891b31474285864c91ab137c36648cf839a072c1b683a288670c6421948c9814248da462c1c91a591b5636d8d4881f7072c07d46d3827e30c228dc1610a3502be00a81b90236408403a80af01ed1b4636986d50da1227614f833c911b156c10e8f8a910b0ce419a85b516c921de7cd89d490e7153429582030ae5200e37a86e70d291fde38391a307211f4670f8dc48f7f005435886b50b091d3e242848308ee39da364c4dd23a919fe0d781ad12d5146e0e681cb0d6e0cf2284c1af035a2182030c5e90e1e0182013c0150342035c06d89e10285008e1ac835713450056011888d004e005444e81cf1999009e00a8026897b1c3c7db444d8baa09ca21bc8a10d2d10ce2cb822687bb165c11443b78fa21efa1dac37d029a45ca1d9c63f060219fa1d8c02f2295008e011851b0a12191400a891d1d15008e48c83b30762008c1da83b710e6139a1d9c44d0a3614243228015076612f423e8d028767146c2848645002a122468143b18866250c48e8ced086e146c2848645127e0ec41d983b5076e21dc497842309b6416c2dd8e91124e0f7425387f708b6241a219c91d0a3614243228433097b0edc6fc443389ca10dc28d85090c8a24fc219892f08b61d3a219c3b107660ed42188be902f2109c2dd892f07bb10cc25e845b1256002c38186c9107e0f743ff474f8e9e1fde6bf89028e9f0ecc1da83b7094e249a226c01507620edc73a851b0a1219142268015076239ea226c023127e0ed41db863911de0f0c49b845b125510de28d85090c8a0ed448e8de48303381c6fa84811b99022e2dd860880471fdc442808b19da008a045c4e50047250c49f874f12320ecc1db90d1004624fc4a187030d52146c284864506fe0ed431c892707ba24bc045845b0f2e3a0c7408803086e113448581811275230e0a58752917f0dac1d148bb9ac632fc12a8dae9153358c65f8253190114463728ff887bb0ecc1db86530caa30fa011c4ed09d6248a00acd7f0029007617a921a802b0054454892707ba33b448c83dd07620edc497845b111a227400e8311159a3e9401182ff1c62393a00ec89d07ba007428883b7119e07e417a88bb1c9e34546ab813f0402319a45dc3b1076e120c67f8e311aaa04fc1008c64915322a449348ad8bbe28ea454c3dd19da146c28483b70c9624642548933128e247482d48a5849e225665f924d1b3d22465c3848708f2394a446c0811c71221e2598881a35e0ef243dc4871b9121de1be83830046230a439c3c311cd21a613c827506d20932422c70d0c0511362ef85e11216113446143dd9afe0f7449347959cd611e473243dd87ba146c28483b7128621143ca8919090e11e43268e6a908b211448c84a9127d211627e835911f51fde0b180148f2b0ec41d983b71cc6123473046dd8402310a366c6a70e0e1b3235cc087006214dc12985a5078244a43d345178a2e333228fcfa91999145e6b7825319150ba633082e88747055419a40278a2e333428d85090c9a49a409f851b004e0ec41da851f0582) (ReplayFast.packedGroup 6 0x51e0758021067e051c43781c506d20c8c47f870d24e21e843a88393123d07160a388bd028e21bc0d680c50a36008419f80a7205e1cf43a68935216a247a0a3c0eb0e0a146c18e80c50bc2008419f8147038a031c0d68f5104ee05343538753116107163828021067e0314432885d0d4e137c2e1881f1085051e07587050a360c7406285e100420cfc1c1824f06d214240a3886310ca218427780cb029a1a9c26f9025072a1f1c2e087a10f321e5c3e58f2d0ffe3eb475790390a9e07120a3c7050a36008419f814709b2137c4798905154249c20a3c7050a360c74010833f028e23cc169814d0ea623c20e2c61d0389051e06280c70e0a1784010833f037e4a3487f92710b7a028c05287a10f321d443a187cb1e5a051c3d28f4b050601147b1876d0e420eac21d885881d7008419f822d04b6219c2c988e51106146c1b481ad125a23dc4a086a703ca0ba481485bb01d5164e433825b045a031445a88e51106029c28d81ad205e24b44a0873d029a0ba43a692aa8647146c49a42779156146c459425b84b6219a075c0c5018e008419f82f3071e1e843a188c901d5096e49c825b045a220c51d816484b708b4010831d06f108b601080c50396096c1b7836b045a22f413b88ec845b008412d836b06de031419f8909116a239411690390eea1e44191829909771d144664277845a35b212dc93910ce250412d81e580420cfc06281c911ee24243838c2724e21e843cc87430f963cb43d28eaf174a017c0158f1f03ca44b43b3425b80420cfc062838311ee242438384ef0bc6309c93887a10f321e6c3a187cb1e5a206c3d2904320724a8c02f889b0b2623941b688fb0a3622d4350892d04b61ffc36784bb04ed164e0e491010caa24f42c9822482cb052c0d680c5018e008419f80eb0e7a1d340b24a3b8142496a481c90310cd0c9e19388e493d314ec3264585a2da1a542c289e18a7217624a3c059164525162c5857f0a41250e05390028b6f02742db8248927f0ab466b493b81b600a249bc33d03560a147e048c38d52230a499c44f12b924c629d86250d22192a497c49f167a198c15546978dea1b9c34b40af823202ba2bbd10703c915d62ad81c90a761a3434392af0b6a148227bc57709ee15d22aec55d2525005600a8ba6925700545f14927802a2fd2492c0152129248e00a89e08b1b00542c643f9802a0fe20c4c0150311020e00a808282bf00540af491d802a27a20a8c01502a1246e00a92a09233005480a4585802a1612488c01524f5243600a9262920f005453e48fd802a2cb2474c015165501b600a806c91cf00547bd4075802a01d2471c0152041237e00a8f188be700542f948db802a3cfa46bc0151e5d013600a804c91ab005482c484b802a212a429c01510a5233e00a8f0c8257005409548cb802a3ae2462c0151d7500a600a80288a43005429045c98d821722460cd970576382a45fc2bb1a7922e60e488af874e3522451c70f11c522760e481cd15e224940938acd05de24f432886e50dea1c2c30485691592245244cc52f109d225e377861085ab07340e4831b05aa2222447c35f11a921162f0884491172c9454046d38a3a1b4a444cbaf00410e8e28e83a290ff056444e487d958e2bea43cc7131e05056e0d8927480d7056c035487580162daa438c01504f603147d347f789be47ba237c2f108dd1dbe2d88eec8da7199491c46cb839a48c20e2c1c50edd10ce1c08f5887471994764439f81b6491a1c9c1af24390d1e7e591a885ab1bb4177426780420cfc133427f876e329c65f8205185909f693f8cc884a331ec1288c6e81f7020416a4021818a03ec010822d039609fc6b2402191ca07340e5833502aa146c13e802105d30d1c4414021839a072c19a815505d20284010827d0e0e051413f905511050d1e26f892c8043008447b42e984fe23a407d427f84fa03ec1278021039a072c1ae836711b60e8c43f427d81f600840e681cb11fe09f41a1835b11da0e8c445427d81f603140e5827d114623140ec88d71182411c476427d81f6031428e81cd0a16072c13e88ed045a35e465c82990576235c6c082e90c8d09f60e58d6504fa0bc401088ff018a07340e5833502aa222c0d7838f0f32146c49a84eb1182235c19b86a10706072418c89450e1619543ff827f1a5909f607d80c5004223fc0e681cb068e08b4476851b066a23040aa8935028a235c44584eb035e0bcc13e87a1071d0d1e0e681c90396349c6bc8d7b05a23e5c46b42d38d421a9c354922284fb03141c181cd0392072c1798e0f1a8a35ec169827d031909de3cc8f2d0f420e0c06381b110760b5c0c640fb804207340e58277072622f407d834706be0cd40aa887481f703ec1cf83190a3a142c32384331b890e7e14a80fa872709dc07d8393073e22e21c9c51d0a160e4c46f888b06ae10cc6e283190c8d0e4e92c80c1072510ce0e68e1e87270bc41ac8433039609cc0e68e1f07261e6c40d87070b761b4c365443386b20c6428e850b0c8e10cc44446d3839a072c35086a9066e239213bc0fb04ee1fdc18c86d28fef0e7c36942e9839a072418782e88da7008447f851d0a1623f432384338c7637121cfc597232909de01088af04ee008445788ff119e0d9443f4347868e22ba07dc0fb116909de46f887c81f703ec92c80c1110503ee010894101f61e3c3cc8bd511ed)) (q (ReplayFast.packedGroup 6 0x302a0cfd1a113d22c4431382b31725053e8d08259019613c426d8641033e0dac528829503c6053c1858315213628f44ef8299039e2c0214ad1a1052a305423b8c1e852b468426c91bd16320acc5c984771729067e27884db125a09640bb80cb049e06a40d286e9033e1bdc1b98a63052a0bc4179830105fe28f454b89df05d60bb457583290542075c471809f0812163421b429589b619048d081e3029e0a5423b82d4852b2bcc14a8c1e829f06a40d28197033e2e8423b8ba2819746840a780cb09b60b445b74283981613cc54984a9090a2a7c3488c148197053c12c84d9034a13cc0cb86f709e213d45388a8d141e0304850836f14a2298c54c91a10d521c1c320828305e20bcc17f8a3d13be0bac1768bff237a075c5138c1517d6032c24a877c850713c454c86412342078c141847717420b565778c15052b1a440544283835206940cb819f174613c45288311213628f414c8b9483c713cc2788ea10c92307a0a7c4f115062a2c12c833f09b213cc0cb84e909ea1a9c5028a6b14fe0304850836f1496296c8d0837f029e1c1c14a8ae9146e0b540eb8fa305d20c8c14182dd05ae0c9c0f180a9109a0aec9568bea864f12342188491086a1fc4262432386fe069427486f717420bac30a8297086a12548708f1485d32e7c27984f51f4646841418bd709e629fc2468c0085af2e4c2468b9085ab069437b82ef052e3c543c987830d5a2b34544428383ae0b7414188a101522b6457b82bb15c10a0e58a92ad05050a5627a8a6b034a1bdc17882f305fe28dc4ea82eb05da2ffc14b81d714463c5483e8ba484b309640cf84d9032e05fc060829505ae0b545d942d789e613c45058a0f08b6281216ac29506c60b4214ac2592342300212cc4d9032e067c8d0817f018243cc16a8bb5052a0964502836315150a562788a0f06c62a6212cc4f509b629e450b897f089e2a7412c8bef08622f6416b841f178a120c14a42d789b21bec37488ef0c1109668e08419168a096460942d589e613c427a82d514e2284453642d5833e136487982d1032e05fc05984f105aa2a0c4b984b704b60ba420c82d70d821b145dd42e9833e13640cb817f018228141b18bb085ab0b4427884db08ee11fc23e8979089e2a5416b82d508620ba420f8bc885d3136437d86e90c12108c1f08bdc85af136437d84f109ea10642068e3d20ba2d0216acbb117821b1c20f8bfc85a313cc2788a931532116c54542838506307a14acbf3096e302a141c2bb172909de02280470e45099e2e785d30a41096e2278a86845b42ec5668e26836b06d48b541c5925e04b425041bf8cea0eec3d687a910121c6c680408b9e1e0f0a030c1450d420cf2005c1bf11b20314050822d10ce049c3a281c9039a3e5c46c808b00160b5c2f481c50c1e018416880e9027e085a030c061037e008413782d4838b01840df800b11b207340e486e50e2644ec12d40618116018400541bf801607242ca925082cb31cc64d82bb192903ee0e681c91f2e229a075cc05005a03ac3b0400b81f605940e2800b10b61b6c174400b8392494407d886b038a0bc4010833f02ca21b41898861234a1e7c410879d10661e6446c80a103fa1c2406285e10ad2087c10b85ff108a002c18682f110da215c0628383037e217c32a81df0ffe19f4034859f0c2e18f48f241c581f6059414a81c90daa216a0b2c0fb11b203140e68f8d10be028413381d902ca0c6442d40fb839a072407d82770506234c7cb830d038a227a141c0fb039a07241418f97061a1b6c45c889a85d307241d3428385d22364050827701f6008419f80c50392231c468825b03620c041c781fd0f3e02044108217044a0114141856910890ba625d827784ee03ec46c80c50142076413381650626227c36d826702ca0c4c06280a103b20734012801305d20a6444984ff02390ba66cd8d970cea364a133c0a1039a099a16bc1cd05a7363c6f882bb199109de46c80fb059e096c06280a103ba0764045842f039a07240408217044a0a0c13b8cc885a30734746428381d22364050808b085e00840e6802504ee3bfc6374277805a019c393872f0e321ec48e3916b04ee0aec6c583e11b1109de6ed83e11ba1096e18d89bf02c903ee07d825a84cf0b446cd82c11979096e46c80a1039a3e34062822d9136076446640a1839a07240504217839a047a0f2c43f084905960e681479b6232fc15d8d8481172364045411f985a429c621408b8116031408f893911ee07340e490f90e8a226c46681d9014334a445f8ca68117047c49c886703620e340508021067e051c045889b05fe0e3c444879d0f361b8c37787690ee2184430785690b76147428585190a2622dc13381cf01d2085a045c14710ce0e3401083731112146c37186ef0362008419f8941125a245426d90250b2a022a0a3c8670baa03140d88021067e24242f1925511360bfc1c78acb0f3a0764419889d1199047e48180a081d71cb403340a1818a03ac2f08021067e219c063811f11ee250494690ff0b76170c05092371169047e08f80eb004203144a0888306de0dac19388b4823f219c0a3811f02c60de4010411f835a03ac0a38021067e047c48788dd0e0a230c480411f928213bc0d680c50bc20e0c0e681c90e0a23940a586a902ca028491b85bb0ee6180482488250ca2307408f82d705de23320e2c6db1171) (ReplayFast.packedGroup 6 0x25406f48938dc60ce2442c1d7164a131417285a90a41220e0fc8151025606aa437c019123921b62978c17105121ae23384e690cf0084068892b0bd63f4c8318495162d219610d8f9480af024402b90788bff17ac5998037123a0e2c0108b170bfe0564095810f111a0ce437186108ae33fa41ad835d130d05c62b8845480af0244247817100ae12e23eec1b30fb91c860858720854b0a94290486381a23fda430c0b9083e235c42fceb307d9210e010884290bb011444c485b828204e40474859828204e40d54857861a44aa428c2dd22552136022854d22990a7e90988e8848b00dc0278b650122143414f82449087236c19d481f8e1e184437a929a8ff7464c34d853f12350a7e010802903f6056414f88848fe305440d547d5821600a2363c6c10d8e37123e3c54322291f062ef8c9e8f7b06242d947b985ee28ca3dbccd51d5638323cfcfd11bdd1e4e0af84d28eff08f42dc477d8312133a3bac6e50dea183a379c6f309a91dce6b48dd88edb333c6b882551c091d9e74c8dae8ebb1d742e44753918a12823a6c5a10f791d1604d809709e1053e2f2814e8e7b343474582bb1c511c8e6448cc904a635b2390c4c505551c7e16182b71c5516ce2d9840c8a03062426a43ad870e1efc1dd400999aa331c6698ca7199e332c0e1852d0b420eb425b86190ff614043e0871f00111bfe18b87110d311bee15e82b31b0d1bde0ae815900511ba679a8bca8dab0e2409381aa8d9f2e7419b46ad837203440d5468781061b5a33ecf8f0b5a109a328c3291e1118f631c84e10da118a602b805303550a5601782948c3b149c760461789e605ac0d545c5870a0b8c17085c50c2b02640d5461399aa382c1078c5a826719ac0999197179a00a403a815d035502a605489368c1302a44a34575815215d22aec0a90ab917fe0548bf08b5302a42d444cd81521332239c0a908e5178e0548c208b8b02a45e74015815200522dec0a90fa9164e054877e8a9f02a42e241118152044228dc0a9257114660548abe811f02a4047450b815218a2284c0a9255d13ee0548ea289eb02a44e344f381522d2a278c0a91dc513be0548ac289d302a459b44c5815240fa25dc0a9219912e605488de809b02a4026449581524102248c0a91ddd123e0548eda890302a47c344758152214207fc0a901fd118e0548686887f02a4789443781523b5221ac0a90c2510260548eca877702a437f41ab815206aa1cacadf19f10b4627d83fa843b013c10e8ff084ef477421891c50f6d06a61f585590b3106962838598832f1454206414f8b9e183a054c395015103de130924c819714fc16840a9829e04fc07b814f032e032c5bc81a5156e189c0859117154e4adc05441a5877606940cb80cb16f202a45ca921715e506961dd80f7029e06a41dd8b7f01ee22841048475029e065c29581a5156a09dc2b9880b10223b0c3b18c03180a0b3c12f91ce84ef082413b814f032e13cc43b830d1c4e03ac12f8b96877703dc29d814f0d22065c85d8b4e872711e477b40f7971203dc5ab41e1805a0114100806681ef102430c814f032e0b0c58080f7160e14cc240839316fe2c5409f8675155a07846128b1f0f5a1b0c8db439388120b0c07b8b07032e2c040a78b1507261e9c38c843515f2086c2ad82dd1f160eea1c9c14f184a0e4a21ac2c3162a10241dd83e505ae2c22205c21b23190eee1618aad08120b0c07b8b07005e12040cb8b01021646840658b7909e6445c56c8b15184a1ec4397840b077629fa205c04500c603a458740f78586053c0658b79083a2b6409f8b15015211ec07b4409a3422c4460a82c31769053e0a78b528743042c5c141e3803e092a0cbc197056e2bf20d4c0cb16f23e245bf80a911422c4456c8b15083a2c1c23c813f155a078c8774197872a2d5a07bcaad15b2032c5bc81a9032e13d420783e1161e03dc5868b0901d225ba1c9c13f155906965db80cb16f246845da80a911422c14572841d175a11e409f91b31579053e2048393034a00e4178814f05fe0c0c37b86e902161a641d043bb9622123442643a181962de43748197023a05ec1d08a66834b053c0658b79086a0b041058ad4829f10240a78b21081621348d08b1105e2069437484f3032e1bdc1dd8699091a19e488889dc829f10240a74395819647245bc439387260e545cc440985e21bdc0d2840905d6189c37486f70c9227a434e443596420afc8e48b048817032c5bc82f10dee06940eb82ed081213c40a78b21057e4674582440985e2032c5bc8e2723922db458082b116090eee60f82c116290e9e12a85ca872b0b045804393856a0acc590437f8ab20f7a193c48d05ae1ee4887432384f209d411e837486170c5c1ba42e985ba426a16bc48d1e150b562468b4885a316b413585d8852b03a42314009a57a0024205425b8b061482117c25b14d5078e0eb822f04122ab2065c0cb052a078c545429589e21b2414a84db13590a5627882838d92269a12cc4db09ba26b20f1c0cb134213c4506419f80e200a2065c0cb16e9053e1608b888197053c12c80cb14b60dac5258a8b09e629fc2788a830dd2065c1d282f115d20c2451b40cb89e2053c54180cb23422a2c2798a7f09ea29ac0d484e916de12e4247819f149e25ca0cfc37d0192242c0d89170829f468412c8177029e0b4457780a905062e840cf8c15090a))) (q (q (ReplayFast.packedGroup 6 0x284127807d0aa2409c79180f9240e06f212cc7cd04b20a0a3e6ca8b0f9a2a0a1cac39521ad1f3626f8259134106f605d81bc8a37146c95a85208ccf199c46c477383fe35823b6cc9304a733541298d768143164405046ad92360eb210bccc91a6207fc6d240a1a3ea02ec00291f50aa201f47d98f23177a18143038385128e093c29c80e106f2107c05c85cf1e6215ec03a81cd042e0284022884f0b37330c6e882bb1b1115468fa80bb11dd12b679e8c4888af358c6d28d2b1b4616946d04455990a330c1298d66800b0014306405980b204a41ef4377841221320b8c5031f71034e04d815f081900162c8800480db00f44884005800a334c0368a9701a6218c72b40d381c2001403683e107ca373c62c8d3b016f14dc1009134815310c422a84ad187901b60028dd923ea334c6f785f901c201b41f38c59005a011c2098de30862115494387d680db00146e780a910c62a5c03640a9800a37bc07085f9049e334c8b587a90f9e11542188de30a6e3e842db876c800b05c454b80051cae0f9483191cb20363f4c7918eb30b0e15ec12780a91ede3e3c150921e815305c454b80051cae0f9480d91f50bd62ccc02d83e1039215ec06983df0db202e4211886b005100160b88a9706ee02dc1f391f5015217e40708cc9198a30b42098047000a331a05bc24f016e02a466485f901c21f3403e8c2c815302a40b88a9706ef3f4c036cff10032005c00681c900d902a60b8857b01520f9c0eb8b25152e418c0c88351837203c63568fc28153093c05480b790c616da054c0e10bf2097c054817100fa02dc078824f23ea02ec048922f0ff20dea078cdb51b6e21b46d940b7989a312c4c98c48815305c4298857b01c202a46e38c4f2512374a054c24f23ea024491787f903ae2c940e48a97006e03cc078821d111a17148e58351015202dc1bb41718b3647d422b83e10aa205c465b85a3082620322cdc45707c2154413e81719f42093c2fc80e10b6e331c6648ca702e233122a8c25508ae0f848fa85f901c2154413e8d250ee605c42098d6a8aa3115c1f38a9707c206443ba84a504be47d47d0824f0bf2038490385b70ff215448578db51b6e05c469645519e3e24146f444578aa2115c2cd80e11502217465345518b362a042cd85510a5e26743b6d1f50bf2038428f84170eda120c5bb499d88ae166c2a88cbb196e4a0c1f2880c88af166c54085510bf245ac07084568b37166c03e8c2d198614bc07091a7194d1f366618cc510da331a0b8d1dd086205c22cdc55123ea166c12f824f1f42481c3fc85f901c226743e690af1b65267629880e11a5e115c414459b8aa201f42fc80e11892115c8b5455184fa33248fa824f1f42444c5b2859b0aa203846278d310402011484c8dc68aa302440e583e500de33246e38d311ba60d440e0916b0a620ea42a8832912461e9c3aa8d8f0c3e379a406cca70ee6203466345a58b4a20360448431101a47724c9c431182e45aa3e6c045040242621a8ccc91b72097c6f7434f881200a21a1c34f0686264c1a8899c800b10c422a87cd0fae1ecc397800500c521b6218886c95330b8c472426395ea098a540ce9b1b9d265e6608dc1188e083c540462d8aae19b21b3c62d048d0d0e1a1835d132d0d3e1ad8367069e292254bc07f0b2a2cc403f8a8d8b2a0fca540ccc11b82311c6da852b005a42fa2ffccc11a5a311c93b8db286c337fc12f8ccc848b17fc122425d99821bec6ce425786aa0d841b1899c84a34304128825d04ae32da41ec83d1982320c1308dc294fb14a42928dce8de3023c3784a758b563b42529c8b905d529460dd8c0c949f22e48034a3f834217341494a3d8132439a490c24b1242156c3164a3b917a10b2508c1bb070a3c5c7a98940836f06dc6064a0d92820882504c09904952776482851e80eb14847ff8074938f2d842348bec934f3c3c35b49878d6a1ac44a2496f80de4002384c9c90d52279a036c06d00ea3eca341c7090d0514ce29985371d62348a466c33d0d6223324a3c53b115525062ad84fa850f0a1c110493d9ffe00a234cc6f50dce1a6249cc6b10d6a163208bc1171dc924de2ac92b491cb0e1c1dd843f11c9068e37c81a3094916e62dc8082926b1ac419e489d913a16f2497c91b0d2924b629f891f8b52176235bc6b722ed247637685b8862b0c54114491588063b420dec379037a47a405880b920c6225c81380fd067a3e6406781cd0051225e3718896921f328433b8ca292172a6c5298a3e9213007c06f490590ee2792481c62903e5240689f82aa91ff23c443f48f7a206064c47b48fba2b611b247bd1f30a1a13ea479c8b9077523c6376832d05d5220e1c5828f1d8e014c476486f80a607e2054c1f104f603141c5832904820cbc09580a88b8b005c43743998732171205bc0b7110523be127837a91db12040fc41c59e1e0712472c6b10a4121be006886e91bf29d433385208f731ee453348dd8a2a092a46cc3d90acd234e26d8a6291a3422c7d148cd8d6a1482464cfff067a1adc23648c7837613ca461ce5f1411131e26391be917f325c33a8c9882fb05f476b48bd97b6109a45cc6690cca148245bc27b018a0e2c120832f119606aa459c1891163057c26a48ab8a12192a344c6890d1e0eea453c66d077522861dd833d098a19b244fc09917c1227619781aa913706540d380fc9133) (ReplayFast.packedGroup 6 0x10b421384c90b65263628a898c95fb291c1a68a688aef12342bb4a79953a25fc2278a7895f31c648e34af7890e11ec731445387aa114a57ac4491f452b7e56f8dac95e7057c26b4af18312134a577c5fd1c092a6e6628ca7153632f2572cbd11cad2b8615692130a311fd677b8cbe821f043c3fa4adf8bfa36ba2d2cddb1a7a35dc2d28de48dd71be4375869c95b314ac81a4aa984ea2aa413c4ad598d60ca441e4ac9965e0dd254bc53f152d2b1e6608ef71b652b0e3488fba957f131c13a4abd8c9a2aee90985089573042c66b4ab790e614ac8c34ab599922ac66f88aad85823692554c23506e90c1e66683071b252a9e24284771bf12a866638d8d0576379216cc447088a43140c981a105b12a6e1938cca952f2a942ec4a5388de29da51ac3890cc216a228dcfdd0a3523ce1c488f2942330bc8624a0f9cae0fa20f8c23903e1251e01a89468cfb1434282867c8cd319a47fa4a0b9b5e36942fe8dac93fb0aec6c746958dda1b8c34a49f38dea1bbc3198906898f109c263842c834b143c0d2499d88fa3a3a4cbcd4b132e372c2448dfa933337142428dbe932f121c2428dcc932734c46e98d8f064e379a4c8cb3f16be16945b1498d8a0e1762237c46f1bfa36b433a8db093130fdc212493393c624cc4e94983920e112a4a3c03318dd250e0f788e683e307c42904839917220e249ece570aca0d1a495d11d015a021c6b54925843a284202bd10300ad0eb638783ac91ef0d6c4a143b389520eca013c193004d0ed60d783b484af01fc49540fb84ae03ea3f9c6e50fe505f6134817c90a70a1447b46e98aca1ba214fc605053d0e9e29883a68faf43f4492470b80fe214a357c7d716a113b6317870a84cf0014133406b8d5e01aa002c005001501fe8ff800a80f301e4039807f001600a2275c4ed210d11ae604846a876b13ac1da492182aa28d226ec4dd18311a165fd8b3c8b4f098434244f58b4e13d248cc4491cad23be1bd825091bf375c6b78de91bbe169469a48d99dca07c431848d7937e22ea1b0c3611b7917fe2ff842691ab43d406f42a59986373c1308c8482b305641524863998a331c6538cc90b4a32da33ec5150cf92186430835910c522d616182b919c10bae1759209025521b601088e290d7294c0e482e690cf09d4930824c90c70d944cd4861935a0d5c534485d94be0d944cc484d9f02135a41cd2091231203643f83748ff3142c25142a580420a9419d47f5822606aa3ebcb2503fe2bea0aec01f02ba2cea3b7c9c313ce27943ed89c88b9b26b44c887db132902be03e80ae8b7328b450d8a2b0fb628722c4c9e706ca2612152c23d054a0ce22bec50b0ef915e646284a288d31f5c7ae443f813209321f6c653159104ce62a8d370402333a05ec02508d1001600280bd24b5033e9068982815f48d4002407b860226e203ac2f3135d001603a800500f6485409985890afa06e47d980f920c6226c06680cf01a202bc01e8e9f0442235408584fb0b9e1dd480343b7863e04a41f2814286a3164430642f991be0eea03ac075000a086410d830d1f66034489583ec80eb01d42ca800480eb001403d8224800b01d400289b6826718348fa841f050503ee21f898913fd02e68ec82a680eb07f403e85b900ea156c58580b881e32c2c1a8407580fa01d410287f50af2001407882f9059e03ec0dc91f5032225bc047803d0faa0b9a078c3b7197d01d62dc807d03fa01d42ad85cd0173075c59281b920c603c203ac075037247d44b780b9026511361c486070b9e099c45c84c505dd04ce0fe8fa10af201f40dc8005250222d409982fc817733042268d2c80eb20e403e8fa10b7206e48fa8ff723da15ec83181912396203482687f90ede179405c80bb06f201d40e6833c90733e8403e85b901f22ef47d98539000a15ec406904d0172173c05d8379116a01d2406c57903fa0c6a2dcc07d1f6a20340fe8e5700fa0fb22bcc07d03fa20e44268579161616e47bb484d80fa16e41ca48438bd6157a2dcc1fd10720c442dc48398b22203603e8c3a8fe7072437688b908e91f5e37688de8f9b0c0c17f89fc8e170cb415446ad8c5207da336c5870a4117fe7b792011f1d0fb659883ec8b731c3c0e487f31fa617ac7e48bd31f8a3ad43568920890327bc0ec89ea86a70d4c4f94345868a458a21fc35906ae26321c8c6530e160e4441c8ac886ef1bb42dc42fd940a28542548a0a82670e240994205964a0ddc10281ff15510be617e89fd05f227c21bbcb2515720804581424583ae07d459284808153143428a866d087d028626d8a0e80df351c1048c5c800b0014122806f20c6181c29c91f5014241342bd8867177a210c1bb800523ea0284122853900de181c2bd8867177a2a5c2fc80e11aca36e40548c4719820f8472b85ff01e70804696406f848a03cc7e9821d23ea001401b80a1209a0084037857b07ca10643e680bb0162099c49e83428f9b35946dc8d2d1b6a16946db424580fa47d40508005152e093c44b9063048a16b45de8a7301223e844308338848b01f4831889723ea02848268a970bf203847e9927d067609141bbc0bb068509166608c47132e14ac0168e5706ee34b2079d1f501e60284002824f177a09147d040a9883236d40548db68de70ce412088d687b30f641ed88b28aa3057c268419d833a1bca141c07d07e506f61558ba88143)) (q (ReplayFast.packedGroup 6 0x274e30481ab012a00a23dcc7b905e60c0452049d1990636e40748c4693972da430449b9919601724bbc8b91ff1229613f822114a225dc4df88a50442015a4bbcff90cca155c13387748c2b025430a4975892a2b5a008c011216508162168205084d25c64f889b8913b47cc44e496d86060bd451c4953811e41e24a6c94d12e2137c4ba45199112413c4d943ad8e1e02bc00583ad0a31252e6e28dc30d8236fa49bc95312da252a448cee9077d22261b1835513a107c60f8860c8feb1fd46cf47f9912239321e5c9370a42020c3fc41f18796156c585814303661bcc02b8efb1fe207e42c38fcd0bd63ff411b8a5103e20e8c3fec03d24c91f768188d9c8ebb25cc4bb84a912f9131e2f5894283e302bc00581f11f990f2e2c883cb14a2131c6d443cb84fe1d741e583e10eea425c482475d94a2131e3fe89be879715ec2c3827f00ae1dd41f583cb0bca17a402c8143036624147ae80bd1d3e2afa1e5c77504fe472c528860f120a3fe48ac86f31ea6015c3ee83cb1eba3c3c3ae8339098e0cf23aec0cf06ea36722ffc23d0a41131e13484c6891f17ac3eb42bf8a621d740ea420587fe139a078ce470cea3922036c0411219015e02b806d01e2274c7af88890d3645b455287fb131903d65888e1281e329bc32480f11e5624146ba40b1808213ca036c6f301e201b467e80b101ea08144db40f580da1bcc2ff817701e908164e5848e816301b467e80f101620dac091ca6f0edd02c603686f322b23d4c3ee80f109fa192448282bf160101b6379820501ea3ddc0918eff040a06e437980f5004202c4036420593a629bc1bd82049397270c17989cc9383270417989ca840b002c07889b719f6081441e448f8ece123c45d49d380ae03c446bc9e50c9211ba45bc8b706f117fe07885ff0d6733ec4db45ff804203c4102883d136d08163798b0d091d06560dd891080af1bcc7d98057032a1acc1028a6f01e2002c46b89d30bfe06cc08d8143121a100c48845ff91ae17fa3e0c5ab13c10816359819500ae456437980f11ea61f0453780f50016235c10281b30fba046c0a18125121a0dfc20883ea91af14e4567420592660812359c0f10d66235c3798fb313a7002c4e99079003e3a7a3e0c6f31f66002c3e089d3836602cc03647c181e20654499805714de08162b482048d671bcc0e58b45091e1f040d9811b1222027435986f3168a123c0ca80f112661e7c4db47c18de62d14247805714de03c44db837b10791ace223846987c2109a1b8ccc9249a371a102c9b713c626144e685710f82274a0cac59100af03c4564819500ae3d1c7c18f9f0aae3fe4234419580ae081456486f301e23f340ca8cfd0d660dc42ffc8ef136d0dc667e8370832b2b24078819508d10dc637980af0c0a1064768837088d324144df8da886e334441bf9248832b015c30286070a7204a47948937032a02bc00582670b9e11a202bc057040a1bcc0788f5306e2235c2ff89dd93ba26da2ffc1a50d663b942ff8ec680af0814078805711af31ac4db40578de60dc467e80570ffb1dd47fc43719592081407888d7136d08161b88b450ffa08125a2c1cb0de603d4586cf77007a0244465420586e21bcc078848f040a2c344db890521a52c360938f9f0b3214ec7ef893315690dc60e5857b0b0e2c341c4812706e216b430386050a4213144354371961a1bcc057848f159233f40788775136e0dc48034b0d815e1bcc2478ac901e22c0e4df8c4519023694074895c840b2b24102448f839600f4048911f1196123a102c0f1040a26da234c50b08d12b2607881bb1e560e9438981a5120a3f1c6ba49b993720bdc4d7488593860bdc4f246f383263eaa02bc0af1a22015c7e68ff081e30e540788b0e86e320f456a837081e309fc2ad8b0b028606cc77d80f08aeb31ac17e4205937e1d9a078c27f0ab62c2c0a181b3032608140e48b4525663fc40788f8d0b1615d458686988aeb3b1c2ba837b04af38dc5648b031b8903c613f8ff12566156c585814303263d4c12b81a51e8e2cc40788ec71f961bd480385ff18d6221436c842722ea10b22ffc6ef1e02493a078c27f0ab6095c2cc853b16622d147a9820501e23d1c0d292b31616050c0c980570bfe1bca442cb3d05f91bce213842d22ea3b7c17e45ff8ece0a943db8679090e0bfc52e425784fe3fc4959855b1616050c0d981931ea608140788b450b0e17ac763805704ae17fc02091cb06f61bcc41e89f70f9a367212bc5eb0ab607243038257110a199480345ff9ea6081413f855b01e22c2c0a181931fe217ac76380570b0e4acc0d98b4523960dec2ff49f186060bd44f84b45872a06ec0a181251e2e4acc13f4b0f961e36a25a0c44b01b63fc259dccc9189e082c6d24b379ec23692598c53d1f292cb645c82ec95af40cc29048818ab62b5a257c881095d2cae017806296472514231c5b10b6a118a590cae507e12c7e08782ae9633395c1f54b1787b2344a468c8d11cad246648c8fa2917f22fc64d4b158802108a588ce4b0576339a587cc5304163332586c6270be52c263148ff0960f1a3428489e8960b05b431445639dbe3acc24f84a10ac6466a098c6b303e6395c0fa813125690cee15a8cbc8227044c19d42bf97f233d415f8d1896070b046604b0199d238cc1618e54959338dc6ce485d920e1112011c02310b916ce8768ac88993) (ReplayFast.packedGroup 6 0x87c08e802304d605867ff83748047047408688a10f7a058445a8477004507ae43d826b0ba20154208800b0a8204fc112813700820fc442b805b002a3afc2248b53043207ac1f8852110da0f7a43dc055083e106c43e887a91432b6c49b8dbc910f042c08e813d061a4284153487d8082043409f813d023a0fc40bf815302ae0f6c8cf487b8ba201542088541001604fc1868b2f044a0fc457a912a90db198c7ae47bd933236d46968dbb064e361a081cc4f1992374c6f58d8f1bba32246f3802d008e040a3c2cdf11bd611fc6f3474f98b64a446f8472b9d123a2c23f8e868e3f2de418d45f7a2f2143c8be45938a52459a2aac93b0895057e0af822689db08dc4bf4055827e0152271c93306e11256014893b12290fe63eb8bcd17210b6623d887a852b24ec1fc8446851f0e6c38a428d8372164a0b0c71f19ba0ae468b4085810a0a52079c72b00d1036666a8d3d0402316a041c083212d015602a80c107e6036418b83131339036602a826f07e6093c06c869106320c4421083eb1d6603cc4cb802281b30fcc4ce8055049e09bc0fe88611719022e04582a880ab015453783f301b22672088c90524e503661898054817344e416c405581f20154135828f0016044418883f30d22036429c824f0afe02e40b1836d036605ec4cb887d026e046c0b68119213613d40d5862f16a617dc49580ff012e1ef205cc57f00161a4433783750172265c4ea9281095a251c44340b98a7210542738161134e089a02ac3f302221a44127805516b22dc443e848717090156005811107e609c42d68945049e1a4414780f30afe0c4434980d9092a06cc02a899721421d3a02ac5ad001614e420a83eb09ca0a3405c805902ea025402a80de892b16b42bf86912062008c4c38235132e03fc2fb83eb09ce04dc09e8b92851f044418880d91d660faa146d08f071613d429c83eb00b22b24144817481e7330462380f3171104461f9899d01b30fcc956923507e6165c436826b07e6086c12787150ba20364186828d06da06cc0bd816d026e046408d909b001607f429c8111035624ec14f83cb092a2652146c30d07e607f410d886d04d6174406c8375070e174438a800b04d614e4146832b09da3c3c2748a39114217dc7f384e307d6139c3c2428d8d6e139c1278b45132e2d844a6859b1dee2dbc16940d9801614e41c5828f051a15540cd81a101b200541ba88cd0c6228e41a383ea90db0fcc2cb86490e2a0fcc13885ad03fa093c5ca88eb061a06cc21f8415022216b40d9843f09ca008429c858307d6249c05c829f00b20f2c0b784958c120dfa088cb59249a2bea05cc1b30fd20f5c24a86f50dde1bf422181110c6602e411d886c91d72e5438a83f3036609c411b821b211e0e2c2d680210a72160c49383eb1592016414481ab02ea23aa5cbc25911c12e560fe824f10c22e2224ac0211da2066c06b849504992b261c5850b172228fc5644af795ee36e25c9c161088606aa57bcdf1058633224dcc9b9005121f65ac887d1dee2bea14accc3052a30b24cac59b132e3cc44a38ef7185a30d48a5497f90e20a324bec9331f4630ea4bcc97912e50d2e4ca834b24a525e64bf84db12f125a654489ab09c22a7a0a9c02102a5259e4be897f12ce1f6c4b4479595ee1e52484cefb09e6242408e4b919e6a0a4a5c6cdb3249a33025c4cdb31b8a2b1c2438dbc887f05fc7b8843e861f0894187912a96972d2c18d4b8785ba45025c1c56500b624f41a391fc96ff2aec325485790ae08925bcc8b915ad2dde223844501b64a2a5bacf81233e143c2804b6f81d230b25b6d24d0b352dae66a924d1ba124ae2cd8e8d128e24ac1de4b6198de3bdc6424b5fa4e62d142418b5788ee3722495d06b12552c463a78b1096a70a3c385828d0dea1bbc438810b24cd2c160eb81f3164a2c125a7ccc91bda083c6274b4b8d0a2412582cb051df52d264388ec6968b333c9268dcc965f3d7437c8a38962334b462390ef1b652c367ab8f4e8c5f0e7c3174b0183e63b3434f4aff889e296257ecc6d1a3a08046ae4ae994f218ec53b493b81ae24ea56bd13b06352b264b084a294bf31a423c848714bd01ae03582a694bf35641008d1682eb05d40b781aa81d701140754a4d933a0fca522c09f118918be7f3802885df426c4e2862f219504ae09582ee933b3e0c2ac83ea8913142c7c04181891206024afcee1165d1d3e5228a5f06822932244c74f133a12244af499d8e9e267473d4abf95fa0d641a08a5693e306cc4f84a5d963a3b7c18d4a398252128c17cc6e505f128c60ab84d091a7234c53442f98dda1bd417c415382fe054c47149f19ee247423c2c425087a1e12470c8b511c126564d6834d132922d645a8d1d056e38ba4cfc99f13e20ae461c49f19c5a0adc68c499f9cda388c15d8cf492eb26a44a7844f133d258637686f50df20be24afc47f1ce915762ae8520912328dc53f8a4b15d22a0a3e6c88d1d660fa203dc7cd00f5171e44885c68bff140c286850f23a2293a26bc2b1057a2bfa0f8c1f10baa17fc4ba42278312135a0f8c5ff044e07c22ffc5910bfd25664ac830105e628e24adc02f008a452a4acca3105ee29724abcff9137d2526270898489bb257c4b0894912b2255c26e895a914b19e433d8ca48bff17fc2ea88a512eb089c02b45ff914a183224ac4950bfe25d203dc07b1365))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1754135824f07aa249c271862513aa12545af8119021226721eac00b09ba0f520f6c0550ace0974036869b0a7e2f0c7af86eb14de01dc038826f04d6002c6a485d109ba104448687e703da3fd2317cc81197e358c6d186b91b3d07b600a8b4906ea21fc0f645678ace015446b45d788de27922b3c25d00aa135c6a486af00da1754135800b0ba2175c26e841109f2192452944dd87d21f3472b893d118e28e226bcded199208346d2438b9fea17fc882406d80aa0974137826b001601b47a986f30d362f0c8b48b1d07e20fcc2088041013e3b443f3891107be0d2e0b98efa80db01b402a825d072a09bc135800b07e60104208890d028605cc1ba8b0311fe0472148c94913cd01b602a825d04de09ac00581bb02860fcc208806c83db0e1c14881f90336143c4e2833c80ab09741a5805506de1754561802280ab0d2c29c825d04d6175402a84111586008c1c28317037607b47c183c70afa24221a5c25d04de09ac005834b06de06cc2ea80550822008c3e3813f026e05b408c811b0fce29741f88b210c5e0f7c4be89ca8697097413585d500aa0d2c1e391ad22da0dd47ff811c8697175402a854108220974137833f0016008c18b83090ba2106c1e3813f023a2284084810d18762cbc268890515b61372138c5d500a909761a5877d04ba02041ee864884bb09741c5877d0016135c0608119023609c449b8871046e232c0ba44d7869617543be825d22da188c3138835154a14fc0058a4f22d21f9c878838b1df640c40fc908f09ae25840cd899d09a633cc4a689750d9208ba26bc00b1ea609fc4ce84d31ae6253212ec77d069614fc0058aa522da1f9c311825d0836107c1e3827102b224dc08e425d86961f9c8b686270efa19940fa8623049e43c4552853f0016159c038807709ae04d4490826d01823d5c818825c924309c40ac811d005224dc04a817489af2d4426b8b5482b3007c0ac824c8acf43c47a9827f06722afc5c643d58ace35241ea84e28efb0d2c32483190ef9222e56d89791bf51df62ea80550696002c20d8649082214fc3f387c70efa45b4313868f0d22107c138888b138e04fc61d8a0112422afc4e8895c940330ec6b9805d12b9271e27e86489117075c27c8ca9111515861068cc0869717541a5405d80ba37aa1a5ca49027e271c52480231f5e1b9c37181bb06122804522841b078e107c2eb85d111421584005811d021204340858339165e2ae41a580ba957324144cf456199ca0a4c2b04a49948a106c1e3841f001624dc55c811c948b015412b4a01958a008c12b49f79df607ea4e3c5d504ae13f401149a7850a22624d2c37f07d5267620a8995844e139a4b0c077027613ca4a6ccf71c4a0acc71a49378366046c710834900e2050a495c3d51305245625489a491d7165c34d48d99df6401c914471588e21c52155c2ab13ed036e06d9060815b014c056485386d640da3ebc707254d1f560cd88528b6316c43eb444d839a1f52002c005089921360c4884c9193141c4e343778dea0dda30bc03d0c2d13ae1c084ea918f236474e48c3870a231a453c2f111851c5608a88c88bbb26349128715114d176e2ed85dd0ea922867a3905e845f08bc4b9489190f6125210fc21f0a0e3e02443c9c519ad21f63738b4890f70f5c2aa47959426258c2278a00833306640d08a4486c730ac499434982a205fa155c35506920d8c52441138556044c15445278f2a36f20dfc527090e06fa10cc21b04320fca3ebc28923e50ae615c8cbc8ccb143c332920e8f7b21c4399c5f31d8d067e03b819e8e171b944b041ed9f2a069438541a9872a3e5413f412f83520fca039c07303da04bc1cf40f181e2391216ccccd05b233522f8c90d0285043e08782a68afb0f542f88444833b143c0ce857c8e570e2416f85a882a7086c10c830d0892215c0a944f98892395c5bb43fb92760ab64838ed082a711142238053245103ae6208c7b01d235b202ecc5501d23232011c02300aa106c005854105e2107c20885d1027e04f407583e10106054c08c90a1043e28c4156868b0622251484d86330dde11140f58a791d1a017444842ad9f063d1c0d28557055a2b5a0a9c0eb00aa150400585d10082106c09f8411083e008c0a9868b0afe251408e8efb1166042c0868633130e0dd481889d112f223820a9cf831e8e155c1fd811c81d701542a0841b026e04f409f80410ba2107c011800b049e0fc427c81192142054c18888031d661f5c61d856104d605b431789331bda313c69880eb1991158621f827082a7442408c8041027e0fc409b813d00161c5418d88b902a605b40d588711276395c5708ad682a704fc1f8813d02a621f402d83d7187624cc5a5872b13a913e602a80410a8204fc1f885d10822107c011841b001613e41358375023a3ffc0858109021a249c19e8b210ac21a5456b44f9808204fc1f884f906221a5443e811d1d66133c0858c3b1ae6238227cc13f0082002c18d887d023a22e459083fb82162b5a02ec05d0c8203a44bc8e06843f467c0ab8b7483d71e1408140ad850a07ca02ecc5b18aa11fc628402380aa01040f5841b026e04f420f84110436087c0fe824f110e0f84011816300ba09ac4318e8d1542021c01880ad0e661cdc3d9876103aa13e429a8f7507f501760a98ce500b9008e0f58055001601041f08583124e106c443841f0436) (ReplayFast.packedGroup 6 0x127c0cc812d09990d4e3728bde864f16d412441c5867244f20b0c26902c106e636286c71c19064670286c31c0d043e1a989fe81fb14b42928e0a81e705b421a40d19f7627a43468aba80d301f403440cd8652043a034d0c700fa226c03e8fb500fa06e42e880d1038a0f840dc80af01f203f40c8906312de104c01f841d019a113408e8025021a15440348b090b520c1c0798259026503ce4ea8aa71b2901a606880f9007e0474086841d082607f418c821b0c92038419383071542365408f806901e61c9c7ba84310fb212146c5916f1ba90c9e6c78de91bce34c46e98785064d071619080d107d606e405780e101f2064483190c912de023c1bf803d1d3e122c226810d10da3b7c58d8fc71282155c0978a4d0e4a148c5b285dd1502147c941884f1e7220a40228a5f0f4e1f640e245dd936e28142568a5f2501155e0dc80f9007a03444b783eb21920dfc0c88e9f021a2c6c4368fc7011e11340fe80e10aad0b9e1738669200d034603e80d0851b066c91d92ba81a303440dc85d081a30fcc07c841f007e03443108309062e199c01083f11d663c8c91a81b901fa06448318faf18761b2c37285dd051a2772333c3f101a218841848eb31e460c5c1f980f9082600fc0dc80af073603f4864896f18761b2c74f841d078a0094086855116fe35cc6ca462187e603e420f803f246a03441f881b90c4203f4790819120c625bc0668e57089a30ec2ee86b28c4348d41bd40d187e23fdc06888568bbb47cc5c085bc8ba306440a145a99586050a2d2c10d222d160e326869a8acf20f444f8250893b011424e455d941a08a22abcf310b363ce408f45338a6639fa28bce351c4a0ad473944ef8392016c01444e395120c0452d44df85fe0bd44f644dd91761fd224ecb2b005e454a244d0d91b5d120637686e31259115e63a8d1b03fe356a22ac4df13bd0f5610e8b1887973ff41ba434b890226da19bc5e70ccd0abe6478cd0838b34a48878d3281132cf40e24005800a0204044429f9b7a0adc6c9409f8e1e027a044c00506320222089c64b0c421272044c11300aa02244fc426f81d203ca089c089000a07f402a898d07e608642c78acf244a0c341898113037a042c5d4411380aa2634567922500160fcc47483eb2486044c19b826f0bba0f4c5888997164e1084128879484df2bec5aa82c3170909761e9885c82a725ac57f8a6482231a9c5314089951a0012042c1531f45001602a91c3000a1644345869301120f9429c89e1123e2b3c2d58084811300148e186930d161a442c8853900aa27844c6891f159e16ac51a8387164a2d645b881c307522e145598b3f16c60114612802f01121e9c38b8101055e2d3415d8afa81d716a42ae40a980aa27e2002c13f149a1924002409f96721842002c13f00aa002c1f985390af6181c30283eb04ba027c0548127000902a6005805507e615ec303860507d6097404f853906360e140dd813702221bc40058b91091209bc1a583790152227428b84550e461d744828a5f01d60a7a1a5c11b023205b40d5860912760dfa137c2fd04dd03ae07580e921850a7e6148c6f236631e2137d28103db2b6c4aa409fa1f6027c0f6425d87d60fcc302857b0a72015400587410636049c00286050c0e15ec29c809f153223420f6c5651d66395c468830906f63cd42f14111829e0f2a04fc53903ae43ec04f8b250795027e0eb8b250b5a16a4171888080db023406f405580aa01b42cb91f900aa0c640364085964a26445b4406d8c92097402a8111010a1044137826b001602047a986f300da08a4020809f0b0624440b980410a820dd43a488cc810b0974798811100aa07f4137826b049e02141b8406d810201b4110408596d6225404082c118de021465b41118baa01543248313004501b60eb8b2501023d4c379900d03763c5c11486e71d8e250202ac06d00aa0974135824f001607b41f3807100ee0f9408885910afe29bc49383d5003e2d1c14f834b09c50a7e34c86271f1a22344bf829e87ab00a47ff811906e90d2e12e80550d5e002c0368539022207b41f3807100ee0f942c8826b0afe174448d89270696085c583829b07aa10544cb822f08962d1c013844d0c650f5643185a50582115a1a5c88d043a293c1518b48822301b40f683e507ce14e4127800b0ba2020c08881ed00da17547c1855700aa3d1c7fc800b0a7241fc0d2807707ce085c7dd834b0afa24ac4488415004e06044b6810b028d0d2e53b8a79060618ec6d841ed80da0f542bf853900aa0974137826b00161744493891b09ba0d2c37386ef0dfa1a647a981ed1eb60dd40d9811b02322444277897f1fce0a7a1a5c4dd04ba09ac137805500da0f541a585d1001615fc4938539123616441278f530de645640f6856712663f9c2258ed107c20f5c20a83ff168a238c6b945678a7236941b883e10822106c0418b75160e1e144e044dd94de0f521a5c06d07aa15fc29c805504ba002c357827f0ba2249c48d8f530de629bc58581ed03560d2c0fc43d580da14e402a800b0de617547c18f47034a06a47dd85571f3e24ac7fc8933138a241439e41ed99fa4974803406d84ba01b42ea805504d6159c34d8bc303da0f541f1841108361f1c22287e722da24cc3138f8d1f16237c4c98deb08ee379a1eac00b00aa159c12e806d0d3614fc2e8891b03da2f0c375807700e2)) (q (ReplayFast.packedGroup 6 0x94e52891ad18361d04537812d0e26161c129877507c2425c2b0909b0082273c3a445618e26183c057800b0bca3c0c47e8385166a273c123830702ee15d21c2c0411d7d094e09687130c1e02bc005858704a623f4389812d0c1e179c76e874103760e141f58059021a3bfc2b0816d1475158676e8f03015e182446a81aa84a71c4c0968edd0eea1d0460d81bb070a0cac7878f5d07d618242e8412d84a643e4389812d0c21094e302856121f217ac5288a6f0baa1c4c05780050836107c32489d71c0e324c14889b7139e3fcc129456194a204fc3898c1b21f230ec421861084b7163c12d454f8a7247da297cd9d0ac23702285c53f00aa176226dc22f14f2136c4bc8a71089e2a5226ac2611ded131601681d50e3a1d642278af888a317f42188c2308a2205224fcae31ef22b7223ec2110cf63df222ec8191de111463e78450879f082c28d43ad8a5617f476985a687130acc6cd408b81d23c1a035cf0f01160f0c03542d18f661c64023843105a20f3a1c3c191137506e60148609118a2ca42394191929606e40c8435d82a629e41ae8794864f0c9c5ab8dca864f11f42418df285f336746dd8dbd1b6634b46e084790a9a164a177c52f0761090622e883084672c742bc41bd923a128a0d1d14303462bec8a38b8480cf135468940039016203c3b5872d0466000c03341a3964a06f40d182ef05f22bec5bd8b511566090433788731ef2078217cc2ef027e2d42177c1a3037a0e241c282f10dd626fa0d1c06903461a448ac81a30d2206f41f286fd034e1abc225859112662da20d1c1bd05de0f940d182410d5e24145b842ef837a4564120c3891c4e2c940eb86f9070a2b5a0decb2503ae497c956901d164905a620f800482bb333c64682611c0902860508a1681a308243b28c02811302242384095812a05a2011c155070e06cc034800b0232046c068813f026e05744e983f101a204dc2f1815d012a046c08c8871062e05541c3806900161a440de836d047a09040bc8023029e1efc43392328047008c13c4241870e034409b85e302360464438815d037a06cc85041bd812a16c419380fe82bb06cc068831906220e1c0aa811b023204dc2f18871120601a4005893b062e04fc177836d02ee05744e281bd15da1bb4371858518d6090461d89b682bb0bbc1b6817702aa002c28a8507126a0be461d815d136e1c3c2ec81e285f31ac41c380ff0b22484a120c00b130e06f20aec5150a0e3d6c49740d1823604640aa8387036601a400582f9091e005c26284f10d721d1404680d1159a3e34150821d0b061a6c2a1853f085503461c38155098a13c417c81b30232046c247808d19ca0db44298069001624ec3a280170d72090424f83e702ba0a6c3df893901a105761c3815d1752145428386270c561a641d685d90855131612081b3070e055408c811b091e33f4177836d00ae165c24fc69b1ebe3d6c0ae424183660e1c0aa81190236123c04a824104761b54278849e891f01a4005804d12210be608d811902aa01a4005817b05f20bbc23f83391c4e1a642628891091d131608d8119070e06cc034800b10e209042a78910891f05ec177811b02aa0e1c0d980690016123c25d854f119608ec24fc55d00ad123e03486f3012a10d223fcf5f05361ac44f442ef82aa0bbc19a42f9823604640aa8387036601a40058acd19fa1b5431488711276226410e8f5f21950b5622285b1088d099e0188203156d07ae0fc850f163d06768288834829f1654096c0af05aa00141f083e700aa053c096857b0b22211430386050a72002c1e385cf0836104420f82671156067428584c505f207ac23f849f12f22b4c4828259036605b407981190c96123c0e791f310c5127e6fd805d0eb90b560a7857b015e01542c888450c0e181402b83e707ca223452882670a1626fc65f8da11b3e36a46958da705aa45aa0a7c605025a02bc005857b00aa181c29c8c1b06e6236c2e788f2825b181c0a7812c85f30be424f447f8016281423f808305f911fe7008df308fe37ea096c6050c0e2114057800b0a7215ec2908509098a015443683e10b220f1c20f86c3025a094417e899e8d8718143038845015e14e42bd805510da0f9c2c883c70836107c7d780af00161484262805706361c7c45c88e504963ab400f86c3023921b62bd80af108a181c302800504ce13142848cd6908b16442ca8389070a0c6c1c28389137e2d42414c0e9016d1fd6295820f008e146a3c2c13f200d1df6034811900211cf639b8ef88de301a402a45c78a5e171a2c9c67b0b251b760bb813d026e254a365c6e50e262b5a325c629256515e682e864b119e18942bc46c99d3a395c55546c780aa09e2250c0450402146a1ddc031224615420c2c031005a30a20b4d0ab0b620eea071c18501c605a2239c4a509421b9437684d508e5115e63a8caf08ad1b165be867b0cf23482361c1b301e6433a35cc13500291ace1bc81b706e51a4e11480568d1732f436e8d288cd317ac90546678c6a1a6a310c1d7211d177647580568ba326941f941e398d62b540f182a685530a9c154801f11b913d627a89e08b6b2abc7de90dc8b5349b4422416182c20dea2abc27516b608ec1ba4291852227522a8c03103a9146e0168f048493072c465824b049221c42f144cd82ee371221ac04b01bd0dfe6cb8c43041e32f2096c70b0a36) (ReplayFast.packedGroup 6 0x33e02b8269161e033c6de486b829e3c0a2dfc5bf22bd1846318886a82b3083c0ac4333829e184215cc2c3057109160fa84fb06660912466c1f5115d231e01e81c509dd1cf607485310aa23c1c3b080070e790f7604083dc8df3335462d84a11a791a5e8ed8c2289bf31f472e42039a7e080c70d438b88e23a747874207840e32d2173c6970a7e19a20cdc10b2249035602781bb00d2002c09f803901aa0e2c463819b05ce0a1443883a5073a1d2408686e3067a0de43df86f885cf013c06a838b027e04d40f9874705cd0e2e09f815182f643c206ac04f007204fc09a81bb00d2002c06a84df002a20d40a8838b011a0dac0bf40d5827e04d4027874701aa0b9c0f940d58e8e013c01c813f037601a400580d512460d3c0cd874b074a3e2c37187e709a6232612c8d9481ab1d1c09a804f0376185406a874b0bc9144e4298512918f00e4461418989a61f9c0c448c58c4e2b421b3c10b11cd092e1b3824a892b02bc00584948a3f147c86948b982761cca12fcdef1992093c12f879f0b2636e2455c1e9002911b6426846c8a3f093c1b0907b0a3d228604890b085bf0b7c172822090bb100442e489f94ee0c040a9489d8b2e3f1a2f9d24d19a5031613d80c50be5226e09b813500ad21d609b8014853b21d414e457990ea15e244cc8751ec9224643a9048910321d4767487f90ea4402400c8751001063643a818c8e6321d439846e190ea1b82403c875100d201643a88048fff21d43ff487b98d605dc67d436186c205dc869429f853e3332436c1b30c2a0922175c44d05d5219e1288b888a6b011489b44df82361cb203dc7231be233246448ddd0a6a0eea03ac07b0e82137c03a89b285d304fc4fa89b50fa20ba405d486382d605542b340f382e603ca42dc4f303f1216672c8ceb05763862422c06912c517fe09b813d0bfd207e0a7881f015e05a2421c4791b7520e633d820d1ecd0756016820103a91e368de8749004619221e0c52907811a8e1308c04853b0a74351878c906b01c447142d1810e0b42418c15b243210ea40ac069001621c411b8814903322bc1a0404b80d2002c02580d711c5205646581aa8b07140c2878582901f106c002480b8e8a248a3fdc569115d133e20984ce86ab0d5c1aa898a8fe3425c17e44418bd211022b0c56103fe08346af45619a3e081c65941a38346158234ec1a30d391ef60d1885883d7068c0f541b9834606e2247c1a3091d1e060d1885a8e8b068c3a2461583461852239c1a308e513d60d184f48c97068c32540f3834603ca058c1a3016103360d180cc8abb068c2ae40eb834603aa356c1a30d5905d60d181748d13068c48445a78346169a314c1a31611183e0d18b0688c7068c23146098346247a240c1a3090116f60d18aba8b1b068c455434f83460d3a2c0c1a311d914260d1868889f7068c48144f3834618a2278c1a30c1113a60d185bc811f068c04744bd8346142225cc1a309f510de0d184f28813068c2784289834613a2026c1a3009903fe0d180fe850f068c21b41c5834610220d5c1a30355008632487bd007a1e041348091038a47e40d181cb08c61a3429d858d0b02142408e810900420a1c14484f0838b068c3de803d0e92071429d84631f1a02443c0826921e2072c3f3811d1df627a458381f9021a042401086230bea0a240ce860f09e22bcc13f84e70fe107163c084b904d212f47af81c4897b1ef477d41c5807a02440e5802902122a940e244b98f7a1e04134826d046a12f48de8f8d0ff622bc1ca80ad009e04ec25c47fba1e2033c75389e28fe30a444a647cf8346072c59147bf89ce105c57947bd81821e060348649154a29cc011907a868333ec4d989b1135e0d048484765801e1e023a0c741068a13f4155831107a11d063a083450622095a3a0cf8d054219340118f8d0e821d1e01c87488e8314ec1888692868b29bc1a1c37300460dea087c34313160d1408742478346092c1238a0901aa10da276c00f09d91cce0d18615069d1cb60d181b30fe113b600f84ec8e43049c00a471f83462af238ec41304e90676818819d01f50ab622982ac8bdf12ec2f74703825a0c6a358d12b1dbe3e8a1d6c9f10e910b5686285b705a909362f490c5168105661d68747175500860108521049a1ac40ac425584aa457a2a6c069000901f603e83e300090cd6020803d085908f611e823b1071067611a833503360672068c54d01a1152e6f6854b1ba51bf6298852b1c11045e08b84ee8df700b41008ab68d8f01a436346f980aa09d2375c27104f1171e2d185c68d3b13a434e46dd9276111a361cc9101d237ba032c0450cea01947bc861c8d73158c49e461d84121872357c14f2265185e074802b0e5e1ce403180071df10f466ce8257198246f437d42cb859a0b2c17890728003152c8bd8ad9101600041e8460f8dde105c91685ae8c0f1b8c579451d8a2a1472302c14f0ff517fe0d18616834f450c3904095834e02522c9c1a30db9006e00d85928973068c25c43378af60cda2f3c053134d17960fc850f0392140c39981f2835307f40d44295806e0a52187c30f0451169e0e589d28a3b14744644593801a21ea03fc07f0f790d2601083488b0b068c4a945138a2617fa2bcc3810e061954370425384f203ea096c12d04a618322bac775212d1586123824b147e18521b8cf1f06e1094e129813f14a1))) (q (q (ReplayFast.packedGroup 6 0x146f6852b0b4a0e14644879f02c60eea00bc0170f8e379a00bc00500be0fc402085431bda3324107852b038237a422c83af08ee37ac20d841d118a103c6f78c8901f21e7c6c78ddd0d46002c1dd861f0b421d640b187b30eaa04748c08545027a007c0e2842f0d1208cc79a4005999237a40448de7000a11e423b847b1b8e37ac6f8841b083a0f841f38def0f3e374c6278531008e0f3c9568da4800b33240028da505820acc6f88d8f0a7646c2002c017027e02241f5807f1b8e332486e87b10ec614dc6278d311e3e01140ea915101c2001203fc2190ac61b647998919087a16341694017802e37ac0448de71bd2010420d841d07c21e7c6e9848d1a0a280c13c92ad02f61d24169401782064ab4081853b1992005c6e380351b4a01fc6278b3b21ba3bdc15982bd23661ec46c78db91a621cbc0e6810b0c4e389c8de918305ca060419690bb24fe1a34075407f9b4a040c29d80891bce33246f4803905660af46c78db90216189c713918300fe0b3c10e83e51a62085c2bb8dd2836b40b413e8a851b71040e6648df1155a04fc6f88cc913fa33246f880891bce37a400b8dc7189e30943d68809058636e43d588170c3215a45b3810b1dfe15346f7879f0d82190c87585c90ce219cc2cf859d1101005e26c8cc9002e040c6f882c1032f02146d241038082022420f83e708220f843c68102802f14f402080891bce37a400b8df107ce0f846e98197036a2abc6c791cd1c4e33f43a441b59992313c01687e10e5e4ab459d9144832f37a41168992802f33246f785310112379c31a861907ce313c1608da5002e1d8441582c30c8636e4169866f032e34c40ea806904bd065e08580410ab6086c16e819b1662212c7e681f4802f02246f38cc907ce313c1608da50c3237a43dd87df07c2374c0238aaf091a0b5c6c7845f079a34c4085840b096a12dc2179179002e065c6ee4089999202246d282c11be218944f44089851e06d466489311be20a8c4988088854737ac6f786c11bd212146e390dd0f56205c16182bb074e36e46c786511ad90a3e0da80851b4a332412ac2c122d237c20dac1b504aa01a44078ab484ab06d40868255051e33246e38b271bde37c41618db9027e3bfc1f58c890f3e1354169837103fa3cca147c1b501130f8404482d284ab2ad40daccc9126236948b481b50042371a0daccc9033b23140ce4021954637746f785a1221a12d40da916b1ada1e9c3d983fd010e008464441a78a8e15244484005800a097a0cec2b31b1d06060c08c4e833318d46e38de9164e0f0433a8840830345146e941699a26060205ecae320d20f0204fc1272009026603880770ded0216034800500aa15040208169010a26342ec807b138a0eb43958741051d01ee0348055000a15040429225131a2b3c03d813f07e213d4189889d17521b3c15587d0810b01ec0a7813f07e101f6050805d12c501ee034800507c201f40b480550a8210440428acf131a490c905922500f6456c1a38f8110ae1ae44458c3b120a0c5c2848311138a14645d486cf13320944174407b80d201540028541010a4894905898d159e0f8403e81690082104400583d907a606646898b1b09463b7c4fc86e5034e01ec09e80050822002c2a08055159e066425186e507b6489490583e100fa29745d4822510ae0d240ce82a31b7101ee18981bb0d72220c3448c3b02c624cc03d4085825a173c034800507c201f40208541082202641128085001608942b28521168602f428e8137027a215c30a88711f990266034800507c201f402a80410a821044005809f0aca395c590805b21f619a4086802910e22d2404c813d0355027e0348055000a0f8444b85cf00fa05a42a08411001630ec12a8fed1116027c34283370a420c6c90186ae813f241404f8023027a13c41b98567136d0fee1fd807f0d6105a603481688fbb25d43ca835b02a51c8633f899a8c97334c15d8d988c730bc41b38e948c1329e41178a770c7236c22e2c3e700ad163630786488ae30314763455187fe1fa21c4caef1c05045608a91fa86cf0b041c442a38546107c1f942a3839203e43788005131a2b3c304841104ba197c2c6822f0f2a29e453b86390ed9095602a80050836107c0a785f904aa22bc6468e03199e34dc2958ffb10221d8c2a8857106f636fa149c5711301095645782908143028450240b9a18a02e20d0c2a30635033e09f80158b2a21ac37281a100ae0054094910a802b16540d0805707ce02bc067814f162617ac2fc80151b3e32fc6d7853722d61eac40b82551ac60a4c3b382fc8527015c00588a1166620d200ac5eb0b2a068402b85c510d61c4c372814f015e002c467855b161600541bd8293107a228467d42938b2a0684435871300e9068643586e50bd61c842ca886b0e26068458989be834321ac38985950bd61ff40d086f31ea63b647fe864b03660dd43ee41a190d61c4c58985eb015e002c2e2888d05263c6c27681a1046a248c00a83670c920d4c1ba88868ffb21ac37285eb0e4307bc803872106cf00e41b347218bd607bc057800b0e4221ac37290070e26053c3798ffd02161ff44a140cf9b5221ac38986e50b2a033c467cb1312ad033e2f580cf0b8a21ac37280af0016223480387210e8d033e4358713029e16542f580570de63b647e68ffd0ab62c2c0a181b3019e015c3798ffd24c9) (ReplayFast.packedGroup 6 0x6ac4388069001624ec042850d0d5a173c0b485c506770004153c8af126505a6146808f02f60214552851502d20dac8e8801282d30a34047816d0a2a05ec034800b0a1a16ac2828501154a05a4042817706e60c7401184e30c5d0a3603e889b0232046c2d6886c811f023c10fc069101e02120bcc16f02aa055c15580a11b7d023e0d9839d011e01f403a8d9d0556008c586807f1b61023e03e889b0232046c0d9817904a205ac047848e82f309440bc808480fb046408d833b026e01f40ba8871027e087c16983f084fb192413e407d8676021403e821f0c1909f603f80a11ce501f613e8347217a0d1c13e833b026e04fc18c8119023606cc034800b0c920a9c0c8800114f224ec14385ff0976055c146826300f90a9e19d81370232046c0d98069001621c443a82a70bdd0d1e042833a84fb01a4005811902360cec079893b10e205b40bb817b026e04fc18c821f03660894169827d09e6179c28792b511c63e0404b8a31010a192413a8c6b05fa028403f8e928677020410f8228854f01a400588aa84872a1c53591ab14b5087e04092790b2e046408d81b300d2002c324833b06262b141d28f2b1ea6123c0bd836b0dce0a9c2ae8b490486027412d821f06a50cee04092790232046c0d9806900160d1c49d833b1ea6123c2ae8fcb0bea0274768434d87c22d1a1a4c403084d0cee040813704360cea1a3c5970c9202042ca81fd00d20d1c10d800114f22ba40a98cd518b634f41ac81e11b8a1ca40bd81770eb602146498bab1c190d1e32480690002227c304433b8232046c034800b12760e7c39643379cbe229c6d44333805e00d4616432d86ce15aa15cc2b91c3d0c9e0408246864b1ad43bf432188f216d217cc5e90929012e02586f2849b165412642e98cba1a72147c503051d006e331851c8033006400d42e5915e0be20f1c24f03c50b8637a88d885af44c426842d390ae08a2167c561104d038e0d680e2851f143c495420787fe13e20e5c4df051e083410341c98392143c0e581f8854726349218988839714543138a4e80b306ec02c814282cb05941b381cb18ed0a3e3b98d20850b02647a9428381821b1a132c35b014e099213ec1b324f212e2133c6f317ed097e71f86751c85095627c88ae84a717a41998edc8167030405981b302d61df424740bd8a5202f2124c3271bea37ec23c8dcc848f165c1f9423399aa38346e88c930c2603da116c27f1129085e08d800e828f1a2c15d80d8801f1bc40074013828e0d9c19d8cd4801f010401e842d117a081401c800d001e2c742e8400f801e010401e8205099209d433e842d117a000419080390026003432483f30ba23d745978edf0dca1dd42c7858114f208bc499864101b107561708285035507368e8836683970ad463841c1808200f410241b580d206d4048803d20f213fc08583091fde09220dac03d0396030477d87490dee224c7d741a79df6042c3a3882d0bee050a0cec3c507d106662bd866c832f0cfc129418b86ce03d20c1c443097a19320c0c61908f61234230417da47a002c36e409b927600a404d8ed0822f18e442c4103a1ea026e04d81aa81f33a7408b86d681d71c1c0c586cc81c3058c306889708223fb40508e03191a333c6d58de1041a14ac1dd40cb85560f42044c6a905320d341924087883609c203fca19140d01ee72b855f089500c622286dd021627ca010c44f151d00160348741002248fa000cde9000a37b4000866f0cea19246f84001804201ec20f802100f6021c6c788c51be2106c6f585bb000a01fc0008cc91bda14ac5b3808919923224018802100f623146f8800500fe37b416091d71b4a2bdc12787230b5a0ca412340898ebe1d6c404871b1a0213dc2b986bf0d7a069a043ccc9004201ec20d82b3032d01ee03d82d31992001403d8ab1039a37a46f68df10cea0084020807f0a561d24034813f04be313c0c186fb0a36374c698804310ea214203dc0210a8601ec8d88d8e80f71924002807f000233241598da506322752010c00500fe00046648dc71dee0084816827d0f3e36e41418a84804300846f58dc70002332400290dd0f521c6c3d68809006a01fc6f68de916ce16ec03d8df1033219d42a385491a0213dc35f86bd112101ee010808700f6021c29f80011992371c0028ded21ba1ea438d8627239a34c4439866f0c8d021e29f80011992371c002807f1dee093c86e87a90e3600d46f6852b1bd2369434980bd0cf620e415982bd04aa00e469884f70a8a152c6c78db9039217e4085862701960fdc1fd40219992001403f8021010e369416082b31be21cd46c74087800a470a03fcb4f027e135a010cdc70002332477b902d04fa1e7c6dc803d002f01a40be4001800a33246f480011b8e2c9c24184791bd6379c551810d221a12d400b8021027e445c5a78086802f00045938de91b8e11e48b48de6800300146f68de9002e369426b867b0112379c03f8deb090a37c42a1910d229e45a424584b5021a010466480051bda14ac0708c890f3e021c1338001080e34c42778dd281c3122c0208cc9000a37b4295841300d2002c1ec8dd3036a0002043cddd1bde32245d580870e9901fe00b80891bce001426b807e811337a400b8da5199211ec0ce8df0802f005c09f8c4e802f00146f68cc91bd2083c00b8df1090a11ec6f58de700ff103c6ee841b1992)) (q (ReplayFast.packedGroup 6 0x197c83a41b9889e3cda04fc5fb0d76201a03dca1100a707cc029807a81331bc405a8428804b087c0dd83a50e221c4c37889f9131a490c37186e5073a01a4005800906f202640128285013e0cf42d68acf13c2153c0ce840903562a140f2409f938a027c08582ed1e2e1b54040807710950266004806900161bc4208841f0a8201042ec8acf03721d1c04c8aec837306ec2f841b591d22f0a0d5ca530001009620a80250a9a054427390f1025a0de44c683c3021a3e0424d8f2a804b105413882171772139c77d811d1ee600940868606834316542cb80a980d202a20c5c0090935060e209844482ff0da427e4179a50a315a087c65b0c65006e72b824c801f053c00480f304f2003c057801b08260f846788e9f23d617fa00dc0f3042e1dd4007859507aa1d240968ad6801f0024057800b01e6053c1398239033209e42c3857b0306043c2f58b130b2a003c209841d007e0c6c0f784c7116606845cb400f815e002c079814f04e608e40cc8b5b04f2033c2bd85eb07d6003c00d8f35172204f4463410f96261922079c14f02f200240bf808f01e6109c2db842d09ce22f48cc8a0502de04b408740f3811e053c3ba85950b2215ec0bc817f07ce0f8407981f505ba1fc414f40f38eea02bc3f8928101e5023e004808e82ff00240a78179030605fc06780fb13a221120c1c14f10f105fe05785eb1666002483c4179849e20f467d80af001241ea010c0690eba00845364175922a26aa0b7cdbd108636ca0b6c07100d2002c491416b82961aa444c41698206109a0b1c3370d3627920abc10b00120472099c2ad1305046e108820905b503d607a818b19b5015608d805502aa16ac099415580aa046c22285ed026727841f4411b80aa1504208920b088904665ea91b9098503ce36381ec81c30c9429040a19eba34141f090f6811f01a409e81370b09021e0c183de810b207c306407d915e175a026c36f05050026026800900d2015403ac27302ee09d2026c0090232046c0d9804d102a05ac0b686c6809b01d403e8177001209ac0269139085101f600480c10366002403a827904da16b421f4075801201a402a80090232445c3ab404d82aa0134004836d036601d40bf808704f101d60608008809b00245dc800900d20154004836d04e6008c324800902aa01f408c811b036601a4005823b11c60134279827f13ae093c034800b1b6226fc11e85230df1002603e8119023606cc034800b11360214004808f02aa008c2f186491276028403a887b0c2a179c026827f111227944ec84cd0f6d01d6324807f00ea36c2050c36b21e1023e042807d1136046408d81b3011e06ac43884e910f6046403e889b0012028408d81b3011e06ac4388373068e03cc07081330c9201fc1a58d4e82670284537837281e7427c7fc40e18142046408d807d113606cc04781ab10e200241b9834714de3e442888970814301f444d81b30232046c04781ab10e213a4004808521e20aac6ce887b00e9023e004816d21e2055c0b6816f001201f4155808f00ea028471a408f82da05ac004808500fa226c08c811b04c621b428a8aa5127d002609f808500fa226c08c811b036600240b7817b02ea21c404780e100461d0427482ab213613ec05d834081c3023c08c811b00fa226c004817510e2445c042817b107a05bc09f81b30c9201fc7008dc505fa14647cf86ad01b1023e08c811b00fa226c004817510e2445c042817b107a05bc09f81b3062e0c248d6807f09f633547068c5b01b234f429880450a35002609f808500fa226c08c811b0366002418b8309235a023c438828701e612ec0ab886304fa426c05088b4811f023c43d807f1c0e335470685310142055c27d86f8811f13a41b581b510a50026042807d1136046408d81b300d2002c04781ab10e224ec00480e110f60d8443685a70b6213a42db85e70a1a141401184730b3222bc48240e18012038403e81190236226c0d9808f035621c409f808502660c6c03f8e0719aa383470080a10a620bf485286f91cae1292099c119023601f444d81b3011e06ac438808500461d041b982ab09f602ec1c340e180d2002c08c811b00fa226c0d9808f035624ec43880850c921f9c3478aa50b7a3c7401187410d5a21b48e888af06e60d02004c119023601f444d81b3011e06ac4388085001219243f38aa500461d04348824b0d5a0dcc8dd8818801317e4034800b0232046c03e889b0366023c0d5893b10e204fc04280e110f60d84436861509d216dc2f3850d0a0a14540dc802308da241406c8133039e1214653800903b6288a070c119023601f444d81b3011e06ac438813f010a058c070817706e6008c03f8e0719aa383464980a10a6206147f085bf0b6e35da070c191142d023e0b6886302f10216146808f02f602140b4828d011e01f408c811b113606cc0b681ab10e201a4005893b01c2490c4f086ad067506de499800081c30a34047807d0232046c44d81b302da06ac4388069001605dc0bd81b70d66008c3248359160a13cc31488f111c6025c844842506e203843b682af0cee279454481cf05fe234c6674359851a023c03e81190d66008c0db816902ee05ec034800b06b20e2c4af8371137e174c4bb43719b5622a405043598c92004a1a3c16d02ee05ec03e81b3160a144c356416980fa0a34047817b0232046c44d81b302da) (ReplayFast.packedGroup 6 0xcee0058554852b002c14a433780162cba192c00b0e1500460348010861701a42c242278016089a069c00b01a50bce0348a7885db002c4c142e780161d4a172c06912e90b76005837685b7002c426422f80d208ba16bc00b11650b260348932855f002c34342ad80162512155c0690cfd009e0058026854f002c235429b80162dca149c0690f290a460058f92851f002c36b428d80d2492a142c00b120d0a0e03490b084df01a483c426d80d229da135c0691dad098e00588ca818701a406140df80d2037a014c00b005108f60348964844701a43ae41fb80d225ea0dec06912b906de034894e836701a44b5400b80d2002a0d0d1e10d6d065e36d87251f2a2cb20c7c1bd165d0626086818a811701f44f14007805a03a4003808a82f311dc8b7417585fe0c044f2414f8b2a01f2087c625050503d60288b1481c300e445c40af801622c47f68d1080fb1834028c14f043e489c0708b43019617542e785d3015e002c10f83f30c0a00940288039001204ec09a858501ea1f3403e88af06f6448414982e481eb002480382eb06f642ec30a80fb0a5e219a070c0cb07d101f6111807c819701040ab80cb04c6087c07086f101ea0f8c34940f5883607bc06586f10822087c66b82d700d2002c00081170082150401884da81c3038420d821f022e03d466b81ef0082032c2a080690de20f84005841100620b5c26d40e1843e06841f3826a8197053c10f80e119ae20dc378864922da44cc1428175019503860f780af0016150480580e111fa409c07fc00906f50386057800b04d902e6956827e814b021c09d813d008206cc0dd8193031e057c034800b01c2150c3a48f8d03de3bec58e81890172029419c833d04da00045428429237e0a3c12c837b049e08d40fd8ccf18aa3234702827f0e7902e6020811d003e3bec07f859707c2171430792b30de209fc05c8413088e06da05cc42904ea02e42d740ff9df62f0c1f8858307be3b44209841104b20dd48188cf71cce31847388e6f02b23272070c087027a06cc0c7815f053601040f784d304b21d2408b408781fe05e40f78b1d027e002402083f101c2150c34784371df61f9c04340e182f20c641258f8d01fe04fc1f88eb303de002418b821f02be01a400586951006043c0008197047a0dec2d98259186624cc1e284530afa03820cbc19710c230c20cbc29111c103fe0bc813f00820c641258f8d02be4ab42bf80ff04de000207fc53d00d2002c0bc821f02be4ab41f081ef00120c5c12589f3088a03fc20983ff130e065c12c823d1b7d09be004806912ea08bc4998a79086e1904270886f15f905e6004824b1f1a057c034800b008205e41378f5f08220a3403880810e8a202c1a785830f2621bc12c800108ae0e244f1428d8de610da137c00907ce1bcc058417982f20104004843682f31bcc1f385830de60f8c1f38bc3088a02041258f8d00d221bc19d415f849601a4005828d055609bc0bc870f043e057c305426f8d1e150c25e8aa50fce14820bcc00102be0a3418c831100d204fc1f88eb3054e0a3418c831102be04fc1f88eb3043e10bc457841d13c605e41378e8c8557057c40186ef00d2002c20783c700121f1c2738efb15e50a7e0348009027a1a220afc57f0a7a01a40058041001207bc77d840f02be139a146c06900160a3429e83e10afe0f9c004831f1ea6103c14f8f8d08e2265214fc28d07c20f9c379840f088e01a42c885970afe002477d81f9000209fc499428da3f2000434d88c51f1a2f0c20d8e3d081e0a3403486f307e23b447598362851b1a6c020840f00123d7c034800b00e20f8c18f914f15e6139a032c20900c90a1610f82e68507043458b8f7e84fb3f2c895427184522792136c21f0de20774324426b8de2015a131d16d0de2263212ec08113c9093602083a0849701040ab424395520dea11ec009061508ee76681310cca3dfa11cc217089907ce11a86b683bf1a6c03e41dd954a181454b41af99be0ad468c41758a2a188c3138fce823317b476840bb81762b1a079c175134103be36380f281571454200825c800f001c05540ed90ba096a068c1b1035e2542044c0c90bbe3c9c7f540038012000c5258a6f14b62a1c4d08ac10f321e3c545814b17ce022414b8f8d146d000e4b98a6f14b62a1c01189a1000608bc0f28a7f01a2288c2248fe507ea2a0c08c8a8a81a306c401189a106ae3f643cc8f2d0f3a1e1c3d0870d06fa1784063883b1e96075c1158acd146e0bcc0908659211a06343ff8061852e0182052c9871ebd000e5438a6f12e6000c51180231342296c38680a5019229ac06880ef20de2812068c97314de2a1c0018a23014a032453581e514fe296c0d8802313420d5c7ec879d0f0e1e0c0688a3705e6188487240a594b606c4543802313420d5c7ec87a10f961d0c3ce87870f061c3433788f7200603b450280a501a228dc179906f048629ac456843b0a4a0f247be831f0412439453f40d186ae244c48b866f1f1a0c4494c8a8b052e275417f82c51b520b240e9820f096618dc64f85db0fc9000e01189a1063a296c3868973036219bc2f080c711ee0d5c7798fd90b521e843cc85250e863cb400187a501a220ea001c1b10b52149406385e10e1a0bcc85c8fd71596168c10481df03ba000c2b94021895200820f7c009070905561e9815483db28cc32c8a6083cb)))) (q (q (q (ReplayFast.packedGroup 6 0x26fa048c52d0251021619e87bc80db04b407f400f8136021403e800f003200dc038801500da043c048826301c1043e08780850012014409d813504e60c2a087c009025a0dec042812d026201c401b8269016a0712007c085029e1e04007812d0012043c1418269026220343814085825a064c1f58009010a01f42c8857b0032053c381803d0bfe3a7c14f8f35021a3b7a0c9c07d0012104c01f857b0b0e10740c982591df60b5a0c9c00910c21074042807d029e16441f08703167a15a417881b703260e2c54541b780fa02149568e06832718ec3208a88810b064c2c880850327192401e816f82ae004a0a8c009133504a622e882282270dec07d8c4681fb4ab407e8da9022629bc2cb815305fe0b22089c9e900224ab407e83590526085c6d48009034a020437988c3070903f600482e50a76044c11780fd0042453c537868d05e6054c1af824902de139c1ba91b1068607cc38f40fd8a76044c0948f9f01fa0c9c1db831f163a0a9c164819302760f6c312846304fe15c40fb40fd8a76446c07e41138a860294089802081fb417419b4021804209b2078c1511e2e1d1c3a540b3816a155a00dc01b1b3d009e192828e803731140db8001016602046d480270036104c1f380f10cde008412a887681e3104c1f183e7167a425c37286ed0dea11d422280fc804f006c0138da901e204a41f184a50cc62cf442483e70522100407ec8af059103c6337802110ee01ee038803b07ce100420183c5115e01ec3f982ea804f0f8c8a480268043008411740279b520f9c07e825f0d8a009c078843104c23b140e040b3836e31140598da303920f9c5a191930012103c544864912d22a7c3208e5883930724052826c83930f9c0088adf081e0ffc00490131b5502ce05983e307ce36b42288da0816700ec008824f039222ec0598362839300443b341c187ce3974130869707c6390a0dbc0111b5d022e1148395011506d60dc91ab0fea20c20d7cc5919a6078469d40b9817212b4940848701b1060e33a861c82f74ab462240a98a0a02a20aac051159d04ce0288774826301448e54117841214d208ac0110409042632b829c820b004445e40f98402131207ac507039102ae33580f8815314541bb4069857631fa007c00f00f9019e15581b706e101566d4832d035d012e7c58f5310b5009e45f88a5121d004637880510002032c013822f004a00444c6835d00961394689817b02dd012e028898d248609244cb811509020a6c033401180020144013822f01961bc40258419084200441248997178e120401e8068809700040288027004a1bc4149822f009614e456788ee80970004028802505ca0aac378836d02a60a4c065804b0546265a025c051043e16ec26c82f30fae1e6c40d863d0da2199c136402781961bc4028821f004e012c05480ab132e2a242378539131a01543e0922507a623ea055c05113f102a602586f100a210544c681551f01012e01380cb0de2014410f804b082a27e402a80a907e6020427c81de81531bc4028821f13c204641f286f2809712ac013802501961bc410f824915122814054846f0a72296c05589a1009603d2055c56900a22a1c10f85bb0556301c1ad879b24de1dc42f08a23211e3f2c7a3822b03ce09944ac82231b5102a602880a8804f032c3788051004e02ac124800281571bc4028821f082a26340da84450156041434d40ab843e1bc40ee402780a2087c0558415131a06d40138ed08157014410f80ab0d360154082c3e50bb902ae028853f09020d1c31285ab015623ea07ac0510bb2482c53a40dd842e055a06bcb5b0471028605283ee813701441a8401f8b0e1654028801f002a04c404d81f103de028204dc07107ca341484b808302da0dac11f82dc803f1654028805707ca15d200dc3e700f9006604d80511146094c389801b003e002437186e50bd2006417c83c502120434085864906a60ce4099903101ba035c1cf807c81af19242f48051083a060c26788471cae096456b8516813701444518253003e002437185e900320be4086810b040a19241a9834b01ea11040cc82592386045a00fc0090381006e129871301fe085c04d82530e261b8c2f48019038a035c08280510bd2006412986e30e26211c04d81c5003e21f419d8e5700361d140f8826700f90716004844d00520424910409b80a2002400d83610c1a099c102401b84a61c4c02888a30bd200640048137027a0dec42382170136071408580dd0d96006c306426787ce0f8413341c5838a026a1cfc58703320ddc2008468873b085c473801f05d50e460dd831301023ca21c5ca69153e0e4454941b7836206da0cfccd9170d063e2f98dce8017002c0c7410f8016067a057c00b021d01a603480ae81c3002c07040d180d203421c4c00b15e102ae00580aa83bb002c0ee40ed801603b20dac00b0369000e034800282ab01a40aa4195801606520d5c06903550a8e00582a280ab01a402a4387801626e21c2c069113d0d76034835c81f3002c07c437980d2259a018c00b00610666005819886ef002c42e409b8016026a1b8c0690e410db603487dc86d7002c405436380d222821b0c069150901b6034806c86b301a428f434f80161cca099c00b02650d2e00587be84b7002c12d434780d2142a1a0c0690b2504ae005812a867b01a421a415380d2054a041c00b0105) (ReplayFast.packedGroup 6 0x36cc15d802e814313b411b85e4813f279c0048001139a0df403380cb0e0a024c0f289db130a0d7c7ed87a10f323cb40de809f040e3f941ff8acd137a270c2f080c70502048432c887f031a08ac3ff89c9028a1a840d0409f837a0d7c0658fdb0f421e5c3a887a306fa1c1422a89df01c603ac81283b50982125c04f400f801e0282069c00f032d034600780d0819f003c4324003801e000a065c00f13c5008600780208187003c50940bd801e0e1205bc00f121502be0078152814f003c09740a5801e0bca04dc00f1f75025e00781a48127003c1644091801e0a4a046c00f0e49022e007907e810f003c7ca4085801e166203ec00f135101ee00781fa80db003c5324065801e28a2031c00f1539016e007813d00b6021c324405ba55a470a028c00f000201442098035043e107402d819105e5016e1e2803f043e00240478361016a07bc09f85ff1df604dc1f880df16a6002e145800b1705014620e83c5082615f401f80db05ae00240ab88c8806b013c01a803b07c60674209800f0d3600ac0d5404f88de1a6c01a825d001e00d4008804f08521a6c0fe807b0355013e007803507c60674000846f0d3600ec207802b04d900d601a804f1b5a0b04705404f801e0e5411489e3009e0002019c46f0065013e06580458bfa001201ac00f0002334406580050bfa022c01d8cbf19aa19dc34d8ccd07c600d46678485150d00d60078cc519aa0004543847b1996103c0868cc702fa10c453d4033872a09c2018c83d04f200244c58365142d00be77e87ab102e1ec439c87a70ed614b43d78b5d22fe44742e580e720e100ae0be810d0061009e0078a8680330ae43e882b71b35001e0ac8000800b001c62c8005004e3832002cdff000e31640028dcf19a623146cc813f056636ba002c00718b2001423c81891bed0016007802b1b5e00647068cd3000e3164019853b000a07fc1f28d3b043a431407e8000800b334c77b82b3049e366415e802f1b8605dc00290ba806700ac6d780191c1a334c01a800718b200e47048489017a34ec77b82bd0566013c1278dc31b321134017808d23221022015c007027e3162013c045027e36ba00cccd3000e316409f82c11b5d001e6ff805f004e001c1148daf19a61bf40168c5f1c12127c33d847d0d2634ec4f28dd900b63acc72b8bc30cc20e72003c02b1922009c66986fd00be317c70480071bfe0064706802b107a31ac0138e0919221b0c03280328033011c00c4007980a1d8439b80070001011e00780a50c91007e00780a4803300ac0138cd3005a017c62f8dcf031e45ac127883d18d61ec439791451bb2007c70680191a76011c197805100c6395c187864880c70cbc09e81d480a31f54143404799a600b40138dcf22d61ec4397805f18be45146ec80191a76016c2b2802b031e007c7068c6b107a093c1b98ead038e0e640fc83150c910066013805f18be0064704402f95aa46f200fccd31b9e45ac3d4871b0056009c02f8c5f031e31ac41e8dff1c12192c0c1801e8057009c02f8c5f005e063c127802b0d2500be6ff803d004e334c37e802d00be317c704841d082600bc6d78229093e11f40b18d3b1bb2150c0578b20805f009c000841d1c0a104c6f1803d19a638240158c050eb21d8438c87d90fda455c6ec802f1c1a19d424284b2805f378c7028543015e055c6fb81791b3100ae004803d049e0d041358cfa804f00040138dcf1bfe00ac283858f0b1614ec6698e0d008e00bc64886c3084e20a48ba8d3b0ac6088a017c03d005d011e19a802f82ae192a015cdff004e373c017802b1c0a10b419a84230906024c1de87b10e5e003c6698e050906017c00481af0186000c127886503523bda015c00f004e017c6e7802b0d86334c8b587b10e5e06bc02388651b5e0b043248e0c808f0fac20b82470b4a2b92015c00f004e373c6698537016e213c79c8d3b008607f41058f9525660c446d7402787c237640008047004e10742078c910d86378c01582d10e4e018a013ce05001e00041f08dff00a2009c11780fd090a3832013c53d021a0f84020817d07fe10041a68027233d01466ff80011bb237dc23b848d001e29fc36f822e808b0b0466940338c96007e0cd8d3a8033011453e83b11b9d003e007807c802b159424884ee801f005400780ef00320664096800900a20c8c0364019802a006400780510a2a007c1f38071027201dc0a0842701a6040c0678084803f007c1e38015025a002400c800f00a203bc0368aa9053d007e00a801f0a2a161c0048019001e0144213842d07d6041426583370ba204f4278401f8012003c028801f0a2a005400c8c0f081a025c143401f89ce10a200ac0090032007c00a80330a2a1d942064033803e006400a91bf0066103c1f385910b0e0024000800f00a217e412c86451ae232347028c550122381a00fc03307c204b400f809b167a049c1f38f530af6161c004800f00a210a427380a3844e0b6c28a8610803f00cc1f38591001e36a400f8b37044501268cf8d130cc6425a00ac033081e053c00a83e71ea61bcc1f083c70af6161c1c48407080a0434318823b070d00ce0968051001e109c2c88009029e17e4099801507aa07c47fc83e500e201dc04d90971b5236bc6408da11b3e34ac11180f31dfa00cc05183ab0092070c05387a70b8e1c5c6b18101013a00a204dc591029e)) (q (ReplayFast.packedGroup 6 0x86014802307ce00845dc86f3037602c2010c02b0b2e00a41f083e700121bcc020800103de34140168da90042055c862844b05c20882016c3e7005200ac00080410de6165c011801107c214f405e87b905da01cc22383a3013a1c72015c02900560f1c0b7402b803e026a014c0010a7a0f8401192ad003e033c014803f03de002420e8413013200ac17381570bfe3bec06f8b5300420d844cf402980820f9c1f08023255a14f400f80cf005207bc95683e102ae341411183068053093c0088279000a1d3c296802901d231bc6438c791d1a00b407c8201049a0afc02e40298082055c08f4023803e0f8429e8001009e0f1c04880a9168e0abc0618023255a00441f380cf05fa37fc6298dd71c02333469a852d01f1008e1f380570082165c1f0853d009e000450a8091168e02a40768195055e1b4c4fd82fd13de0bec6d4401d943e28ac1d98a24802f19246d8400f82ea000e534800302a2013c4fd89cd0046003c51982f5002d003e011801d02a20d940018a59015e0aac02789fb0366014c4e6866100523fe40938fa3001e15a4108820d0d363cdc31a873f0f060b2a007c6611ff2075c803829700da1c142ef82ab0366004404487c307ea209440e87431e5a1e3c0dc8ba517ce017c50f8a47001e11fc15080c480531984530806d0e0a29642ef80af0366009c6d48ff91ea6049c7d1800f0ad2162c2bf808901d61f0c1fa848d104a028c3cb84c114c5008e00e815106ca000c52c80af055601b40d98053139a008c59e8ee507920a5c075843b0f8a15a4108820f0f921a6c3c182c68047122c00e8053036601b40018a59015e19bc4e68a3305ea02540138da909621fac18f87ad07923acc00f80eb171e01ba00ec06d000629640578151009e27ec0d98053139a0bc41888017063e0f2475987fb01d5005e5198381036601b43828a590192177c05782ab11f223d453081ed024205ac0848a47002e00743c587890f0e1f2c0c68821100205340a486010c061a942e08438803b04841c0806d0e0a29642ef80af003a423408d8a1f052e22040f98110802f04841c081b314b2032403685df015e3cdc3e9873f0e76287c3c387310ffe08d4030908c800729a4029802302a2013c4fd806d0e0a079415580110006059c3208a470fee298c7f183ff02be109c06d81870786022c05f80170e2a00a2029c00100da2734533830302a2299c4e6856d015e014c94b8a610ca602940418682814b02bc94b8a611fca298c2fa882f01c6296a041c0af00a64a5c5338f9d14b5014e0d9808301ca0024033815114ce49144e6856d11f223d40578011009e287c00283830bc203340eb8053040e20ec6568a630eee1dec3bc8a61029a1da44198653031a08543708683092614c42a980a4819b020c02f89cd14ce22bc0668d2b255a036431f8a5a819b273450f80830366299c922856d009e27ec0578011040207645198cad14c2296c7ce83ed105e3cb47a5822b04e60cfc0664083812a04fc53389cd0ada315c0bd808d14ce314c07783c507c2296c0418f9c81df3efc52d40eb8bbe10ec79287c281c7116c25487e30fde126425f83c907ea1112062c58b055a031480b40e18c7618fc54540cd8c7e0904340407987fe0f4c0548b47094e11142328467050a096c03c91d2815b0da456240a58b3e1a9c3558ef4804721840118abe812b009c622408b816a0d22013c011004e017c00d808b027633bc0c48e5121ba1e9c3ec804f1dee002401c8da90e8e10dc70e8aaf221e390424583e50dd20b3a013ccbf0072002409d8011011610dc04a80270102282c001809a812b017c00d808b0316040401c8157031202943be824f1dee02546d840a58116017c00d90dd0f4e1f646d4816501ee02547298d9b0642443c721848b07ca1ba40e540958116017c00d90dd0f4e1f646d482bb1c2a18640c084611c22122c1f286e90405022e02f801b1b5211e40c48da6810b02d40b44077809e030a034d24d009f093c02780090eca09ba027c24f01de00441a280ef01d6093c0028c6b0f6e013c07980690ece0ad4070918b15aa10ac12780f1055101a6127806901e601dc02782a5128e03ac3db90d3090e31ac077831306120e6c04b808d147a12bc143848b0c5a0252034c0f300ee013c15280eb0f6e434c24380050cf23a641898309011a078c004828d004e170c03490b7134501de077824f01fe0014869804f054a435407587b70cea093c243894707821ea438d80e3115e1a7c0fe8c6b037602143b38057056a01dc0708ad51d5a0d3c09381ea810b0014869804f054a435407587b70cea121c4a383c10f521c6c07188af0d3e07f4184813f10a9013e07587b718d6434c00280ef049e03cc0dd808521aa013c33a831306120e6c4f288af015a09140048041116d021607981bb01d61edc63590d3000a03bc127853d014a19e474c83130736022c046808503460cc414440a581e60f9c78b83e10a7a06ec07587b718d603bc06680cf062627940e780a4819b1bcc066801281e703bc12780fe81df004441e40eb849e03ac41e82510a7e0552075c24f068a1922073ca6f0102026a071c4f70b8606fa034c26100d1038665e826118fd02966538c6f000231ac002824f05aa331413b8cc7081e057436080a4805f087c0478c6b027e016c089837b01f635946e2807f003e33040c28c83000a) (ReplayFast.packedGroup 6 0x83c00c80210b36074c1df87b1009e3a34017c6170001001e0178007004200de02d8050800f016c010800d00360064003811e8017006c005822903fa0084018c069001a36241598d9e801707f4005802f80b6013c0068b6c8017002c010805b00330034460400b8016003402d80188017002c2b480368017006c2b48225043e01040f7802f011e0d8420980b507e20f1427785ff020e002c169402f80b6087c003800d0036047a003c00d000a001c746400d849600ec02d800d0076002409e81a70076087c299802f007a023c02e400d806e00ec10f800d005e086c02b808f006200e478785270099015e10f8273046a0c3484d403d8012042c74f86ea80770034017801b002200ec02b8273046a46f412b403b805e003400d822103ce389c12b400d8076087c0028531005e00340ab803d00bb00c4027801b188e1284696404d809e006c02682c31ba2036477b404d809e006c05d400d8216055c006819e80770024017801b0076095c08591bd00ae004474f9260807700bc00d8229002208842ad803b0c4e240416f8aeb01ae1d047e3403b84ae00be004803b00ba013484d8329138a0cac713804f0022042c00d8063007a085c030802f14de025c03f823280c721c4143403b8012006c01d805d009a426c1948f0f1c4e013c008801b03fa018c3798ec70dce1a6480690df0ff21372031c05d003608840f4804d213600441b480b304710176004804d00ba426c19489c50c56389c03180dd006e025c37f802e80c7017406e804d21360ca4030c313005d0176026832b138a389c00d80610aba05cc02e40618a1e07d40ef805f8056025a02ec04d138a143c00d89f704410136004804d00363c5c06e91b5005d013601c801b0077037402b403980360c3411081e703fa055c10b8052806f006c1f940298a7600ac043401b8052017c01b83b90042004401d8001009a016c00d82b31d4a00e2026c0370076017c1b3804c807700ec0ab40398102032a01bc13f006e017c04a82b30312013c0148d891b260e4c6c840378072055a014c13f03fa00dc0148002806f017c01b820d009900de0308a6f03fa025c01b805f00ba1b1c1b4809b039a0132030c13f14de017c04a82c10c92382a02eca6f039e017c50a8303009901661c791a501a100de01b805f009b04fc04a403783fa00dc10681ff1a720bfc06a8002806f07fc178803703fa0f94015804f0002013405a826300b2034c29d816e80b30bc401580210f9a0b044df80e71a790136038877d052a0242024c04d037a00044ea809313ca000c02483b313b5014e004804d00a60204027898b022603ec1bd805913f6007403b85e1009e2f543cc8f2d002200142e08845107612846604059809e285a026c017009a014e02789b6809b29bc00b804f142a0e44040831305fa3c5c4f782f71b5100960408f16802f0074026802514de02b41c880811e2e0de406380590bc2005c4d68a9314862a7c52b81ad00a5005e53780ad01023c5c1bc900d0e020e44026801714aa29044d58a910d52052c0d684ea802f29bc05680811e2e0de480687010626013431d85cd035a017451782f7002d01760b387db146d016605b806280a7052c14c82f70865009600e80cb0bc201341c1898513ce1c14012830914de43c43a589e506d20a5c4e487090d922f9c4ed87910ca62012012c9c313ce01342c4812306d205fc4f289d7004a1a9c4ef856f00d60ffc32480931cd1009632a80cb13ce1c140de85e1070615e43ff8779107e3d2c7b6822b233235ca00ec05d003a287c0298025015a26f200ec05914560024180838d00ce0194027823d131e056c1ab879d0f421e6c3c18743103628b431d888f144e007451081b5059900761c6823d00b200944de8079003a288a02cc025137a0c641ee4053809e27ac01289bd143a4034380804d145a08f44c781ad00d900960fe89bd00b2017c0128ae700a626f4010827f1e2e2c02012c05d00a629bc4de830900de01840dd802510d209d409b861480c3014c537830900ba016402f806106d216e2030c9bd00a629bc184806100e6025c76689c505720362039c8af00a22c02037c50d011a2332036c1671445016602c805c80c34ab40b888cc80b30184029836900a626f402c8a2b0b720c0c184809480c3014c537805300ca26f4515856d009a43c44c78a2d06ca18ec6e092ad1b89017602789ea80b329bc029ca23000608f40d8805900ca1c344de82ff072e1e743c3805d0622286c03088af0042014a030c1d71cae439418f8a2480bb00ac013839480b3288c00180650e1a26f411e8a2b036215b4182916523561e74510883307da2894024c3d30aa201242554053827e02e201fca0f115d00ae2cb802b14de009c016c09f05fe000a015c59700ae085c0b7859700561f3c0048efb14de027c07a827e8057165c02b8217002209cc13a807513d20474537816080530bfc013402380220024127802107d61564011858f0056016404980bd0052085c13f8fa31d66090c05a80aa805700841f580230b1e1bcc00483d700560da478b92b304fe1dba015c24f000605d401485f5079500a601083d50459008e01083eb014e00a41eb802304b60044004808b022a02fc1348221074609f2014c1fd00420fac2ac824f0051008e01080a703fa0fac2ac86f3049e008c014c059017a2252011c4010231))) (q (q (ReplayFast.packedGroup 5 0x85c003800b255a0dbc08e810d004201ac01a80e11511005615c8034800f04fc003800b042e4ab401a81570571001e004800b255a0084003866f00ae017401e8035184a121c3d687eb0965001e0058007043607f401086f1255a005a003c33f0016008437892ad0a660bc40018015000e012400280b900ba00f401a805900520ea41998b8b093a1e743cc81c303b61e9c06387831e5a00e430d87550b3a168c1404007802a04dc18d821700164ab4010806d01ba04ac87486f500d2019c086806b000e015a00ac003067e0bc4005856903ae005402480591252013200ac00b06360b8c09e821700421bc403880b5002a0faa00bc53300ba00f44ad80288017002c53780170032009c00581bb01020e9437280d5115e3fe44424019827e005e0058019062e08a400c800b0e220c5c7af82e90f6a002c0dd804b002d006600c82290032007c00bc00b03761bcc78b8143024a085c4578195002e007200fc019001606ec7a98f1710b605c4019401980160c4c02d800b0612417c45789d70069002e00c800b0076007c040802c803f0e54114809e8017006400f8319027e016c005806100ae017401e803500520ccc08b8c248033006417891f9001d006601d800900320204112821907e2019401b86f100dd0066001802f00321bc40028061008200042fe835700f90066378824f04d20dd418e800500c2000401885250bfa168c8af80cb10261dac7aa82310032104c01f402f80061bc4363833f000a01840178059000217f43ce80cb0ed222bc0eb805101d201ea00bc27b002d012613d804880a709ec029403f84f600fa00ec0a10039005600a801c80e3090c00e4007800e2a6a037caa9003901b6276801c80d7001c16c406987f20072033c9430039019613d82d280c709ec4924061800e334202ec0071985015e0038ccc80a3001c109404d800e0852023c007197901060038cc0807b001c616403b800e32fa01cc007058900d60038cd48063001c65b402f800e31ba014c007194d006e327801c8033001c663400d83ce0072005c01f0622217a003c011000e002c006801b00320e5413f80290025006600c8007006100660038021008e00d2003c019000a013c00380390042016c006859b011e3a3400d811f1dfa00bc3d8403980b6003400d837f0576184a00cc00700b6003400d811f041e006401d8039018200f42ad800d00161d2c020403d80b6003400d811f041e006401d80c1009a0c4401e404d8ab6002c020cefb03f100f6005805b0076003400d811f041e006401083d500160c6c171813d016a008410b801b002a0faa01dc00d0036051a01cc05b000e0744006801b023e) (ReplayFast.packedGroup 3 0x140614019800a0dea00bc00521bd00560028a16802700144db400f800a27ba005c0051429001e9568021043e005a002c0050016003c003802707ca00ac01086f10376020402f809b21e20e9409a83690dca129404291d10f0a05b402a890500d625b2007c00f0016001c0158648801f003c0038221000a003c10b800700164034031801b0329003e00280070016017c0078f171389003e0038012800b001c0028027001600ac040800e800b0064003800b005600540fe803b001600843788005008200f402e82ef0562010c06b80468033002c003802b0046000200ac00f0075001e0038a6f00164ab410b8157002a)) (q (ReplayFast.packedGroup 2 0x16c01a4003809e00040028a6f000600ea002c001009e0c4c537800b000a003c17b803a800b0094000400380160c0c009400180020024001801d00320102000c1fd000a0204003801100c2013c00d80450001001602781fd01020f7401d8221002e001400640078436001a002c00500a5007600283548037) (ReplayFast.packedGroup 0 0x804f000629bc00580150c76))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27594 : (runProg 6 (evenMask 217) (s27594,get4 s27594 0) p27594).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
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
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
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
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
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
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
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
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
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
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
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
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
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
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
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
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2148 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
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
  have Z2535 := (m.upC 48 1 [52, 32] (by decide))
  have Z2536 := (m.upC 48 1 [52, 16] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2538 := (m.upC 48 1 [56, 16] (by decide))
  have Z2539 := (m.upC 48 1 [32, 16] (by decide))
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
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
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
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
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
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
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
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2980 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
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
  have Z3074 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3083 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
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
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3189 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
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
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3365 := (m.bitC 4 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [7] [16, 32] 1 0 (by decide))
  have Z3943 := (m.poolC true [38] [16, 32] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4537 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4657 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4659 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5911 := (m.poolC false [29] [30, 46] 1 0 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5947 := (m.poolC false [53] [30, 46] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5987 := (m.poolC false [3, 29] [46] 0 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6047 := (m.poolC false [5, 23] [46] 0 0 (by decide))
  have Z6048 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6180 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6239 := (m.poolC false [18, 23] [46] 0 0 (by decide))
  have Z6240 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6296 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6319 := (m.poolC false [20, 36] [46] 0 0 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6352 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6356 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6360 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6373 := (m.poolC false [23, 39] [30] 0 0 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6376 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6382 := (m.poolC false [23, 43] [30] 1 0 (by decide))
  have Z6383 := (m.poolC false [23, 43] [46] 0 0 (by decide))
  have Z6384 := (m.poolC false [23, 43] [46] 0 1 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6392 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6396 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6407 := (m.poolC false [24, 29] [46] 0 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6508 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6597 := (m.poolC false [34, 57] [30] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [18, 23, 40] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [18, 40, 45] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [23, 24, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [23, 24, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [23, 24, 40] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [23, 24, 43] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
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
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [23, 29, 40] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [23, 34, 40] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [23, 40, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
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
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [24, 27, 40] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h24 h26 h48 h74 h76 h82 h88 h90 h100 h102 h104 h106 h108 h112 h126
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u10 := (R u74 Z459 74)
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u36 := (R u100 Z1818 100)
  have u38 := (R u102 Z1924 102)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s27594 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3771,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z973,(R (R Z5393 u48 48) u112 112),Z973,Z973⟩,⟨(R u102 Z1900 102),(R Z6632 u104 104),(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R Z2883 u24 24),(R (R (R Z7560 u24 24) u88 88) u108 108),(R Z2883 u24 24),(R Z2883 u24 24)⟩⟩,⟨⟨(R u100 (R u76 Z187 76) 100),Z4160,(R u100 (R u76 Z187 76) 100),(R u100 (R u76 Z187 76) 100)⟩,⟨(R Z1153 u24 24),(R Z5840 u106 106),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2144,(R (R Z6947 u24 24) u88 88),Z2144,Z2144⟩,⟨Z3095,Z7786,Z3095,Z3095⟩⟩,⟨⟨Z406,(R Z4622 u106 106),Z406,Z406⟩,⟨(R u26 Z1407 26),(R Z6184 u82 82),(R u26 Z1407 26),(R u26 Z1407 26)⟩,⟨(R u49 Z2524 49),(R (R Z7252 u82 82) u108 108),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3264⟩,⟨⟨(R u15 Z730 15),Z5057,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z6395 u24 24) u88 88),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2682,Z7443,Z2682,Z2682⟩,Z3564⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3829,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R (R Z1017 u82 82) u88 88),(R (R Z5484 u48 48) u112 112),(R (R Z1017 u82 82) u88 88),(R (R Z1017 u82 82) u88 88)⟩,⟨(R u102 Z1970 102),Z6695,(R u102 Z1970 102),(R u102 Z1970 102)⟩,⟨(R u113 Z2940 113),(R Z7581 u104 104),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨Z247,Z4247,Z247,Z247⟩,⟨Z1274,Z5911,Z1274,Z1274⟩,⟨(R Z2237 u108 108),(R Z7028 u108 108),(R Z2237 u108 108),(R Z2237 u108 108)⟩,Z3124⟩,⟨⟨(R u15 Z531 15),(R (R Z4672 u106 106) u126 126),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1465,(R Z6232 u82 82),Z1465,Z1465⟩,⟨(R u113 Z2540 113),(R Z7291 u82 82),(R u113 Z2540 113),(R u113 Z2540 113)⟩,Z3325⟩,⟨⟨(R u79 Z751 79),(R (R (R Z5174 u48 48) u106 106) u112 112),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1655,Z6472,Z1655,Z1655⟩,⟨(R u49 Z2706 49),(R (R Z7503 u24 24) u88 88),(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3618⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),Z3874,(R u74 (R u65 Z70 65) 74),(R u74 (R u65 Z70 65) 74)⟩,⟨Z1063,(R (R Z5648 u48 48) u112 112),Z1063,Z1063⟩,⟨Z2019,(R (R Z6779 u24 24) u88 88),Z2019,Z2019⟩,⟨(R u26 Z2984 26),Z7658,(R u26 Z2984 26),(R u26 Z2984 26)⟩⟩,⟨⟨(R u102 Z293 102),(R (R Z4354 u48 48) u112 112),(R u102 Z293 102),(R u102 Z293 102)⟩,⟨(R u26 Z1303 26),Z5999,(R u26 Z1303 26),(R u26 Z1303 26)⟩,⟨Z2318,(R (R (R Z7204 u24 24) u82 82) u88 88),Z2318,Z2318⟩,Z3194⟩,⟨⟨(R u76 Z608 76),(R (R (R Z4718 u48 48) u112 112) u126 126),(R u76 Z608 76),(R u76 Z608 76)⟩,⟨(R u26 Z1501 26),(R (R Z6296 u24 24) u88 88),(R u26 Z1501 26),(R u26 Z1501 26)⟩,⟨(R u113 Z2573 113),Z7321,(R u113 Z2573 113),(R u113 Z2573 113)⟩,Z3395⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R Z5240 u106 106),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R Z1736 u36 36),Z6540,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨Z2764,(R (R Z7519 u24 24) u88 88),Z2764,Z2764⟩,Z3665⟩⟩,⟨⟨⟨Z147,Z4006,Z147,Z147⟩,⟨Z1095,(R (R Z5739 u48 48) u112 112),Z1095,Z1095⟩,⟨Z2107,Z6835,Z2107,Z2107⟩,⟨(R u127 Z3051 127),Z7688,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨Z353,Z4492,Z353,Z353⟩,⟨Z1375,Z6052,Z1375,Z1375⟩,⟨Z2367,(R Z7223 u82 82),Z2367,Z2367⟩,(R u63 Z3247 63)⟩,⟨⟨(R u79 Z660 79),(R Z4783 u126 126),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u26 Z1517 26),(R (R Z6368 u24 24) u88 88),(R u26 Z1517 26),(R u26 Z1517 26)⟩,⟨(R u113 Z2634 113),Z7396,(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3495⟩,⟨⟨Z939,Z5305,Z939,Z939⟩,⟨(R u100 Z1847 100),Z6588,(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨(R u63 Z2815 63),(R (R Z7542 u24 24) u88 88),(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3706⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3791,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z980,(R (R Z5402 u106 106) u126 126),Z980,Z980⟩,⟨(R u102 Z1907 102),(R Z6655 u108 108),(R u102 Z1907 102),(R u102 Z1907 102)⟩,⟨(R Z2906 u104 104),(R (R Z7564 u24 24) u88 88),(R Z2906 u104 104),(R Z2906 u104 104)⟩⟩,⟨⟨(R u1 Z213 1),Z4182,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1171,(R (R (R Z5848 u48 48) u106 106) u112 112),Z1171,Z1171⟩,⟨Z2153,(R (R (R Z6952 u24 24) u88 88) u104 104),Z2153,Z2153⟩,⟨Z3101,(R (R Z7823 u104 104) u108 108),Z3101,Z3101⟩⟩,⟨⟨(R u74 (R u65 Z437 65) 74),(R (R Z4634 u48 48) u112 112),(R u74 (R u65 Z437 65) 74),(R u74 (R u65 Z437 65) 74)⟩,⟨(R u76 Z1426 76),(R Z6200 u82 82),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R u113 Z2528 113),(R Z7264 u82 82),(R u113 Z2528 113),(R u113 Z2528 113)⟩,(R u63 Z3269 63)⟩,⟨⟨(R u15 Z737 15),Z5077,(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z6400 u24 24) u88 88),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z2686,(R (R Z7491 u24 24) u88 88),Z2686,Z2686⟩,Z3577⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3847,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R (R Z1022 u82 82) u88 88),(R (R Z5503 u48 48) u112 112),(R (R Z1022 u82 82) u88 88),(R (R Z1022 u82 82) u88 88)⟩,⟨(R (R u102 Z1974 102) u104 104),(R (R Z6717 u24 24) u88 88),(R (R u102 Z1974 102) u104 104),(R (R u102 Z1974 102) u104 104)⟩,⟨(R u113 Z2952 113),(R (R Z7613 u104 104) u108 108),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R Z269 u38 38),Z4264,(R Z269 u38 38),(R Z269 u38 38)⟩,⟨(R Z1283 u90 90),(R Z5962 u82 82),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2245,(R Z7176 u82 82),Z2245,Z2245⟩,(R u63 Z3128 63)⟩,⟨⟨(R u79 (R u76 Z545 76) 79),Z4684,(R u79 (R u76 Z545 76) 79),(R u79 (R u76 Z545 76) 79)⟩,⟨Z1478,(R (R Z6240 u24 24) u88 88),Z1478,Z1478⟩,⟨(R u49 Z2544 49),(R (R Z7307 u24 24) u88 88),(R u49 Z2544 49),(R u49 Z2544 49)⟩,Z3352⟩,⟨⟨(R u79 Z755 79),(R (R Z5187 u48 48) u112 112),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6488,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2731 113),(R (R (R Z7507 u24 24) u88 88) u108 108),(R u113 Z2731 113),(R u113 Z2731 113)⟩,Z3633⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3880,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1072,(R Z5662 u126 126),Z1072,Z1072⟩,⟨(R Z2027 u104 104),(R (R Z6796 u24 24) u88 88),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R (R (R Z3014 u90 90) u106 106) u126 126),Z7666,(R (R (R Z3014 u90 90) u106 106) u126 126),(R (R (R Z3014 u90 90) u106 106) u126 126)⟩⟩,⟨⟨(R u15 Z309 15),(R Z4444 u106 106),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R u26 (R Z1311 u10 10) 26),(R Z6011 u108 108),(R u26 (R Z1311 u10 10) 26),(R u26 (R Z1311 u10 10) 26)⟩,⟨Z2329,(R (R (R (R Z7208 u24 24) u82 82) u88 88) u104 104),Z2329,Z2329⟩,Z3198⟩,⟨⟨(R u15 Z620 15),Z4751,(R u15 Z620 15),(R u15 Z620 15)⟩,⟨(R u26 Z1505 26),Z6344,(R u26 Z1505 26),(R u26 Z1505 26)⟩,⟨(R u49 Z2596 49),Z7339,(R u49 Z2596 49),(R u49 Z2596 49)⟩,Z3408⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R (R Z5254 u48 48) u112 112),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1765,(R Z6552 u108 108),Z1765,Z1765⟩,⟨(R Z2777 u38 38),(R (R Z7525 u24 24) u88 88),(R Z2777 u38 38),(R Z2777 u38 38)⟩,Z3683⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u36 36),(R (R Z4036 u48 48) u112 112),(R (R Z166 u12 12) u36 36),(R (R Z166 u12 12) u36 36)⟩,⟨Z1110,(R (R (R Z5749 u48 48) u112 112) u126 126),Z1110,Z1110⟩,⟨Z2125,Z6873,Z2125,Z2125⟩,⟨(R u127 Z3062 127),(R Z7717 u104 104),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z366,Z4504,Z366,Z366⟩,⟨Z1389,Z6071,Z1389,Z1389⟩,⟨Z2401,(R (R Z7233 u82 82) u108 108),Z2401,Z2401⟩,(R u127 Z3251 127)⟩,⟨⟨Z695,(R (R Z4845 u48 48) u112 112),Z695,Z695⟩,⟨Z1528,(R (R (R Z6374 u24 24) u88 88) u104 104),Z1528,Z1528⟩,⟨Z2647,(R (R Z7402 u24 24) u88 88),Z2647,Z2647⟩,Z3510⟩,⟨⟨Z949,(R Z5312 u126 126),Z949,Z949⟩,⟨(R (R (R u100 Z1865 100) u104 104) u108 108),Z6597,(R (R (R u100 Z1865 100) u104 104) u108 108),(R (R (R u100 Z1865 100) u104 104) u108 108)⟩,⟨(R u127 Z2840 127),(R (R (R (R Z7547 u24 24) u88 88) u104 104) u108 108),(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z3727⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3800,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z990,Z5409,Z990,Z990⟩,⟨(R u102 Z1956 102),Z6667,(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨(R (R Z2910 u88 88) u104 104),Z7569,(R (R Z2910 u88 88) u104 104),(R (R Z2910 u88 88) u104 104)⟩⟩,⟨⟨(R u65 Z226 65),Z4192,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R Z1179 u88 88),(R (R Z5858 u48 48) u112 112),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2197,(R (R Z6957 u24 24) u88 88),Z2197,Z2197⟩,⟨Z3112,Z7839,Z3112,Z3112⟩⟩,⟨⟨(R u65 Z447 65),(R Z4648 u126 126),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u76 Z1430 76),(R Z6212 u82 82),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R u113 Z2532 113),(R (R Z7277 u82 82) u104 104),(R u113 Z2532 113),(R u113 Z2532 113)⟩,(R u127 Z3297 127)⟩,⟨⟨(R u79 Z743 79),(R (R Z5123 u48 48) u112 112),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R Z1628 u24 24),Z6416,(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u100 Z2690 100),(R (R Z7495 u24 24) u88 88),(R u100 Z2690 100),(R u100 Z2690 100)⟩,Z3591⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3859,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1045,(R Z5601 u106 106),Z1045,Z1045⟩,⟨Z1978,(R Z6753 u82 82),Z1978,Z1978⟩,⟨(R u113 Z2958 113),(R Z7636 u104 104),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u102 Z277 102),(R Z4286 u106 106),(R u102 Z277 102),(R u102 Z277 102)⟩,⟨(R u26 Z1289 26),Z5972,(R u26 Z1289 26),(R u26 Z1289 26)⟩,⟨(R (R (R Z2267 u12 12) u36 36) u48 48),(R Z7185 u82 82),(R (R (R Z2267 u12 12) u36 36) u48 48),(R (R (R Z2267 u12 12) u36 36) u48 48)⟩,(R u127 Z3163 127)⟩,⟨⟨(R u79 Z556 79),Z4700,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1482,Z6260,Z1482,Z1482⟩,⟨(R u49 Z2548 49),(R (R (R Z7313 u24 24) u88 88) u104 104),(R u49 Z2548 49),(R u49 Z2548 49)⟩,Z3365⟩,⟨⟨(R u15 Z766 15),Z5196,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6504,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2739 113),(R (R Z7511 u24 24) u88 88),(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3641⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3884,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1081,(R (R Z5698 u48 48) u112 112),Z1081,Z1081⟩,⟨(R (R (R Z2051 u36 36) u38 38) u48 48),(R (R Z6800 u24 24) u88 88),(R (R (R Z2051 u36 36) u38 38) u48 48),(R (R (R Z2051 u36 36) u38 38) u48 48)⟩,⟨Z3018,Z7676,Z3018,Z3018⟩⟩,⟨⟨(R u79 Z334 79),Z4458,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1343,Z6023,Z1343,Z1343⟩,⟨Z2343,(R (R (R Z7212 u24 24) u82 82) u88 88),Z2343,Z2343⟩,Z3202⟩,⟨⟨(R u79 Z645 79),Z4765,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1509,(R (R Z6354 u24 24) u88 88),Z1509,Z1509⟩,⟨(R u49 Z2610 49),Z7350,(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3456⟩,⟨⟨(R u26 Z878 26),(R Z5267 u126 126),(R u26 Z878 26),(R u26 Z878 26)⟩,⟨(R Z1789 u36 36),Z6564,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u102 Z2789 102),(R (R Z7530 u24 24) u88 88),(R u102 Z2789 102),(R u102 Z2789 102)⟩,Z3691⟩⟩,⟨⟨⟨(R u100 (R u76 Z176 76) 100),Z4122,(R u100 (R u76 Z176 76) 100),(R u100 (R u76 Z176 76) 100)⟩,⟨(R (R Z1123 u82 82) u88 88),(R (R Z5828 u48 48) u112 112),(R (R Z1123 u82 82) u88 88),(R (R Z1123 u82 82) u88 88)⟩,⟨(R Z2133 u106 106),(R Z6904 u82 82),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨Z3074,Z7728,Z3074,Z3074⟩⟩,⟨⟨Z380,(R Z4526 u106 106),Z380,Z380⟩,⟨Z1394,(R Z6083 u108 108),Z1394,Z1394⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z7237 u82 82),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,(R u127 Z3255 127)⟩,⟨⟨(R u74 Z708 74),(R Z4884 u106 106),(R u74 Z708 74),(R u74 Z708 74)⟩,⟨(R Z1547 u90 90),(R (R (R Z6382 u24 24) u88 88) u108 108),(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨(R Z2670 u36 36),(R (R Z7407 u24 24) u88 88),(R Z2670 u36 36),(R Z2670 u36 36)⟩,Z3528⟩,⟨⟨Z961,Z5350,Z961,Z961⟩,⟨(R (R (R u100 Z1869 100) u104 104) u108 108),(R Z6611 u108 108),(R (R (R u100 Z1869 100) u104 104) u108 108),(R (R (R u100 Z1869 100) u104 104) u108 108)⟩,⟨(R u127 Z2849 127),(R (R (R Z7551 u24 24) u88 88) u104 104),(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3735⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3817,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1004,(R Z5417 u126 126),Z1004,Z1004⟩,⟨(R u102 Z1960 102),(R Z6676 u108 108),(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨(R u49 Z2920 49),Z7574,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u65 Z237 65),Z4234,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u26 Z1236 26),(R (R (R Z5865 u48 48) u112 112) u126 126),(R u26 Z1236 26),(R u26 Z1236 26)⟩,⟨Z2210,Z6979,Z2210,Z2210⟩,⟨(R Z3120 u108 108),Z7852,(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨(R u76 (R u74 Z486 74) 76),(R (R (R Z4660 u48 48) u106 106) u112 112),(R u76 (R u74 Z486 74) 76),(R u76 (R u74 Z486 74) 76)⟩,⟨(R u76 Z1440 76),(R Z6220 u82 82),(R u76 Z1440 76),(R u76 Z1440 76)⟩,⟨(R u113 Z2536 113),(R (R Z7286 u82 82) u108 108),(R u113 Z2536 113),(R u113 Z2536 113)⟩,Z3318⟩,⟨⟨(R u79 Z747 79),(R Z5141 u106 106),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1644,Z6448,Z1644,Z1644⟩,⟨Z2695,(R (R Z7499 u24 24) u88 88),Z2695,Z2695⟩,Z3614⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z3864,(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,⟨Z1053,(R Z5636 u106 106),Z1053,Z1053⟩,⟨Z2001,Z6767,Z2001,Z2001⟩,⟨Z2977,Z7646,Z2977,Z2977⟩⟩,⟨⟨(R u102 Z286 102),Z4306,(R u102 Z286 102),(R u102 Z286 102)⟩,⟨(R u26 Z1295 26),Z5982,(R u26 Z1295 26),(R u26 Z1295 26)⟩,⟨Z2302,(R Z7191 u82 82),Z2302,Z2302⟩,(R Z3175 u126 126)⟩,⟨⟨(R u76 Z599 76),(R (R Z4710 u48 48) u112 112),(R u76 Z599 76),(R u76 Z599 76)⟩,⟨Z1496,Z6283,Z1496,Z1496⟩,⟨(R u113 Z2568 113),(R (R Z7317 u24 24) u88 88),(R u113 Z2568 113),(R u113 Z2568 113)⟩,Z3380⟩,⟨⟨(R u79 (R u76 Z789 76) 79),Z5206,(R u79 (R u76 Z789 76) 79),(R u79 (R u76 Z789 76) 79)⟩,⟨Z1712,Z6527,Z1712,Z1712⟩,⟨Z2750,(R (R (R Z7515 u24 24) u88 88) u104 104),Z2750,Z2750⟩,Z3647⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3943,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1085,(R (R Z5728 u48 48) u112 112),Z1085,Z1085⟩,⟨Z2083,(R (R Z6804 u24 24) u88 88),Z2083,Z2083⟩,⟨(R u63 Z3037 63),Z7684,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u79 Z343 79),(R Z4468 u126 126),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1364,(R Z6036 u82 82),Z1364,Z1364⟩,⟨Z2348,(R Z7216 u82 82),Z2348,Z2348⟩,(R u63 Z3235 63)⟩,⟨⟨(R u79 Z656 79),Z4778,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u26 Z1513 26),(R (R Z6362 u24 24) u88 88),(R u26 Z1513 26),(R u26 Z1513 26)⟩,⟨(R u113 Z2623 113),Z7387,(R u113 Z2623 113),(R u113 Z2623 113)⟩,Z3488⟩,⟨⟨Z922,(R (R Z5297 u106 106) u126 126),Z922,Z922⟩,⟨(R u100 Z1799 100),Z6580,(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R Z2801 u126 126),(R (R Z7537 u24 24) u88 88),(R Z2801 u126 126),(R Z2801 u126 126)⟩,Z3697⟩⟩,⟨⟨⟨(R u100 Z183 100),Z4138,(R u100 Z183 100),(R u100 Z183 100)⟩,⟨(R (R Z1128 u82 82) u88 88),(R (R (R Z5834 u48 48) u112 112) u126 126),(R (R Z1128 u82 82) u88 88),(R (R Z1128 u82 82) u88 88)⟩,⟨Z2138,(R (R Z6918 u24 24) u88 88),Z2138,Z2138⟩,⟨Z3087,(R Z7759 u108 108),Z3087,Z3087⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),(R (R Z4539 u48 48) u112 112),(R (R Z402 u88 88) u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨Z1399,(R Z6172 u82 82),Z1399,Z1399⟩,⟨(R u49 Z2510 49),(R Z7245 u82 82),(R u49 Z2510 49),(R u49 Z2510 49)⟩,(R u127 Z3259 127)⟩,⟨⟨(R u74 Z715 74),(R (R Z4894 u48 48) u112 112),(R u74 Z715 74),(R u74 Z715 74)⟩,⟨(R (R Z1551 u90 90) u126 126),(R (R Z6388 u24 24) u88 88),(R (R Z1551 u90 90) u126 126),(R (R Z1551 u90 90) u126 126)⟩,⟨Z2678,Z7412,Z2678,Z2678⟩,Z3540⟩,⟨⟨Z967,(R Z5366 u106 106),Z967,Z967⟩,⟨(R Z1893 u38 38),Z6619,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨Z2859,(R (R Z7556 u24 24) u88 88),Z2859,Z2859⟩,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3773,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z974,(R Z5397 u106 106),Z974,Z974⟩,⟨(R u102 Z1901 102),(R (R Z6636 u104 104) u108 108),(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨(R Z2884 u24 24),(R (R Z7561 u24 24) u88 88),(R Z2884 u24 24),(R Z2884 u24 24)⟩⟩,⟨⟨Z194,(R (R Z4174 u48 48) u112 112),Z194,Z194⟩,⟨(R Z1154 u24 24),(R (R (R Z5843 u48 48) u106 106) u112 112),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2147,(R (R Z6948 u24 24) u88 88),Z2147,Z2147⟩,⟨Z3096,Z7807,Z3096,Z3096⟩⟩,⟨⟨(R u1 Z426 1),Z4628,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u26 Z1409 26),(R Z6186 u82 82),(R u26 Z1409 26),(R u26 Z1409 26)⟩,⟨(R u113 Z2525 113),(R Z7254 u82 82),(R u113 Z2525 113),(R u113 Z2525 113)⟩,(R u63 Z3265 63)⟩,⟨⟨(R u15 Z731 15),Z5062,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z6396 u24 24) u88 88),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u100 Z2683 100),(R Z7482 u108 108),(R u100 Z2683 100),(R u100 Z2683 100)⟩,Z3566⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3830,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R Z1018 u82 82) u88 88),(R (R (R Z5490 u48 48) u106 106) u112 112),(R (R Z1018 u82 82) u88 88),(R (R Z1018 u82 82) u88 88)⟩,⟨(R (R u102 Z1971 102) u104 104),Z6696,(R (R u102 Z1971 102) u104 104),(R (R u102 Z1971 102) u104 104)⟩,⟨(R u113 Z2943 113),(R Z7583 u108 108),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨Z249,(R Z4250 u126 126),Z249,Z249⟩,⟨Z1277,Z5943,Z1277,Z1277⟩,⟨(R Z2238 u108 108),(R Z7030 u108 108),(R Z2238 u108 108),(R Z2238 u108 108)⟩,(R u63 Z3125 63)⟩,⟨⟨(R u79 (R u76 Z539 76) 79),Z4676,(R u79 (R u76 Z539 76) 79),(R u79 (R u76 Z539 76) 79)⟩,⟨Z1469,Z6236,Z1469,Z1469⟩,⟨Z2541,(R Z7292 u82 82),Z2541,Z2541⟩,Z3326⟩,⟨⟨(R u79 Z752 79),(R (R Z5177 u106 106) u126 126),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R Z1656 u88 88),(R Z6474 u108 108),(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R u49 Z2707 49),(R (R Z7504 u24 24) u88 88),(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3619⟩⟩,⟨⟨⟨Z88,Z3875,Z88,Z88⟩,⟨Z1065,(R (R (R Z5649 u48 48) u112 112) u126 126),Z1065,Z1065⟩,⟨Z2022,(R (R Z6793 u24 24) u88 88),Z2022,Z2022⟩,⟨Z2986,Z7659,Z2986,Z2986⟩⟩,⟨⟨Z294,(R (R Z4356 u48 48) u112 112),Z294,Z294⟩,⟨(R u26 Z1306 26),Z6000,(R u26 Z1306 26),(R u26 Z1306 26)⟩,⟨Z2319,(R (R (R Z7205 u24 24) u82 82) u88 88),Z2319,Z2319⟩,Z3195⟩,⟨⟨(R (R u76 Z616 76) u108 108),(R (R (R Z4720 u48 48) u112 112) u126 126),(R (R u76 Z616 76) u108 108),(R (R u76 Z616 76) u108 108)⟩,⟨Z1502,Z6319,Z1502,Z1502⟩,⟨(R u113 Z2575 113),Z7331,(R u113 Z2575 113),(R u113 Z2575 113)⟩,Z3397⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R (R Z5243 u48 48) u112 112),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R Z1737 u38 38),Z6547,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨Z2768,(R (R Z7520 u24 24) u88 88),Z2768,Z2768⟩,Z3668⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),Z4018,(R (R Z163 u12 12) u36 36),(R (R Z163 u12 12) u36 36)⟩,⟨Z1096,(R (R Z5743 u48 48) u112 112),Z1096,Z1096⟩,⟨Z2108,Z6836,Z2108,Z2108⟩,⟨(R u127 Z3056 127),Z7691,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z357,Z4496,Z357,Z357⟩,⟨Z1376,Z6059,Z1376,Z1376⟩,⟨(R (R Z2369 u38 38) u48 48),(R Z7226 u82 82),(R (R Z2369 u38 38) u48 48),(R (R Z2369 u38 38) u48 48)⟩,(R u127 Z3248 127)⟩,⟨⟨Z671,(R (R Z4795 u48 48) u112 112),Z671,Z671⟩,⟨(R u26 Z1518 26),(R (R Z6370 u24 24) u88 88),(R u26 Z1518 26),(R u26 Z1518 26)⟩,⟨(R u113 Z2635 113),(R (R Z7399 u24 24) u88 88),(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3496⟩,⟨⟨Z940,(R (R Z5307 u48 48) u112 112),Z940,Z940⟩,⟨(R u100 Z1848 100),Z6591,(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R u63 Z2826 63),(R (R Z7544 u24 24) u88 88),(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3716⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3793,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z984,(R (R Z5404 u48 48) u112 112),Z984,Z984⟩,⟨Z1911,(R Z6656 u108 108),Z1911,Z1911⟩,⟨(R Z2907 u88 88),(R (R Z7565 u24 24) u88 88),(R Z2907 u88 88),(R Z2907 u88 88)⟩⟩,⟨⟨Z218,(R Z4186 u126 126),Z218,Z218⟩,⟨Z1174,(R (R (R (R Z5849 u48 48) u106 106) u112 112) u126 126),Z1174,Z1174⟩,⟨Z2189,(R (R (R Z6954 u24 24) u88 88) u108 108),Z2189,Z2189⟩,⟨Z3106,(R (R Z7826 u104 104) u108 108),Z3106,Z3106⟩⟩,⟨⟨(R u74 (R u65 Z440 65) 74),(R (R Z4636 u48 48) u112 112),(R u74 (R u65 Z440 65) 74),(R u74 (R u65 Z440 65) 74)⟩,⟨Z1427,(R Z6203 u82 82),Z1427,Z1427⟩,⟨(R u113 Z2529 113),(R Z7271 u82 82),(R u113 Z2529 113),(R u113 Z2529 113)⟩,(R u63 Z3271 63)⟩,⟨⟨(R u15 Z739 15),(R (R Z5084 u48 48) u112 112),(R u15 Z739 15),(R u15 Z739 15)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z6404,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u100 Z2687 100),(R (R Z7492 u24 24) u88 88),(R u100 Z2687 100),(R u100 Z2687 100)⟩,Z3578⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3848,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1023,(R (R Z5504 u48 48) u112 112),Z1023,Z1023⟩,⟨(R u102 Z1975 102),(R Z6748 u82 82),(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨(R u113 Z2953 113),Z7622,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R Z270 u38 38),Z4266,(R Z270 u38 38),(R Z270 u38 38)⟩,⟨(R Z1285 u90 90),(R Z5963 u82 82),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨(R (R Z2263 u36 36) u48 48),(R Z7177 u82 82),(R (R Z2263 u36 36) u48 48),(R (R Z2263 u36 36) u48 48)⟩,(R u63 Z3136 63)⟩,⟨⟨(R u79 Z550 79),(R Z4692 u126 126),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1479,Z6244,Z1479,Z1479⟩,⟨(R u49 Z2545 49),(R (R Z7308 u24 24) u88 88),(R u49 Z2545 49),(R u49 Z2545 49)⟩,Z3353⟩,⟨⟨(R u79 Z757 79),(R (R Z5188 u48 48) u112 112),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6490,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2732 113),(R (R Z7508 u24 24) u88 88),(R u113 Z2732 113),(R u113 Z2732 113)⟩,Z3635⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3881,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1074,(R (R (R Z5689 u48 48) u106 106) u112 112),Z1074,Z1074⟩,⟨(R Z2028 u104 104),(R (R Z6797 u24 24) u88 88),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R (R Z3015 u90 90) u106 106),(R Z7672 u104 104),(R (R Z3015 u90 90) u106 106),(R (R Z3015 u90 90) u106 106)⟩⟩,⟨⟨(R u15 Z320 15),Z4450,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R u26 (R Z1313 u10 10) 26),(R Z6012 u108 108),(R u26 (R Z1313 u10 10) 26),(R u26 (R Z1313 u10 10) 26)⟩,⟨Z2330,(R (R (R Z7209 u24 24) u82 82) u88 88),Z2330,Z2330⟩,Z3199⟩,⟨⟨(R u15 Z621 15),Z4757,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u26 Z1506 26),Z6348,(R u26 Z1506 26),(R u26 Z1506 26)⟩,⟨(R u49 Z2597 49),Z7340,(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3451⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R Z5261 u106 106),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R Z1786 u36 36),Z6555,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R Z2778 u38 38),(R (R (R Z7526 u24 24) u88 88) u108 108),(R Z2778 u38 38),(R Z2778 u38 38)⟩,Z3686⟩⟩,⟨⟨⟨(R (R Z167 u12 12) u36 36),Z4038,(R (R Z167 u12 12) u36 36),(R (R Z167 u12 12) u36 36)⟩,⟨Z1111,(R (R (R Z5819 u48 48) u106 106) u112 112),Z1111,Z1111⟩,⟨Z2128,Z6878,Z2128,Z2128⟩,⟨(R u127 Z3063 127),Z7722,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R Z377 u24 24),Z4508,(R Z377 u24 24),(R Z377 u24 24)⟩,⟨Z1390,(R Z6076 u104 104),Z1390,Z1390⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z7234 u82 82),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,(R u127 Z3252 127)⟩,⟨⟨(R u74 Z702 74),(R (R Z4855 u48 48) u112 112),(R u74 Z702 74),(R u74 Z702 74)⟩,⟨Z1529,(R (R (R Z6375 u24 24) u88 88) u104 104),Z1529,Z1529⟩,⟨Z2654,(R (R Z7403 u24 24) u88 88),Z2654,Z2654⟩,Z3517⟩,⟨⟨Z950,(R (R Z5323 u48 48) u112 112),Z950,Z950⟩,⟨(R (R (R u100 Z1866 100) u104 104) u108 108),Z6600,(R (R (R u100 Z1866 100) u104 104) u108 108),(R (R (R u100 Z1866 100) u104 104) u108 108)⟩,⟨(R u127 Z2841 127),(R (R (R Z7548 u24 24) u88 88) u104 104),(R u127 Z2841 127),(R u127 Z2841 127)⟩,Z3729⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3810,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z991 u24 24),(R (R Z5412 u48 48) u112 112),(R Z991 u24 24),(R Z991 u24 24)⟩,⟨(R u102 Z1957 102),Z6668,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R (R Z2911 u88 88) u104 104),(R Z7571 u104 104),(R (R Z2911 u88 88) u104 104),(R (R Z2911 u88 88) u104 104)⟩⟩,⟨⟨(R u65 Z227 65),Z4206,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R Z1180 u88 88),(R (R (R Z5859 u48 48) u112 112) u126 126),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2198,(R (R Z6958 u24 24) u88 88),Z2198,Z2198⟩,⟨Z3115,(R Z7845 u108 108),Z3115,Z3115⟩⟩,⟨⟨(R u65 Z449 65),(R (R (R Z4657 u48 48) u106 106) u112 112),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u76 Z1437 76),(R (R Z6215 u82 82) u108 108),(R u76 Z1437 76),(R u76 Z1437 76)⟩,⟨(R u113 Z2533 113),(R (R Z7278 u82 82) u108 108),(R u113 Z2533 113),(R u113 Z2533 113)⟩,(R u127 Z3299 127)⟩,⟨⟨(R u79 Z744 79),Z5127,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1629,Z6428,Z1629,Z1629⟩,⟨Z2691,(R (R (R Z7496 u24 24) u88 88) u108 108),Z2691,Z2691⟩,Z3593⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3860,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1048,(R (R Z5604 u48 48) u112 112),Z1048,Z1048⟩,⟨Z1980,(R Z6760 u82 82),Z1980,Z1980⟩,⟨Z2961,(R Z7638 u108 108),Z2961,Z2961⟩⟩,⟨⟨(R u102 Z282 102),Z4294,(R u102 Z282 102),(R u102 Z282 102)⟩,⟨(R u26 Z1290 26),(R (R Z5974 u24 24) u88 88),(R u26 Z1290 26),(R u26 Z1290 26)⟩,⟨(R (R (R Z2268 u12 12) u36 36) u48 48),(R Z7186 u82 82),(R (R (R Z2268 u12 12) u36 36) u48 48),(R (R (R Z2268 u12 12) u36 36) u48 48)⟩,(R u127 Z3164 127)⟩,⟨⟨(R u79 Z557 79),Z4704,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1483,Z6264,Z1483,Z1483⟩,⟨(R u49 Z2549 49),(R (R Z7314 u24 24) u88 88),(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3372⟩,⟨⟨(R u79 (R u76 Z785 76) 79),Z5197,(R u79 (R u76 Z785 76) 79),(R u79 (R u76 Z785 76) 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z6508 u104 104),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2743 113),(R (R Z7512 u24 24) u88 88),(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3642⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3885,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1082,(R (R Z5702 u48 48) u112 112),Z1082,Z1082⟩,⟨(R (R (R Z2052 u36 36) u38 38) u48 48),(R (R (R Z6801 u24 24) u88 88) u108 108),(R (R (R Z2052 u36 36) u38 38) u48 48),(R (R (R Z2052 u36 36) u38 38) u48 48)⟩,⟨(R u63 Z3024 63),Z7677,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u79 Z335 79),Z4462,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1355,Z6024,Z1355,Z1355⟩,⟨Z2344,(R (R (R Z7213 u24 24) u82 82) u88 88),Z2344,Z2344⟩,Z3203⟩,⟨⟨(R u79 Z646 79),(R Z4767 u126 126),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1510,(R (R Z6356 u24 24) u88 88),Z1510,Z1510⟩,⟨Z2619,Z7352,Z2619,Z2619⟩,Z3458⟩,⟨⟨(R u26 Z879 26),(R (R Z5288 u48 48) u112 112),(R u26 Z879 26),(R u26 Z879 26)⟩,⟨(R u100 Z1796 100),Z6571,(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R u102 Z2791 102),(R (R (R Z7532 u24 24) u88 88) u104 104),(R u102 Z2791 102),(R u102 Z2791 102)⟩,Z3692⟩⟩,⟨⟨⟨(R u100 Z177 100),Z4124,(R u100 Z177 100),(R u100 Z177 100)⟩,⟨(R (R Z1124 u82 82) u88 88),Z5829,(R (R Z1124 u82 82) u88 88),(R (R Z1124 u82 82) u88 88)⟩,⟨(R Z2134 u106 106),(R Z6905 u82 82),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨Z3083,Z7729,Z3083,Z3083⟩⟩,⟨⟨Z390,Z4534,Z390,Z390⟩,⟨(R u26 Z1395 26),(R Z6084 u108 108),(R u26 Z1395 26),(R u26 Z1395 26)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R (R Z7241 u82 82) u104 104),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,(R u127 Z3256 127)⟩,⟨⟨(R u74 Z709 74),(R (R (R Z4885 u48 48) u106 106) u112 112),(R u74 Z709 74),(R u74 Z709 74)⟩,⟨(R (R Z1548 u90 90) u126 126),(R (R (R Z6383 u24 24) u88 88) u108 108),(R (R Z1548 u90 90) u126 126),(R (R Z1548 u90 90) u126 126)⟩,⟨(R Z2671 u36 36),(R (R Z7408 u24 24) u88 88),(R Z2671 u36 36),(R Z2671 u36 36)⟩,Z3536⟩,⟨⟨Z964,Z5352,Z964,Z964⟩,⟨(R (R (R u100 Z1870 100) u104 104) u108 108),(R Z6612 u108 108),(R (R (R u100 Z1870 100) u104 104) u108 108),(R (R (R u100 Z1870 100) u104 104) u108 108)⟩,⟨(R u127 Z2850 127),(R (R (R Z7552 u24 24) u88 88) u108 108),(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3739⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3823,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1005,(R (R Z5439 u48 48) u112 112),Z1005,Z1005⟩,⟨(R u102 Z1967 102),(R Z6679 u108 108),(R u102 Z1967 102),(R u102 Z1967 102)⟩,⟨(R u49 Z2921 49),Z7575,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u65 Z238 65),(R (R Z4238 u48 48) u112 112),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u26 Z1238 26),(R (R Z5869 u48 48) u112 112),(R u26 Z1238 26),(R u26 Z1238 26)⟩,⟨Z2229,Z6981,Z2229,Z2229⟩,(R Z3121 u108 108)⟩,⟨⟨(R u76 (R u74 Z496 74) 76),(R Z4664 u106 106),(R u76 (R u74 Z496 74) 76),(R u76 (R u74 Z496 74) 76)⟩,⟨(R Z1442 u90 90),(R Z6223 u82 82),(R Z1442 u90 90),(R Z1442 u90 90)⟩,⟨(R u113 Z2537 113),(R Z7287 u82 82),(R u113 Z2537 113),(R u113 Z2537 113)⟩,Z3320⟩,⟨⟨(R u79 Z748 79),(R (R Z5144 u48 48) u112 112),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1645,Z6452,Z1645,Z1645⟩,⟨Z2700,(R (R Z7500 u24 24) u88 88),Z2700,Z2700⟩,Z3615⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3866,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1057,(R (R Z5639 u48 48) u112 112),Z1057,Z1057⟩,⟨Z2002,Z6768,Z2002,Z2002⟩,⟨(R u26 Z2978 26),(R Z7647 u108 108),(R u26 Z2978 26),(R u26 Z2978 26)⟩⟩,⟨⟨(R u102 Z288 102),Z4308,(R u102 Z288 102),(R u102 Z288 102)⟩,⟨(R u26 Z1297 26),Z5987,(R u26 Z1297 26),(R u26 Z1297 26)⟩,⟨Z2304,(R Z7194 u82 82),Z2304,Z2304⟩,Z3182⟩,⟨⟨(R u76 (R u74 Z602 74) 76),(R (R Z4712 u48 48) u112 112),(R u76 (R u74 Z602 74) 76),(R u76 (R u74 Z602 74) 76)⟩,⟨Z1497,Z6288,Z1497,Z1497⟩,⟨(R u113 Z2569 113),(R (R Z7318 u24 24) u88 88),(R u113 Z2569 113),(R u113 Z2569 113)⟩,Z3392⟩,⟨⟨(R u79 (R u76 Z790 76) 79),(R Z5207 u126 126),(R u79 (R u76 Z790 76) 79),(R u79 (R u76 Z790 76) 79)⟩,⟨(R (R Z1733 u36 36) u38 38),Z6528,(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,⟨Z2753,(R (R Z7516 u24 24) u88 88),Z2753,Z2753⟩,Z3649⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3982,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1086,(R (R (R Z5734 u48 48) u106 106) u112 112),Z1086,Z1086⟩,⟨Z2084,(R (R Z6805 u24 24) u88 88),Z2084,Z2084⟩,⟨(R u127 Z3045 127),Z7685,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u79 Z344 79),Z4470,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1366,Z6040,Z1366,Z1366⟩,⟨Z2354,(R (R Z7220 u82 82) u104 104),Z2354,Z2354⟩,(R u63 Z3239 63)⟩,⟨⟨(R u79 Z657 79),Z4779,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1514,(R (R Z6363 u24 24) u88 88),Z1514,Z1514⟩,⟨(R u113 Z2624 113),Z7392,(R u113 Z2624 113),(R u113 Z2624 113)⟩,Z3489⟩,⟨⟨Z924,(R (R Z5299 u48 48) u112 112),Z924,Z924⟩,⟨(R u100 Z1800 100),(R Z6583 u108 108),(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨(R u63 Z2808 63),(R (R Z7538 u24 24) u88 88),(R u63 Z2808 63),(R u63 Z2808 63)⟩,Z3699⟩⟩,⟨⟨⟨(R u76 Z184 76),Z4140,(R u76 Z184 76),(R u76 Z184 76)⟩,⟨Z1129,Z5835,Z1129,Z1129⟩,⟨Z2139,(R (R Z6932 u24 24) u88 88),Z2139,Z2139⟩,⟨Z3091,(R Z7762 u108 108),Z3091,Z3091⟩⟩,⟨⟨(R (R Z403 u88 88) u104 104),(R (R Z4540 u48 48) u112 112),(R (R Z403 u88 88) u104 104),(R (R Z403 u88 88) u104 104)⟩,⟨Z1401,(R (R (R Z6178 u24 24) u82 82) u88 88),Z1401,Z1401⟩,⟨(R u49 Z2514 49),(R Z7246 u82 82),(R u49 Z2514 49),(R u49 Z2514 49)⟩,(R u127 Z3260 127)⟩,⟨⟨(R u74 Z716 74),(R (R Z4898 u48 48) u112 112),(R u74 Z716 74),(R u74 Z716 74)⟩,⟨(R (R Z1552 u90 90) u126 126),(R (R Z6390 u24 24) u88 88),(R (R Z1552 u90 90) u126 126),(R (R Z1552 u90 90) u126 126)⟩,⟨(R u100 Z2679 100),Z7423,(R u100 Z2679 100),(R u100 Z2679 100)⟩,Z3542⟩,⟨⟨Z969,(R (R Z5369 u48 48) u112 112),Z969,Z969⟩,⟨(R Z1894 u38 38),Z6623,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨Z2862,(R (R (R Z7557 u24 24) u88 88) u108 108),Z2862,Z2862⟩,Z3765⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3774,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z978,(R (R (R Z5399 u48 48) u106 106) u112 112),Z978,Z978⟩,⟨(R u102 Z1905 102),(R Z6640 u104 104),(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨Z2886,(R (R Z7562 u24 24) u88 88),Z2886,Z2886⟩⟩,⟨⟨(R u1 Z200 1),(R (R Z4176 u48 48) u112 112),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1167,(R Z5845 u106 106),Z1167,Z1167⟩,⟨Z2148,(R (R Z6949 u24 24) u88 88),Z2148,Z2148⟩,⟨Z3097,(R Z7811 u108 108),Z3097,Z3097⟩⟩,⟨⟨(R Z429 u10 10),Z4630,(R Z429 u10 10),(R Z429 u10 10)⟩,⟨Z1412,(R Z6192 u82 82),Z1412,Z1412⟩,⟨(R u113 Z2526 113),(R Z7255 u82 82),(R u113 Z2526 113),(R u113 Z2526 113)⟩,(R u63 Z3266 63)⟩,⟨⟨(R u15 Z732 15),(R (R Z5069 u48 48) u112 112),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R (R Z6398 u24 24) u88 88),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨Z2684,(R (R Z7489 u24 24) u88 88),Z2684,Z2684⟩,Z3572⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3831,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R Z1019 u82 82) u88 88),(R (R Z5495 u48 48) u112 112),(R (R Z1019 u82 82) u88 88),(R (R Z1019 u82 82) u88 88)⟩,⟨(R (R u102 Z1972 102) u104 104),Z6700,(R (R u102 Z1972 102) u104 104),(R (R u102 Z1972 102) u104 104)⟩,⟨(R u113 Z2946 113),Z7584,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨Z258,(R Z4252 u126 126),Z258,Z258⟩,⟨Z1280,Z5947,Z1280,Z1280⟩,⟨(R Z2240 u108 108),Z7035,(R Z2240 u108 108),(R Z2240 u108 108)⟩,(R u63 Z3126 63)⟩,⟨⟨(R u79 (R u76 Z543 76) 79),(R (R Z4678 u48 48) u112 112),(R u79 (R u76 Z543 76) 79),(R u79 (R u76 Z543 76) 79)⟩,⟨Z1470,(R (R Z6238 u24 24) u88 88),Z1470,Z1470⟩,⟨(R u49 Z2542 49),(R (R Z7293 u24 24) u88 88),(R u49 Z2542 49),(R u49 Z2542 49)⟩,Z3327⟩,⟨⟨(R u79 Z753 79),(R (R Z5179 u48 48) u112 112),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R Z1657 u88 88),(R Z6476 u108 108),(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R u49 Z2719 49),(R (R (R Z7505 u24 24) u88 88) u104 104),(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3620⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3876,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1070,(R Z5656 u106 106),Z1070,Z1070⟩,⟨(R Z2024 u104 104),(R (R Z6794 u24 24) u88 88),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R (R Z3012 u106 106) u126 126),(R Z7662 u108 108),(R (R Z3012 u106 106) u126 126),(R (R Z3012 u106 106) u126 126)⟩⟩,⟨⟨Z300,Z4424,Z300,Z300⟩,⟨(R u26 (R Z1309 u10 10) 26),Z6007,(R u26 (R Z1309 u10 10) 26),(R u26 (R Z1309 u10 10) 26)⟩,⟨Z2321,(R (R (R Z7206 u24 24) u82 82) u88 88),Z2321,Z2321⟩,Z3196⟩,⟨⟨Z618,(R Z4730 u126 126),Z618,Z618⟩,⟨Z1503,Z6328,Z1503,Z1503⟩,⟨Z2594,Z7332,Z2594,Z2594⟩,Z3399⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z5245,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u102 (R u100 Z1750 100) 102),Z6548,(R u102 (R u100 Z1750 100) 102),(R u102 (R u100 Z1750 100) 102)⟩,⟨(R Z2774 u38 38),(R (R Z7521 u24 24) u88 88),(R Z2774 u38 38),(R Z2774 u38 38)⟩,Z3680⟩⟩,⟨⟨⟨(R Z164 u36 36),Z4030,(R Z164 u36 36),(R Z164 u36 36)⟩,⟨(R Z1100 u24 24),(R (R Z5747 u48 48) u112 112),(R Z1100 u24 24),(R Z1100 u24 24)⟩,⟨Z2121,Z6842,Z2121,Z2121⟩,⟨(R u127 Z3057 127),Z7696,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z360,(R (R Z4498 u48 48) u112 112),Z360,Z360⟩,⟨Z1382,Z6060,Z1382,Z1382⟩,⟨(R u102 Z2383 102),(R Z7227 u82 82),(R u102 Z2383 102),(R u102 Z2383 102)⟩,(R u127 Z3249 127)⟩,⟨⟨(R Z692 u10 10),(R (R Z4809 u48 48) u112 112),(R Z692 u10 10),(R Z692 u10 10)⟩,⟨(R u26 Z1519 26),(R (R Z6372 u24 24) u88 88),(R u26 Z1519 26),(R u26 Z1519 26)⟩,⟨(R u113 Z2636 113),(R (R Z7400 u24 24) u88 88),(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3498⟩,⟨⟨Z941,(R (R Z5308 u48 48) u112 112),Z941,Z941⟩,⟨(R u100 Z1854 100),Z6595,(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨(R u127 Z2834 127),(R (R Z7545 u24 24) u88 88),(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3725⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3794,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z985,Z5405,Z985,Z985⟩,⟨Z1923,Z6660,Z1923,Z1923⟩,⟨(R (R Z2908 u88 88) u104 104),(R (R Z7566 u24 24) u88 88),(R (R Z2908 u88 88) u104 104),(R (R Z2908 u88 88) u104 104)⟩⟩,⟨⟨(R u65 Z221 65),(R Z4188 u126 126),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z1176 u88 88),(R (R Z5853 u48 48) u112 112),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2191,(R (R Z6955 u24 24) u88 88),Z2191,Z2191⟩,⟨Z3108,(R Z7833 u108 108),Z3108,Z3108⟩⟩,⟨⟨(R u74 (R u65 Z441 65) 74),Z4644,(R u74 (R u65 Z441 65) 74),(R u74 (R u65 Z441 65) 74)⟩,⟨(R u76 Z1428 76),(R Z6204 u82 82),(R u76 Z1428 76),(R u76 Z1428 76)⟩,⟨(R u113 Z2530 113),(R (R (R Z7273 u82 82) u104 104) u108 108),(R u113 Z2530 113),(R u113 Z2530 113)⟩,(R u63 Z3273 63)⟩,⟨⟨(R u15 Z741 15),(R Z5087 u126 126),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1606,Z6407,Z1606,Z1606⟩,⟨Z2688,(R (R Z7493 u24 24) u88 88),Z2688,Z2688⟩,Z3579⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3854,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1025,(R (R (R Z5505 u48 48) u112 112) u126 126),Z1025,Z1025⟩,⟨(R (R u102 Z1976 102) u104 104),(R (R (R Z6750 u24 24) u82 82) u88 88),(R (R u102 Z1976 102) u104 104),(R (R u102 Z1976 102) u104 104)⟩,⟨(R u113 Z2955 113),(R Z7626 u108 108),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R Z272 u38 38),Z4268,(R Z272 u38 38),(R Z272 u38 38)⟩,⟨(R Z1286 u90 90),(R Z5964 u82 82),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨(R (R (R Z2264 u12 12) u36 36) u48 48),(R Z7179 u82 82),(R (R (R Z2264 u12 12) u36 36) u48 48),(R (R (R Z2264 u12 12) u36 36) u48 48)⟩,(R u63 Z3140 63)⟩,⟨⟨(R u79 Z551 79),(R (R Z4694 u48 48) u112 112),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1480,Z6248,Z1480,Z1480⟩,⟨(R u49 Z2546 49),(R (R Z7309 u24 24) u88 88),(R u49 Z2546 49),(R u49 Z2546 49)⟩,Z3357⟩,⟨⟨(R u15 Z760 15),(R (R (R Z5189 u48 48) u112 112) u126 126),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6496,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2733 113),(R (R Z7509 u24 24) u88 88),(R u113 Z2733 113),(R u113 Z2733 113)⟩,Z3637⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3882,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1075,(R (R Z5692 u106 106) u126 126),Z1075,Z1075⟩,⟨Z2029,(R (R Z6798 u24 24) u88 88),Z2029,Z2029⟩,⟨(R (R (R Z3016 u90 90) u106 106) u126 126),(R Z7673 u108 108),(R (R (R Z3016 u90 90) u106 106) u126 126),(R (R (R Z3016 u90 90) u106 106) u126 126)⟩⟩,⟨⟨(R u79 Z328 79),(R (R Z4454 u48 48) u112 112),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R u26 (R Z1314 u10 10) 26),Z6015,(R u26 (R Z1314 u10 10) 26),(R u26 (R Z1314 u10 10) 26)⟩,⟨Z2338,(R (R (R (R Z7210 u24 24) u82 82) u88 88) u108 108),Z2338,Z2338⟩,Z3200⟩,⟨⟨(R u15 Z622 15),(R Z4761 u106 106),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u26 Z1507 26),(R (R Z6350 u24 24) u88 88),(R u26 Z1507 26),(R u26 Z1507 26)⟩,⟨(R u49 Z2598 49),Z7341,(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3452⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R (R Z5264 u48 48) u112 112),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R Z1787 u36 36),Z6559,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R Z2779 u38 38),(R (R Z7527 u24 24) u88 88),(R Z2779 u38 38),(R Z2779 u38 38)⟩,Z3689⟩⟩,⟨⟨⟨(R u76 Z172 76),Z4042,(R u76 Z172 76),(R u76 Z172 76)⟩,⟨Z1112,(R (R Z5824 u48 48) u112 112),Z1112,Z1112⟩,⟨(R Z2130 u106 106),Z6880,(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨Z3068,(R Z7726 u108 108),Z3068,Z3068⟩⟩,⟨⟨(R Z378 u24 24),(R Z4510 u126 126),(R Z378 u24 24),(R Z378 u24 24)⟩,⟨Z1392,Z6079,Z1392,Z1392⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z7235 u82 82),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,(R u127 Z3253 127)⟩,⟨⟨(R u74 Z703 74),(R Z4858 u126 126),(R u74 Z703 74),(R u74 Z703 74)⟩,⟨Z1534,(R (R (R Z6376 u24 24) u88 88) u104 104),Z1534,Z1534⟩,⟨Z2665,(R (R (R Z7404 u24 24) u88 88) u104 104),Z2665,Z2665⟩,Z3524⟩,⟨⟨Z951,Z5341,Z951,Z951⟩,⟨(R (R u100 Z1867 100) u104 104),(R Z6604 u104 104),(R (R u100 Z1867 100) u104 104),(R (R u100 Z1867 100) u104 104)⟩,⟨(R u127 Z2846 127),(R (R (R Z7549 u24 24) u88 88) u104 104),(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3730⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3811,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z992 u24 24),(R (R Z5413 u48 48) u112 112),(R Z992 u24 24),(R Z992 u24 24)⟩,⟨(R u102 Z1958 102),Z6672,(R u102 Z1958 102),(R u102 Z1958 102)⟩,⟨Z2912,Z7572,Z2912,Z2912⟩⟩,⟨⟨(R u65 Z232 65),Z4208,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1181,(R (R Z5863 u48 48) u112 112),Z1181,Z1181⟩,⟨Z2203,Z6959,Z2203,Z2203⟩,⟨(R Z3118 u108 108),(R Z7846 u108 108),(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨(R u65 Z450 65),(R (R (R Z4658 u48 48) u106 106) u112 112),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1438,(R (R Z6216 u82 82) u108 108),Z1438,Z1438⟩,⟨(R u113 Z2534 113),(R Z7279 u82 82),(R u113 Z2534 113),(R u113 Z2534 113)⟩,(R (R Z3316 u112 112) u126 126)⟩,⟨⟨(R u79 Z745 79),(R (R Z5134 u48 48) u112 112),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R Z1630 u24 24),(R Z6432 u108 108),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u100 Z2692 100),(R (R Z7497 u24 24) u88 88),(R u100 Z2692 100),(R u100 Z2692 100)⟩,Z3595⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3861,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1051,Z5606,Z1051,Z1051⟩,⟨Z1983,(R Z6761 u82 82),Z1983,Z1983⟩,⟨Z2965,Z7639,Z2965,Z2965⟩⟩,⟨⟨(R u102 Z283 102),(R (R Z4298 u48 48) u112 112),(R u102 Z283 102),(R u102 Z283 102)⟩,⟨(R u26 Z1292 26),(R (R Z5976 u24 24) u88 88),(R u26 Z1292 26),(R u26 Z1292 26)⟩,⟨Z2295,(R Z7187 u82 82),Z2295,Z2295⟩,(R u127 Z3165 127)⟩,⟨⟨(R u76 (R u74 Z593 74) 76),(R Z4706 u126 126),(R u76 (R u74 Z593 74) 76),(R u76 (R u74 Z593 74) 76)⟩,⟨Z1494,Z6272,Z1494,Z1494⟩,⟨(R u49 Z2550 49),(R (R (R Z7315 u24 24) u88 88) u108 108),(R u49 Z2550 49),(R u49 Z2550 49)⟩,Z3375⟩,⟨⟨(R u79 Z786 79),(R Z5201 u106 106),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6512,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2744 113),(R (R Z7513 u24 24) u88 88),(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3644⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3886,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1083,(R (R Z5703 u48 48) u112 112),Z1083,Z1083⟩,⟨(R (R Z2053 u36 36) u38 38),(R (R Z6802 u24 24) u88 88),(R (R Z2053 u36 36) u38 38),(R (R Z2053 u36 36) u38 38)⟩,⟨(R u63 Z3025 63),(R Z7681 u108 108),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u79 Z340 79),Z4464,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1356,Z6028,Z1356,Z1356⟩,⟨Z2345,(R (R (R Z7214 u24 24) u82 82) u88 88),Z2345,Z2345⟩,(R u63 Z3232 63)⟩,⟨⟨(R u79 Z647 79),Z4768,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u26 Z1511 26),(R (R Z6358 u24 24) u88 88),(R u26 Z1511 26),(R u26 Z1511 26)⟩,⟨(R u113 Z2621 113),Z7356,(R u113 Z2621 113),(R u113 Z2621 113)⟩,Z3460⟩,⟨⟨Z887,(R (R (R Z5294 u48 48) u106 106) u112 112),Z887,Z887⟩,⟨(R u100 Z1797 100),Z6572,(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R u102 Z2795 102),(R (R Z7533 u24 24) u88 88),(R u102 Z2795 102),(R u102 Z2795 102)⟩,Z3694⟩⟩,⟨⟨⟨(R u76 Z178 76),Z4126,(R u76 Z178 76),(R u76 Z178 76)⟩,⟨(R (R Z1125 u82 82) u88 88),(R (R Z5832 u48 48) u112 112),(R (R Z1125 u82 82) u88 88),(R (R Z1125 u82 82) u88 88)⟩,⟨Z2135,(R Z6906 u82 82),Z2135,Z2135⟩,⟨Z3085,(R Z7754 u108 108),Z3085,Z3085⟩⟩,⟨⟨(R Z400 u88 88),(R (R Z4537 u48 48) u112 112),(R Z400 u88 88),(R Z400 u88 88)⟩,⟨(R u26 Z1396 26),Z6087,(R u26 Z1396 26),(R u26 Z1396 26)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R (R Z7243 u82 82) u108 108),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,(R u127 Z3257 127)⟩,⟨⟨(R u74 Z710 74),(R (R Z4888 u106 106) u126 126),(R u74 Z710 74),(R u74 Z710 74)⟩,⟨(R (R Z1549 u90 90) u126 126),(R (R (R Z6384 u24 24) u88 88) u108 108),(R (R Z1549 u90 90) u126 126),(R (R Z1549 u90 90) u126 126)⟩,⟨(R Z2672 u36 36),(R (R Z7409 u24 24) u88 88),(R Z2672 u36 36),(R Z2672 u36 36)⟩,Z3538⟩,⟨⟨Z965,(R Z5356 u106 106),Z965,Z965⟩,⟨Z1871,Z6615,Z1871,Z1871⟩,⟨(R u127 Z2852 127),(R (R Z7553 u24 24) u88 88),(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z3746⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3826,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1006,(R (R Z5450 u48 48) u112 112),Z1006,Z1006⟩,⟨(R u102 Z1968 102),(R Z6684 u108 108),(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨(R u49 Z2926 49),Z7576,(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z4240 u48 48) u112 112),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u26 Z1239 26),(R (R (R Z5870 u48 48) u112 112) u126 126),(R u26 Z1239 26),(R u26 Z1239 26)⟩,⟨Z2230,Z6988,Z2230,Z2230⟩,(R Z3122 u108 108)⟩,⟨⟨(R (R (R u74 Z510 74) u90 90) u106 106),(R Z4668 u106 106),(R (R (R u74 Z510 74) u90 90) u106 106),(R (R (R u74 Z510 74) u90 90) u106 106)⟩,⟨Z1447,(R Z6227 u82 82),Z1447,Z1447⟩,⟨(R u113 Z2538 113),(R Z7289 u82 82),(R u113 Z2538 113),(R u113 Z2538 113)⟩,Z3323⟩,⟨⟨(R u79 Z749 79),(R Z5147 u126 126),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R Z1653 u88 88),Z6460,(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨(R u49 Z2701 49),(R (R Z7501 u24 24) u88 88),(R u49 Z2701 49),(R u49 Z2701 49)⟩,Z3616⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),Z3868,(R u74 (R u65 Z66 65) 74),(R u74 (R u65 Z66 65) 74)⟩,⟨Z1058,(R (R Z5643 u48 48) u112 112),Z1058,Z1058⟩,⟨Z2015,Z6775,Z2015,Z2015⟩,⟨(R u26 Z2980 26),Z7651,(R u26 Z2980 26),(R u26 Z2980 26)⟩⟩,⟨⟨(R u102 Z289 102),(R Z4310 u126 126),(R u102 Z289 102),(R u102 Z289 102)⟩,⟨(R u26 Z1299 26),Z5988,(R u26 Z1299 26),(R u26 Z1299 26)⟩,⟨Z2312,(R (R (R Z7202 u24 24) u82 82) u88 88),Z2312,Z2312⟩,Z3183⟩,⟨⟨(R u76 (R u74 Z603 74) 76),(R (R Z4714 u48 48) u112 112),(R u76 (R u74 Z603 74) 76),(R u76 (R u74 Z603 74) 76)⟩,⟨Z1499,Z6292,Z1499,Z1499⟩,⟨(R u113 Z2570 113),(R (R Z7319 u24 24) u88 88),(R u113 Z2570 113),(R u113 Z2570 113)⟩,Z3393⟩,⟨⟨(R u79 Z792 79),(R (R Z5218 u48 48) u112 112),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R (R Z1734 u36 36) u38 38),Z6532,(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨Z2755,(R (R (R Z7517 u24 24) u88 88) u108 108),Z2755,Z2755⟩,Z3661⟩⟩,⟨⟨⟨Z139,Z3986,Z139,Z139⟩,⟨Z1093,(R Z5736 u106 106),Z1093,Z1093⟩,⟨Z2095,Z6819,Z2095,Z2095⟩,⟨(R u127 Z3049 127),Z7686,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u79 Z346 79),Z4482,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1369,(R (R Z6047 u24 24) u88 88),Z1369,Z1369⟩,⟨Z2355,(R Z7221 u82 82),Z2355,Z2355⟩,(R u63 Z3242 63)⟩,⟨⟨(R u79 Z658 79),(R (R Z4780 u48 48) u112 112),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1515,(R (R Z6364 u24 24) u88 88),Z1515,Z1515⟩,⟨(R u113 Z2632 113),Z7394,(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3491⟩,⟨⟨Z934,Z5301,Z934,Z934⟩,⟨Z1808,(R Z6584 u108 108),Z1808,Z1808⟩,⟨(R u63 Z2811 63),(R (R (R Z7539 u24 24) u88 88) u104 104),(R u63 Z2811 63),(R u63 Z2811 63)⟩,Z3703⟩⟩,⟨⟨⟨(R u100 (R u76 Z185 76) 100),Z4142,(R u100 (R u76 Z185 76) 100),(R u100 (R u76 Z185 76) 100)⟩,⟨Z1141,(R Z5838 u106 106),Z1141,Z1141⟩,⟨Z2141,Z6935,Z2141,Z2141⟩,⟨Z3093,Z7766,Z3093,Z3093⟩⟩,⟨⟨(R (R Z404 u88 88) u104 104),Z4546,(R (R Z404 u88 88) u104 104),(R (R Z404 u88 88) u104 104)⟩,⟨Z1403,(R (R (R Z6180 u24 24) u82 82) u88 88),Z1403,Z1403⟩,⟨(R u49 Z2515 49),(R Z7247 u82 82),(R u49 Z2515 49),(R u49 Z2515 49)⟩,(R u127 Z3261 127)⟩,⟨⟨Z717,(R (R Z4899 u48 48) u112 112),Z717,Z717⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R Z6391 u24 24) u88 88),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨Z2680,(R Z7429 u108 108),Z2680,Z2680⟩,Z3543⟩,⟨⟨Z970,Z5371,Z970,Z970⟩,⟨(R Z1896 u38 38),Z6624,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨Z2871,(R (R (R Z7558 u24 24) u88 88) u108 108),Z2871,Z2871⟩,Z3767⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3787,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z979,(R Z5401 u106 106),Z979,Z979⟩,⟨(R u102 Z1906 102),(R Z6648 u104 104),(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨Z2896,(R (R Z7563 u24 24) u88 88),Z2896,Z2896⟩⟩,⟨⟨(R u1 Z201 1),Z4180,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1168,(R (R (R Z5847 u48 48) u106 106) u112 112),Z1168,Z1168⟩,⟨Z2150,(R (R Z6950 u24 24) u88 88),Z2150,Z2150⟩,⟨Z3099,(R (R Z7818 u104 104) u108 108),Z3099,Z3099⟩⟩,⟨⟨(R u74 (R u65 Z434 65) 74),Z4632,(R u74 (R u65 Z434 65) 74),(R u74 (R u65 Z434 65) 74)⟩,⟨Z1425,(R Z6196 u82 82),Z1425,Z1425⟩,⟨(R u113 Z2527 113),(R Z7256 u82 82),(R u113 Z2527 113),(R u113 Z2527 113)⟩,(R u63 Z3268 63)⟩,⟨⟨(R u15 Z734 15),(R Z5072 u126 126),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z6399 u24 24) u88 88),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u100 Z2685 100),(R (R Z7490 u24 24) u88 88),(R u100 Z2685 100),(R u100 Z2685 100)⟩,Z3575⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3832,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1021 u88 88),(R (R Z5499 u48 48) u112 112),(R Z1021 u88 88),(R Z1021 u88 88)⟩,⟨(R (R u102 Z1973 102) u104 104),Z6712,(R (R u102 Z1973 102) u104 104),(R (R u102 Z1973 102) u104 104)⟩,⟨(R u113 Z2947 113),Z7587,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨Z261,Z4262,Z261,Z261⟩,⟨(R Z1282 u90 90),Z5956,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2241,(R (R (R Z7174 u24 24) u82 82) u88 88),Z2241,Z2241⟩,(R u63 Z3127 63)⟩,⟨⟨(R u79 (R u76 Z544 76) 79),(R (R Z4680 u48 48) u112 112),(R u79 (R u76 Z544 76) 79),(R u79 (R u76 Z544 76) 79)⟩,⟨Z1471,(R (R Z6239 u24 24) u88 88),Z1471,Z1471⟩,⟨(R u49 Z2543 49),Z7296,(R u49 Z2543 49),(R u49 Z2543 49)⟩,Z3351⟩,⟨⟨(R u79 Z754 79),(R (R Z5183 u48 48) u112 112),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1659,Z6483,Z1659,Z1659⟩,⟨(R u113 Z2727 113),(R (R Z7506 u24 24) u88 88),(R u113 Z2727 113),(R u113 Z2727 113)⟩,Z3632⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3879,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1071,(R (R Z5659 u48 48) u112 112),Z1071,Z1071⟩,⟨(R Z2025 u104 104),(R (R Z6795 u24 24) u88 88),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R (R Z3013 u90 90) u126 126),Z7664,(R (R Z3013 u90 90) u126 126),(R (R Z3013 u90 90) u126 126)⟩⟩,⟨⟨(R u15 Z308 15),Z4426,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R u26 Z1310 26),Z6008,(R u26 Z1310 26),(R u26 Z1310 26)⟩,⟨Z2326,(R (R (R Z7207 u24 24) u82 82) u88 88),Z2326,Z2326⟩,Z3197⟩,⟨⟨(R u15 Z619 15),(R Z4732 u126 126),(R u15 Z619 15),(R u15 Z619 15)⟩,⟨Z1504,(R Z6332 u108 108),Z1504,Z1504⟩,⟨(R u49 Z2595 49),Z7333,(R u49 Z2595 49),(R u49 Z2595 49)⟩,Z3405⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z5247,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u102 (R u100 Z1751 100) 102),(R Z6551 u108 108),(R u102 (R u100 Z1751 100) 102),(R u102 (R u100 Z1751 100) 102)⟩,⟨(R Z2776 u38 38),(R (R (R Z7524 u24 24) u88 88) u104 104),(R Z2776 u38 38),(R Z2776 u38 38)⟩,Z3682⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u36 36),(R (R Z4034 u48 48) u112 112),(R (R Z165 u12 12) u36 36),(R (R Z165 u12 12) u36 36)⟩,⟨(R Z1102 u24 24),(R (R Z5748 u48 48) u112 112),(R Z1102 u24 24),(R Z1102 u24 24)⟩,⟨Z2122,Z6870,Z2122,Z2122⟩,⟨(R u127 Z3061 127),(R Z7714 u104 104),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z364,(R (R Z4500 u48 48) u112 112),Z364,Z364⟩,⟨Z1388,Z6068,Z1388,Z1388⟩,⟨(R (R (R Z2397 u106 106) u112 112) u126 126),(R (R Z7231 u82 82) u104 104),(R (R (R Z2397 u106 106) u112 112) u126 126),(R (R (R Z2397 u106 106) u112 112) u126 126)⟩,(R u127 Z3250 127)⟩,⟨⟨(R Z694 u10 10),(R (R Z4834 u48 48) u112 112),(R Z694 u10 10),(R Z694 u10 10)⟩,⟨Z1520,(R (R (R Z6373 u24 24) u88 88) u104 104),Z1520,Z1520⟩,⟨Z2645,(R (R Z7401 u24 24) u88 88),Z2645,Z2645⟩,Z3505⟩,⟨⟨Z948,(R (R (R Z5309 u48 48) u112 112) u126 126),Z948,Z948⟩,⟨(R u100 Z1860 100),Z6596,(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨(R u127 Z2837 127),(R (R (R Z7546 u24 24) u88 88) u104 104),(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3726⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3799,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z986,(R (R Z5408 u48 48) u112 112),Z986,Z986⟩,⟨(R u102 Z1955 102),Z6663,(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨(R (R Z2909 u88 88) u104 104),Z7567,(R (R Z2909 u88 88) u104 104),(R (R Z2909 u88 88) u104 104)⟩⟩,⟨⟨(R u65 Z225 65),Z4190,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R Z1177 u88 88),(R (R Z5857 u48 48) u112 112),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2193,(R (R Z6956 u24 24) u88 88),Z2193,Z2193⟩,⟨Z3110,(R Z7836 u108 108),Z3110,Z3110⟩⟩,⟨⟨(R u65 Z446 65),(R Z4646 u126 126),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1429,(R (R Z6208 u82 82) u104 104),Z1429,Z1429⟩,⟨(R u113 Z2531 113),(R (R Z7276 u82 82) u104 104),(R u113 Z2531 113),(R u113 Z2531 113)⟩,(R u127 Z3295 127)⟩,⟨⟨(R u79 Z742 79),(R (R Z5098 u48 48) u112 112),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R Z1627 u24 24),Z6408,(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u100 Z2689 100),(R (R (R Z7494 u24 24) u88 88) u104 104),(R u100 Z2689 100),(R u100 Z2689 100)⟩,Z3589⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3858,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1027,(R (R Z5594 u48 48) u112 112),Z1027,Z1027⟩,⟨Z1977,(R Z6752 u82 82),Z1977,Z1977⟩,⟨(R u113 Z2956 113),Z7629,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z275,Z4270,Z275,Z275⟩,⟨Z1287,Z5968,Z1287,Z1287⟩,⟨(R (R Z2266 u12 12) u36 36),(R Z7184 u82 82),(R (R Z2266 u12 12) u36 36),(R (R Z2266 u12 12) u36 36)⟩,(R u127 Z3162 127)⟩,⟨⟨(R u79 Z555 79),(R (R Z4696 u48 48) u112 112),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1481,Z6252,Z1481,Z1481⟩,⟨(R u49 Z2547 49),(R (R Z7310 u24 24) u88 88),(R u49 Z2547 49),(R u49 Z2547 49)⟩,Z3359⟩,⟨⟨(R u15 Z761 15),Z5195,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6500,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2738 113),(R (R Z7510 u24 24) u88 88),(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3639⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3883,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1076,(R (R Z5694 u48 48) u112 112),Z1076,Z1076⟩,⟨Z2040,(R (R (R Z6799 u24 24) u88 88) u104 104),Z2040,Z2040⟩,⟨(R (R (R Z3017 u90 90) u106 106) u126 126),Z7674,(R (R (R Z3017 u90 90) u106 106) u126 126),(R (R (R Z3017 u90 90) u106 106) u126 126)⟩⟩,⟨⟨(R u79 Z331 79),(R (R Z4456 u48 48) u112 112),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1341,Z6016,Z1341,Z1341⟩,⟨Z2342,(R (R (R Z7211 u24 24) u82 82) u88 88),Z2342,Z2342⟩,Z3201⟩,⟨⟨(R u15 Z634 15),(R (R Z4764 u48 48) u112 112),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1508,(R (R Z6352 u24 24) u88 88),Z1508,Z1508⟩,⟨(R u49 Z2608 49),Z7342,(R u49 Z2608 49),(R u49 Z2608 49)⟩,Z3455⟩,⟨⟨(R u26 Z875 26),Z5266,(R u26 Z875 26),(R u26 Z875 26)⟩,⟨(R Z1788 u36 36),Z6563,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u102 Z2782 102),(R (R Z7529 u24 24) u88 88),(R u102 Z2782 102),(R u102 Z2782 102)⟩,Z3690⟩⟩,⟨⟨⟨(R u100 Z174 100),(R Z4046 u126 126),(R u100 Z174 100),(R u100 Z174 100)⟩,⟨Z1122,Z5825,Z1122,Z1122⟩,⟨(R Z2131 u106 106),(R (R (R Z6903 u24 24) u82 82) u88 88),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨Z3071,Z7727,Z3071,Z3071⟩⟩,⟨⟨(R Z379 u24 24),(R Z4512 u126 126),(R Z379 u24 24),(R Z379 u24 24)⟩,⟨Z1393,Z6080,Z1393,Z1393⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z7236 u82 82),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,(R u127 Z3254 127)⟩,⟨⟨(R u74 Z704 74),(R Z4876 u106 106),(R u74 Z704 74),(R u74 Z704 74)⟩,⟨Z1540,(R (R Z6380 u24 24) u88 88),Z1540,Z1540⟩,⟨(R Z2668 u36 36),(R (R (R Z7406 u24 24) u88 88) u108 108),(R Z2668 u36 36),(R Z2668 u36 36)⟩,Z3525⟩,⟨⟨Z960,(R (R Z5348 u48 48) u112 112),Z960,Z960⟩,⟨(R (R u100 Z1868 100) u108 108),Z6608,(R (R u100 Z1868 100) u108 108),(R (R u100 Z1868 100) u108 108)⟩,⟨(R u127 Z2847 127),(R (R (R Z7550 u24 24) u88 88) u104 104),(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3733⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3813,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z996 u24 24),(R (R (R Z5414 u48 48) u112 112) u126 126),(R Z996 u24 24),(R Z996 u24 24)⟩,⟨(R u102 Z1959 102),(R Z6675 u108 108),(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨(R u49 Z2917 49),(R Z7573 u108 108),(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨(R u65 Z233 65),Z4210,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1235,(R (R Z5864 u48 48) u112 112),Z1235,Z1235⟩,⟨Z2205,(R Z6977 u108 108),Z2205,Z2205⟩,⟨Z3119,(R Z7848 u108 108),Z3119,Z3119⟩⟩,⟨⟨(R u65 Z452 65),(R (R (R Z4659 u48 48) u106 106) u112 112),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u76 Z1439 76),(R Z6219 u82 82),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R u113 Z2535 113),(R Z7282 u82 82),(R u113 Z2535 113),(R u113 Z2535 113)⟩,Z3317⟩,⟨⟨(R u79 Z746 79),(R Z5137 u126 126),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R Z1631 u24 24),Z6444,(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u100 Z2693 100),(R (R Z7498 u24 24) u88 88),(R u100 Z2693 100),(R u100 Z2693 100)⟩,Z3613⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3863,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1052,(R (R (R Z5634 u48 48) u106 106) u112 112),Z1052,Z1052⟩,⟨Z1989,(R (R Z6765 u24 24) u88 88),Z1989,Z1989⟩,⟨(R u26 Z2972 26),Z7642,(R u26 Z2972 26),(R u26 Z2972 26)⟩⟩,⟨⟨Z284,(R (R Z4300 u48 48) u112 112),Z284,Z284⟩,⟨(R u26 Z1293 26),Z5980,(R u26 Z1293 26),(R u26 Z1293 26)⟩,⟨Z2300,(R (R (R Z7188 u24 24) u82 82) u88 88),Z2300,Z2300⟩,(R u127 Z3166 127)⟩,⟨⟨(R u76 (R u74 Z594 74) 76),(R Z4708 u126 126),(R u76 (R u74 Z594 74) 76),(R u76 (R u74 Z594 74) 76)⟩,⟨Z1495,(R Z6276 u108 108),Z1495,Z1495⟩,⟨(R u49 Z2551 49),(R (R Z7316 u24 24) u88 88),(R u49 Z2551 49),(R u49 Z2551 49)⟩,Z3378⟩,⟨⟨(R u79 Z787 79),(R (R Z5204 u48 48) u112 112),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z6516 u108 108),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2745 113),(R (R Z7514 u24 24) u88 88),(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3645⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3895,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1084,(R (R (R Z5704 u48 48) u112 112) u126 126),Z1084,Z1084⟩,⟨(R (R (R Z2056 u36 36) u38 38) u48 48),(R (R Z6803 u24 24) u88 88),(R (R (R Z2056 u36 36) u38 38) u48 48),(R (R (R Z2056 u36 36) u38 38) u48 48)⟩,⟨(R u63 Z3031 63),Z7682,(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R u79 Z341 79),(R Z4466 u126 126),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1361,(R Z6035 u82 82),Z1361,Z1361⟩,⟨Z2347,(R Z7215 u82 82),Z2347,Z2347⟩,(R u63 Z3233 63)⟩,⟨⟨(R u79 Z648 79),(R Z4777 u106 106),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u26 Z1512 26),(R (R Z6360 u24 24) u88 88),(R u26 Z1512 26),(R u26 Z1512 26)⟩,⟨(R u113 Z2622 113),Z7384,(R u113 Z2622 113),(R u113 Z2622 113)⟩,Z3465⟩,⟨⟨Z917,(R Z5296 u106 106),Z917,Z917⟩,⟨(R u100 Z1798 100),(R Z6576 u104 104),(R u100 Z1798 100),(R u100 Z1798 100)⟩,⟨(R u102 Z2798 102),(R (R (R Z7534 u24 24) u88 88) u108 108),(R u102 Z2798 102),(R u102 Z2798 102)⟩,Z3696⟩⟩,⟨⟨⟨(R u100 (R u76 Z182 76) 100),Z4128,(R u100 (R u76 Z182 76) 100),(R u100 (R u76 Z182 76) 100)⟩,⟨(R Z1126 u88 88),(R (R Z5833 u48 48) u112 112),(R Z1126 u88 88),(R Z1126 u88 88)⟩,⟨Z2137,(R Z6916 u82 82),Z2137,Z2137⟩,⟨Z3086,Z7758,Z3086,Z3086⟩⟩,⟨⟨(R Z401 u104 104),(R (R Z4538 u48 48) u112 112),(R Z401 u104 104),(R Z401 u104 104)⟩,⟨(R u26 Z1398 26),Z6100,(R u26 Z1398 26),(R u26 Z1398 26)⟩,⟨(R u49 Z2509 49),(R Z7244 u82 82),(R u49 Z2509 49),(R u49 Z2509 49)⟩,(R u127 Z3258 127)⟩,⟨⟨(R u74 Z714 74),(R (R Z4890 u48 48) u112 112),(R u74 Z714 74),(R u74 Z714 74)⟩,⟨(R Z1550 u126 126),(R (R Z6387 u24 24) u88 88),(R Z1550 u126 126),(R Z1550 u126 126)⟩,⟨(R Z2673 u36 36),(R (R Z7410 u24 24) u88 88),(R Z2673 u36 36),(R Z2673 u36 36)⟩,Z3539⟩,⟨⟨Z966,(R Z5362 u126 126),Z966,Z966⟩,⟨(R Z1892 u38 38),Z6616,(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨Z2855,(R (R Z7555 u24 24) u88 88),Z2855,Z2855⟩,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3827,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1016,(R (R Z5460 u48 48) u112 112),Z1016,Z1016⟩,⟨(R u102 Z1969 102),(R Z6688 u108 108),(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R u49 Z2932 49),Z7577,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨Z244,Z4246,Z244,Z244⟩,⟨Z1273,(R (R (R Z5871 u48 48) u112 112) u126 126),Z1273,Z1273⟩,⟨(R Z2236 u108 108),Z6990,(R Z2236 u108 108),(R Z2236 u108 108)⟩,(R Z3123 u108 108)⟩,⟨⟨Z512,(R (R Z4670 u106 106) u126 126),Z512,Z512⟩,⟨Z1464,(R Z6228 u82 82),Z1464,Z1464⟩,⟨(R u113 Z2539 113),(R Z7290 u82 82),(R u113 Z2539 113),(R u113 Z2539 113)⟩,Z3324⟩,⟨⟨(R u79 Z750 79),(R (R Z5168 u48 48) u112 112),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R Z1654 u88 88),(R Z6468 u104 104),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u49 Z2705 49),(R (R Z7502 u24 24) u88 88),(R u49 Z2705 49),(R u49 Z2705 49)⟩,Z3617⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3873,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1059,(R (R Z5647 u48 48) u112 112),Z1059,Z1059⟩,⟨Z2016,Z6776,Z2016,Z2016⟩,⟨(R u26 Z2981 26),Z7657,(R u26 Z2981 26),(R u26 Z2981 26)⟩⟩,⟨⟨(R u102 Z292 102),(R Z4312 u126 126),(R u102 Z292 102),(R u102 Z292 102)⟩,⟨(R u26 Z1301 26),Z5996,(R u26 Z1301 26),(R u26 Z1301 26)⟩,⟨Z2317,(R (R (R Z7203 u24 24) u82 82) u88 88),Z2317,Z2317⟩,Z3189⟩,⟨⟨(R u76 (R u74 Z605 74) 76),(R (R Z4716 u48 48) u112 112),(R u76 (R u74 Z605 74) 76),(R u76 (R u74 Z605 74) 76)⟩,⟨Z1500,(R (R Z6294 u24 24) u88 88),Z1500,Z1500⟩,⟨(R u113 Z2572 113),Z7320,(R u113 Z2572 113),(R u113 Z2572 113)⟩,Z3394⟩,⟨⟨Z811,Z5236,Z811,Z811⟩,⟨(R (R Z1735 u36 36) u38 38),Z6535,(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨Z2757,(R (R Z7518 u24 24) u88 88),Z2757,Z2757⟩,Z3663⟩⟩,⟨⟨⟨Z141,Z3998,Z141,Z141⟩,⟨Z1094,(R (R Z5737 u106 106) u126 126),Z1094,Z1094⟩,⟨Z2104,Z6826,Z2104,Z2104⟩,⟨(R u127 Z3050 127),Z7687,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z349,Z4484,Z349,Z349⟩,⟨Z1371,(R (R Z6048 u24 24) u88 88),Z1371,Z1371⟩,⟨Z2358,(R (R Z7222 u82 82) u108 108),Z2358,Z2358⟩,(R u63 Z3244 63)⟩,⟨⟨(R u79 Z659 79),Z4782,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1516,(R (R Z6366 u24 24) u88 88),Z1516,Z1516⟩,⟨(R u113 Z2633 113),Z7395,(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3493⟩,⟨⟨Z935,(R (R Z5303 u48 48) u112 112),Z935,Z935⟩,⟨Z1817,Z6587,Z1817,Z1817⟩,⟨(R u63 Z2814 63),(R (R (R Z7541 u24 24) u88 88) u108 108),(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3704⟩⟩,⟨⟨⟨(R u100 Z186 100),Z4146,(R u100 Z186 100),(R u100 Z186 100)⟩,⟨Z1142,(R (R (R Z5839 u48 48) u106 106) u112 112),Z1142,Z1142⟩,⟨Z2142,(R (R Z6946 u24 24) u88 88),Z2142,Z2142⟩,⟨Z3094,Z7768,Z3094,Z3094⟩⟩,⟨⟨(R (R Z405 u88 88) u104 104),(R Z4550 u126 126),(R (R Z405 u88 88) u104 104),(R (R Z405 u88 88) u104 104)⟩,⟨(R u26 Z1405 26),(R Z6182 u82 82),(R u26 Z1405 26),(R u26 Z1405 26)⟩,⟨(R u49 Z2518 49),(R Z7251 u82 82),(R u49 Z2518 49),(R u49 Z2518 49)⟩,(R u127 Z3263 127)⟩,⟨⟨Z721,(R (R (R Z4900 u48 48) u112 112) u126 126),Z721,Z721⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z6392 u24 24) u88 88),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u100 Z2681 100),Z7442,(R u100 Z2681 100),(R u100 Z2681 100)⟩,Z3563⟩,⟨⟨Z972,(R Z5372 u126 126),Z972,Z972⟩,⟨(R u102 Z1899 102),Z6628,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R Z2881 u24 24),(R (R (R Z7559 u24 24) u88 88) u108 108),(R Z2881 u24 24),(R Z2881 u24 24)⟩,Z3769⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27594 ok27594)
