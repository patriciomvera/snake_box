import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H3_R1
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
private def s17515 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 8264961094718503436332) (lf 90117) (lf 90117)) (node (lf 133603213631667) (lf 1004421476105519154) (lf 133603213631667) (lf 133603213631667)) (node (lf 999919527894007962) (lf 9002893916859104002108) (lf 999919527894007962) (lf 999919527894007962)) (lf 3211569)) (node (node (lf 1155211) (lf 9150593962542034059310) (lf 1155211) (lf 1155211)) (node (lf 7010609527555859234970) (lf 1099000919121363032) (lf 7010609527555859234970) (lf 7010609527555859234970)) (lf 1892519) (lf 3424633)) (node (node (lf 6107144219) (lf 8265123247394833252438) (lf 6107144219) (lf 6107144219)) (node (lf 1663171) (lf 765688909715030028) (lf 1663171) (lf 1663171)) (lf 2023543) (lf 1008913530592428078)) (node (node (lf 12349391012) (lf 1004413777510744084) (lf 12349391012) (lf 12349391012)) (node (lf 16174948559) (lf 9002893903664964468772) (lf 16174948559) (lf 16174948559)) (lf 1958111) (lf 7084324429206577840156))) (node (node (node (lf 1597587) (lf 927836086473392172) (lf 1597587) (lf 1597587)) (node (lf 7852154917) (lf 1004421476776607804) (lf 7852154917) (lf 7852154917)) (node (lf 1827031) (lf 891820485607211076) (lf 1827031) (lf 1827031)) (lf 3547567)) (node (node (lf 1695887) (lf 9150449853951027707962) (lf 1695887) (lf 1695887)) (node (lf 4362575917) (lf 936838887815544840) (lf 4362575917) (lf 4362575917)) (lf 1126030764498567338) (lf 3539327)) (node (node (lf 85835946946058649289785356) (lf 105014500835336) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 1035945575395639430) (lf 9002749779680795328532) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 16712130805) (lf 1008913531397734458)) (node (node (lf 3020251149) (lf 860288694903832612) (lf 3020251149) (lf 3020251149)) (node (lf 14564352149) (lf 6936777503711955402790) (lf 14564352149) (lf 14564352149)) (lf 17249050817) (lf 8264961085922410414108))) (node (node (node (lf 13221798021) (lf 8265123224305089069100) (lf 13221798021) (lf 13221798021)) (node (lf 93696104730989123407757334) (lf 1098986074036666436) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (lf 1892581) (lf 3162451)) (node (node (lf 14161191059) (lf 9150548936441364922432) (lf 14161191059) (lf 14161191059)) (node (lf 139101174472877) (lf 972878680487821320) (lf 139101174472877) (lf 139101174472877)) (lf 16040911023) (lf 1116999920441557020)) (node (node (lf 1564823) (lf 14966161416) (lf 1564823) (lf 1564823)) (node (lf 8634058124478159274122) (lf 6936741473815424745508) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 16846315707) (lf 1116998271643877440)) (node (node (lf 59926403915789) (lf 1099000915631702052) (lf 59926403915789) (lf 59926403915789)) (node (lf 65426781003847) (lf 7969876238833885413418) (lf 65426781003847) (lf 65426781003847)) (lf 3227913) (lf 963856087936204828))) (node (node (node (lf 1188989884648439812) (lf 8043645202929371578414) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 1515703) (lf 1099000918181838922) (lf 1515703) (lf 1515703)) (lf 7852630117) (lf 3514795)) (node (node (lf 1499287) (lf 1008926169741606984) (lf 1499287) (lf 1499287)) (node (lf 1581121) (lf 945870276460675080) (lf 1581121) (lf 1581121)) (lf 16443662515) (lf 1116999921515298860)) (node (node (lf 10773348923200854310916) (lf 122604942622732) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 131405666967751) (lf 9002839860469435924516) (lf 131405666967751) (lf 131405666967751)) (lf 139105000128700) (lf 981902379597906006)) (node (node (lf 131403384971407) (lf 860285396771553322) (lf 131403384971407) (lf 131403384971407)) (node (lf 66526963769431) (lf 891810588928819250) (lf 66526963769431) (lf 66526963769431)) (lf 3440927) (lf 9298167905236374257692)))) (node (node (node (node (lf 1106053) (lf 7084387488397454164012) (lf 1106053) (lf 1106053)) (node (lf 1089973376620322978) (lf 1099000916571226162) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 68725987057755) (lf 891816087560699964) (lf 68725987057755) (lf 68725987057755)) (lf 3506487)) (node (node (lf 11611119757) (lf 7084387493895012302902) (lf 11611119757) (lf 11611119757)) (node (lf 9224227823600260169882) (lf 134155384815724) (lf 9224227823600260169882) (lf 9224227823600260169882)) (lf 2040037) (lf 3187075)) (node (node (lf 12550627475) (lf 9150593986731289870426) (lf 12550627475) (lf 12550627475)) (node (lf 1459221259681833026) (lf 7305757406889440149516) (lf 1459221259681833026) (lf 1459221259681833026)) (lf 16712130775) (lf 1135002774548742190)) (node (node (lf 90068884478223274941366282) (lf 1004421474092253204) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1728595) (lf 891802893421166628) (lf 1728595) (lf 1728595)) (lf 8658067577) (lf 8043555121041219354652))) (node (node (node (lf 1409359877) (lf 1080958476085690412) (lf 1409359877) (lf 1409359877)) (node (lf 7852236857) (lf 1004411581708681284) (lf 7852236857) (lf 7852236857)) (node (lf 106389051217826615441096736) (lf 972885278900027460) (lf 106389051217826615441096736) (lf 106389051217826615441096736)) (lf 3260741)) (node (node (lf 1163404) (lf 981890277923422272) (lf 1163404) (lf 1163404)) (node (lf 68723839311917) (lf 1098968476816801800) (lf 68723839311917) (lf 68723839311917)) (lf 13429788193594314407980) (lf 878297595318222876)) (node (node (lf 86321998758028) (lf 122607894986760) (lf 86321998758028) (lf 86321998758028)) (node (lf 40136939708425) (lf 6936804515414115024916) (lf 40136939708425) (lf 40136939708425)) (lf 16712114393) (lf 1135014320964337722)) (node (node (lf 59926403964965) (lf 1004410480049553444) (lf 59926403964965) (lf 59926403964965)) (node (lf 16443449541) (lf 7453367402570055188518) (lf 16443449541) (lf 16443449541)) (lf 17248952545) (lf 8264979100320919928860))) (node (node (node (lf 4764803079) (lf 9298167914032467279916) (lf 4764803079) (lf 4764803079)) (node (lf 100617327796375) (lf 1004418178912763974) (lf 100617327796375) (lf 100617327796375)) (lf 1876131) (lf 3424599)) (node (node (lf 7748434236364146507923) (lf 8855446067257749012544) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1135012671898730652) (lf 882808885621522440) (lf 1135012671898730652) (lf 1135012671898730652)) (lf 8657969261) (lf 819749701120606252)) (node (node (lf 999903581216882830) (lf 860277698176778252) (lf 999903581216882830) (lf 999903581216882830)) (node (lf 14027366541) (lf 765702103854563364) (lf 14027366541) (lf 14027366541)) (lf 68727732084797) (lf 113262784528456)) (node (node (lf 103915460059277) (lf 860288695038050342) (lf 103915460059277) (lf 103915460059277)) (node (lf 103367511432038939215151126) (lf 1098971775352274986) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3178765) (lf 1116978477548503068))) (node (node (node (lf 5033287691) (lf 9298023799943902789678) (lf 5033287691) (lf 5033287691)) (node (lf 16711688377) (lf 122609506025552) (lf 16711688377) (lf 16711688377)) (lf 7852564517) (lf 3309923)) (node (node (lf 14429642887) (lf 1080987063388209224) (lf 14429642887) (lf 14429642887)) (node (lf 106115624304824) (lf 7248510984) (lf 106115624304824) (lf 106115624304824)) (lf 16846315699) (lf 837765199141748782)) (node (node (lf 56628003266567) (lf 1004392886789505044) (lf 56628003266567) (lf 56628003266567)) (node (lf 8781650092566125297806) (lf 7674692301558441803812) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 115457138689183988937637950) (lf 1135024766928781398)) (node (node (lf 1071961176664227982) (lf 1004411579963850794) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1777879) (lf 7969876246530466807864) (lf 1777879) (lf 1777879)) (lf 3195173) (lf 6862972516317008347180)))) (node (node (node (node (lf 1138823) (lf 864785691287486508) (lf 1138823) (lf 1138823)) (node (lf 4094107699) (lf 1004411580903374904) (lf 4094107699) (lf 4094107699)) (node (lf 1567320846287716380) (lf 7969930291925018607676) (lf 1567320846287716380) (lf 1567320846287716380)) (lf 3506491)) (node (node (lf 11611119757) (lf 8855301946572114755638) (lf 11611119757) (lf 11611119757)) (node (lf 35738222026781) (lf 747687700647411720) (lf 35738222026781) (lf 35738222026781)) (lf 7315742795) (lf 3416479)) (node (node (lf 1286173) (lf 9298240000213807661152) (lf 1286173) (lf 1286173)) (node (lf 1459221259480481796) (lf 7969876222341210996748) (lf 1459221259480481796) (lf 1459221259480481796)) (lf 16577650871) (lf 1008913531129298998)) (node (node (lf 6862972516324592599178) (lf 1098983322371915796) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 16309215443) (lf 9002947946860493013028) (lf 16309215443) (lf 16309215443)) (lf 8658034801) (lf 6715398554930970476572))) (node (node (node (lf 4630618117) (lf 8265069181109560524844) (lf 4630618117) (lf 4630618117)) (node (lf 4093943829) (lf 1004417079266902084) (lf 4093943829) (lf 4093943829)) (node (lf 123709958062288) (lf 7969903275824812474438) (lf 123709958062288) (lf 123709958062288)) (lf 3211591)) (node (node (lf 1704076) (lf 1135012667535720512) (lf 1704076) (lf 1704076)) (node (lf 8389107741) (lf 93465736462344) (lf 8389107741) (lf 8389107741)) (lf 7584211023) (lf 864780749122306076)) (node (node (lf 221207) (lf 122608700391432) (lf 221207) (lf 221207)) (node (lf 44535120437257) (lf 846758099980615700) (lf 44535120437257) (lf 44535120437257)) (lf 16711884985) (lf 927848738507571264)) (node (node (lf 4094009381) (lf 1004418176631062564) (lf 4094009381) (lf 4094009381)) (node (lf 134154915823812) (lf 9002893904764476096550) (lf 134154915823812) (lf 134154915823812)) (lf 3162371) (lf 864776895194464284))) (node (node (node (lf 13355835527) (lf 6863008546213539004462) (lf 13355835527) (lf 13355835527)) (node (lf 9076653869361651826838) (lf 122608834936902) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 1892515) (lf 3539291)) (node (node (lf 1220755) (lf 9298239982621621616704) (lf 1220755) (lf 1220755)) (node (lf 532543) (lf 103361341259784) (lf 532543) (lf 532543)) (lf 17248952529) (lf 94568939323436)) (node (node (lf 303139) (lf 860285394758287372) (lf 303139) (lf 303139)) (node (lf 13557596300) (lf 7969795170742057713700) (lf 13557596300) (lf 13557596300)) (lf 68726792364093) (lf 131954482479176)) (node (node (lf 95119165653132) (lf 1004411579695415334) (lf 95119165653132) (lf 95119165653132)) (node (lf 119311441649815) (lf 7231970451485188653106) (lf 119311441649815) (lf 119311441649815)) (lf 3277077) (lf 8043744272225569259548))) (node (node (node (lf 11476770955) (lf 1116988373153153070) (lf 11476770955) (lf 11476770955)) (node (lf 33539064487979) (lf 122609640243282) (lf 33539064487979) (lf 33539064487979)) (lf 1876133) (lf 3342701)) (node (node (lf 14564139159) (lf 1135039055815114824) (lf 14564139159) (lf 14564139159)) (node (lf 140750441922744) (lf 6272631652368769122316) (lf 140750441922744) (lf 140750441922744)) (lf 8389599349) (lf 95668450951214)) (node (node (lf 12282355879) (lf 1004396185324437524) (lf 12282355879) (lf 12282355879)) (node (lf 53331750412361) (lf 846766897147379748) (lf 53331750412361) (lf 53331750412361)) (lf 2105567) (lf 1080987068958376032)) (node (node (lf 7583834157) (lf 122606955888682) (lf 7583834157) (lf 7583834157)) (node (lf 1843417) (lf 7969885253729721565240) (lf 1843417) (lf 1843417)) (lf 3162407) (lf 8855220876281263800364)))) (node (node (node (node (lf 1204363) (lf 8265006130714777223212) (lf 1204363) (lf 1204363)) (node (lf 4094058533) (lf 1099000916973879352) (lf 4094058533) (lf 4094058533)) (node (lf 778327) (lf 9002983988851651575868) (lf 778327) (lf 778327)) (lf 3408193)) (node (node (lf 5301985295) (lf 8855446061760190873654) (lf 5301985295) (lf 5301985295)) (node (lf 8389107771) (lf 846766893925957640) (lf 8389107771) (lf 8389107771)) (lf 16040943787) (lf 3383707)) (node (node (lf 33537050976269) (lf 122604941836296) (lf 33537050976269) (lf 33537050976269)) (node (lf 98531217821732469624815622) (lf 6789140490831622602772) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 113643749955258445950812216) (lf 878307492936286266)) (node (node (lf 8633913991695749628042) (lf 860280998322323492) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 133605092909203) (lf 90167201988644) (lf 133605092909203) (lf 133605092909203)) (lf 8657838145) (lf 8855220867485170778140))) (node (node (node (lf 10000375941) (lf 8265105209906579554348) (lf 10000375941) (lf 10000375941)) (node (lf 1499191) (lf 107764958068804) (lf 1499191) (lf 1499191)) (node (lf 843877) (lf 1098987168514932806) (lf 843877) (lf 843877)) (lf 3359055)) (node (node (lf 5570453523) (lf 9298086860234290741312) (lf 5570453523) (lf 5570453523)) (node (lf 139101174472891) (lf 97862709297160) (lf 139101174472891) (lf 139101174472891)) (lf 16175194343) (lf 963877533110681628)) (node (node (lf 1269903) (lf 122609640030216) (lf 1269903) (lf 1269903)) (node (lf 12101460473106039078920) (lf 9002947938064399990804) (lf 12101460473106039078920) (lf 12101460473106039078920)) (lf 8389615675) (lf 1008911880586788928)) (node (node (lf 7315365933) (lf 122606553104420) (lf 7315365933) (lf 7315365933)) (node (lf 134154915709076) (lf 828755797172748330) (lf 134154915709076) (lf 134154915709076)) (lf 3285391) (lf 8855301932278463594524))) (node (node (node (lf 891803995751956615) (lf 7896044228741662457902) (lf 891803995751956615) (lf 891803995751956615)) (node (lf 8120639543) (lf 972888583004946506) (lf 8120639543) (lf 8120639543)) (lf 1990851) (lf 3408225)) (node (node (lf 1237015) (lf 1117005965339246664) (lf 1237015) (lf 1237015)) (node (lf 1581247) (lf 1098986069003108360) (lf 1581247) (lf 1581247)) (lf 7852679219) (lf 1008913530458210348)) (node (node (lf 1368227) (lf 1004413776973873164) (lf 1368227) (lf 1368227)) (node (lf 61028197556295) (lf 7231952429390097743908) (lf 61028197556295) (lf 61028197556295)) (lf 141304224719037) (lf 981897981551394894)) (node (node (lf 3154468903) (lf 122606687322150) (lf 3154468903) (lf 3154468903)) (node (lf 9076798002144061472918) (lf 7969876243231931924530) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 3391773) (lf 9150566931048665137180))) (node (node (node (lf 1155085) (lf 9298086850338686091310) (lf 1155085) (lf 1155085)) (node (lf 103916399648939) (lf 122610042765400) (lf 103916399648939) (lf 103916399648939)) (lf 6912794663) (lf 3178869)) (node (node (lf 14497022102) (lf 8855446074954330406990) (lf 14497022102) (lf 14497022102)) (node (lf 614467) (lf 738667311950757900) (lf 614467) (lf 614467)) (lf 16980582645) (lf 963877534318641198)) (node (node (lf 8486322024707295297670) (lf 860290892853379092) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 15101206735) (lf 7674728330355460833316) (lf 15101206735) (lf 15101206735)) (lf 2056415) (lf 1135043458626453624)) (node (node (lf 3959873587) (lf 1004410480989077554) (lf 3959873587) (lf 3959873587)) (node (lf 67626072694859) (lf 7305793462074738245692) (lf 67626072694859) (lf 67626072694859)) (lf 3162411) (lf 819749695013699628))))) (node (node (node (node (node (lf 286725) (lf 8855256905078282829868) (lf 286725) (lf 286725)) (node (lf 133602945163411) (lf 122607492628530) (lf 133602945163411) (lf 133602945163411)) (node (lf 1126021967331868826) (lf 7674737350748855124028) (lf 1126021967331868826) (lf 1126021967331868826)) (lf 3244337)) (node (node (lf 10537246859) (lf 9298167915131978907694) (lf 10537246859) (lf 10537246859)) (node (lf 9224227824150620029098) (lf 14966161500) (lf 9224227824150620029098) (lf 9224227824150620029098)) (lf 16040911047) (lf 3449251)) (node (node (lf 6107389979) (lf 9298140915524447191126) (lf 6107389979) (lf 6107389979)) (node (lf 1728707) (lf 6936804511016068513804) (lf 1728707) (lf 1728707)) (lf 8121147479) (lf 1080959579020197934)) (node (node (lf 1400875) (lf 1004417076045676564) (lf 1400875) (lf 1400875)) (node (lf 1843409) (lf 7674737337554715590692) (lf 1843409) (lf 1843409)) (lf 1958079) (lf 774704902646890524))) (node (node (node (lf 7158066364012550996100) (lf 963864884029227052) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 7852154901) (lf 105015977803836) (lf 7852154901) (lf 7852154901)) (node (lf 1827023) (lf 7969903274725300846660) (lf 1827023) (lf 1827023)) (lf 3178821)) (node (node (lf 11745222791) (lf 9298023806540972556346) (lf 11745222791) (lf 11745222791)) (node (lf 4362575901) (lf 972867685371379720) (lf 4362575901) (lf 4362575901)) (lf 68727060930605) (lf 774708756574732316)) (node (node (lf 85837127663781805736280084) (lf 122606686879752) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 8486466157489704943750) (lf 6936777493816350752788) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 16712130777) (lf 1080966176089964602)) (node (node (lf 7315234859) (lf 1004403882979688484) (lf 7315234859) (lf 7315234859)) (node (lf 16443400389) (lf 846767996659007526) (lf 16443400389) (lf 16443400389)) (lf 17249018097) (lf 8855256896282189807644))) (node (node (node (lf 882795696851353733) (lf 9298140892434703007788) (lf 882795696851353733) (lf 882795696851353733)) (node (lf 101717107957927) (lf 1099000917779185732) (lf 101717107957927) (lf 101717107957927)) (lf 1925349) (lf 3277139)) (node (node (lf 12013723795) (lf 9298122889031309770816) (lf 12013723795) (lf 12013723795)) (node (lf 139101174472861) (lf 101161244229640) (lf 139101174472861) (lf 139101174472861)) (lf 16040714415) (lf 1134996726765027356)) (node (node (lf 1826967) (lf 134153237331976) (lf 1826967) (lf 1826967)) (node (lf 14027415749) (lf 7231889378995314442276) (lf 14027415749) (lf 14027415749)) (lf 16846250171) (lf 1116999922857476160)) (node (node (lf 59927477723149) (lf 860280998456541222) (lf 59927477723149) (lf 59927477723149)) (node (lf 47834326425623) (lf 7969885246033140170794) (lf 47834326425623) (lf 47834326425623)) (lf 3260681) (lf 981870486714122268))) (node (node (node (lf 145140366778372) (lf 8265006131814288850990) (lf 145140366778372) (lf 145140366778372)) (node (lf 16711622839) (lf 972891881539829840) (lf 16711622839) (lf 16711622839)) (lf 7315693637) (lf 3539297)) (node (node (lf 1761431) (lf 1080983764853276744) (lf 1761431) (lf 1761431)) (node (lf 4362575929) (lf 972892974139195400) (lf 4362575929) (lf 4362575929)) (lf 16577880275) (lf 1135001675037114412)) (node (node (lf 15369347237) (lf 1098983321835044876) (lf 15369347237) (lf 15369347237)) (node (lf 114912858267791) (lf 7231970443788607258660) (lf 114912858267791) (lf 114912858267791)) (lf 140754468896956) (lf 1008923977362178134)) (node (node (lf 855780147877691534) (lf 1004400584847409194) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 66526426882121) (lf 9002983983354093436978) (lf 66526426882121) (lf 66526426882121)) (lf 3490079) (lf 9298239962830412316700)))) (node (node (node (node (lf 1138821) (lf 8264979109117012951084) (lf 1138821) (lf 1138821)) (node (lf 1089971177395601554) (lf 860290895269298232) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 53332555816989) (lf 7969903270327254335548) (lf 53332555816989) (lf 53332555816989)) (lf 3522871)) (node (node (lf 1286285) (lf 864791188845625398) (lf 1286285) (lf 1286285)) (node (lf 1548349) (lf 846753699786227720) (lf 1548349) (lf 1548349)) (lf 2040049) (lf 3219847)) (node (node (lf 12550627467) (lf 9298239996915272777818) (lf 12550627467) (lf 12550627467)) (node (lf 1459205866317692932) (lf 7674692288364302270476) (lf 1459205866317692932) (lf 1459205866317692932)) (lf 16712130743) (lf 878307492667850806)) (node (node (lf 90068884532266470469812234) (lf 122605479362580) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 12470404365078690807826) (lf 7969903257133114802212) (lf 12470404365078690807826) (lf 12470404365078690807826)) (lf 8658067569) (lf 8264916049926136627228))) (node (node (node (lf 2483101701) (lf 1116987273641525292) (lf 2483101701) (lf 2483101701)) (node (lf 3825508373) (lf 909834889686761540) (lf 3825508373) (lf 3825508373)) (node (lf 106390194929471084095537184) (lf 9002983993249698086980) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (lf 3293509)) (node (node (lf 13959807116) (lf 1008911876090298432) (lf 13959807116) (lf 13959807116)) (node (lf 68723839311901) (lf 972868784883023880) (lf 68723839311901) (lf 68723839311901)) (lf 13429788191944845590572) (lf 878301993364799516)) (node (node (lf 103364630364308) (lf 105015977410568) (lf 103364630364308) (lf 103364630364308)) (node (lf 48933703852103) (lf 9002839851673342902292) (lf 48933703852103) (lf 48933703852103)) (lf 16712114361) (lf 105564055601216)) (node (node (lf 33538124898317) (lf 891817740586237988) (lf 33538124898317) (lf 33538124898317)) (node (lf 14564237461) (lf 7969876236634862157862) (lf 14564237461) (lf 14564237461)) (lf 17248952513) (lf 8855274910680699322396))) (node (node (node (lf 4764852231) (lf 9150666019036560490540) (lf 4764852231) (lf 4764852231)) (node (lf 7010591510958326464662) (lf 972886383981690950) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 1925351) (lf 3490135)) (node (node (lf 1220629) (lf 9150593972437638709312) (lf 1220629) (lf 1220629)) (node (lf 9298023808194401632412) (lf 891816085010481160) (lf 9298023808194401632412) (lf 9298023808194401632412)) (lf 7584194641) (lf 837764099630121004)) (node (node (lf 4362346525) (lf 1004392886252634124) (lf 4362346525) (lf 4362346525)) (node (lf 13960298692) (lf 6789203550022498926628) (lf 13960298692) (lf 13960298692)) (lf 68727329366109) (lf 117660831105096)) (node (node (lf 103915460010125) (lf 860290894061338662) (lf 103915460010125) (lf 103915460010125)) (node (lf 103367511432038939215052822) (lf 6936804531906789441586) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 3244301) (lf 1134992876326420508))) (node (node (node (lf 5033517067) (lf 927837185985019950) (lf 5033517067) (lf 5033517067)) (node (lf 16711688377) (lf 1099000918584492112) (lf 16711688377) (lf 16711688377)) (lf 6778560549) (lf 3178861)) (node (node (lf 14429905047) (lf 1117015860944044104) (lf 14429905047) (lf 14429905047)) (node (lf 1153027620231151800) (lf 134148203970568) (lf 1153027620231151800) (lf 1153027620231151800)) (lf 16309182643) (lf 878304193596047406)) (node (node (lf 10846928735012479320070) (lf 860278798225293332) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 8781650092566125265038) (lf 7748479277853414228004) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 2105595) (lf 1008926176385433690)) (node (node (lf 4362461229) (lf 972882534281707562) (lf 4362461229) (lf 4362461229)) (node (lf 15101272279) (lf 882806688208945208) (lf 15101272279) (lf 15101272279)) (lf 3227941) (lf 7084333445201925619756)))) (node (node (node (node (lf 1204359) (lf 7600923344060025405484) (lf 1204359) (lf 1204359)) (node (lf 3825623077) (lf 972882535221231672) (lf 3825623077) (lf 3825623077)) (node (lf 1826911) (lf 936852083834486844) (lf 1826911) (lf 1826911)) (lf 3522875)) (node (node (lf 1171471) (lf 9298023804341949300790) (lf 1171471) (lf 1171471)) (node (lf 68723839311931) (lf 765702099425329160) (lf 68723839311931) (lf 68723839311931)) (lf 7315742763) (lf 3506557)) (node (node (lf 51129237069845) (lf 9298276029010826690656) (lf 51129237069845) (lf 51129237069845)) (node (lf 47834058006599) (lf 7969885229540465754124) (lf 47834058006599) (lf 47834058006599)) (lf 9150697582724241866934) (lf 1116999922186387510)) (node (node (lf 8633913991695816810658) (lf 1099000914557960212) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 14698569875) (lf 945846088949710884) (lf 14698569875) (lf 14698569875)) (lf 8658034785) (lf 7084333436405832597532))) (node (node (node (lf 2483200005) (lf 8855364991469339918380) (lf 2483200005) (lf 2483200005)) (node (lf 7852236837) (lf 945863686705791044) (lf 7852236837) (lf 7852236837)) (node (lf 140752589668568) (lf 972886377337913414) (lf 140752589668568) (lf 140752589668568)) (lf 3424585)) (node (node (lf 1204243) (lf 8265069192104676802624) (lf 1204243) (lf 1204243)) (node (lf 68723570745373) (lf 882803388063301640) (lf 68723570745373) (lf 68723570745373)) (lf 7584210991) (lf 878307490923020316)) (node (node (lf 188431) (lf 122608834625544) (lf 188431) (lf 188431)) (node (lf 48933166948361) (lf 846758101054357524) (lf 48933166948361) (lf 48933166948361)) (lf 9445854497302812229816) (lf 963875884313002048)) (node (node (lf 3020201997) (lf 972882533879054372) (lf 3020201997) (lf 3020201997)) (node (lf 118761350267028) (lf 7969885243834116915238) (lf 118761350267028) (lf 118761350267028)) (lf 3187075) (lf 7600923335263932383260))) (node (node (node (lf 11208417415) (lf 7084369475098456277038) (lf 11208417415) (lf 11208417415)) (node (lf 9076653868811560468630) (lf 1098987173548294214) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 1990891) (lf 3277149)) (node (node (lf 10537312389) (lf 9298276011418640646208) (lf 10537312389) (lf 10537312389)) (node (lf 516155) (lf 972885277557686280) (lf 516155) (lf 516155)) (lf 140753663541456) (lf 107213927022636)) (node (node (lf 319523) (lf 860288693293219852) (lf 319523) (lf 319523)) (node (lf 13960249484) (lf 801730900873592868) (lf 13960249484) (lf 13960249484)) (lf 114852675792889672658288700) (lf 136352529055816)) (node (node (lf 103365704237196) (lf 972882534013272102) (lf 103365704237196) (lf 103365704237196)) (node (lf 9076798002144061571270) (lf 7674692309255023198258) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 3293461) (lf 8855401011470265925660))) (node (node (node (lf 11476787339) (lf 1135002771931070510) (lf 11476787339) (lf 11476787339)) (node (lf 67623924949035) (lf 1098993770618060882) (lf 67623924949035) (lf 67623924949035)) (lf 16443547813) (lf 3285391)) (node (node (lf 14564139157) (lf 9298122896727891165262) (lf 14564139157) (lf 14564139157)) (node (lf 1597507) (lf 6936714439023520940044) (lf 1597507) (lf 1597507)) (lf 13724936103172250681444) (lf 107214061240366)) (node (node (lf 11745419399) (lf 860285395295158292) (lf 11745419399) (lf 11745419399)) (node (lf 62127843434569) (lf 9002857874867945439268) (lf 62127843434569) (lf 62127843434569)) (lf 2105535) (lf 1117015865977405536)) (node (node (lf 167130062766124) (lf 1099000916034355242) (lf 167130062766124) (lf 167130062766124)) (node (lf 2040025) (lf 891813887463702584) (lf 2040025) (lf 2040025)) (lf 3211559) (lf 9150368781461153497132)))) (node (node (node (node (lf 1335435) (lf 8855301941074556616748) (lf 1335435) (lf 1335435)) (node (lf 4094058517) (lf 882810542942093372) (lf 4094058517) (lf 4094058517)) (node (lf 778319) (lf 1098981670956793916) (lf 778319) (lf 778319)) (lf 3440961)) (node (node (lf 1171595) (lf 9298167919530025418806) (lf 1171595) (lf 1171595)) (node (lf 33539064438813) (lf 882795691481792520) (lf 33539064438813) (lf 33539064438813)) (lf 16846250187) (lf 3408255)) (node (node (lf 51129237020685) (lf 122605478772744) (lf 51129237020685) (lf 51129237020685)) (node (lf 1035945575865442498) (lf 6936714443421567451156) (lf 1035945575865442498) (lf 1035945575865442498)) (lf 13872496543863466033208) (lf 107214866546746)) (node (node (lf 1417261) (lf 1004396186398179364) (lf 1417261) (lf 1417261)) (node (lf 8929206034056095482002) (lf 1098968476817260580) (lf 8929206034056095482002) (lf 8929206034056095482002)) (lf 17249050873) (lf 9150368772665060474908))) (node (node (node (lf 11074117765) (lf 8855401020266358947884) (lf 11074117765) (lf 11074117765)) (node (lf 31339772796967) (lf 122608700588100) (lf 31339772796967) (lf 31339772796967)) (lf 876645) (lf 3440975)) (node (node (lf 10134659219) (lf 8043744292016778559552) (lf 10134659219) (lf 10134659219)) (node (lf 103916399599773) (lf 97863783038984) (lf 103916399599773) (lf 103916399599773)) (lf 16175194319) (lf 981891931620196380)) (node (node (lf 1564827) (lf 118760074313736) (lf 1564827) (lf 1564827)) (node (lf 1663051) (lf 6936723459416915230756) (lf 1663051) (lf 1663051)) (lf 8255135803) (lf 1008913531800387648)) (node (node (lf 7315234829) (lf 105014367191076) (lf 7315234829) (lf 7315234829)) (node (lf 1761367) (lf 7674692304856976687146) (lf 1761367) (lf 1761367)) (lf 3293443) (lf 9150449837458353291292))) (node (node (node (lf 145136138895364) (lf 8264979110216524578862) (lf 145136138895364) (lf 145136138895364)) (node (lf 66524816023607) (lf 1004421477716131914) (lf 66524816023607) (lf 66524816023607)) (lf 1990819) (lf 3440993)) (node (node (lf 5838921751) (lf 981902372551442504) (lf 5838921751) (lf 5838921751)) (node (lf 1564859) (lf 972886377069330440) (lf 1564859) (lf 1564859)) (lf 7718199347) (lf 1080958479508570156)) (node (node (lf 1400995) (lf 1004418175020449804) (lf 1400995) (lf 1400995)) (node (lf 43435743043599) (lf 7305739405685070168100) (lf 43435743043599) (lf 43435743043599)) (lf 140754468946164) (lf 1008919579315667022)) (node (node (lf 7449468971) (lf 105014501408806) (lf 7449468971) (lf 7449468971)) (node (lf 9076798001593970114710) (lf 882803389674061874) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3490077) (lf 9298140883638609985564))) (node (node (node (lf 1206988890263601156) (lf 8265105211006091182126) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 103916399648923) (lf 118760074477656) (lf 103916399648923) (lf 103916399648923)) (lf 1958119) (lf 3228021)) (node (node (lf 14497022100) (lf 9150593980134220103758) (lf 14497022100) (lf 14497022100)) (node (lf 680003) (lf 6936723446222775697420) (lf 680003) (lf 680003)) (lf 16712114405) (lf 981880387217866798)) (node (node (lf 1368229) (lf 882810540257738772) (lf 1368229) (lf 1368229)) (node (lf 16174948559) (lf 7969876235535350530084) (lf 16174948559) (lf 16174948559)) (lf 2056383) (lf 6420241642551826022428)) (node (node (lf 3959840787) (lf 1004411580500721714) (lf 3959840787) (lf 3959840787)) (node (lf 104576584825608357357961242) (lf 7674728343549600366652) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 3195179) (lf 7600878308063751618604))))) (node (node (node (node (node (lf 155659) (lf 9150404810258172526636) (lf 155659) (lf 155659)) (node (lf 133603213598867) (lf 105015306715186) (lf 133603213598867) (lf 133603213598867)) (node (lf 1126021967331803290) (lf 7969885255928744820796) (lf 1126021967331803290) (lf 1126021967331803290)) (lf 3359031)) (node (node (lf 10537246853) (lf 9150666020136072118318) (lf 10537246853) (lf 10537246853)) (node (lf 9224227824150620029082) (lf 134155384815708) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 15503777959) (lf 3506553)) (node (node (lf 12550643867) (lf 8855446079352376918102) (lf 12550643867) (lf 12550643867)) (node (lf 1613893) (lf 828739304498331660) (lf 1613893) (lf 1613893)) (lf 8121147447) (lf 1116988376039227438)) (node (node (lf 32438747504683) (lf 1004418175557320724) (lf 32438747504683) (lf 32438747504683)) (node (lf 1974481) (lf 7969885242734605287460) (lf 1974481) (lf 1974481)) (lf 9445859000902036996286) (lf 7600833263271384809500))) (node (node (node (lf 1089541) (lf 981879282807144492) (lf 1089541) (lf 1089541)) (node (lf 4094107685) (lf 1098983325056270396) (lf 4094107685) (lf 4094107685)) (node (lf 1843297) (lf 7748569367438147846212) (lf 1843297) (lf 1843297)) (lf 3195205)) (node (node (lf 13892968591) (lf 927847081589669952) (lf 13892968591) (lf 13892968591)) (node (lf 8389140541) (lf 90166127788040) (lf 8389140541) (lf 8389140541)) (lf 13429788193594314408036) (lf 878296495806578716)) (node (node (lf 85837127663781805736280076) (lf 122606955347976) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 44535120453701) (lf 7674647256766074994708) (lf 44535120453701) (lf 44535120453701)) (lf 16712130745) (lf 1116999922454822970)) (node (node (lf 33538124898341) (lf 860290893927120932) (lf 33538124898341) (lf 33538124898341)) (node (lf 14161584277) (lf 9002857875967457067046) (lf 14161584277) (lf 14161584277)) (lf 17249018081) (lf 9297978754052024352796))) (node (node (node (lf 1105927) (lf 8855446056262632734764) (lf 1105927) (lf 1105927)) (node (lf 101717107957911) (lf 1004413780866187334) (lf 101717107957911) (lf 101717107957911)) (lf 1990885) (lf 3293523)) (node (node (lf 12013756563) (lf 8855419045659984740416) (lf 12013756563) (lf 12013756563)) (node (lf 864795044787617948) (lf 101162317971464) (lf 864795044787617948) (lf 864795044787617948)) (lf 8855513644349823500462) (lf 1135014318951071772)) (node (node (lf 1564815) (lf 134155384815624) (lf 1564815) (lf 1564815)) (node (lf 14027415693) (lf 7674611236765148987428) (lf 14027415693) (lf 14027415693)) (lf 16846119099) (lf 1135012670153392192)) (node (node (lf 103915460059301) (lf 860285396503117862) (lf 103915460059301) (lf 103915460059301)) (node (lf 65426781003799) (lf 936842188229836842) (lf 65426781003799) (lf 65426781003799)) (lf 3293449) (lf 1008892084880998428))) (node (node (node (lf 2885787659) (lf 8855301942174068244526) (lf 2885787659) (lf 2885787659)) (node (lf 16711622839) (lf 1004421478118785104) (lf 16711622839) (lf 16711622839)) (lf 7315693605) (lf 3162467)) (node (node (lf 14429642899) (lf 1117012562409111624) (lf 14429642899) (lf 14429642899)) (node (lf 4362575905) (lf 118754504278024) (lf 4362575905) (lf 4362575905)) (lf 16577880243) (lf 819750800632234030)) (node (node (lf 1026915284114751620) (lf 1099000914021089292) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 8781650092566125297862) (lf 7305757420083579682852) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 1056887) (lf 1080981571400237142)) (node (node (lf 1071961176664260774) (lf 860288695306485802) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 66526963769417) (lf 846777892263657528) (lf 66526963769417) (lf 66526963769417)) (lf 3522847) (lf 9298275991627431346204)))) (node (node (node (node (lf 1204357) (lf 9150422824656682041388) (lf 1204357) (lf 1204357)) (node (lf 1089973376418857106) (lf 882810542673657912) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 68725718605853) (lf 909830484996472892) (lf 68725718605853) (lf 68725718605853)) (lf 3359035)) (node (node (lf 1417357) (lf 7896071254737473241142) (lf 1417357) (lf 1417357)) (node (lf 4362575931) (lf 972854491231649800) (lf 4362575931) (lf 4362575931)) (lf 136355549855972) (lf 3375485)) (node (node (lf 14698373275) (lf 9298276025712291807322) (lf 14698373275) (lf 14698373275)) (node (lf 11953940559313576148996) (lf 7969840193544191967244) (lf 11953940559313576148996) (lf 11953940559313576148996)) (lf 16577880279) (lf 927848737836482614)) (node (node (lf 102816082665643) (lf 105013293449236) (lf 102816082665643) (lf 102816082665643)) (node (lf 12470512453668770955282) (lf 909817291930681380) (lf 12470512453668770955282) (lf 12470512453668770955282)) (lf 8658067553) (lf 9150359765465805717532))) (node (node (node (lf 4630585349) (lf 1135001672419442732) (lf 4630585349) (lf 4630585349)) (node (lf 7852204069) (lf 1004413780731969604) (lf 7852204069) (lf 7852204069)) (node (lf 106390194929471084095471648) (lf 1098986069003305028) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (lf 3342661)) (node (node (lf 13959807116) (lf 1080969471201968192) (lf 13959807116) (lf 13959807116)) (node (lf 4094009373) (lf 91266713174024) (lf 4094009373) (lf 4094009373)) (lf 13429788193594314358828) (lf 837759151358033948)) (node (node (lf 103364630364300) (lf 122608163454984) (lf 103364630364300) (lf 103364630364300)) (node (lf 44535120453641) (lf 7674692292762348781588) (lf 44535120453641) (lf 44535120453641)) (lf 17249018073) (lf 107215269199936)) (node (node (lf 59927477723179) (lf 1004411579561197604) (lf 59927477723179) (lf 59927477723179)) (node (lf 16443449493) (lf 882796792604295206) (lf 16443449493) (lf 16443449493)) (lf 17248821441) (lf 9150422815860589019164))) (node (node (node (lf 4765048839) (lf 9298239971626505338924) (lf 4765048839) (lf 4765048839)) (node (lf 9076653869361651925158) (lf 1004421477447696454) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 1990887) (lf 3359067)) (node (node (lf 1243008891726479364) (lf 9298167925027583557696) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 1135011022429847708) (lf 936852081955274760) (lf 1135011022429847708) (lf 1135011022429847708)) (lf 13577380161132323242064) (lf 864785697394393132)) (node (node (lf 6509830173) (lf 860278797688422412) (lf 6509830173) (lf 6509830173)) (node (lf 114362766885004) (lf 6936777502612443775012) (lf 114362766885004) (lf 114362766885004)) (lf 68727329366077) (lf 119859854393416)) (node (node (lf 846771849111306380) (lf 882810541465698342) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 119311441748167) (lf 828760195219259442) (lf 119311441748167) (lf 119311441748167)) (lf 3293453) (lf 8265069172313467502620))) (node (node (node (lf 9597722763) (lf 1008901980485648430) (lf 9597722763) (lf 9597722763)) (node (lf 2039993) (lf 1004421478253002834) (lf 2039993) (lf 2039993)) (lf 2007269) (lf 3244397)) (node (node (lf 12416376981) (lf 1135030259721961544) (lf 12416376981) (lf 12416376981)) (node (lf 1153027620231151800) (lf 134148204101640) (lf 1153027620231151800) (lf 1153027620231151800)) (lf 9224480056519836713138) (lf 864786796906020910)) (node (node (lf 10847144907794593103878) (lf 1004393986301149204) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 8781650092016033906830) (lf 7969840206738331500580) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 2105591) (lf 1117012567442522202)) (node (node (lf 7583686701) (lf 1004421475568648234) (lf 7583686701) (lf 7583686701)) (node (lf 16711885015) (lf 882806689282687032) (lf 16711885015) (lf 16711885015)) (lf 3309861) (lf 783720897994670124)))) (node (node (node (node (lf 1335431) (lf 7896071249239915102252) (lf 1335431) (lf 1335431)) (node (lf 3825623061) (lf 1004421476508172344) (lf 3825623061) (lf 3825623061)) (node (lf 794719) (lf 9002947960054632546364) (lf 794719) (lf 794719)) (lf 3350935)) (node (node (lf 5301723147) (lf 8265105215404137693238) (lf 5301723147) (lf 5301723147)) (node (lf 4094124077) (lf 801730896981164040) (lf 4094124077) (lf 4094124077)) (lf 7181262891) (lf 3539325)) (node (node (lf 51131384569883) (lf 14965792776) (lf 51131384569883) (lf 51131384569883)) (node (lf 47834057990151) (lf 972854492574449676) (lf 47834057990151) (lf 47834057990151)) (lf 13872528070710259515480) (lf 1135014320695902262)) (node (node (lf 8633859947400709554314) (lf 860278799299035172) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 16309182611) (lf 972867686713983012) (lf 16309182611) (lf 16309182611)) (lf 8658034753) (lf 783712101901647900))) (node (node (node (lf 4630683653) (lf 9150512896649229615148) (lf 4630683653) (lf 4630683653)) (node (lf 7852236821) (lf 1004418178778546244) (lf 7852236821) (lf 7852236821)) (node (lf 140752589668560) (lf 972886378411655238) (lf 140752589668560) (lf 140752589668560)) (lf 3457353)) (node (node (lf 3422724115) (lf 8855365002464456196160) (lf 3422724115) (lf 3422724115)) (node (lf 106115557187757) (lf 891810587452260360) (lf 106115557187757) (lf 106115557187757)) (lf 7449731119) (lf 107212853280796)) (node (node (lf 86441664369572614215221262) (lf 122609103093768) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 48933703852041) (lf 9002857866071852417044) (lf 48933703852041) (lf 48933703852041)) (lf 2056315) (lf 963877535526600768)) (node (node (lf 7315234853) (lf 1004421475165995044) (lf 7315234853) (lf 7315234853)) (node (lf 1098997070428668052) (lf 6789203553321033809962) (lf 1098997070428668052) (lf 1098997070428668052)) (lf 3195139) (lf 7896071240443822080028))) (node (node (node (lf 13355901063) (lf 8264961095818015064110) (lf 13355901063) (lf 13355901063)) (node (lf 1515577) (lf 1099000917913403462) (lf 1515577) (lf 1515577)) (lf 1925315) (lf 3318163)) (node (node (lf 1286293) (lf 981897974504865864) (lf 1286293) (lf 1286293)) (node (lf 516151) (lf 107758314094600) (lf 516151) (lf 516151)) (lf 1990771) (lf 963877534184423468)) (node (node (lf 352291) (lf 882810539720867852) (lf 352291) (lf 352291)) (node (lf 44535523139655) (lf 9002812838871671652388) (lf 44535523139655) (lf 44535523139655)) (lf 114852675792889672121417788) (lf 138551552344136)) (node (node (lf 103365704188044) (lf 1004421475300212774) (lf 103365704188044) (lf 103365704188044)) (node (lf 8191327264458147414166) (lf 7969840214434912895026) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 3326229) (lf 9298122869240100470812))) (node (node (node (lf 11476885643) (lf 8855364992568851546158) (lf 11476885643) (lf 11476885643)) (node (lf 94905178124558541550665754) (lf 1099000918718709842) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 15369543845) (lf 3457393)) (node (node (lf 12349259924) (lf 8855419053356566134862) (lf 12349259924) (lf 12349259924)) (node (lf 565315) (lf 7674584201973245181964) (lf 565315) (lf 565315)) (lf 16712114419) (lf 927837191689322542)) (node (node (lf 12282290311) (lf 1004400583371014164) (lf 12282290311) (lf 12282290311)) (node (lf 62128917192783) (lf 7305793448880598712356) (lf 62128917192783) (lf 62128917192783)) (lf 2056439) (lf 1135030264486920288)) (node (node (lf 167133283991596) (lf 860290894866645042) (lf 167133283991596) (lf 167133283991596)) (node (lf 16711950553) (lf 891813888537444408) (lf 16711950553) (lf 16711950553)) (lf 3227943) (lf 9297942734051098345516)))) (node (node (node (node (lf 1597579) (lf 9150449846254446313516) (lf 1597579) (lf 1597579)) (node (lf 7852236851) (lf 1004411581171810364) (lf 7852236851) (lf 7852236851)) (node (lf 1843423) (lf 1098981670956924988) (lf 1843423) (lf 1843423)) (lf 3506497)) (node (node (lf 1171591) (lf 8265006138411358617658) (lf 1171591) (lf 1171591)) (node (lf 68723570860077) (lf 891802890870751240) (lf 68723570860077) (lf 68723570860077)) (lf 16846250155) (lf 3441023)) (node (node (lf 51131384569877) (lf 105014366601224) (lf 51131384569877) (lf 51131384569877)) (node (lf 963883583311200390) (lf 7674584206371291693076) (lf 963883583311200390) (lf 963883583311200390)) (lf 13872528070710259286072) (lf 927848738104918074)) (node (node (lf 3020251173) (lf 860285396368900132) (lf 3020251173) (lf 3020251173)) (node (lf 14564352197) (lf 1098968476817391652) (lf 14564352197) (lf 14564352197)) (lf 17249050865) (lf 9297942725255005323292))) (node (node (node (lf 13221601413) (lf 9150548925446248644652) (lf 13221601413) (lf 13221601413)) (node (lf 30239992635415) (lf 107764958199876) (lf 30239992635415) (lf 30239992635415)) (lf 876647) (lf 3457359)) (node (node (lf 10403094675) (lf 8265105220901695832128) (lf 10403094675) (lf 10403094675)) (node (lf 139100906021021) (lf 1098976173398310920) (lf 139100906021021) (lf 139100906021021)) (lf 16175194287) (lf 1008913529384468508)) (node (node (lf 1826971) (lf 122610042732552) (lf 1826971) (lf 1826971)) (node (lf 12175328519691862294538) (lf 747687705345048612) (lf 12175328519691862294538) (lf 12175328519691862294538)) (lf 16980599003) (lf 1080969474624847936)) (node (node (lf 33538124849165) (lf 122606553235492) (lf 33538124849165) (lf 33538124849165)) (node (lf 48934106587207) (lf 846770195682263082) (lf 48934106587207) (lf 48934106587207)) (lf 3178761) (lf 9298023790048298139676))) (node (node (node (lf 1188989884648439812) (lf 864786790799114286) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 8120705081) (lf 122609103241290) (lf 8120705081) (lf 8120705081)) (lf 8929278100447367282850) (lf 3473761)) (node (node (lf 1237139) (lf 1008923970718318664) (lf 1237139) (lf 1237139)) (node (lf 1564855) (lf 108858899480584) (lf 1564855) (lf 1564855)) (lf 16577896691) (lf 1080971124496269356)) (node (node (lf 1466531) (lf 972882532268441612) (lf 1466531) (lf 1466531)) (node (lf 100949364644900102929465358) (lf 7674674287159932289060) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 1153060609606975676) (lf 1117005970372755534)) (node (node (lf 3154436111) (lf 1098983323579875366) (lf 3154436111) (lf 3154436111)) (node (lf 1777753) (lf 9002893911361545863218) (lf 1777753) (lf 1777753)) (lf 3522845) (lf 8855446047466539712540))) (node (node (node (lf 9887652997285959254020) (lf 9298140893534214635566) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 103916399583387) (lf 122610042896472) (lf 103916399583387) (lf 103916399583387)) (lf 2023655) (lf 3252619)) (node (node (lf 1269787) (lf 9298167932724164952142) (lf 1269787) (lf 1269787)) (node (lf 1614019) (lf 6936741460621285212172) (lf 1614019) (lf 1614019)) (lf 16980549861) (lf 981891932828155950)) (node (node (lf 1515687) (lf 1004410478975811604) (lf 1515687) (lf 1515687)) (node (lf 1712335) (lf 882795693092667428) (lf 1712335) (lf 1712335)) (lf 2023663) (lf 6715389547731715719196)) (node (node (lf 7718002739) (lf 1004413779524010034) (lf 7718002739) (lf 7718002739)) (node (lf 104576584825608357357895706) (lf 7969876248729490063420) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 3244331) (lf 7896026213243641315372))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 9297978762848117375020) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 837769598262853778) (lf 122607492759602) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 9224371956382669815962) (lf 891816086486958140) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3424567)) (node (node (lf 1155205) (lf 9298239972726016966702) (lf 1155205) (lf 1155205)) (node (lf 9224227824150619963546) (lf 134153237332076) (lf 9224227824150619963546) (lf 9224227824150619963546)) (lf 1974501) (lf 3539321)) (node (node (lf 14698127515) (lf 9298167937122211463254) (lf 14698127515) (lf 14698127515)) (node (lf 55530236715013) (lf 7231970430594467725324) (lf 55530236715013) (lf 55530236715013)) (lf 7986667575) (lf 1116999921649516590)) (node (node (lf 90068884532267570048622626) (lf 972882532805312532) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 16175079633) (lf 891802892347424804) (lf 16175079633) (lf 16175079633)) (lf 2105473) (lf 7895981168451274506268))) (node (node (node (lf 872488965) (lf 1008900880974020652) (lf 872488965) (lf 872488965)) (node (lf 4094107669) (lf 891820491177246788) (lf 4094107669) (lf 4094107669)) (node (lf 53332555800657) (lf 7969939303522319876164) (lf 53332555800657) (lf 53332555800657)) (lf 3227973)) (node (node (lf 14026924173) (lf 963875879145504832) (lf 14026924173) (lf 14026924173)) (node (lf 35738221912093) (lf 90167201529864) (lf 35738221912093) (lf 35738221912093)) (lf 13429734148749317144620) (lf 783715955829489692)) (node (node (lf 103914386137229) (lf 105015708942344) (lf 103914386137229) (lf 103914386137229)) (node (lf 48933166964805) (lf 9002812830075578630164) (lf 48933166964805) (lf 48933166964805)) (lf 17249018101) (lf 1135009371618508858)) (node (node (lf 24741897609229) (lf 882810541331480612) (lf 24741897609229) (lf 24741897609229)) (node (lf 16443400341) (lf 7305793449980110340134) (lf 16443400341) (lf 16443400341)) (lf 17249018049) (lf 7084387479601361141788))) (node (node (node (lf 2617319431) (lf 9150593961442522431532) (lf 2617319431) (lf 2617319431)) (node (lf 135802102669491) (lf 1004417079401119814) (lf 135802102669491) (lf 135802102669491)) (lf 1876163) (lf 3359063)) (node (node (lf 14161436819) (lf 9298140903429819285568) (lf 14161436819) (lf 14161436819)) (node (lf 1135012671898730668) (lf 1098979471933243400) (lf 1135012671898730668) (lf 1135012671898730668)) (lf 1974385) (lf 783720904101576748)) (node (node (lf 1826959) (lf 860268902083624972) (lf 1826959) (lf 1826959)) (node (lf 13624713357) (lf 7969759141945038684196) (lf 13624713357) (lf 13624713357)) (lf 2072701) (lf 1135014321366990912)) (node (node (lf 95119232770189) (lf 1004400584578973734) (lf 95119232770189) (lf 95119232770189)) (node (lf 103366625961301253300994070) (lf 972870985248866346) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (lf 3326217) (lf 1080949679992668188))) (node (node (node (lf 5033271307) (lf 9150449847353957941294) (lf 5033271307) (lf 5033271307)) (node (lf 1581241) (lf 122609505894480) (lf 1581241) (lf 1581241)) (lf 7852564549) (lf 3195235)) (node (node (lf 12282159239) (lf 1135026961187029064) (lf 12282159239) (lf 12282159239)) (node (lf 96718788228421268288241696) (lf 1098997064119549960) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (lf 16846315731) (lf 878301994572759086)) (node (node (lf 1368103) (lf 860277698713649172) (lf 1368103) (lf 1368103)) (node (lf 8191291231262545068174) (lf 7453331372673524531236) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 1007735) (lf 1117010368419266646)) (node (node (lf 1071961176664260750) (lf 882810541734133802) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 15101272279) (lf 9002857885863061717048) (lf 15101272279) (lf 15101272279)) (lf 3178789) (lf 6715398563727063498796)))) (node (node (node (node (lf 1597573) (lf 9297996777246626889772) (lf 1597573) (lf 1597573)) (node (lf 8929061901273685835922) (lf 1004410481391730744) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 68725987057693) (lf 909830486070214716) (lf 68725987057693) (lf 68725987057693)) (lf 3391803)) (node (node (lf 10537246853) (lf 8265006136212335362102) (lf 10537246853) (lf 10537246853)) (node (lf 35738222026797) (lf 972858889278226440) (lf 35738222026797) (lf 35738222026797)) (lf 1925227) (lf 3391869)) (node (node (lf 8043618171440365453450) (lf 9150666047623862812768) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 11953940559313576148996) (lf 846753703007846412) (lf 11953940559313576148996) (lf 11953940559313576148996)) (lf 16577781975) (lf 963877534855512118)) (node (node (lf 102816082649227) (lf 122605479493652) (lf 102816082649227) (lf 102816082649227)) (node (lf 14698602707) (lf 936838889694953508) (lf 14698602707) (lf 14698602707)) (lf 8658067521) (lf 9297933718055750565916))) (node (node (node (lf 2483134469) (lf 7896134299634698403884) (lf 2483134469) (lf 2483134469)) (node (lf 7852204053) (lf 936856487451033668) (lf 7852204053) (lf 7852204053)) (node (lf 106390194929471083827036192) (lf 1098986069003436100) (lf 106390194929471083827036192) (lf 106390194929471083827036192)) (lf 3162439)) (node (node (lf 1704078) (lf 1116998268757803072) (lf 1704078) (lf 1704078)) (node (lf 8389107757) (lf 972870983906312200) (lf 8389107757) (lf 8389107757)) (lf 1957999) (lf 878304192388087836)) (node (node (lf 270359) (lf 107764957872136) (lf 270359) (lf 270359)) (node (lf 48933166964745) (lf 7969840197942238478356) (lf 48933166964745) (lf 48933166964745)) (lf 17249018041) (lf 927847087293972544)) (node (node (lf 59926403964941) (lf 1004413778584485924) (lf 59926403964941) (lf 59926403964941)) (node (lf 16443285653) (lf 882796793678037030) (lf 16443285653) (lf 16443285653)) (lf 9482761497348356702400) (lf 9297996768450533867548))) (node (node (node (lf 11208351879) (lf 9298276000423524368428) (lf 11208351879) (lf 11208351879)) (node (lf 9076653869361651925142) (lf 122608834805830) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 1892547) (lf 3490139)) (node (node (lf 10537312403) (lf 9150666030031676768320) (lf 10537312403) (lf 10537312403)) (node (lf 1135012671898615964) (lf 972880879511109640) (lf 1135012671898615964) (lf 1135012671898615964)) (lf 16175194321) (lf 878307491996762156)) (node (node (lf 6510092321) (lf 1004396184787566604) (lf 6510092321) (lf 6510092321)) (node (lf 13960298636) (lf 7231925407792333471780) (lf 13960298636) (lf 13960298636)) (lf 68727329235005) (lf 123158389325896)) (node (node (lf 103365704237220) (lf 1004410480183771174) (lf 103365704237220) (lf 103365704237220)) (node (lf 135804250415303) (lf 9002839868166017318962) (lf 135804250415303) (lf 135804250415303)) (lf 3326221) (lf 8855364982673246896156))) (node (node (node (lf 10403029131) (lf 1080959575597318190) (lf 10403029131) (lf 10403029131)) (node (lf 1531963) (lf 122609640112210) (lf 1531963) (lf 1531963)) (lf 1876165) (lf 3309933)) (node (node (lf 14563860629) (lf 1117024657037197384) (lf 14563860629) (lf 14563860629)) (node (lf 140750441922748) (lf 666609717912698892) (lf 140750441922748) (lf 140750441922748)) (lf 2007157) (lf 878307492130979886)) (node (node (lf 10847144912192639614982) (lf 860280997248581652) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 1712209) (lf 846766896073637924) (lf 1712209) (lf 1712209)) (lf 2105583) (lf 1135026965952036954)) (node (node (lf 7583834159) (lf 122606955757610) (lf 7583834159) (lf 7583834159)) (node (lf 16711950553) (lf 9002893914660080746552) (lf 16711950553) (lf 16711950553)) (lf 3326245) (lf 8264925065921484406828)))) (node (node (node (node (lf 1597575) (lf 8043645201829859950636) (lf 1597575) (lf 1597575)) (node (lf 7852204083) (lf 1098983324787834936) (lf 7852204083) (lf 7852204083)) (node (lf 778331) (lf 972880880853516348) (lf 778331) (lf 778331)) (lf 3375425)) (node (node (lf 5301723143) (lf 8265123229802647207990) (lf 5301723143) (lf 5301723143)) (node (lf 4094124061) (lf 828752495148040200) (lf 4094124061) (lf 4094124061)) (lf 16040943819) (lf 3359103)) (node (node (lf 51129505521685) (lf 105012755791880) (lf 51129505521685) (lf 51129505521685)) (node (lf 98531217785703672605851654) (lf 6567779561946705330196) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 13872528070710259515448) (lf 864793393975787578)) (node (node (lf 8633913990596238000266) (lf 1004393987374891044) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 120410953375891) (lf 9002983975657512042532) (lf 120410953375891) (lf 120410953375891)) (lf 8657969249) (lf 8264925057125391384604))) (node (node (node (lf 4630814725) (lf 9298086849239174463532) (lf 4630814725) (lf 4630814725)) (node (lf 7852040213) (lf 1004421477313478724) (lf 7852040213) (lf 7852040213)) (node (lf 1153045214564909264) (lf 9002983994349209714758) (lf 1153045214564909264) (lf 1153045214564909264)) (lf 3162443)) (node (node (lf 5570207763) (lf 9150512907644345892928) (lf 5570207763) (lf 5570207763)) (node (lf 106115557187741) (lf 972875381952888840) (lf 106115557187741) (lf 106115557187741)) (lf 16175194347) (lf 927848736091652124)) (node (node (lf 1269911) (lf 122609505796104) (lf 1269911) (lf 1269911)) (node (lf 12101460473106039095364) (lf 7969885233938512265236) (lf 12101460473106039095364) (lf 12101460473106039095364)) (lf 8389615707) (lf 981891934036115520)) (node (node (lf 4094009357) (lf 105014367060004) (lf 4094009357) (lf 4094009357)) (node (lf 134154513055892) (lf 6936777505910978658346) (lf 134154513055892) (lf 134154513055892)) (lf 3219847) (lf 8265006121918684200988))) (node (node (node (lf 13356032135) (lf 9150404811357684154414) (lf 13356032135) (lf 13356032135)) (node (lf 4362543159) (lf 1004418179181199434) (lf 4362543159) (lf 4362543159)) (lf 1925283) (lf 3375457)) (node (node (lf 1220741) (lf 1080977167783411784) (lf 1220741) (lf 1220741)) (node (lf 516143) (lf 107759387836424) (lf 516143) (lf 516143)) (lf 7852679251) (lf 1008900885470511148)) (node (node (lf 1351843) (lf 1004411577950584844) (lf 1351843) (lf 1351843)) (node (lf 61028331806795) (lf 6936804524210208047140) (lf 61028331806795) (lf 61028331806795)) (lf 139105067245757) (lf 963883583041880142)) (node (node (lf 1433647) (lf 105014501277734) (lf 1433647) (lf 1433647)) (node (lf 9076798002144061571222) (lf 9002857882564526833714) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3375389) (lf 8855419025868775440412))) (node (node (node (lf 13624500363) (lf 9150512897748741242926) (lf 13624500363) (lf 13624500363)) (node (lf 94905178124558541550600218) (lf 118760074346584) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (lf 1892455) (lf 3482023)) (node (node (lf 14496743572) (lf 9298140911126400680014) (lf 14496743572) (lf 14496743572)) (node (lf 581699) (lf 7969732107153134878732) (lf 581699) (lf 581699)) (lf 16980549875) (lf 963865988708352046)) (node (node (lf 15503515783) (lf 860288693830090772) (lf 15503515783) (lf 15503515783)) (node (lf 62128917192777) (lf 7453367401470543560740) (lf 62128917192777) (lf 62128917192777)) (lf 2056431) (lf 1135039060579942512)) (node (node (lf 1466419) (lf 882810542271004722) (lf 1466419) (lf 1466419)) (node (lf 51133398278219) (lf 9002902921859335503928) (lf 51133398278219) (lf 51133398278219)) (lf 3309863) (lf 7084369473998944649260)))) (node (node (node (node (lf 1335443) (lf 9298023798844391161900) (lf 1335443) (lf 1335443)) (node (lf 3422855189) (lf 972882535489667132) (lf 3422855189) (lf 3422855189)) (node (lf 1827035) (lf 7969885260326791331908) (lf 1827035) (lf 1827035)) (lf 3522881)) (node (node (lf 1433743) (lf 8855301948771138011194) (lf 1433743) (lf 1433743)) (node (lf 68723570860061) (lf 909817289648668680) (lf 68723570860061) (lf 68723570860061)) (lf 15772246187) (lf 3506559)) (node (node (lf 51131384569869) (lf 122606552645640) (lf 51131384569869) (lf 51131384569869)) (node (lf 1035941177349128326) (lf 738671709997269012) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 13872528070710125068344) (lf 963877535123947578)) (node (node (lf 4094009387) (lf 1004400584444756004) (lf 4094009387) (lf 4094009387)) (node (lf 16443449555) (lf 6936741474914936373286) (lf 16443449555) (lf 16443449555)) (lf 17249050849) (lf 7084369465202851627036))) (node (node (node (lf 11074183301) (lf 9298122878036193493036) (lf 11074183301) (lf 11074183301)) (node (lf 93696104730989123407855638) (lf 122608700719172) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 106994141370981130044981282) (lf 3490127)) (node (node (lf 12013707411) (lf 8855401031261475225664) (lf 12013707411) (lf 12013707411)) (node (lf 106115557073053) (lf 882806686598234120) (lf 106115557073053) (lf 106115557073053)) (lf 16040943791) (lf 1080953531236483100)) (node (node (lf 1237135) (lf 14966030344) (lf 1237135) (lf 1237135)) (node (lf 14698537163) (lf 6789167521225479897124) (lf 14698537163) (lf 14698537163)) (lf 16980598971) (lf 1080971125838446656)) (node (node (lf 59927477723173) (lf 1098983323445657636) (lf 59927477723173) (lf 59927477723173)) (node (lf 65426915254355) (lf 9002857878166480322602) (lf 65426915254355) (lf 65426915254355)) (lf 3211529) (lf 927827290380369948))) (node (node (node (lf 1188989884648439812) (lf 7600923345159537033262) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 12953526455) (lf 122609103372362) (lf 12953526455) (lf 12953526455)) (lf 1876069) (lf 3490145)) (node (node (lf 1237127) (lf 1135024762163740744) (lf 1237127) (lf 1237127)) (node (lf 1564847) (lf 972888576092618760) (lf 1564847) (lf 1564847)) (lf 16846332147) (lf 1116987276527599660)) (node (node (lf 1351717) (lf 122604942491660) (lf 1351717) (lf 1351717)) (node (lf 100949364644900102929432590) (lf 828752498637864996) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 140754468946108) (lf 1135020368882270286)) (node (node (lf 131403384971431) (lf 1099000915765919782) (lf 131403384971431) (lf 131403384971431)) (node (lf 53332287348809) (lf 7969885250431186681906) (lf 53332287348809) (lf 53332287348809)) (lf 3359007) (lf 9150593952646429409308))) (node (node (node (lf 10537246859) (lf 8855446057362144362542) (lf 10537246859) (lf 10537246859)) (node (lf 138001260109979) (lf 1098997069152944216) (lf 138001260109979) (lf 138001260109979)) (lf 1892551) (lf 3375481)) (node (node (lf 3959660571) (lf 9150666037728258162766) (lf 3959660571) (lf 3959660571)) (node (lf 1630403) (lf 7674611223571009454092) (lf 1630403) (lf 1630403)) (lf 1135043461982863588) (lf 1008901984982138926)) (node (node (lf 1515685) (lf 1004411578487455764) (lf 1515685) (lf 1515685)) (node (lf 15101206735) (lf 882795694166409252) (lf 15101206735) (lf 15101206735)) (lf 2023615) (lf 6862963500321660567580)) (node (node (lf 102816619585683) (lf 972882534818578482) (lf 102816619585683) (lf 102816619585683)) (node (lf 1126021967331868874) (lf 882808888305942588) (lf 1126021967331868874) (lf 1126021967331868874)) (lf 3309867) (lf 8043600165833586163756))))))
set_option maxRecDepth 524288 in
private def p17515 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x14dc327469984ee184c331452d882a14b2348c2f518ad1a3e16e8cac8d170b7c652430d85ea0c32344c02b18cd1a0e2308c5e8cfb057461f467785a23222330c2f51921195617a8c808c9f105c639418782aa061a0c4c155031110b620a842c84830b54120416f82a605ba0b6c15302d905ae0a9816a8c430b4461d42e785a20b9a184c2f506110c4617a8310862f0bdc18b438b85f60e2a1fec41707f90d7620d835c8bc318842f0461f8c42187a309c6210c25182e310860a826b198409a45db8cc2176a31fc6610c7d1856330864e8bdf18542f745cf8c2a173a2e3c6150b8d001e32a80068b9b19542e646458caa191233ac6770ce918f633b863c8c6b19dc31a46498d061922319c6830c6519ce348868e8c1f1a4430746658d3219922ddc6990b75193634c864c8c8f1a6432346398d3218e2306c6990c19181634c86048ca719cc32946038cfa180a2e5c67d0b95180634586008bcb1a242f245b18d1216c2320c6890c8115a635085688d2f1a6c2b446698d3e15a2333c69d0ad1199634b8568887f199c21f45e58cca10fa2f1c669087d04d62f181348bc3179409a45df8bc204d22ddc5df0269001e2dd80068b6b16d400345b18b62001a2ecc14d082a10b432c86910bb203fc091868f0a72154c32b86990c1a088c13ac2d304e909de169827687f7105c1fd43c988320f221e3c419078d0f2e20c83ca86bf106c1af433d85f20cf21c6c2fb071910ae20a842a885310542144cbb829e32ea65ac2db19690bb616c82ec993b108464e4caf85b632ba297c46f0a5d00ee0ab803a992b125464a4c8389d6320a629c2f518a517460ae85d098db0b4c636431985ee0c62291c2df0a4517ee23885fa83cb0b7c0f2436d88460db20c8c15b032106560ad81948327056c0c943ff883e0ffa1a0c3010681310e0ae8c4286cf108c1b3436588460d921b5c42306d5093616e824c84a30b74128425385ba094a144c2db05110a0e16d828285030b6c140417982b205e20cbc15b032d081e0ae820684170574105439b86060e6a190c2ff06410f6e21083da87b310841ec43d788420f5a125c2dd0495093e16e824e841f0574107420982ba0822106c15d041906660ad819886470bfc191431f85fe0c7a18dc2ff06350c7617f831c87a710841e943d588420f52175c2d905d50ba616c82e8880f107c2034403883e100a200c41f0801101620f8404886310742184435883a10d265fc2ff197d32f61328cbc98d705746354cc188da13fa325c6610c95181e3418606997f015c2428322861f0bd41874cbd85ba142c070824e997710542cc842a99730b7c04f8522996f053433181230bbb18842ee4cb58a7e0a0a217c415085d228625c84b708b9203616e80e104951eee32d86818d061a023d6c56d0aea156a1dac30305fa0ed23c6c80d0f761eb4147878c901b228440e829110190a1616d8284996704dc07a4cb1828603d2450c29b054e2282657c53f05090bb62d082ec8b8b19542e24cad81c20942655c2ff08fe0c7a143c2db050d32a616d853f050d329e2c484f10aa507a616f81e882cb055c239816496032c0457e81a3161d2c060dc819f160130f60db8c3c994b0794651c4c1097e11720c5c15500ca062a650c0030b91327e2c58552993b038c1eb4c9b85b6137c2708288993300c46484c97826e03da64ac15500d6062a649c157039600ea648c463062118ae32a862a991f04dc07c45d38caa174a01dc03b02c9175630a85d4991b0b0c645c5a105dd32262c782e68c6311843184c878006179a297c47116fd1496292852f0b09321605080aa985f32142348465185d32165bf84611701320e063839a847f0b5411f430d805a0c3402ec05d0c4b16fc3124c81805a0c3263fc2ff00a202941914c7d8cb231ee34885d898f3038c07c4c77813e02ba178c2d905e131d629e855e98e704041fe4369884602941b44c718c3a197e330865e98df00e405d802298db14ec08182748a870b6c2a184b70b0910ce20e843298d713ac063820a98d3027c0544c5b887e316c255431988f2013418c4c6782c2017c632c5e90b7f1a2c2df4c6380920182630c66d0bd5317e2a584aa98bb129c21f8c5b8cd61a243324c5984fa052262bc30d09563156313866d8cfa19b2629c467006a0c422e8c4e90a8a0832296c14d026a10ac2ef86990cad149e33985d08a43148429385848a4712f40f44437883a10da256c48d0a4614b42c244a9895a10ec2544c4d81da052205ec491095502ee05e80bb0291158e0d1800086d3130c1b441e785be079a2b0c5610ad6158a31bc42306d117e662685f88c5f1a2431b45b38b6618ba321c349171d000e34485f88003000c0008493031118c62a684aa8b7316e432145b78b6e18c2628c4751895313e31b8c4d8d1219aa2fdc46d08de2e020f1c2df03c517ce2f9868b0bf517c634485f08bfb19f42fe4c4b82ae0592624c0850251311e07280e90045037606f80dd00450bbe16c82ee988b183434c868c988702fc1054c41836a06cc0ce8b00987b06ec0d08bbc82c305440b0420182b211341008178979f2f3c61e8c4116e6084c5eb4bcf979e08a4108822516a9310610b822d169930f65e78c3c987f02fc011845904192f3e5e7821d04662d2a5e7cb6104322f3a61ecb57179608845f3404f809e014c0a4430b85ea0c2a61dc14f05cd) (q (ReplayFast.packedGroup 6 0xb74682492785b60b7c4ed491783820582341c4930d05189e63084a689d725340b0420f841e00b40138954841f24bc0188916805300a40a0817d01ea00a40be89430c4e083c116892689d313ac2f6420f9286189c234802902fa00ac1078161045a2792107c4e90c4e00ac4b5894308d217b431583110bd619b42f685cd005611a40148995144e083c1968a2f135625544e5807a89d3189c4a1822d09d126ae1a28a3d145628e405ec54b017913a6313802b12d6250c234802902fa28344f284e90ca925ae01483ab02fa25aa313c94300520b7416f848102f201140be817b132a05044d58a4b0c4e269a525c91d08ce29cc194805c92d7050407c4943805205f40a08627128600a40be896b1481250e014817d149625ac4a14a4b8052265467583290666292c1d68a5299d733ac23582dd00520b7c0bd8a73090205e4022805c9a4f05842f6862b0cc133ae014817b137e00a40be896a94e700dc016891c92d705041d680f8841f066c0ce896b13cd031e05b82db05ba031c10784e114e531961948c629397019403389e7139628aa4f2c19b033a27944b5c2db05ba0b7c0c9896b0321017602e830e93bb0b6c16e8a4102c627da4edc07103312736032807a93970b6c16f89c9893e01dc0cc49c58c960f2a4e1cc6502c1265616e82df090b121402b817892d7112c0088178892b01ac24a833c80fb019c03e44eb8c560c42063c2db05ba031c275820e929b274c03d4921870202ba3d2c2db05be34ca01fc385015900a601f89c9132a05040bf8921005a00a44e6896b0c4f0eac07c403f807e349c0a080f482c71384104403f93b600fc4ee82dd05b634144e28627007e2774230816305ba0b6c68289c51392265416c82c9058a151c0cd87a50396270c4a6849300ca12ac33785cd00f5058e01f82dd05b634144e2857b0ae60b640b189cb13af156c163416393b60b7416d8d05138a00fc3d289c3139226540b1819b0222277424989cb192625344eb80650d0633ac03e49cb8c4e27723d2c9dd139226540e28627843a272a08fc06500f900fe4ed8d2b1392265401f84731896066c1d789cd08c619843118627000619b408f8c93038a25344e18065092634a208fc9cb1392265401f84731896066c16e82db1a0a271416c811f129a071c4e182710926061c09689d70aa2228c0f784a8825b15ec2b9855e823f272c16e82db1a0a27144eb80790af60b6c2b9813b05ba047c2a8812d0abe1e940fc87ae9a57276c2e7862d075e19844e64d27939205fc4ca49d38b9617aa4e4c9d3124200ac4e485ed1a4e05824e9cd2d138a08644e5821f12d60b6c16c819b058a049c69549c99a5a271410f896b04262724490802b01e6274c3158d31139a11ac69a4d319a5a271410f896b044234c269bc14101ed34d6199830e9a6701c40c84d31875e2772697c47f064134b616d82dd04123414270896b046e2772695c9db03822532694c2db05b212ac03e854702220b22693c46513b50dae1c0836a9a4b0a9433b4d2385a614e43324cd98526036c28381f904ae08fc33b86050c2d155601b830909d333640b04399889a0c7c1cc83da89cb13a427244fd8a72155227bc4f709fa328a21bc3870b5210da690c0e301ed1a7e20485370b1a053467182b10d3d347e045812c9a3b011c312c02d00c218941854403821a15142014d018b1a340268dc09b013a008a68cc59f0869345e07f853904e931be2d2843284d309a463746358566061431a4d15881e0492637c5a705e12366038815b18dd232e46c88ca9a270ddc1b887ce9a230dd43e34c81829a04042058843990210aa3c4c7891086102c3c747898812103c3c44d0f81d60f6a686c5030a3123fe16d8105029123ee08282868493035407b420184020922477c8fb06e623aa46cc37706ea2362465c8ff06e223ba202c0db080921de46588af06e222da438c87106e221da304c0db0a0e04d4304823e9a17034406b802299f7130c67d4d09845e088c11f4cf999f2048a31ec63d0cb9341e0fc827499ff036c67f4d05817e081a681c0e307b13406215869f8d3e154a67fc41905a6141c0fc823f0c1615a267ec3030602100267dc0a503d11016283823e867f0cfc2024cdf99be18ea202c56b0ade101409c863699f3176c30845d9881e17620f2c17103ca078c2be813f04a133de24280570641315e0528c5699eb01ec679c5cf0c592bd609c80ae834b069457a4cc9832a064424f8cc899e311c401d4cef8bb618722d5c5ab05dd33b607183dd07b10926124820a99d7173c33844e589ca16120b2c03f02c933a601f8c4a99cf187432f842e99cb03fc148812499c7103c2c6842c8c6b03fc29c8276867310bc19c86350cb9338606980cf0045337e32483ca99bb167c61f4cdb83c607a425f819699b317bc3164cd78152335609f80f499a702641af4cd18b56331a667c545080d33361ef83130a0e036c1e54ccb81c2093a2d6c5a9187d15062d68cc6840b15040848205051133260868404998f099c1784cc58bba1a52661c13f01ed0ff629b83fc995b31842554ca581aa04a2648c0a1011602b2644c09f03cd320663e812498bf027c62f4c7381fe0492633c4b106260d7a62fc4bd03cd315e26181e6987f0fc421945b98b7218a261dc2b504191a8609f80f88d3f19cc32c469d800e178a34dc1350cd10dae25d836a8c9f) (ReplayFast.packedGroup 6 0x2dba1f3c4cb03e2128c5b488b107060d14199832901162dbc4668b6d16ca1ef4205831b118e0f34086840686c311bc5b1825506c223ec42643618ade0bbc2658b6909922a6422088fb105a207c199832916da2d941b0831b07ce2124310814f19cd23ee2a58b6e91a31eec217465d903e07bc151865d0f1e203e04f8675811602a2122cd1108da09142388b5f04522e72122cd110aee15bc2ae8471048a345c33a81f111a119d66888d1319c909166888471173a15dc2b7855d048a23ec42642459a2215dc2b7855d08e22e7424484451a2e34540be85830b0207bc33a8d2b03c2203c15282a3046a08743c78b1f048a2d4a407c5770ade15744074d2b888611042628195014201c405448fb8a9e2e6233acd2b11f619d43bd82ab0fe934ae69487f505261fa2694c09f03c5345e2b782ee9a2b207c278881c9a270abc156808b0f7909160828c43048a052233ac2870272078a32ec2a50fe9133632e8675099934462388b709a1f13c412e8be6910b343c46781eb1109343e0f881ed10cd203e68782a5051a203a687c8090532207a679c1390151018e016862d0b8e018a468c2af05420bbc4684ceb86fa1312672cce5037206dc57c4ce595e606ec5b84ae995da153c5744ce38a9a21324e1c02b1385182620c86088d23118c348415588c60552100c46b0aa9014e029820098cf053468a45d985321762525c0c5149528e60a68a38940b102c5024917805e245a630c37318cd294e0d78c6081cf039c529496381c2258a64cc29f1a2d321e0a68ce28c431664310433f86f20cfa1f7c3ef18dd0dae050836a8e4f04e405646c3990e326439382910d85326614982ab0d59321e38b8745053e1ac25ddc1b1033a2eea641c4751925318603284930311315666d8190989311ec23e8584847f141411f439988e20602072c44f088e1232009c01301ca0e62543c4970681120e241831e94e7160c2be842101d20f6452fc0510291294e0ba82509387270c02d4a4b827a04ec272820c945f108c0508148826f04dc5174a39881610aa4f8c3e113e110d61608c8a867f0cfc21a4a2f8252312403f80dc944f01c40cb4a258ade15dc2ad4a1799ae021403f8a0b81ba03d2502c101024927d60a68122824b053409249f3829633924f8c5931a19279653083c113e5278611b8223133d031e05b80c693bb138427f49bf8b2632024dbcc87192925660388194929f253c1e08958922324443f149a394be0fdc538499d933a1f8a0aac2f5092605542f286231931268617a868318aa3262344c0470d1126764858911881624424ccc1c1034e27c24cac355062d23ae07989a2861f33cc18747c98f92102c47540c18842107c060499193b232fc52744db87ee136a471c4e1017e083246ac8e306ea235218bc04d08f20c5a4c6c7bb0a39012e02585b088e7072c239469b816e0332341c1af0d05074e0e981648783107c211835b80ee127c1a0435987860f041ad83590d35025e04a80970b6111ce239803a92f3108420f896e92ef108420f842306360c74225801106811f46210841f0812103c3e84973811a02a21cdc12f085d0306060839a92df0c0c641459f8b3e10ca493c49108c6249a4b3c26b05e11efe6898d110f7d258e130825092a701340b6494d80ce253229ec53d07fd2546033807a929303c40a4418b892606bc0c549478a22343a2dcc5b90621215e02e801910ae251c10c821f12f1251e4b9823113e9215e02e801910ae254410f894690af01744a480190392215c4c6821f1409215e2358037062218b42f7895312de06a442b4953843e27840d484e89293017400c89f7043e25ea48ec9e703b200a20e4c1c90f49136e05c84da90af11ac01b816089d311ac01b84e890a717bc0b044db89b60e32059c4930955024630f868680bb00644ce809100ba259c10d89a480bb00644d380b300ba2682048c019134e252416d82d901220b14093885712cd024605989a100ba259c01a894910a6024202ec9bb08c603cc4d98029123a29cc023833300b9215e42b866f05b60b6404887a5058e26642a389bb08c6124c0d184aa812319bc16d82d9033607244dd899908c6124c04882c90a8e12aa42bc03510a718ac33089ba833318b418840c787ee0e32059c99d016625244b3802904760b6c16e82df05b2084410b89a5137e049c16482c5039226640ec885304ba13e442b40b3842a267200cc0b3018e254c4d382db05ba0b7c16c82071a0a082400c896708a613840cc89bf1332258c4c882c712ee26dc2a589ba932315ec2b9855a92ef066c4dd849313ca19bc2554963937e259c11a89a492a70b6c16e894313b6082422289531322258c6498a25044e05fc50b495392860b7416d8209088a254c1178947192608a44bc49539286254c0bf897692a70b6c16e8209088a254c649899492a705fc4a94995846a05fc505496b8be205b2063c0c708ce118451e40c785b60b744b5846302c62a1a059c1f7016611ac23489dc8167250c4ca80b3144e26544a180b3046e251a059c0c7046e00dc188862d0baa17bc4ed80b305b60b640b082310336289416281110199249e1888c55094d031e16d82dd0412114c493896f006e067427440b38166031a513c9db12c527963158c5289d313a40b049db85b60b740b14995928626544bd49ab808e016a4cac23712d707dc4ee494385b6))) (q (q (ReplayFast.packedGroup 6 0x4624380108bd717ac5c1485d90be0dc442e407392b2065403980a891071a1418980db138921e628285fb03f2242c33f812f0c0a08fa426c7f906e21fea401c78506e21e0a2b3c65b0cb21a0433985190ace329a092c12508511a2603981948bd706d42f5454d8a9a31fa32ec87910e60dc444146038132120e06d84828c0314dc0808553198a048a2f5cbc5033a2e3a241c3130a0e120a2a6c19d036a2f1a266c2a500e9068662081a0832709e40c944c9996e10b2244cc7d0855049663e81248907337c1af42e585ca1fbc41384c306e620c2172c37706ea0b94261882088df053414d8c7286ff165c217419985461df20c1c2a307cd04de099835e8023060c0088c6880eb0dc41f340118306112409b801106fe06d404f81b1088e160c2c0807508de117c5d18ad117fe00ac023805b0b8e06621bfc1b5033a05f40af818108da077c5e4822d17710d8601b831083eb0dcc45941f38b2e1334217401183e609b40f980111052112409b884b03ea21141b0836f06e21534419436187ca0954539881b029e120c1f341f58022212c1b08449026e110c22f844106fe13140eb81f50c0217a40b0884d006e11b42378ad889070f942c9842f0cb61a0412a82330a3d0d8600884490886110409b845f005605842f5860319c607d20f9c011089204dc0af845f0ade0bc40c0881b08de1224425818303ae05c40fa88030c02096c2f48161005600dc55f401183e623c41b784490306004463441f383e60d8219cc2a3080d07ce4788449026e057c0c0818302e6029c22484470b0616040408087004602ec22484471415060e22188f1088233aa05ec1ef0fdd0046241813711e2122400884c9017a0e0c237846d0aee15bc66d855b03062b6456a854b109e21243c783e5029a0ce20c1c45f006e349a05ec17d026e117c01581610bda17ac2e2862b0cda0d14237846d08be19844d58bb1175202f45d6401182fa34a40c181d708de11b422f84410aee15bc3448aad15ae00dc0b085e70bd617c4301895303e62b74170801115a21574574865c8d13117c01581610bda18ac2378689175e1fb602389c28d13117c188448382fa11bc236856f09061fb40f78d14890704dc22f84c31a56120c2bb856f0aaa2b542ad8ad90a9620b2241c02b0d1205842f685c50c56017c0228049090619545d34d2b9a56155456b4d2b8d1215545d74d178aba20b2671c1d719c53456663881081d703ac128496b92d6179a558c6810a2d2ab655881df1559000600084aa9a27124c25380018cd619c400185ef000205824a9c47912a534461c180ac93a700bc4e689d302c1343e6108ae515ba0c9c56b4c219a1e30841978c289a1f0ca41998c34909b13bc4264ce7836a06cc5874c598cfe145a59fcc1d046e2cca2ecc58d0bb1028e18f80a303c5258e0d18b3e918b23243dc89bf118901d603a8149010e258a0d0cc59034104de2218441026e338e262886f81420df405741e190de07c40f6885c826f15bc663813703c121be43781eb1159328645a8371119131fe5ca81a3168d2be6023830c83432d240d08af898b306ec0d18af097072e3c0d18b4496f331641734aa195422e0c5bc4c5981221472539c56f198d01d609c807503c5041e086810705990f4646481eb10fd0e3e2cc8c80802329cc1e8801086470e3c1d840118986160c2c0832318fe00446504a73898629ca1e8c4c30b0616041e884830022028c62c437f86fe23c266dc08b06c12d6e2c484f10a312d661a480ae944f289c402825710392a5e5ac8b5b152d328602a8c5999b631640f14a7389060c6c00880a314e6336c13e81e28be717cc0b6413788da04da638cc7119422a6c1938a9c99430cbc1998b7487cf053c1f34c7195462dec1948b8497070ca45c14b9b80920ca41864b5d80ae32aa5adc32916b52d4e65089cc91e3110c22088f0848319fc34386050c3e090409782e680eb09f403a8cda909b15dc2b7884c944f096412e87f6931b053c4854963827e037403881e2826f04dc634491186260f2a426c4f10ab6213209bc4470aee16042b7809f0ab604da1b0c36111ff04fc05448f198ee13142a6c0a1015d101e65d8c710c410f9e2cc8ce70c410b9640881ef0fd90916024830c826f0b1c1678127026e23fa0f0c443048a078417281b9034611c46728b4100e206540ef839885cb15bc12281e105d615dc23882e510360f9c171846d0aba338c5b043e78ade0bac40d857708da157442684891a1e212a172c56f03c20bac2bb857d099613242a6846d0aba101c40f81ef05c60b9424487f516ba213c41688f107ce242e1f288fb931a10ba478c5030a0a20fc40380eb02e20942203c46d080d15362b781e105d615dc2be8b5708da15742a6881f091207bc42787f504b6201c463c17112c5153623688fb16e5078623681e086c3110c220858319e602a4517809f098907862bb856f0aba11c40f081b906c22134203c5510a9a2e6a1b0c2670aee15bc2ae847103c20d842a684068bf7141428e4407837219721b0c4c9099606e412a8b910bf612245548361103e213c41682e50666147c342865f085e0f9e1c1884886c315445cd41e188e215dc2b7855d088611042c1858116e611bc5b18361034633945a08a2700e2065426181e11a2e2a641f388fb11e20cc41948b6916ca32ac02a814911fe043448583831222) (ReplayFast.packedGroup 6 0x331c05780b1027200442bb808b010e00ec00f82890416057422c8d1a807715dc2b782c50abd004e25c84bd002215f400985490302133c057813f013a026c07c84bf02f1004e2b78011097a098412a8205096e01cc25d8cc701d215dc1c28287007602bc05882c70272027404d80790116021c1e48cab0cba0fd41548013098221c2009c4bd0f2e1bfc380885b10aa052c0098cd910f513062c484af0afa188430d861d0c2e1a042ed851d135633b4260451d8f22214420789f2898310542c485051356348c1f0885887eb21744314205897a12dc03984b90ade331c07480110aee15f410285490302133c0d080af027e027404d80f502f20a1c043867d1995081607481eb097a12dc03984bb0ade331c008857707ea234c43b82af070a0a1c163820487eb15bc25e84b700e6331c2bb83f5050f0e1405780b10272022c167828688df06d45de43f58ade331c1638011097a098412a80e903d612dc03984bb095e0e1401d80af01620f2409c813f013a026c045808708de0fd4466873b111e1ce444e8589002614e467f88bc87eb004407481eb0976164c1fa8583029a12dc25c84bb095e1fec260851c8b071cc42b2c3710e5913062c9872b0e661304397451d88ba008c685839501ee03241ee81f70a390fd60f5889307ea222228ec14d0b2617ec342867f0cbe18142158405081e230a27ec3e101b60e42260c3e50305122618182fd0761081601d83c916d225640d98b0a803f008400f8205114111be3d987b106e21eda1e4cbbb16d2067c5a2403b807602c2009c4bb0b0616042be88a1188e004c1e443f5881e18d41fa86110376176c23743f5856618d462284fc8723102c080852c8407103c2448c6682cb068c5a04115987a2c02048c0910c4103a608a848b022a1304074856f0afa1fc41368203108a0fd447880f901f605942994203872220ec4148269103612bc0a783df0b32060c437883283070dc4189863d085d045626080e9002212bc2be81150fe6212c36f86e10976228441a82e5107a20ac0c18805040610dc42383df0905080e1ee83f10906211a0c1c8a10afa03841308ccb01ea133c10180d71a3602ba08ac56f187e1b7407480110266060c3c384cf016202bc049813f013a026c08a80f70dae1b646854183802204cc3fd857d096e12e42b284bb0dba03a426780b1015e024c09f809d013612fc08a8801103220c441c8785104d04563fd857d096e12e42b284bb095e10542c9877d05a2053c3fe850303060974485851d109a1a1434380db0116197c09a861f100632ec08a86208307053c1688593082a1b4c36887f91142096c06d81830c36196c2ef808b0c4232ec08a87828ffb053c2c9882f10461ff41b8850504b6242a25fc261097e03d41d58d0b06020d2a3bec81310220dc43be463d8c7a334a3ffc25d12151fee25c84bb0afa0b9407183e915aa0f644508015802a0c7a241c09906e2120a3c3c0e104c203e22b2c78707ca159417289c48f0f209c36986d107c2117417288228f0b1654282888313551dfe0a582a305cd1df63f58813102a180c3fb46dd99a204ca36ac15902ae060233ac61b0d02121a19cc25d0671191e22684530989159e151828d0efd042e08581948a3704fc057447b870a02c21e9c58907a505960b280df08f6146a2a4c03b19d2335a260c0e90022130413683f311e203ec07c847b19d2037c28dc179030113062638133802204ca1e9c14d07a512fe0ac815d0499126624c895887a70ac420784f10ace10aa1e4cd1b02910f1e64c829f01fe33e2099c47b091903a60748549097a1b7436d813285cb0fa428d40e98ade30fc074419985621e020c1c681079213bc68640e9802203a436b86d907a604ce04f84c10986160c2c080a904da0e4418d8081010e037407a80bb004605cc02c40e981d212fc26080110ade15f428f813307ba0f941ef818307221b541368ad71945060e556851b107904ce0eb8a7301d20b9400885490afa130c3238133029e0dfc32d8649013e19d41c88199199a060c3c2419984ae1e1a0c1c257030504ce0a7837f0cae18e432d86490986027c33a83910b2e15dc46387fb0efa1ff40cc80a9015e31841898079068a04cc1e38c8107120ffc3ff48c7813e05c41318abf0301191e04f8813118e0e443fb8675102a1e04666814d0c8e195c1bf4ad789ea14ca2a4c01107a7130425e848c81d3209c074809f0a3e02a413686d30102021c06e83f301f10e46071826d07da03e2074ca7301d20f4c1c8882b07c2208a1e9ca7303ae0b921c8c011098212fc1c885971022053c1bf865b0cae0f4c415868105a210542bb856f095e141412d866507ce146414584ef0a920f242ae883e87a715f446387f88723147c369845c81d312fc26084c3002215f41e9851f07220f7407443d394e6075c1728a730b2e10542bb856f095e15f4408882b05a2053c463837f0ff2196c32b850504b61a04332851907ce13bc2a4828b1a2d0e4622e80e306060bfc1ed40e987220f5c1e980e9063d2b5618182ff07a52afe01d80a88f0f20540c187869043209c1ba8820955b1b7c370845c938b1b5c36c845c9357096c2fd43c98a0e036c2bb857d0c92181c1e448f181c2099407c485f8aca211c1ef883c8acb0f941f188388a3f056c0ac8d2887930f24202838903ee13b228dc3911939121e28f85650a35)) (q (ReplayFast.packedGroup 6 0x164c27e4131853204c205acc0518220d54605401980520b6c16e82df04a602d44f3891d041e255400c89f702d6072c50d827110a208ec0bf8a0c82d700a44978047041e00644fb8a3d016a279c249891d04a6066c4d38465005605842f380030be2061c0fc816a841f02d44f38a3d123a294c2ff85cd139601e4129819b041e01ea05ac27f12aa0b7c16d89c91456094c0cd8a3d016a269c0e1802f129902d616f82db139228ac51e827f12aa1244129819b038a286c1d189f7041e02d44a88a410b9e19c431843a393b6250c520823512f502d616f82db139228ac13f895513960be4129819b0052054c497820f008e25442e485b1017202d451983a712f509fe12981c7134e072450d8079003208644fb425384a61e940a280a884a728f44f3891d0346094c50d82dd05be1f9c16d87e904fe07e44fb427f8af60b6c2b982d913b6275a129c2df05b61fa416c87eb0af615cc145829304e21fd44fb89db0ab9062607082dd0b0a094c13f8a4a815b12d43014061950601840c4836f028e0e8c1a380ac874729745418853149e06241aa83a306de16042b8842309a6132c46b43a38312214c527832d127d06265338a830312018651d893f005a216c23186550c5a171c42e806083130d241a1895f14ba2a0c17c806709220624013893e831306244dc8853149e10f454283a307520ebc5378a79131610ec21f817b13b110fe1de8153009a16d42db85f2887b214c52781891372118421e817b13b2054c23c8555087e10ec2db898b07560e9453c8a6f077a17ce18c832f127d15560a9869c83131ce40c4855514760d1c52e85f308460d245338853149e0d54541808d099620ca429c4210846216239cc555147606241a485810ae2134a2aac555127d13ae25388530ce1062649f895f03122a1423484eb14ba0f0439c89ee90df33d432a44eb83122a14234895f00ce00bc2f984ea8313257c01785f302a2062452782f710de29740338555147601ec42e85c90b6210ec1d7898a8aab17cc2aa486f878227bc39c84651505062642e802f0be610842118cbf13b221bc52e83c113de07640c4455588d6216c2aa486f80ce00bc2f9807b0b9a17b40e18a8290bb108421180470092264242dc42108460ca442c8a4e8be706d4541443b816e02d421d443d89b2135c21dca0312f229ba1c6c4d707190626032843d087610e42f98188887b058442d85e7087a000c0c4485b92d60582098c25903f2141429c858909e23164302860d026113ee207814d1a0113d627d84f508b9210e0a6884290b311fc18d483b87e220ea426c46d0919212e0508636907b09ac175483b86de10c2417c10d199d20a62f781c2904316742694813892632b219ec4910679148e235816080830104628450f88e233a40bf80fa80770e0401d404f809e05e21ecc50f07b11396272820889cf2adc55a83271565138e473831311ed137e27384e30b0900ee655847f0076015c29144dd89be13742c2480b8a7e0a22347ca1514260522132c2650d1d166e2cd855a85870b0c2d54805870a0d3a226c3811921111622684450919200e624848c8107020c1f880d5192e04a231dc63b17ed1ff61a087978896110c24645a588e233a2228c30105fa0d42219c0e101e9020e1f885ad08661694041401588a20052368c2a1055e22c2041c0e50106023e22884490919020e041808f01ba09222afc50307c6244228ec6d10da6008a288c44d0075014e06180528a1b164c2af43598b221472172c4b519a5070e2328916837f143417240eb8a2203aa0d6c41b06b1069e0d38797038606b40df8af08f2f1e5c57981a915f91e5e0e087968ff720844144797835e070c5a0477d8efa1e5a3f9c8ff01ed1a76026869c8fe3056c0ab81ce8fc7146c57a80af145e00ea3d7c46317351eae06e80f880c7018c32a47a986fa32123cec463185d1e5e3db889d053620620d3cb0f177a069c5b847858202102c4fa41f583ea22ac3c288ac83eb32841bb81f48f0b0dd4452477d8efa1ea4147878a8efb0a9c148880a8e73069c4e9410b996a042c657434d811a0d32399c08d1a211cbe46588ef121d1cae2c983e111a227c2309cab10c3509d6169850504b207e42b4860b0c2604c611f813104e907360ad815703991b760fc86970c1e32620b7c04d02dd1b6614b82990f79157e2ca855e8cfb08c459c465d829e10ba31ec5930a060f8447d463b958e0ca45f746178a0a096c26746118b2a26322c1c14b0546133a2afc589119915261c2834c86cf02841b34205840a227c14b87b88a3b164c2ca88c8899f16545bc4059813a0162260cc2115c912fe615822117b10b1e16387b682670f9c09944b98e8613c43a343f5851a0a8c15287ae8793056c0ab81d087370f241cd83f507c21d2a1e4c3c90ee50fd61f2839a826704cc47443cb811a02c21e4c76707be1d4a1cdc76307c61d3a103c0bf040d0c7e2818894858f1f740f78796840f081c68d428788c60c32090c14b05461dfc6778120840f1164105420585460a343d54137826e07bc15182a50f3904de15182a50fc504ce0f7886c81cf1cb415186b480e70c4c1af863b0c72192432b839b122101b6037806d02910146062827b040d00ee028831e803f140c18981370795004e09985ad0afa004c3c3826101ce038426780af013612fa009c3850ade12f425b80730026) (ReplayFast.packedGroup 6 0x1cdc359840b029a10a432b86390b760d7c1ae80d906261cd41ed85010a121d0c2c9866507f22b841948c2486cb0bf40458352857b038c3a383ed0e6e03f408081030d661c6415e8d1e867f038c66e874681c71144071808b0d65083e1df83fa82bf0bfc180836481c70e4409286ef05ae0bf4180820f0e8612ac2c4837506f61cec071815f0d2e183c31a86cf07060d320afc41708361cdc19f873081c70dec39d815f0e6a038c1f5415f82be04bc1bc820f0e8616241ba81250dde0b5c1c884ab06060c0438c882f0e6e105c33386490abe1cb20afc37907220c0c1808719105e1cdc2068101041e1d0c2c484ab024a1bbc16b8375082e19a430a83fb07fa18fc2b4837b0e760b242f083a30e6a20ec0af43a381b20faa1bcc30106f61cec17f873106f20d9a1c8c301060614e41eb437b86ea083c3a185890956049437782d706020c0c20a814d081e0e4421586570cbe19a469183d686eb049437782ff060212bc25984b50e7e0dec398420f85920fbc39d858d081e083c39b853706ea0e4621f872c86eb04041d18735029a105409286ef05ae10ac1c886570c9a0fec1e28665091612cc39f42c9824a1bbc17f830101321cc414fc37d06cd083e1f7873b05fe0c04181882f07fe33f42bb813906da1cc438c829f081e04442a382ff06020b242ec8c0706aa3032092c53d014a1cc41ba873b0aca203c092853d0d660c0c180820f105e1cdc080874706ea1cec2c682b1029a1034264869f019613bc25c83f307690dd604f84a30e660dd2251c4bd04a50dd640781250a7a0b3c36783010d661d1c15880a50e620bfc251420f901e049429e86b30e8e0ac40528731003a115417f830105920dd410786cf032e317c251c73f0946302460783550706304a1bac80f024a14f438c87470d660294398801d08aa0bf4180873b0bb20dbc1ba873f18be0d340cb45818d5e1b1409886aa8a7b09a427eccd101c9093e265853d0d89049627e8cdd049e1b3c40786b30e76053417e830108a20fb41a580790e6e0dbc20581010e5a10fc1568124849f0bf4180808d06a104b617e830101160d42095c12d0255072612f80e10392093a1f5c2ff06060fac1ea457b86020c0c38d882f0e9915ce2d082f08adb1c444a387628a7b14f43ba456385fa0c041c341e786020c0c67e83ff027215dc0f345558ad60bba29ec40b0edd13f62d08cc68997132c206840f0ed5132e35e84090d75130e1f883b08977038c1ea44ab85fe0c0c28285030e16251c39a443f86060f941ef874302d21cd221ec4f909110fb618083030a79029626180a487af1c6429b882f0e6d029617f8301014a0db21d1c30302d10d9625d836486f70dec1b2438786de0d2a1c0c23316a1085607f814d0b260f8451c865b0cae1964340860d18f631b4091821504463432188cb3316e208dc60e421b843608cc095421b84362c8410e8b168437086c11a8b5484ff0df45ae426584ba101a0fec3e504ba0f9a0fdc25f1019074e0a6840b099107262b682f083870ac445141ad96a60e1a0c9c09f03d1062e05084bb070218da0b4c0e30a120fb41eb415f85ae06b4172413b851606c4672412d844208cc11b8b22825704ac10f823117ad04ae59a8219164d047e0b881e88233142c132407d84ce0ba2017c5f91929000e2d3883c800329ec08f89b30256287c000895d039227ac08c801900520d2453181a908ca07642658d12800329ec08f89b3038200bc000802905b60b7c0e185e70bda000c2e6838713d6272403e8a58823f046400c812b143e320c4ae8a7b008207144f5802903b2294c2ff85cd0336000408f80271275000653d82d90256287c16d8111058a066c1648547005204b409d89b308ca057c4ae81c913d60764000415f827626cc23282d905b604ac50f8111059204b4162819b0a8e12ac4148670827715ec16c82db0256287c08882c90ae6156c53b81190032320c4ae811b075e261a096c2db05be124c24889eb13922962095c12b051604b2095c15f130e0a2c16d813b05b229dc095811d02c70fd436c87a682bf0b6c16e8d0513fe057c10e8a7e82bf04641d78018823329ec16d82dd032629fc08c816313fd04660c98a7f0282051409d811902be26cc2398311143d057e08c8079060a057c42b827f13d606a401b846305b60b6410c8a1f024e0b242a3881302c1046613f89eb0926118c17a802912ba00c40d780650232044408f81690b91046613f89eb12ba04644d98219143e01940d780310926118c17a802903a605a6001818b14a6054c0fe81fb0bca05a42d841d385b60b6433580b30a8e0b2208cc95d006209fc4f5819314fe118c21e81110746287c08c81d3130d0e8e0d7802905b60b64164854701660e8c335443d835e00a408f843b8b920e8e001838783b2294a13fc27f143e05040a2813b043226cc188c17f04221a3a13fc2df05b627240e4830506a1064e16d82dd05be0c444f5827f130e08dc4d98223046a27fc50f8209038a114c0c9427f84fe26cc4a189ff0282051409d821702fe1a3a13fc2db05ba088413f4311870e0c444ae4387934229da188c387136611c42318029074619ac33780030c5607642b183108747124c0d186311926287a1c3c2db05ba08dc110898704ff34144ff4271813e00fe045803e84a716a41c384d2841f027c399418787ca165c1bb887882d7)))) (q (q (q (ReplayFast.packedGroup 6 0x1664018423987ba1222108c4f903e60f7c1ee82fd06060ecc11c8211081e1d5211cc1f307be1d32108c0cb09de0c04181882f19fa0ffc47180fd0a6a32f44fa85d70bb6183434985530e52341c38a41f3804e0f7417e830106061ae41d883b309de032c0f98763029a080c27c8769081e163415886010ec220bc38f88e3078e32f40fc870e84070e6c0f9c30307ba0bf41d88459088e0fbc2cf84fe804f0f74013406b80d61c020e3c0a106d9039e16882d7024a1c0205cc76b105e1c8205ac4b109661d6c052870080f7097c105406b83de1dc2034c5370b1e154a033c2ff060612ea02dc03708d616e426d404b8a160932024c105050100fe034804a806309a4071402786060bf406a83b2802f14ac4ee4007800e111c17e800f1852005c0cd81b518962dea00bc2fd0602001c611801705fe113c6148491088e12342638ad30606309c60f82f3004e2dec0bd8bab02a611e40188c2b09ae118462e4031800e0bf417f8ad3002e113c6148447091a131c1808c230922009c5bd817b175600c460f8459004200fc2a384a90cd617c40b782390476082c5ec403f802e116422384fe804f00ac0134031802e0bf40038ad30602308c223844f17d212340bf84c716f600ac6148491036a009e23284ea802f0bf4003801716f6009c0da8c28804f001c17e8ad300560bfc60f804900b616fc2f4816108ca30a200bc2fd000e2b4c1808c23088e003c0bf817b17d22eac0358bfd1896324c0cd81c5162230a45e0802708762542003c0070062049405c8021002e007422a800f007e14740ca854c807f001c01880e3007e0ad415f82c10e361ad43aa808d01620dbc1c185d90e9d00fe108803181720bfc0038031007e08045c286d3011a01ea01fc2ff060207c40f587510de6062c1c2809f0e9202d401f82a70d6900c600382ff0062039c2358067151a091458940e78172001c17f8aa3170a01241438b948063001c018857b0516039c04686d281cf01e40f88751011610dc35a838f0e9d019e0d98200806309bc05c80070602071c0cd80e704022e2c0338030838f02e40038021002e007422a800f0a3a065c2a640e7833602341008af681cb163410140b9838e0394223800f1896001c05c808901ce1ad464582b10ea902e60728447001e312c0cd80b900f7001c17f830311fe0f543a580b106020df43a4831503e62a34018806715bd00c6018807b0b9e18b418541f3800e02c41c2875106fa1d2425883830e9e0dbc14381f3029e084603e80e2838f0394223800f1896066c05c800706022b3c605802d0092017c2e085cb038e254458641c7888e003c0d6c08d18950396223800f1896066c05c8c93038a001c0728a8d155e2b9401889cd08c60c3a072c02d0092017c2e085cb050e2c544e68bc68173001c223800f05fe0c0456d8c31005a02e46028c4b1926066c5898c3500ce118c43740b985fe2b6c0168007186a111c0078c4b03360bfc1808c3109221a442a88c32800f0bf417f8301000e0ca40168c3101ca131c26080b9180a06e449340b985fe0bf426080070652098c17f80b902f62eca072c00706520bfc17e80e504c605fc5f8806b180a05ec5d984c101730bfc0168447001e312c0cd8c93038a2c4c0d68bc280d70a2c17180e30b4e0baa003c26305920bfc17e844706022b6c56f8007060e00c4546817f02f62b04555816f0bea17f4336806b01ca071c64984e704222b3a035c2ff05fa111c00784c700d61302003c26302f60c0456f82ff15b6098c16482fd088e003c555816f0bea19b400384c70982118c035c491094e066c625400785fe2b6c555816f0bea17f42fb804d02a60c0456f830315c60bf422382f3001e03940bf8ac11896071c27380b90422001c567806b038a2aba0e3c447001e312c0cd830115be1164010820b041a142c1378251192a04fc55781c70151098e16482ff05fa31c415e833f04c60ca4555816f0be2179c29181b50981098e19f835d04c606021aec2ff060230c417e8c7108d60af4223844f091a131c26081b50922189c291426385fa0bfc6388459004214ac61b822117be098c105433f82fa0bf417f8c7108d60af4180835d065230c45f8822b045a084c1128b37186e2f7c60288e304f209bc19f8bc286bb0bf417f8c7108d60af41808adf158208ac1168213044a2a3c57384e7159e238c13c826f155e0cfe0ce89b702c10b2617f82fd002e113c11c835f18e20cfc164817902fa049412b8ac085930bfc17e845904720084105835f18e20cfc273830115be0af4223844f059208841ae8ae686bf116411c8021041605ec0bf82c8867f0bfc1948459047200841058bdf060230c401682fd088e113c19f82c9044230dc1aec52b091a131c26081b5124d0cfe17f83290472005c227817902fa049412b8bf085930bfc164832917be2fc411d8bb285930bf417f84e7158208ec55542bd805a00dc55141e58aea15ac299416f88f205ba0c6c459004209840b8c17103ca20340c6820c825b111c227848d19a2038e092844708aa113c17f83030dde0b5c0718747067e1cec396843f06ba04b4359814d05920dd41be83ed057a0e1439887370e7e13142058597030614b439a80d908420f541ed85750afe12b21aec33f0e761cb417f830106ce1cc41b881250dde026425a843f082a038c3a382d705fa0c0c1f682bd06ca) (ReplayFast.packedGroup 6 0x1bb40ac825d04ae1c1408c86e480d31034034404b800e1bb4152815d02b219dc12a8257101a1b92018c15d02b60aec024401d81120732003c15d02b2001c0fd86e4800f09a400e80070dd205740ab815b0e0a099c0fc813104b22f2c5da8b4b0e120b045e681a90d8d007600386e9052e0a643848c8d0d4d001e0ae815b000e15541414007800e150437f400785721c24145815d02b600c435380210df6001c27784f10e0a0fcc135804b0039001e15c870902ba056c01886a700421bec29b828b09f6029434f8705000e026438140a587ca1bc2025c60b0bba05740ac815b0b4e0794025853305061b94280850905161bdc3c280db1a11007601086fb0a6e1634205814d0cc61a54328842d003a154c32783dd09de02946538704814b0cec1b780210df6105c0ae815902b6169c0f2804b0a660a2437285010afa04e416a85690c6e0d5c37a4021821a008204cc3770de101ee00180d319c2346c03f80aa80e7164c2fd406b850a0a0424e895880cf0284490402791da1f1420688e0804305740ad85450511003e25a8482800f168c4b34003801e000c1f98006803f142c128401d8b1a10aa007c01d001e0fb43b6800319ba1dcc3a981f3003e04940718707086a323437080210d821c940a6810108160ab429d81850d3210a200fc455088e116400e844f004e2ab4001800f19ba1dcc3a981f30b32197432d8649029e019c3b38003003e0264383401f814a063400f4027800600740078cdd0ee61d4c0f985990cba196c32480670ece066c0f580130e0e02e404f811f003f1d746668712803b01ac00e8027003e019c3a58073001e0fb43b085930006098421980cb01aa1ae40a681010816132419c828b05da038a035c01d004e007c033874b00e601ac387407386020dc41bb875703161d92035c4fd01c6096c101402799ba003a00fc01d00ce1d8a00ec563003a003c66e801f025a097428180030b061af200fc01d001e0bf418180d500f60ecc27783f10e9e009c28180030b2a097428c86850c9618fc0398771016a007c03580a50eb501ce180818b0eb60c4c17282710e010076007801d00e6164c0a785030ffd01ee17e8303032d01ce00783ed024a038c21a8021191a01cc2c98503083201ec35d86a50d5e1aa4081853b052a061413b860f0d2e12bc25a80b90d6d01ee2c98003029a01ec0af86fd0306039c3ac415f852e102c10a407b829a000c375818301ce1c72010c4590042115415c810b00f60bb200ec59307da000c22c8021003a115417e844f0e9a057c35a840b0672049407185a1086a1b4c0ca82ad1902085403c871b01ce0d4c15c810b195201841c282ed0416091c12184c50311057e17e830301aa0edc2778027029e097439540b985fe0c040e340918b2628e2039c2d305ae1baa018c2b70091003e007877909fa000c071800704ba165403387690a060fc43ba8755029e242c0af83770eed003e22c844709fe000c00780070122019c1f880b90b1a01cc01887670ea6141c389817101c6053c04cc183041900c603385030a0a1c3c3a580310132198c30f81e701c605c612f817083cf0a9412e862080630bfc180836f06e20d9c0184073801e02440338003000e0fc405c858d08b2111c27f807303ce1a1432f809906de0bf4180834c8133163400182fd0606197464380e3076e08e406a82e902e20ad42c040738122019c001800707e202e42c687670ea607cc10684b5013201ca106c0e70eb907ce17f830106de0dc41b3875c83cf000c278851482e3116401081e681730b5c00187730ec607cc2c484f1083205c405c867f0a2905c617f80b5096a1dc41b5875a81730c0418186651a4614dc05c40918006003c003806707e205c4106812d09e2162400182a5041e029437c870101223432107c003041e07cc3b1874f0eb62d6c34286870c96187c2af812f1a49083e152800305fa0c041c383e6841b000c38387730ea6029409284cd0eb905c622c802104aa0834383812504ae05c4389420d84aa1164010825d04b2049407186e703cf072461d82e8801f111c22c84ff05fa0c0c00782b1055e1a940cbc0d5076d003e0968459088e13fc107800f1896008417e830106060b840cb81e7076e08e406a84cb059e20bc1068bce83cf000c0f381eb0e02099438341978026116422384ff041e065c11d41e7800611642238455089e27141328aac832f007422a82fd06020c0c1db80d5099620bc0cb81e68477000c11d840704ba095c389809f023d08ee2c780030ee607cc12e809f0326047c5ad816704821c4211cc2fd060608461d880f3076d083e17e83030985057e1b7837102be1d7a0c1c4b50305080e0a786110c7a1414387406787d2019a0f9c2ff0606140c282856c81cf0bfc180829e80630bfc181870d128e1d5a001c3dd00ce000a013cc8d01c5000e00183dd040631bc013848b0ee1009e00183dd040631bc108877501ce009c35e81f3083211640108301060602d42c58031105e0ffc390820d0a6a32f438885070db900c600183dd040631bc10887750b1602d401386bd05620c0c17e83b109de039c0f98419049e1dac0808537193e1a4c3468615041e1992001c425073607cc1ef80270d6a00c414580030546038a018c1f307be0f7417e8303006208441d883b309de032c3aa840b029a1634300421187ba10f2018c2390422)) (q (ReplayFast.packedGroup 6 0xbdc0a889df13262a2452184790f3a0d8431180f302ca13542f284910926279209ec5710af2156c20e842102d2263c1d283ab14e229f41de813d030a10244d188dd06860cac534416985ee05442b885790ab6108420f842308ca05a41d5839d132625b44c2854b08f2135c0b884e3120505c64c283f713020f041a3817112e105a62b885790ab61074210816913262a041d2813d14ea0ef40c2840907ee2374530832b068629aa0c2c41d0842107c48080d50fa105a617b841f0846152c09e89d5131211e41d28a6d09ae05a4271818307820d1c4f681718312124c62d4169883a108420f84231206241c47988df03060dc41a18a64827b1074210813d083e05a448189070816109c0b887d482d3107409e841f02d223b4473842708161f2c0b8cca501aa0d244c14169883a108c1ef831311f9054e210815307ca0f8446f4153883a108448383e311d9030606385710af2156c0bf82550842107c4e08997137a25a423080c102a6152c0d58171135e05a417c85e30c56214c4d6818513520e941d589b1030e26d41de8902830b0c24193818482e327044de854b018211841e0899b02e225dc4d641718356054c17b84790346316a063c17f02e227044cb89bd08c2054c2a581ab034a031c4d783c1133625dc4d682f708f2178c62d862b035e314c4a583471351031e4e081a502a626f40b480c6834b135c26c81a5136105a6210842308ee11e418d89ac818f0be40d589c108c2178c32280c7136225e40b441ab8922124c4d783c1133505c60b8846508d22a220b8c0cb02fe08dc54481ab12f205c20d5c03301960edc53a8853016e29544a281b502c217b42e985c5019a318c08d832d12ca0d2453541a98842107c4fe896f14ad069e210841f140e25bc53840c189aa135c06089b0834b25e44cf4197828603e20c6c471192506260c4818d078226644de81af133506364d181c1030d06264b0894b12b606a41fb894e830f26bc1fb89b0830b26d447589688307296c1fb8a6c80b726d451b8a0114da016c52d417182d2264c4b4822112e905a64f08a09043e27020b2c3b901820ec200bc46d002d05660ae815904c220320afc259030d053e0598c4f092904d606c80f680ab015452f407780ee127c0ca413196e6088c5a6412d80b2008a092c8b310c6223c05688bc82471e4c3cf87b3015a1ed2067c3e918f101ee067807a814b12040ac80a4823f0e5427080c88007000c3d541198006282a082c003142d040e00184f681ff000c68d40e78006342a072c00311b1038e0018ca281bb000c34540d980060372011c0030045034e001845c814b000c290849d09e902660a680e481130a2c10d400f87be003a041c5990cb901a606f80f880930574103403185aa182200ec28d0db1006e018801d0b3a012463a801b08ae1134045834110090076024801d00d2022436d40698092022c0528049011601a41b780490e4e347a034c7f100d2020c044c0490062001c64681ef0d99020e00381ed00d3012404587f102ba056c0188cb501060e14645806881071fc4024815d02b600c465a808305860224365828d0d9902260ab815b01a6069457f4083800e056c36d8723030a034c57f40498092337401840498fe20124041819f033a0462041c0070092076c0ae815b006232d40ab81590d961b5c20a8c8b0d9a02242cc80e704e60604130826d0d9209d436f40498062322c024815702b6020c0e786d681071fc40248083082a05740ad8031196a001c16b815702b21b343518089029e166407f8b9f176e077404c81350c3a0b9c12a8180813305740ac80d9047a1b24130824a810701240ae815b006232d43f886ca809305740ad8031196a020c07180490e2d020e0ad815701060a6c04c40e3991600c2041c007010607b435f4083800e16ac0f586b0809307ac003403182b60124018815702b2038c024803102ae056c041809988de2d02041c1d9000d012604c8031033601f40ae815b05520acc04180490d610266018800700fa07ac3a2403180fa05740ad80310fe21b8c081809905560a0408286a282071b54136845b089213fc08f81028233001c0ab815902b60462081c00702b2056c081411f81ce001c0ab815902b6088408ccb4103b22cea018c0310daa09b403e8745000e116c224815902b61d0427f84f102072e940ec8bbe81cf001c0ae815902b62edc0ec8ba0806301f436680e700fa1b343a2803105621ac204cc0990d99039e00e86c281c72e7c59d81a91745001e28f800681b715bc17840d382ae056c0d581bd168902d640582c481330a4c365408981121a8c14886ca81130a3c15386ac81071b343a2829d0e2d01a636d873d051e1c8a025c15702b200862988180800f008403486c7000e1bb40f8847b0e05008605a8069000e022c041804b00420b2a041c0830132001c3768cdd0dfe16640698c7b0c32022417340d380d2022c66e86ff0d4e01e405a8099000e034a041c0070dda053c0a586ff01061a9a025c7090df6022c02586a681a7281437d8021058902d604c80690d8e056c05a80b9833a11ba05ac15702b602ae0b28b70814b055c0ad81a6813301a4363800705421bb2034c08d0791012e00386ed0296012c30c86730c3a18542ed861b0c0e022415581590202103429b8069194e048c1fd870504460e2408c81690dca101437b4089800e) (ReplayFast.packedGroup 6 0x304c5688047005606745de81b3161e066c4ac844b00ee303c511805f0b7a16cc4ca87e3181101ae072887303d622c202dc19b025602e403b8143153205245b8818100d60d245b1805b03162d743d78b6480b7050c095814900d60d245b180b90336256424e84430896126454c89a505d2078402d815080d706040cd80b9029212640a1812b153201dc5b382e916d2212c0358b5d02a62d920a8c33316d90526672814385d2066c05c812b036a050c3d2849912b22b442258443093a06040a4834917fe0e140f0805b02a105260cd8077181e1264609884b02922d74604815386aa21ac0f588a482a30ccc60b406b86620cb45b1806b16c90526198832d17fe3024035c03d00ae01aa0a3c22b1665050e0958ce6827b08bc5b9406b92b201c4225806b032102e609580ab017204ae0d8819f037204ac5a4413b90ce07b4467412b833604ec038819112b2112c09581b103720ba40c08143007204f20a1c1b903622a9c09d819b00d6027402b8b89015e0d245bf838506520782035c01b004605e408481ff00d504f61138b1e825704ac0d881b916bd04c605f802282572d5c0da8be4803f007c128847d091900163178641067a00141c5411b896e134a08bc2371659044e1b987cc822320fc41688370fea212400788068203217c415882307c2209a072c40f08121f0a041c377010503360958131163501561a48c12802f005c02a40a5802e0292063c01709c9030600b89488177005c401406d802e01b205bc01709bd025e00b84dc809f005c0274095802e0392032c0170a49018600b854280b7005c256404d802e313201fc017017500de00b85848067005c0a440318202074a00bc061002e050c0188033006b0eac07a4033806600c401a83ad1486005c5078037045a26a201bc035028e11c44b98ce8806700dc01f8031006a0e84019804d0452016c48f8939125a11c4674817b09ae072c0e2892312822464492847902a9016e2338b9b0065013601b8031006a0eb401989c1128a0ca40bd8d1d13bd00de01f8031006a0eb4019846b006e0d8431685c7045a31944a2403f802e24a40198329006200d41d680171432119c32a862d0b8e00b46318032806b005c65840338062214c00b8a11145200cc4d6803f075a0e7c4bf8a49006a02dc026862d0baa0334113811b143a11cc4ab404d90a625fc01a866114a100fe4298033135a28a400b8a1114aa00fc117897e807f11c44298017142208a46748a1d192607144ab89e913422942019c03110a6005c508822b12fe08b41d68a548063065c00bc17d02fe005c0608143006200cc03289a8806705fc00b8031136a247c4cb80c1028600b4199830b0c4616cc42989ad01ee04f41d389b08063005c0bf80c1075226a44cb891f10a626b41948d1c802f030412a815110a6005c01f805b075a0ea41cf897d139e28a44988a35006602dc02682f718c616f42e185b30be216c42938319062e05bc04a80cd0226045c10f803080b7016c01f80c1028628dc032c3af01ed016e01f801710a603041ee8143083a108420f80f704920e9c1d78a3514520ef446d88dd08161f0201fc0170182050c2358309006e188c31685b30b8e00fc02d83dd01ee0e9c631815280b700fc23580170612188c2d980c10a56095402d89d5018e34740a9405b88d60c2431685c7006e13bc1d6839f00b6318c491405b88d60c2431685d50c4616cc01b82f502a21074209841f06320c5c68e8915123624e402d80b7078604440898117012e177c340848702d100fe00b885313a23474499401790a605c400b803f06660c9c499403f90a628a41978930802f05c400b89cf126228fc23281b50fd9005e429801713a20ca44914017818205c40328017075a0e7c429803708d60d8431685d5007e016c194897f0d36292202dc91b0d3624e201fc46b06c2188c01b815104aa016c0b08329007e087c48d416192fe087c4fd405b88d600dc1b0862d0bde0584311815104aa07dc01f81b514a100fe32085f105f20ca40b7891b127202dc089811707ee0e2c01f8030802f0cec060817f146e11ac1b080370c4618b4314862f0bde194c06383b300b6060c00b88e3092a151c0b089ed082209e41568a20818f25e41d38a01043e2622032c171018201940c38977018e061451b40c792ee03041cf80c71491061e52d839f14ad01960b8818710a601945168a45065224d2032c85301820eb417d817102a20f0406389d112fe28a449989e9008e00cc05b846b06c20cc43118a470b620d140328956818f05c40a380c7068a02a2063c0c714620ca449b4187946e296c4bb8185949a0ca449e417181820ebc1d4814301ed05a63e488e482cb0fdc3ed4153927a248c49c813d877a0c62063c325065a24c2060c421084604f4060885914a9030609e80c1018e15c42bc855b08d205940b4885312fe29441d283ab0a96292452684d702a613cc33c867b0c5e19043368171148a0fdc19e8005071905c61e0834713d21a0c4ab41698842108c42c8a2882cb0304182813d04420844210842312f221644fd413d8182031c0bf82f7027a05a4234816501e625f44b683b706c211e41c4897902e213644ba416585ee0ec40b2838912f213540c284790442271a0c2c46902e20d8411089f882e311a40a886230bca08840d38491092606a41e089e282d305fc06380c1027a))) (q (q (ReplayFast.packedGroup 6 0x21f2008c01104b21e6a038c005051601c403e80ab120a02dc44c80ad11f102ae095884280fb1f7405587cf0022003c3e9407190fe221c04c8798809f0b640578af501fe013c05f81c880cb001c032826719ad019600382670daa017e0438081023100a62368557017500463c881ed0f45001e05c8007002202a404e809b01ce0044054809f0172066c66b817f04da1e5c012c6890341004605c8005033601e4008825502fa09b40098193110a009406580ed024e0b3c16282db00da33741ac814106de015407e810d00fa0782012c01102fa066c1368013032605fc12a807901720094078802900d60d2442b402981160f744428079000a0a2c0cd82cf058a019466e83e9022e05344df802906de01541f3863d021a22ea014c0af0142066c3cb89590bd6346408d4025817200440be819b04da004c0c9817f01ee348428d80df069207846978128802302e400380050336009401c8127031a06040b3802900be05cc04f8095007e3224011857d0ade004400980e3058a01bc64d80570a65017e0028025031a060424080b902760fcc0cd81670052001409380ef00f201b41678cdd022e0b14065828b110a0d640a0836f00aa078407e810d03fa01c402f4141800e02bc082c09d01cd009605c8007000a066c07d810502820b3c162853f004a14a42cd4025800a066c1628013004a32220a0c0f5028210cc6598005009e050e1cc8c930301013e240804e817302e423d413b8f0e03e464781810282013a095c99d081e10243eb412998e206d4687411b822e07841bb811a82430e0c218411d88fe0f6205cc08b070a066c2458013000a02e4269411597da2b141948bf4800f001c0f6811482370dc40fa81eb10e9045e1e881f103da218a08ac00703d61cf2087c10f177206745af410f836a258a075c0f30251036e45884f1115d02e62ce82ce80a7014c14440b790da07b447440ab8f2a07b43e340a580da043a03ec07100be07ac090879880bf04ec02f83e5119101c6002828b03e207b4038886303a62182032c07100ca1ee2038c1f103da1e4a02fc0050516231409d4055814e00ca023c0e701ed005e00b831c804b027c16f827d004a00cc04388fe807702dc1db403781b63222016ccc7004a1684166402b8692146a012c1d7000e0b7c0c7827d01b200ca010c49b006d00362c8859311d1002e13e82c4801300ac0048acb064a2b22004c32d06622fe2002c005033601040558025022a01dc238817b02fe312c6748009001600340ca844b093a0084038803b005a0ca41a780a519560c841b180eb19660152016c19b004a02ac08a8077000a01042a4802500fa0782012c0ab0336001402081d7004201c4238817b189600ec67d802d001200946558047014a0ca44a985f70b8a017a010c0ab033600140dc81b7017200842388ce9044e2bba05cc17f000902ae002819b19e1029660481bb161101c65ff81bb160d01ae0a280ae80cb07ac3cc405781de00ca02acc55032a0a14229820a80772b440dd8a8a805b2bec0dd8ba2804300840dc81b71609008658181bb17c900160388055007600140cd809f00ae07a40098349005a01940dc8a9900422d8a032c02d00aa01c40cd8005013e015c0f48349002600ec5538b7f00430ccc010806a805b0154038819b000a027c02b81e9069215bc17780130aee00ec0eb81810a5615743688a99167600b45b1405780aa01c401d806500ae2a641a48b6306520292032c05500e200ec1a4805715322dc45b1846300c5015e02a803b0372001404f806505be05cc0be809516be089c02b40a584fe2d92038cc77000901ae01d8b9503722db2032c03b023a02aa02bc03b163e06e458d405599ca00ee002819b036206d40d98b0f013e00ec0f4801300ae2b440c08531182e0ccc19a805480af027c02b8b5917fd015e5d1846b15f22b4201dc1b5036206745de81b3161e001401d805717fe0d246098ad1068e0cb41b48b5d1811015e04f82df15a20ca4604805702fa02540a38be4807700140da81b1033a2ef40d98b0f00762ffc1a48c76807711ac5688c7700760914604403b8902077c04f82df0076015c04a8311014a213202ac05517fd01865f382371651016e08b8c148057300c566832917f5001603285ab00ca00ac02d819b19ca00140cf81b9169201dc4ac807103222e34225849d154e062c0308b7f0692022c321811b0b5a2e64664859d00d60cb419a8b89172a0c6c1d583cd07522c7c5c980b9173901862258aa702560ca4198833317122e3c0308b9482572a9c0be8b3d008e189455340058056339403284c700b6066c5b881a3168201dc4ac807103222d9c247844b093a05f459d8a99008e062c0958b630692022c08d85ad19922dbc5b4859d00d60cb419a8b6516da0c6c1d4839d07762dcc5b584610a960fdc25280050cd504ae2258463061a0ca4198833316ca2da45b68061863613441e7806080cb00ac02d819b19ca04ac0cf81b9169226ec032412b8056339402d819b134a2dc40d18b4100cb12644ac844b08861274032848c805b011c016805f0b7a171c2f8862d02da10e432a411d833e06e45a440b9823a153c0b2406b80d6009a015c05b033606c40ce81b503662ef45118b0f093225642258443093a01940be848d17460e140d881b515a2304c0158331066a2ffc60b83ab07522cfa015c1b1036a) (ReplayFast.packedGroup 6 0xae0158cd701521b5406e402b84ce00ac06880d70086055c07140438056034406b8042801b1e0c4158827104a0034018404399e6038c0ad815d0036074401d4027800a009a015c17f00561fca01ac0f701c2037a015c02b18d2001c0788043015233cc1e481d101c6028401a80c900e627241a8403587260262015c2670056006c0ae815b19e600ea015c02b073e1ea407883f3000e010c13080a919e6038c04d811f0192082420180130ffa0d42015c3f3000e004c13382610f2e02a4679809b013e06541db8c6b007602e2003c075000e00ac01a4075800e23fc01ac03501f100f644d87a1081a225a003c0070116001c06a87f3000e33cc0754007800e035c068803d015e03fc00d815b0136027406c8af501620234020406795762a9c1108aec807b001c06880d7007a006c1a480e2807b001c06b83a501a200f41a4800701a2035c67980e302b60f24020c267007500f6076815d128600fc01e80e301fe0294026403f85b6057413d80ff009900f62e8809680432f845c382211871001e00380b1007a008423a81ac8043099c003810f07d20e741f983f1022603c457a80b1007a02bc01f801b01fe032400985610b5e02840358c7707ba095413080c7080602342b08025004207d43978085029603a4007807f01b500fe14580af014203c403580b100da2bd463b83dd04aa0c140098261068e1e5c0468401032a00fc0fa872f010a0d640a5877f01b6010430e403f8bd600fc01340418cbe024446a808306e223d2003c2670226043c1f483f107e60e74020808d0226043c1f483f107e60e741b783dd04aa0c1400980a919e631a404980a10686100403d856104c201d403380c3026e001a03ac03f026601d4455407b87e60fc41f483dd060a0a2c12a8261007e04cc44587b100f622aa01fc0bd07ce048c056814d0b2e0dfc32d8633007e0cdc4608313116d02f61638125022e052c0f780db110101ee45788a700f622a2020c36f07ba01041a48cf30686100413380a9013e004c05e8561000a009407487890fde20640f78844817b02a4050809f00260a2c049825504c2001401380bd07ce048c40e88150fee01ec40b40bd800a049405e8116815b22d44328891015a22fa08bc8f910fe22640568904808f0404023411387520ebc087ccc316b202a2083c0050201036e30b831f099d00fe31e83e7085e00fc44640ab8156036a07ecaa515d6088455c403980722a8206cc15d026100a62ac8028818b03143ef87e508121f62030c06118862f3a062c0d9081e102c4864071841608240628ca880c3018407e8071027a2c6a038c229044e2c82030c06100e22d8411a8b1881fb08ac112822d166903a65988b6f046e306a03fc37700fd005e51780168147121403ecc5700fa2d7422080a281cb2b641108ab2817702ec11882191649036606c891280fb315c5ae807d0a22078a071c0ff0151007616c82db02c60fd400e40df98d60eca05cc0b9076d037604d810481b72d8c5e882211801031e1048647018d02e6635808880b7016c05c821d070102e65f18219172d016e60c8bd504422db2010c05b01722e4411a8b1c800f001c09140118022008201cc0db00722a6a06dc32506622a7206cc40d12110336066822d042e2a52066cabd04262aa2019c0330415000e040800280c301845ab40c3818622c415887b081870a9415187ca817f07d4151808481772f4c10f8b2c817308cc33e405b80b62da205bc4bf16f502d65be8c2d04422f6a055c0ab046608645ee40ab970208745a7408981120332019c0c30065008624b802081330d6c1a8409786860ffa042c7bf0f8a044c3ee407f884a04aa027c2a10acd0096012804e80fb147c06e404b8096023a03dc2d502d501c611882331655019e03382a500e101d606d88a90f621a7c458407383a209e40ea407185621eda033c7e105462332032cbeb17e60ca45614033818a00ca02ac00100320ccc4954047965e2db410f8bd4803b00740e140078562001a009c38507960e14009403f8f7601ca009c0130daa02bc04d809d01ce3352013c81100aa009a009c17d00260e1400280e91041004e668838504da32e412a800504c2019c05780b115ea146c04d809d002600fc28680470dae1fbc40088491032209c41882d70a0a13c4152841b096a145c342867f0d0e192c30286650c3e14dc173877f108204bc3c5855f047e01ec032883903ee0e5c064404780ea0f94023881f07a6022c3c0404780e2201c41b850506e2184201fc6df007e0f74023407590561fe441688110a1a1414278861303cd01c627883e50cea079a009c01304a5013e0278199103d00fe415881d109e0a9401f406580fe0214011405585461e0a027c2a505461e3a01fc81d106a01d4423403b816a0b3a01cc32d16e9009e40883e7104d003e01380e50f96102c4734007916222e444988c3001e21a2001c007000500b61f48d20804b0a8415682af0f7900461f48513012e00ea003c03901f500160cd800704d201940028c6919a202a43cb85a5004900160328007000a066c01c81270022099c04f802d006d00460328039000e099c36a808100060f7406c8005031a060466385870ae61504668812700f2066c13482d90516013c1b780a700aa0df401f879701fa008c4ac8175021e041c1f4807103da004403e885504b2220203ecc810132)) (q (ReplayFast.packedGroup 5 0x2c03c8007001e15fc00c800100ba041c64e83a70ac2001400e80550401003e00680ed04ce09b401580090016006c003801300da039c1be804500b206fc6218797023a034c22f846d0ac20c8c012800f000a016c055801506662a62007c00f00c50036133826d005600240058007005a34dc01a812104aa05f40068107002d0036002804702020034012400980121694004800b00260eb407983f3088a0182004c00919e200aa004c02b0016006c02f800700560fcc1f883e907ba002c12a80f104ce0024008401786de009a008c013004e0dbc05780a1000a1fea004c25500f2215c1ee801302fa11140088cc1004a008457a80170011008605380330111004600984450f2e01e442b800d015e31dc57a80a112b2005c0388009007202fc05d400d802611141b780a70066003400280210f1a0814027877d00221fda010c0211032211c3c5814b01b500861f3881b0fee2074008c15f1011003600987970036042c0c981030ac1002e015808d00520044015800b05b2003403486a101f2323c04a8cc7006e15cc0a1856b00a60b32006c02b0052035c00582d901de01b41d683a107e60fc400880cf01a2032c14580070026023c2b9814301fe039c1668cf700ae02bc0b9840300a20dbc1be818d001a0014088802300421e2406282590079008601080cd065202d2011c1150c76152c032400b802200ac36a800300560634008802b0052050c06880d70daa0b1416d80ff00ae01bc0118177015e002c16783ad144a14fc1a284a1074201443d684ed01a6011408683f306de033c67b826f19ba151c065828b000e004c0068005144e2a5c274802e8053004407d83f30056004c047805e802b13a403f40118056023400a81390136027400880d70092039c0ad80408023005409f802b01ee029c050809f0136001c133814502720b1416783f3069601dc01d8c6b08060edc1a08a870ab2112c0084015805602040bf804b01e6099c167802b00e601d40df82c501ae010c026810d0016034401f826f0a7e151c136812101960a2c0038013015e0dbc1a2837d014601f400a80230f2e00a423f804501a6156c2c38031001b0014006403188be01ec017833300ce00142748a9115262a7c0ec814f0ef600c43f7402f88be001403f852f16ee00bc5a1407f9386039203dc54d016e13a45ca8b8b168e00be01780b280eb340c25d83a70f5901ce02580d701a209b40768013015e0df442c808f02fa04b2031c0fd00c602d2025c02d04ce0b14167802b000e012c64b80351016056c04381348097099c16282db0182042405780f10056004c043804b00460df402cc85902fa0162021c2db0589) (ReplayFast.packedGroup 2 0x6022c0004003800233cc65240018002038401582dd00da004c13080f502b2039c0ba8399003d0006015808d0016006c015800900060024005801b0056000428d80af00d603dc036810480030024287800902420034136802b0012)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok17515 : (runProg 6 (evenMask 217) (s17515,get4 s17515 0) p17515).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H3_R1.H3 := by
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
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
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
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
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
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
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
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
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
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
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
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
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
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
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
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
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
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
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
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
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
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [30, 46] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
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
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 43] [30] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6634 := (m.poolC false [39, 43] [30] 1 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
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
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [24, 34, 43] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  intro h24 h26 h72 h76 h84 h88 h90 h100 h102 h106 h110 h116 h118
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u68 := (R u84 (R u76 (R u72 Z184 72) 76) 84)
  have u8 := (R u72 Z353 72)
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u80 := (R u79 (R u76 (R u72 Z789 72) 76) 79)
  have u20 := (R u84 Z970 84)
  have u38 := (R u102 Z1924 102)
  have u42 := (R u106 Z2136 106)
  have u49 := Z2507
  have u113 := Z2508
  have u52 := (R u116 Z2647 116)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s17515 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z5348,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1274,Z6432,Z1274,Z1274⟩,⟨(R Z2343 u110 110),Z7696,(R Z2343 u110 110),(R Z2343 u110 110)⟩,Z3546⟩,⟨⟨(R u102 (R u72 Z277 72) 102),Z5504,(R u102 (R u72 Z277 72) 102),(R u102 (R u72 Z277 72) 102)⟩,⟨Z1494,Z6688,Z1494,Z1494⟩,(R u116 (R u113 Z2624 113) 116),Z3860⟩,⟨⟨(R u15 Z622 15),Z5853,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z6944 u118 118),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,Z3018,Z4356⟩,⟨⟨(R (R u84 (R Z1017 u68 68) 84) u88 88),Z6140,(R (R u84 (R Z1017 u68 68) 84) u88 88),(R (R u84 (R Z1017 u68 68) 84) u88 88)⟩,⟨(R u72 Z2066 72),Z7256,(R u72 Z2066 72),(R u72 Z2066 72)⟩,(R u127 Z3260 127),Z5077⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z5374 u100 100),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u26 Z1297 26),Z6516,(R u26 Z1297 26),(R u26 Z1297 26)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z7739 u118 118),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,Z3620⟩,⟨⟨(R u79 (R u72 Z335 72) 79),Z5661,(R u79 (R u72 Z335 72) 79),(R u79 (R u72 Z335 72) 79)⟩,⟨(R u26 Z1511 26),(R Z6757 u68 68),(R u26 Z1511 26),(R u26 Z1511 26)⟩,(R Z2750 u118 118),Z3886⟩,⟨⟨Z692,(R Z5966 u68 68),Z692,Z692⟩,⟨(R Z1815 u100 100),Z7052,(R Z1815 u100 100),(R Z1815 u100 100)⟩,(R u116 Z3099 116),Z4500⟩,⟨⟨(R u24 Z1079 24),Z6186,(R u24 Z1079 24),(R u24 Z1079 24)⟩,⟨(R u106 Z2166 106),Z7321,(R u106 Z2166 106),(R u106 Z2166 106)⟩,(R u127 Z3294 127),Z5123⟩⟩,⟨⟨⟨(R u65 Z71 65),Z5408,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1366,Z6566,Z1366,Z1366⟩,(R u113 Z2525 113),Z3697⟩,⟨⟨(R u65 Z441 65),Z5741,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1541,(R Z6824 u68 68),Z1541,Z1541⟩,(R u127 Z2850 127),Z4184⟩,⟨⟨(R u79 Z752 79),(R (R Z6024 u68 68) u118 118),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1923,Z7191,Z1923,Z1923⟩,(R u127 Z3163 127),Z4546⟩,⟨⟨Z1095,Z6232,Z1095,Z1095⟩,⟨Z2203,Z7448,Z2203,Z2203⟩,Z3353,(R Z5151 u100 100)⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u20 20),Z5459,(R (R Z165 u12 12) u20 20),(R (R Z165 u12 12) u20 20)⟩,⟨(R u84 (R u76 Z1428 76) 84),Z6628,(R u84 (R u76 Z1428 76) 84),(R u84 (R u76 Z1428 76) 84)⟩,(R u49 Z2546 49),Z3763⟩,⟨⟨(R u79 (R u76 Z544 76) 79),(R Z5779 u100 100),(R u79 (R u76 Z544 76) 79),(R u79 (R u76 Z544 76) 79)⟩,⟨Z1606,(R Z6863 u68 68),Z1606,Z1606⟩,(R u113 Z2947 113),Z4308⟩,⟨⟨(R Z887 u20 20),(R Z6096 u118 118),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z2009,Z7237,Z2009,Z2009⟩,(R (R Z3228 u110 110) u118 118),Z4676⟩,⟨⟨Z1171,Z6298,Z1171,Z1171⟩,⟨Z2248,(R Z7601 u110 110),Z2248,Z2248⟩,Z3463,Z5189⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z5352,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z1283 u90 90),Z6448,(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2351,(R Z7703 u118 118),Z2351,Z2351⟩,Z3578⟩,⟨⟨(R u72 Z287 72),Z5587,(R u72 Z287 72),(R u72 Z287 72)⟩,⟨Z1499,(R Z6712 u118 118),Z1499,Z1499⟩,(R u116 (R u84 Z2688 84) 116),Z3866⟩,⟨⟨(R u79 Z656 79),Z5864,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R (R Z1733 u38 38) u42 42),Z6983,(R (R Z1733 u38 38) u42 42),(R (R Z1733 u38 38) u42 42)⟩,(R u127 Z3050 127),Z4366⟩,⟨⟨Z1046,Z6152,Z1046,Z1046⟩,⟨Z2083,(R Z7263 u118 118),Z2083,Z2083⟩,(R u63 Z3265 63),Z5083⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z5379 u100 100),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u26 Z1301 26),Z6536,(R u26 Z1301 26),(R u26 Z1301 26)⟩,⟨Z2476,(R Z7761 u118 118),Z2476,Z2476⟩,Z3637⟩,⟨⟨(R (R (R u72 (R Z400 u68 68) 72) u80 80) u88 88),(R Z5712 u100 100),(R (R (R u72 (R Z400 u68 68) 72) u80 80) u88 88),(R (R (R u72 (R Z400 u68 68) 72) u80 80) u88 88)⟩,⟨Z1515,(R Z6763 u68 68),Z1515,Z1515⟩,(R Z2777 u38 38),Z4132⟩,⟨⟨(R (R Z719 u80 80) u110 110),(R Z5984 u68 68),(R (R Z719 u80 80) u110 110),(R (R Z719 u80 80) u110 110)⟩,⟨Z1822,Z7107,Z1822,Z1822⟩,(R u116 Z3111 116),Z4512⟩,⟨⟨Z1083,Z6196,Z1083,Z1083⟩,⟨(R u106 Z2176 106),Z7354,(R u106 Z2176 106),(R u106 Z2176 106)⟩,(R u127 Z3298 127),Z5134⟩⟩,⟨⟨⟨(R u1 Z92 1),Z5414,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1381,Z6580,Z1381,Z1381⟩,(R u113 Z2529 113),Z3719⟩,⟨⟨Z455,Z5747,Z455,Z455⟩,⟨(R Z1549 u90 90),(R Z6829 u68 68),(R Z1549 u90 90),(R Z1549 u90 90)⟩,(R u24 Z2874 24),Z4262⟩,⟨⟨(R (R u79 Z757 79) u80 80),Z6034,(R (R u79 Z757 79) u80 80),(R (R u79 Z757 79) u80 80)⟩,⟨(R u102 Z1963 102),(R Z7200 u118 118),(R u102 Z1963 102),(R u102 Z1963 102)⟩,Z3184,(R Z4560 u100 100)⟩,⟨⟨Z1110,Z6246,Z1110,Z1110⟩,⟨Z2212,(R Z7488 u118 118),Z2212,Z2212⟩,Z3372,(R Z5155 u100 100)⟩⟩,⟨⟨⟨(R u1 Z207 1),Z5463,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R u84 Z1438 84),(R Z6648 u118 118),(R u84 Z1438 84),(R u84 Z1438 84)⟩,(R u49 Z2550 49),Z3773⟩,⟨⟨(R u79 Z556 79),(R Z5783 u100 100),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R (R Z1653 u80 80) u88 88),(R (R (R Z6879 u68 68) u110 110) u118 118),(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,(R u113 Z2956 113),Z4322⟩,⟨⟨Z936,Z6104,Z936,Z936⟩,⟨Z2027,Z7241,Z2027,Z2027⟩,(R u63 Z3247 63),Z4692⟩,⟨⟨(R Z1180 u88 88),Z6316,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R u106 (R u76 Z2272 76) 106),Z7647,(R u106 (R u76 Z2272 76) 106),(R u106 (R u76 Z2272 76) 106)⟩,Z3489,Z5315⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z5363 u100 100),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u26 Z1289 26),Z6460,(R u26 Z1289 26),(R u26 Z1289 26)⟩,⟨(R (R Z2373 u38 38) u42 42),Z7713,(R (R Z2373 u38 38) u42 42),(R (R Z2373 u38 38) u42 42)⟩,Z3595⟩,⟨⟨(R u102 Z293 102),Z5605,(R u102 Z293 102),(R u102 Z293 102)⟩,⟨Z1503,(R Z6748 u68 68),Z1503,Z1503⟩,(R u49 Z2706 49),Z3875⟩,⟨⟨Z671,Z5870,Z671,Z671⟩,⟨(R (R Z1737 u38 38) u42 42),Z6996,(R (R Z1737 u38 38) u42 42),(R (R Z1737 u38 38) u42 42)⟩,(R u127 Z3063 127),Z4456⟩,⟨⟨Z1070,Z6166,Z1070,Z1070⟩,⟨(R u106 Z2112 106),Z7277,(R u106 Z2112 106),(R u106 Z2112 106)⟩,(R u63 Z3269 63),Z5089⟩⟩,⟨⟨⟨(R u1 Z42 1),Z5393,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u26 Z1305 26),Z6544,(R u26 Z1305 26),(R u26 Z1305 26)⟩,⟨(R (R Z2502 u80 80) u110 110),Z7771,(R (R Z2502 u80 80) u110 110),(R (R Z2502 u80 80) u110 110)⟩,Z3644⟩,⟨⟨(R (R (R u72 (R Z405 u68 68) 72) u80 80) u88 88),(R Z5716 u100 100),(R (R (R u72 (R Z405 u68 68) 72) u80 80) u88 88),(R (R (R u72 (R Z405 u68 68) 72) u80 80) u88 88)⟩,⟨(R u26 Z1519 26),(R (R Z6791 u68 68) u118 118),(R u26 Z1519 26),(R u26 Z1519 26)⟩,(R u63 Z2814 63),Z4146⟩,⟨⟨(R u15 Z731 15),(R Z5992 u68 68),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1831,(R Z7124 u110 110),Z1831,Z1831⟩,(R u116 Z3117 116),Z4524⟩,⟨⟨(R u24 Z1087 24),Z6212,(R u24 Z1087 24),(R u24 Z1087 24)⟩,⟨(R (R u106 Z2183 106) u110 110),Z7361,(R (R u106 Z2183 106) u110 110),(R (R u106 Z2183 106) u110 110)⟩,Z3317,(R Z5138 u100 100)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z5431,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1392,(R Z6596 u118 118),Z1392,Z1392⟩,(R u113 Z2533 113),Z3741⟩,⟨⟨(R u106 (R u76 Z489 76) 106),Z5751,(R u106 (R u76 Z489 76) 106),(R u106 (R u76 Z489 76) 106)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R Z6837 u68 68) u118 118),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,(R u116 Z2902 116),(R Z4274 u100 100)⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z6050,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R (R (R u102 Z1975 102) u110 110) u118 118),Z7222,(R (R (R u102 Z1975 102) u110 110) u118 118),(R (R (R u102 Z1975 102) u110 110) u118 118)⟩,Z3197,(R Z4580 u100 100)⟩,⟨⟨(R (R Z1125 u88 88) u118 118),Z6260,(R (R Z1125 u88 88) u118 118),(R (R Z1125 u88 88) u118 118)⟩,⟨Z2224,Z7578,Z2224,Z2224⟩,Z3417,Z5178⟩⟩,⟨⟨⟨(R u65 Z226 65),(R Z5471 u100 100),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1452,(R Z6668 u118 118),Z1452,Z1452⟩,(R u116 (R u113 Z2571 113) 116),Z3817⟩,⟨⟨(R u76 Z601 76),(R Z5787 u100 100),(R u76 Z601 76),(R u76 Z601 76)⟩,⟨(R (R Z1657 u80 80) u88 88),Z6902,(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,(R u26 Z2978 26),(R Z4330 u100 100)⟩,⟨⟨(R u84 Z948 84),Z6112,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z2035,(R Z7246 u118 118),Z2035,Z2035⟩,(R u127 Z3251 127),Z4712⟩,⟨⟨(R u24 Z1197 24),(R Z6344 u118 118),(R u24 Z1197 24),(R u24 Z1197 24)⟩,⟨(R u106 (R u76 Z2281 76) 106),Z7655,(R u106 (R u76 Z2281 76) 106),(R u106 (R u76 Z2281 76) 106)⟩,Z3498,Z5324⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z5369,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u26 Z1293 26),Z6492,(R u26 Z1293 26),(R u26 Z1293 26)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z7726,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,Z3615⟩,⟨⟨(R u15 Z320 15),Z5647,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R u26 Z1507 26),(R Z6753 u68 68),(R u26 Z1507 26),(R u26 Z1507 26)⟩,(R u113 Z2739 113),Z3881⟩,⟨⟨Z688,(R Z5956 u68 68),Z688,Z688⟩,⟨Z1789,Z7041,Z1789,Z1789⟩,Z3094,Z4472⟩,⟨⟨Z1075,Z6174,Z1075,Z1075⟩,⟨Z2125,(R (R Z7288 u110 110) u118 118),Z2125,Z2125⟩,(R u63 Z3274 63),Z5099⟩⟩,⟨⟨⟨(R u65 Z66 65),Z5404,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1341,(R Z6554 u110 110),Z1341,Z1341⟩,⟨(R u49 Z2509 49),(R Z7793 u110 110),(R u49 Z2509 49),(R u49 Z2509 49)⟩,Z3680⟩,⟨⟨(R u1 Z426 1),Z5731,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1530,(R (R Z6814 u68 68) u110 110),Z1530,Z1530⟩,(R u127 Z2837 127),Z4168⟩,⟨⟨(R u79 Z748 79),(R Z6008 u68 68),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R Z1844 u52 52),Z7157,(R Z1844 u52 52),(R Z1844 u52 52)⟩,(R u63 Z3128 63),Z4538⟩,⟨⟨(R u24 Z1091 24),(R Z6220 u110 110),(R u24 Z1091 24),(R u24 Z1091 24)⟩,⟨(R (R u106 Z2188 106) u110 110),(R Z7432 u118 118),(R (R u106 Z2188 106) u110 110),(R (R u106 Z2188 106) u110 110)⟩,Z3324,Z5145⟩⟩,⟨⟨⟨(R Z139 u68 68),Z5448,(R Z139 u68 68),(R Z139 u68 68)⟩,⟨(R u26 Z1398 26),Z6610,(R u26 Z1398 26),(R u26 Z1398 26)⟩,(R u113 Z2537 113),Z3759⟩,⟨⟨Z512,(R Z5766 u100 100),Z512,Z512⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z6847 u68 68),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,(R u49 Z2921 49),Z4300⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z6072,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1989,Z7228,Z1989,Z1989⟩,Z3216,Z4632⟩,⟨⟨(R u24 Z1130 24),(R Z6280 u110 110),(R u24 Z1130 24),(R u24 Z1130 24)⟩,⟨Z2240,Z7592,Z2240,Z2240⟩,Z3452,Z5185⟩⟩,⟨⟨⟨Z247,Z5487,Z247,Z247⟩,⟨Z1478,(R Z6676 u110 110),Z1478,Z1478⟩,(R u49 Z2610 49),Z3842⟩,⟨⟨(R (R u76 (R Z616 u68 68) 76) u80 80),Z5832,(R (R u76 (R Z616 u68 68) 76) u80 80),(R (R u76 (R Z616 u68 68) 76) u80 80)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z6915 u118 118),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,(R u106 Z3003 106),Z4348⟩,⟨⟨Z969,Z6126,Z969,Z969⟩,⟨(R u102 Z2058 102),Z7250,(R u102 Z2058 102),(R u102 Z2058 102)⟩,(R u127 Z3255 127),Z4732⟩,⟨⟨(R u26 Z1236 26),Z6412,(R u26 Z1236 26),(R u26 Z1236 26)⟩,⟨Z2312,Z7688,Z2312,Z2312⟩,Z3517,(R Z5342 u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z5349,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1277,(R Z6436 u110 110),Z1277,Z1277⟩,⟨(R Z2344 u110 110),Z7698,(R Z2344 u110 110),(R Z2344 u110 110)⟩,Z3547⟩,⟨⟨(R u102 Z282 102),Z5505,(R u102 Z282 102),(R u102 Z282 102)⟩,⟨Z1495,(R (R Z6696 u110 110) u118 118),Z1495,Z1495⟩,(R u113 Z2632 113),Z3861⟩,⟨⟨(R u15 Z634 15),Z5856,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6971,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,(R u63 Z3024 63),Z4358⟩,⟨⟨Z1023,Z6144,Z1023,Z1023⟩,⟨(R u102 (R u72 Z2071 72) 102),Z7258,(R u102 (R u72 Z2071 72) 102),(R u102 (R u72 Z2071 72) 102)⟩,(R u127 Z3261 127),(R Z5078 u100 100)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z5376 u100 100),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u26 Z1298 26),(R Z6526 u118 118),(R u26 Z1298 26),(R u26 Z1298 26)⟩,⟨(R u127 (R u79 Z2447 79) 127),Z7743,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,Z3632⟩,⟨⟨(R u79 Z343 79),Z5662,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R u26 Z1512 26),(R Z6759 u68 68),(R u26 Z1512 26),(R u26 Z1512 26)⟩,Z2768,Z4126⟩,⟨⟨Z694,(R Z5968 u68 68),Z694,Z694⟩,⟨Z1817,Z7096,Z1817,Z1817⟩,(R u116 Z3105 116),Z4502⟩,⟨⟨(R u24 Z1080 24),Z6188,(R u24 Z1080 24),(R u24 Z1080 24)⟩,⟨(R u106 Z2170 106),(R Z7351 u118 118),(R u106 Z2170 106),(R u106 Z2170 106)⟩,(R u127 Z3295 127),Z5124⟩⟩,⟨⟨⟨(R Z87 u68 68),Z5411,(R Z87 u68 68),(R Z87 u68 68)⟩,⟨Z1369,Z6568,Z1369,Z1369⟩,(R u113 Z2526 113),Z3703⟩,⟨⟨(R u65 Z446 65),Z5742,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1542,(R (R Z6825 u68 68) u110 110),Z1542,Z1542⟩,(R u127 Z2852 127),Z4186⟩,⟨⟨(R u79 Z753 79),(R Z6026 u68 68),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u102 Z1951 102),Z7192,(R u102 Z1951 102),(R u102 Z1951 102)⟩,(R u127 Z3165 127),Z4548⟩,⟨⟨Z1096,Z6234,Z1096,Z1096⟩,⟨Z2204,Z7456,Z2204,Z2204⟩,Z3355,(R Z5152 u100 100)⟩⟩,⟨⟨⟨(R (R (R Z167 u8 8) u12 12) u20 20),Z5460,(R (R (R Z167 u8 8) u12 12) u20 20),(R (R (R Z167 u8 8) u12 12) u20 20)⟩,⟨(R u84 Z1429 84),Z6634,(R u84 Z1429 84),(R u84 Z1429 84)⟩,(R u49 Z2547 49),Z3764⟩,⟨⟨(R u79 (R u76 Z545 76) 79),(R Z5780 u100 100),(R u79 (R u76 Z545 76) 79),(R u79 (R u76 Z545 76) 79)⟩,⟨(R u24 Z1617 24),(R Z6869 u68 68),(R u24 Z1617 24),(R u24 Z1617 24)⟩,(R u113 Z2952 113),Z4310⟩,⟨⟨(R u84 Z903 84),Z6098,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z2010,Z7238,Z2010,Z2010⟩,(R (R Z3229 u110 110) u118 118),Z4680⟩,⟨⟨(R Z1176 u88 88),Z6300,(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2250,Z7626,Z2250,Z2250⟩,Z3465,Z5191⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z5359,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z1285 u90 90),Z6450,(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2352,Z7707,Z2352,Z2352⟩,Z3579⟩,⟨⟨(R u102 (R u72 Z288 72) 102),(R Z5598 u100 100),(R u102 (R u72 Z288 72) 102),(R u102 (R u72 Z288 72) 102)⟩,⟨Z1500,(R Z6720 u68 68),Z1500,Z1500⟩,(R u116 (R u84 Z2691 84) 116),Z3868⟩,⟨⟨(R u79 Z658 79),Z5867,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R (R Z1734 u38 38) u42 42),Z6985,(R (R Z1734 u38 38) u42 42),(R (R Z1734 u38 38) u42 42)⟩,(R u127 Z3051 127),Z4428⟩,⟨⟨Z1048,(R Z6156 u110 110),Z1048,Z1048⟩,⟨(R Z2105 u42 42),Z7267,(R Z2105 u42 42),(R Z2105 u42 42)⟩,(R u63 Z3266 63),Z5084⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z5380 u100 100),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u26 Z1302 26),Z6538,(R u26 Z1302 26),(R u26 Z1302 26)⟩,⟨Z2477,Z7762,Z2477,Z2477⟩,Z3639⟩,⟨⟨(R (R u72 (R Z401 u68 68) 72) u80 80),(R Z5713 u100 100),(R (R u72 (R Z401 u68 68) 72) u80 80),(R (R u72 (R Z401 u68 68) 72) u80 80)⟩,⟨Z1516,(R Z6774 u68 68),Z1516,Z1516⟩,(R Z2778 u38 38),Z4140⟩,⟨⟨(R (R Z720 u80 80) u110 110),(R Z5986 u68 68),(R (R Z720 u80 80) u110 110),(R (R Z720 u80 80) u110 110)⟩,⟨Z1823,Z7117,Z1823,Z1823⟩,(R u116 Z3112 116),(R Z4514 u100 100)⟩,⟨⟨Z1084,Z6198,Z1084,Z1084⟩,⟨(R u106 Z2177 106),Z7357,(R u106 Z2177 106),(R u106 Z2177 106)⟩,(R u127 Z3299 127),Z5135⟩⟩,⟨⟨⟨(R u1 Z101 1),Z5415,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1388,Z6582,Z1388,Z1388⟩,(R u113 Z2530 113),Z3722⟩,⟨⟨Z459,Z5748,Z459,Z459⟩,⟨Z1550,(R Z6830 u68 68),Z1550,Z1550⟩,(R u24 Z2875 24),Z4266⟩,⟨⟨(R u15 Z761 15),Z6036,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R (R (R u102 Z1971 102) u110 110) u118 118),Z7215,(R (R (R u102 Z1971 102) u110 110) u118 118),(R (R (R u102 Z1971 102) u110 110) u118 118)⟩,Z3194,(R Z4568 u100 100)⟩,⟨⟨Z1119,Z6250,Z1119,Z1119⟩,⟨Z2214,Z7567,Z2214,Z2214⟩,Z3375,(R Z5156 u100 100)⟩⟩,⟨⟨⟨(R u1 Z213 1),(R Z5465 u100 100),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u76 Z1439 76),Z6652,(R u76 Z1439 76),(R u76 Z1439 76)⟩,(R u49 Z2551 49),Z3810⟩,⟨⟨(R u79 Z557 79),(R Z5784 u100 100),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R Z1654 u88 88),(R (R Z6880 u68 68) u110 110),(R Z1654 u88 88),(R Z1654 u88 88)⟩,(R u113 Z2958 113),Z4324⟩,⟨⟨(R Z938 u20 20),Z6106,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z2028,Z7242,Z2028,Z2028⟩,(R u127 Z3248 127),Z4696⟩,⟨⟨(R u24 Z1184 24),Z6330,(R u24 Z1184 24),(R u24 Z1184 24)⟩,⟨(R u76 Z2275 76),(R Z7648 u110 110),(R u76 Z2275 76),(R u76 Z2275 76)⟩,Z3491,Z5316⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z5365,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u26 Z1290 26),Z6474,(R u26 Z1290 26),(R u26 Z1290 26)⟩,⟨Z2401,(R Z7716 u118 118),Z2401,Z2401⟩,Z3596⟩,⟨⟨Z300,Z5607,Z300,Z300⟩,⟨Z1504,(R Z6749 u68 68),Z1504,Z1504⟩,(R u49 Z2707 49),Z3878⟩,⟨⟨Z678,Z5871,Z678,Z678⟩,⟨Z1770,Z7004,Z1770,Z1770⟩,Z3068,Z4464⟩,⟨⟨Z1071,Z6168,Z1071,Z1071⟩,⟨(R u106 Z2116 106),(R Z7281 u118 118),(R u106 Z2116 106),(R u106 Z2116 106)⟩,(R u63 Z3270 63),Z5091⟩⟩,⟨⟨⟨(R u1 Z43 1),Z5394,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u26 Z1306 26),Z6546,(R u26 Z1306 26),(R u26 Z1306 26)⟩,⟨(R (R Z2503 u80 80) u110 110),(R Z7787 u110 110),(R (R Z2503 u80 80) u110 110),(R (R Z2503 u80 80) u110 110)⟩,Z3654⟩,⟨⟨Z406,Z5728,Z406,Z406⟩,⟨Z1520,(R Z6808 u68 68),Z1520,Z1520⟩,(R u63 Z2815 63),Z4148⟩,⟨⟨(R u15 Z735 15),(R Z5996 u68 68),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1833,(R Z7126 u118 118),Z1833,Z1833⟩,Z3120,Z4530⟩,⟨⟨(R u24 Z1088 24),Z6214,(R u24 Z1088 24),(R u24 Z1088 24)⟩,⟨(R (R u106 Z2184 106) u110 110),Z7365,(R (R u106 Z2184 106) u110 110),(R (R u106 Z2184 106) u110 110)⟩,Z3318,Z5140⟩⟩,⟨⟨⟨(R u65 Z128 65),Z5432,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1393,Z6598,Z1393,Z1393⟩,(R u113 Z2534 113),Z3746⟩,⟨⟨(R u76 Z496 76),Z5752,(R u76 Z496 76),(R u76 Z496 76)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z6843 u68 68),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,(R (R Z2909 u88 88) u118 118),(R Z4276 u100 100)⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z6054,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R (R (R u102 Z1976 102) u110 110) u118 118),(R Z7225 u118 118),(R (R (R u102 Z1976 102) u110 110) u118 118),(R (R (R u102 Z1976 102) u110 110) u118 118)⟩,Z3200,(R Z4584 u100 100)⟩,⟨⟨(R (R Z1126 u88 88) u118 118),Z6274,(R (R Z1126 u88 88) u118 118),(R (R Z1126 u88 88) u118 118)⟩,⟨Z2236,Z7581,Z2236,Z2236⟩,Z3418,Z5180⟩⟩,⟨⟨⟨(R u65 Z232 65),(R Z5472 u100 100),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1465,Z6670,Z1465,Z1465⟩,(R u113 Z2576 113),Z3823⟩,⟨⟨(R u76 Z607 76),Z5827,(R u76 Z607 76),(R u76 Z607 76)⟩,⟨Z1659,Z6906,Z1659,Z1659⟩,(R Z2986 u42 42),(R Z4332 u100 100)⟩,⟨⟨(R u84 Z949 84),Z6118,(R u84 Z949 84),(R u84 Z949 84)⟩,⟨Z2036,Z7247,Z2036,Z2036⟩,(R u127 Z3252 127),Z4716⟩,⟨⟨(R u24 (R (R Z1203 u8 8) u20 20) 24),Z6348,(R u24 (R (R Z1203 u8 8) u20 20) 24),(R u24 (R (R Z1203 u8 8) u20 20) 24)⟩,⟨(R u106 (R u76 Z2284 76) 106),(R Z7656 u110 110),(R u106 (R u76 Z2284 76) 106),(R u106 (R u76 Z2284 76) 106)⟩,Z3500,Z5325⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z5370,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u26 Z1294 26),Z6494,(R u26 Z1294 26),(R u26 Z1294 26)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z7729 u110 110),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,Z3616⟩,⟨⟨(R u79 (R u72 Z328 72) 79),Z5649,(R u79 (R u72 Z328 72) 79),(R u79 (R u72 Z328 72) 79)⟩,⟨Z1508,(R Z6754 u68 68),Z1508,Z1508⟩,(R u113 Z2743 113),Z3882⟩,⟨⟨Z689,(R Z5960 u68 68),Z689,Z689⟩,⟨(R Z1812 u100 100),Z7042,(R Z1812 u100 100),(R Z1812 u100 100)⟩,(R Z3095 u52 52),(R Z4476 u100 100)⟩,⟨⟨Z1076,Z6176,Z1076,Z1076⟩,⟨Z2135,(R Z7289 u110 110),Z2135,Z2135⟩,(R u127 Z3291 127),Z5100⟩⟩,⟨⟨⟨(R u65 Z67 65),Z5405,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1343,(R Z6556 u110 110),Z1343,Z1343⟩,(R u49 Z2510 49),Z3683⟩,⟨⟨(R u65 Z434 65),Z5738,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1534,(R (R Z6816 u68 68) u118 118),Z1534,Z1534⟩,(R u127 Z2840 127),Z4172⟩,⟨⟨(R u79 Z749 79),(R Z6010 u68 68),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1871,Z7177,Z1871,Z1871⟩,(R u63 Z3140 63),Z4540⟩,⟨⟨(R u24 Z1092 24),(R Z6226 u118 118),(R u24 Z1092 24),(R u24 Z1092 24)⟩,⟨Z2189,Z7437,Z2189,Z2189⟩,Z3325,Z5146⟩⟩,⟨⟨⟨(R (R (R Z162 u8 8) u12 12) u20 20),Z5450,(R (R (R Z162 u8 8) u12 12) u20 20),(R (R (R Z162 u8 8) u12 12) u20 20)⟩,⟨Z1401,Z6612,Z1401,Z1401⟩,(R u113 Z2538 113),Z3760⟩,⟨⟨(R u15 Z531 15),(R Z5774 u100 100),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z6851 u68 68),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,(R u49 Z2932 49),Z4302⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z6080,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1990,Z7229,Z1990,Z1990⟩,(R (R Z3224 u110 110) u118 118),Z4636⟩,⟨⟨(R u24 Z1133 24),(R Z6286 u118 118),(R u24 Z1133 24),(R u24 Z1133 24)⟩,⟨Z2241,(R Z7593 u110 110),Z2241,Z2241⟩,Z3456,Z5186⟩⟩,⟨⟨⟨(R (R Z270 u8 8) u38 38),Z5495,(R (R Z270 u8 8) u38 38),(R (R Z270 u8 8) u38 38)⟩,⟨Z1479,(R Z6682 u118 118),Z1479,Z1479⟩,(R u116 (R u113 Z2621 113) 116),Z3845⟩,⟨⟨(R (R u76 (R Z617 u68 68) 76) u80 80),Z5833,(R (R u76 (R Z617 u68 68) 76) u80 80),(R (R u76 (R Z617 u68 68) 76) u80 80)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6921,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,(R u106 Z3005 106),Z4350⟩,⟨⟨(R u116 (R u84 Z1000 84) 116),Z6130,(R u116 (R u84 Z1000 84) 116),(R u116 (R u84 Z1000 84) 116)⟩,⟨(R u102 Z2059 102),Z7252,(R u102 Z2059 102),(R u102 Z2059 102)⟩,(R u127 Z3256 127),Z5073⟩,⟨⟨(R u26 Z1241 26),Z6416,(R u26 Z1241 26),(R u26 Z1241 26)⟩,⟨Z2318,Z7690,Z2318,Z2318⟩,Z3519,Z5344⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z5350,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1280,(R Z6442 u118 118),Z1280,Z1280⟩,⟨(R Z2345 u110 110),Z7700,(R Z2345 u110 110),(R Z2345 u110 110)⟩,Z3572⟩,⟨⟨(R u72 Z284 72),Z5506,(R u72 Z284 72),(R u72 Z284 72)⟩,⟨Z1496,(R Z6700 u110 110),Z1496,Z1496⟩,(R u113 Z2636 113),Z3863⟩,⟨⟨(R u79 Z647 79),Z5857,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1712,(R Z6980 u118 118),Z1712,Z1712⟩,(R u63 Z3025 63),Z4362⟩,⟨⟨Z1025,Z6148,Z1025,Z1025⟩,⟨(R u102 (R u72 Z2072 72) 102),Z7260,(R u102 (R u72 Z2072 72) 102),(R u102 (R u72 Z2072 72) 102)⟩,(R u127 Z3263 127),Z5080⟩⟩,⟨⟨⟨Z35,(R Z5377 u100 100),Z35,Z35⟩,⟨(R u26 Z1299 26),Z6530,(R u26 Z1299 26),(R u26 Z1299 26)⟩,⟨Z2454,Z7748,Z2454,Z2454⟩,Z3633⟩,⟨⟨(R u79 Z346 79),(R Z5709 u100 100),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R u26 Z1513 26),(R (R Z6760 u68 68) u110 110),(R u26 Z1513 26),(R u26 Z1513 26)⟩,(R Z2774 u38 38),Z4128⟩,⟨⟨Z695,(R Z5972 u68 68),Z695,Z695⟩,⟨Z1819,Z7100,Z1819,Z1819⟩,(R u116 Z3106 116),Z4508⟩,⟨⟨Z1081,Z6190,Z1081,Z1081⟩,⟨(R u106 Z2171 106),Z7352,(R u106 Z2171 106),(R u106 Z2171 106)⟩,(R u127 Z3296 127),Z5126⟩⟩,⟨⟨⟨Z88,Z5412,Z88,Z88⟩,⟨Z1370,Z6572,Z1370,Z1370⟩,(R u113 Z2527 113),Z3704⟩,⟨⟨(R u65 Z449 65),Z5744,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R Z1547 u90 90),(R (R Z6827 u68 68) u118 118),(R Z1547 u90 90),(R Z1547 u90 90)⟩,Z2855,Z4188⟩,⟨⟨(R u79 Z754 79),(R Z6028 u68 68),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u102 Z1954 102),Z7195,(R u102 Z1954 102),(R u102 Z1954 102)⟩,(R u127 Z3166 127),Z4550⟩,⟨⟨Z1107,Z6242,Z1107,Z1107⟩,⟨Z2205,(R Z7472 u118 118),Z2205,Z2205⟩,Z3357,(R Z5153 u100 100)⟩⟩,⟨⟨⟨(R u1 Z200 1),Z5461,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u76 Z1430 76),Z6636,(R u76 Z1430 76),(R u76 Z1430 76)⟩,(R u49 Z2548 49),Z3765⟩,⟨⟨(R u79 Z551 79),(R Z5781 u100 100),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u24 Z1620 24),(R (R Z6876 u68 68) u118 118),(R u24 Z1620 24),(R u24 Z1620 24)⟩,(R u113 Z2953 113),Z4318⟩,⟨⟨(R Z915 u90 90),Z6100,(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z2024,Z7239,Z2024,Z2024⟩,(R u63 Z3233 63),Z4684⟩,⟨⟨(R Z1177 u88 88),Z6302,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2259,(R Z7641 u118 118),Z2259,Z2259⟩,Z3467,Z5192⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z5361,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1286 u90 90),Z6454,(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2358,(R Z7708 u110 110),Z2358,Z2358⟩,Z3589⟩,⟨⟨(R u102 (R u72 Z289 72) 102),Z5602,(R u102 (R u72 Z289 72) 102),(R u102 (R u72 Z289 72) 102)⟩,⟨(R u26 Z1501 26),(R Z6726 u68 68),(R u26 Z1501 26),(R u26 Z1501 26)⟩,(R u116 (R Z2694 u100 100) 116),Z3873⟩,⟨⟨(R u79 Z660 79),Z5868,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R Z1735 u38 38),Z6987,(R Z1735 u38 38),(R Z1735 u38 38)⟩,(R u127 Z3056 127),Z4440⟩,⟨⟨Z1051,(R Z6162 u118 118),Z1051,Z1051⟩,⟨(R Z2108 u42 42),(R Z7270 u118 118),(R Z2108 u42 42),(R Z2108 u42 42)⟩,(R u63 Z3267 63),Z5086⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z5381 u100 100),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u26 Z1303 26),Z6540,(R u26 Z1303 26),(R u26 Z1303 26)⟩,⟨Z2478,(R Z7765 u110 110),Z2478,Z2478⟩,Z3641⟩,⟨⟨(R (R (R u72 Z403 72) u80 80) u88 88),(R Z5714 u100 100),(R (R (R u72 Z403 72) u80 80) u88 88),(R (R (R u72 Z403 72) u80 80) u88 88)⟩,⟨(R u26 Z1517 26),(R (R Z6777 u68 68) u118 118),(R u26 Z1517 26),(R u26 Z1517 26)⟩,(R Z2779 u38 38),Z4142⟩,⟨⟨(R (R Z721 u80 80) u110 110),(R Z5988 u68 68),(R (R Z721 u80 80) u110 110),(R (R Z721 u80 80) u110 110)⟩,⟨Z1825,Z7121,Z1825,Z1825⟩,(R u116 Z3114 116),(R Z4516 u100 100)⟩,⟨⟨Z1085,Z6200,Z1085,Z1085⟩,⟨(R u106 Z2178 106),(R Z7358 u110 110),(R u106 Z2178 106),(R u106 Z2178 106)⟩,(R u127 Z3300 127),Z5136⟩⟩,⟨⟨⟨(R u1 Z104 1),Z5416,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1389,Z6584,Z1389,Z1389⟩,(R u113 Z2531 113),Z3733⟩,⟨⟨(R (R Z481 u12 12) u42 42),Z5749,(R (R Z481 u12 12) u42 42),(R (R Z481 u12 12) u42 42)⟩,⟨(R Z1551 u90 90),(R Z6832 u68 68),(R Z1551 u90 90),(R Z1551 u90 90)⟩,(R Z2880 u52 52),Z4270⟩,⟨⟨(R u15 Z762 15),Z6038,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R (R u102 Z1973 102) u118 118),Z7216,(R (R u102 Z1973 102) u118 118),(R (R u102 Z1973 102) u118 118)⟩,Z3195,(R Z4572 u100 100)⟩,⟨⟨(R Z1123 u88 88),Z6254,(R Z1123 u88 88),(R Z1123 u88 88)⟩,⟨Z2217,(R Z7576 u118 118),Z2217,Z2217⟩,Z3378,Z5168⟩⟩,⟨⟨⟨(R u65 Z221 65),(R Z5469 u100 100),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u84 (R u76 Z1440 76) 84),Z6656,(R u84 (R u76 Z1440 76) 84),(R u84 (R u76 Z1440 76) 84)⟩,(R u116 (R u113 Z2569 113) 116),Z3813⟩,⟨⟨(R u76 Z594 76),(R Z5785 u100 100),(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R Z1655 u80 80),(R (R Z6883 u68 68) u118 118),(R Z1655 u80 80),(R Z1655 u80 80)⟩,Z2961,Z4326⟩,⟨⟨(R Z940 u20 20),Z6108,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z2029,Z7243,Z2029,Z2029⟩,(R u127 Z3249 127),Z4704⟩,⟨⟨(R u24 Z1186 24),Z6332,(R u24 Z1186 24),(R u24 Z1186 24)⟩,⟨(R u76 Z2278 76),(R Z7650 u118 118),(R u76 Z2278 76),(R u76 Z2278 76)⟩,Z3495,(R Z5317 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z5367,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u26 Z1291 26),Z6476,(R u26 Z1291 26),(R u26 Z1291 26)⟩,⟨(R u63 (R u15 Z2411 15) 63),Z7717,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,Z3613⟩,⟨⟨(R u15 Z315 15),Z5639,(R u15 Z315 15),(R u15 Z315 15)⟩,⟨(R u26 Z1505 26),(R Z6751 u68 68),(R u26 Z1505 26),(R u26 Z1505 26)⟩,(R u49 Z2719 49),Z3879⟩,⟨⟨Z681,(R Z5874 u68 68),Z681,Z681⟩,⟨Z1783,(R Z7029 u118 118),Z1783,Z1783⟩,(R Z3092 u52 52),Z4468⟩,⟨⟨Z1072,Z6170,Z1072,Z1072⟩,⟨(R u106 Z2119 106),(R Z7285 u118 118),(R u106 Z2119 106),(R u106 Z2119 106)⟩,(R u63 Z3271 63),(R Z5092 u100 100)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z5395,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u26 Z1307 26),Z6548,(R u26 Z1307 26),(R u26 Z1307 26)⟩,⟨(R (R Z2504 u80 80) u110 110),(R Z7789 u118 118),(R (R Z2504 u80 80) u110 110),(R (R Z2504 u80 80) u110 110)⟩,Z3656⟩,⟨⟨(R u1 Z414 1),Z5729,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1528,(R Z6809 u68 68),Z1528,Z1528⟩,(R u63 Z2826 63),(R Z4152 u100 100)⟩,⟨⟨(R u15 Z741 15),(R Z6000 u68 68),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1836,Z7127,Z1836,Z1836⟩,Z3124,Z4532⟩,⟨⟨(R u24 Z1089 24),Z6216,(R u24 Z1089 24),(R u24 Z1089 24)⟩,⟨(R u106 Z2186 106),Z7411,(R u106 Z2186 106),(R u106 Z2186 106)⟩,Z3319,Z5142⟩⟩,⟨⟨⟨(R u65 Z129 65),Z5439,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1394,Z6600,Z1394,Z1394⟩,(R u113 Z2535 113),Z3756⟩,⟨⟨(R u106 (R u76 Z498 76) 106),(R Z5763 u100 100),(R u106 (R u76 Z498 76) 106),(R u106 (R u76 Z498 76) 106)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z6844 u68 68) u110 110),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,Z2912,Z4292⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z6062,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1978,Z7226,Z1978,Z1978⟩,Z3201,(R Z4588 u100 100)⟩,⟨⟨(R (R Z1128 u88 88) u118 118),Z6276,(R (R Z1128 u88 88) u118 118),(R (R Z1128 u88 88) u118 118)⟩,⟨Z2237,Z7583,Z2237,Z2237⟩,Z3420,Z5182⟩⟩,⟨⟨⟨(R u65 Z237 65),Z5485,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1470,Z6672,Z1470,Z1470⟩,(R u113 Z2577 113),Z3829⟩,⟨⟨(R (R u76 (R Z612 u68 68) 76) u80 80),Z5829,(R (R u76 (R Z612 u68 68) 76) u80 80),(R (R u76 (R Z612 u68 68) 76) u80 80)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6910,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,(R u106 Z2994 106),Z4338⟩,⟨⟨(R u84 Z951 84),Z6120,(R u84 Z951 84),(R u84 Z951 84)⟩,⟨Z2038,Z7248,Z2038,Z2038⟩,(R u127 Z3253 127),Z4720⟩,⟨⟨(R u24 (R (R Z1205 u8 8) u20 20) 24),Z6406,(R u24 (R (R Z1205 u8 8) u20 20) 24),(R u24 (R (R Z1205 u8 8) u20 20) 24)⟩,⟨(R u76 Z2287 76),(R Z7658 u118 118),(R u76 Z2287 76),(R u76 Z2287 76)⟩,Z3501,Z5326⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z5371,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u26 Z1295 26),Z6500,(R u26 Z1295 26),(R u26 Z1295 26)⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z7732 u118 118),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,Z3618⟩,⟨⟨(R u79 (R u72 Z331 72) 79),Z5659,(R u79 (R u72 Z331 72) 79),(R u79 (R u72 Z331 72) 79)⟩,⟨Z1509,(R Z6755 u68 68),Z1509,Z1509⟩,(R u113 Z2744 113),Z3883⟩,⟨⟨Z690,(R Z5962 u68 68),Z690,Z690⟩,⟨(R Z1813 u100 100),Z7046,(R Z1813 u100 100),(R Z1813 u100 100)⟩,(R Z3096 u52 52),Z4484⟩,⟨⟨(R u24 Z1077 24),Z6182,(R u24 Z1077 24),(R u24 Z1077 24)⟩,⟨(R u106 Z2164 106),(R Z7292 u118 118),(R u106 Z2164 106),(R u106 Z2164 106)⟩,(R u127 Z3292 127),Z5101⟩⟩,⟨⟨⟨(R u65 Z68 65),Z5406,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1355,(R Z6562 u118 118),Z1355,Z1355⟩,(R u49 Z2514 49),Z3684⟩,⟨⟨(R u65 Z437 65),Z5739,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1536,(R Z6817 u68 68),Z1536,Z1536⟩,(R u127 Z2841 127),Z4176⟩,⟨⟨(R u79 Z750 79),(R Z6012 u68 68),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R Z1896 u38 38),(R Z7186 u118 118),(R Z1896 u38 38),(R Z1896 u38 38)⟩,(R u127 Z3153 127),Z4542⟩,⟨⟨Z1093,(R Z6228 u118 118),Z1093,Z1093⟩,⟨Z2191,(R Z7442 u118 118),Z2191,Z2191⟩,Z3351,Z5147⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u12 12),(R Z5454 u100 100),(R (R Z163 u8 8) u12 12),(R (R Z163 u8 8) u12 12)⟩,⟨(R u26 Z1407 26),(R Z6616 u110 110),(R u26 Z1407 26),(R u26 Z1407 26)⟩,(R u113 Z2540 113),Z3761⟩,⟨⟨(R u79 (R u76 Z539 76) 79),(R Z5775 u100 100),(R u79 (R u76 Z539 76) 79),(R u79 (R u76 Z539 76) 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z6854 u68 68) u118 118),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,(R u113 Z2940 113),Z4304⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z6082,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z2001,Z7231,Z2001,Z2001⟩,(R Z3225 u118 118),Z4644⟩,⟨⟨(R u24 Z1135 24),Z6290,(R u24 Z1135 24),(R u24 Z1135 24)⟩,⟨Z2242,Z7596,Z2242,Z2242⟩,Z3458,Z5187⟩⟩,⟨⟨⟨(R Z272 u38 38),Z5502,(R Z272 u38 38),(R Z272 u38 38)⟩,⟨Z1481,(R Z6684 u118 118),Z1481,Z1481⟩,(R u116 (R u113 Z2622 113) 116),Z3854⟩,⟨⟨Z618,Z5834,Z618,Z618⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6935,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,(R u106 Z3008 106),Z4352⟩,⟨⟨(R u116 (R u84 Z1005 84) 116),Z6132,(R u116 (R u84 Z1005 84) 116),(R u116 (R u84 Z1005 84) 116)⟩,⟨(R u102 (R u72 Z2060 72) 102),(R Z7253 u110 110),(R u102 (R u72 Z2060 72) 102),(R u102 (R u72 Z2060 72) 102)⟩,(R u127 Z3257 127),Z5075⟩,⟨⟨(R u26 Z1242 26),Z6420,(R u26 Z1242 26),(R u26 Z1242 26)⟩,⟨Z2319,Z7692,Z2319,Z2319⟩,Z3521,Z5346⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z5351,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z1282 u90 90),(R Z6444 u118 118),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2347,(R Z7701 u110 110),Z2347,Z2347⟩,Z3575⟩,⟨⟨(R u102 (R u72 Z286 72) 102),Z5507,(R u102 (R u72 Z286 72) 102),(R u102 (R u72 Z286 72) 102)⟩,⟨Z1497,(R Z6710 u118 118),Z1497,Z1497⟩,(R u116 (R u84 Z2686 84) 116),Z3864⟩,⟨⟨(R u79 Z648 79),Z5859,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1728,Z6982,Z1728,Z1728⟩,(R u63 Z3037 63),Z4364⟩,⟨⟨Z1045,Z6150,Z1045,Z1045⟩,⟨(R u72 Z2076 72),(R Z7261 u110 110),(R u72 Z2076 72),(R u72 Z2076 72)⟩,Z3264,Z5082⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z5378 u100 100),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u26 Z1300 26),Z6534,(R u26 Z1300 26),(R u26 Z1300 26)⟩,⟨Z2465,Z7754,Z2465,Z2465⟩,Z3635⟩,⟨⟨(R u72 Z383 72),(R Z5711 u100 100),(R u72 Z383 72),(R u72 Z383 72)⟩,⟨Z1514,(R (R Z6762 u68 68) u118 118),Z1514,Z1514⟩,(R Z2776 u38 38),Z4130⟩,⟨⟨Z714,(R Z5982 u68 68),Z714,Z714⟩,⟨Z1820,Z7106,Z1820,Z1820⟩,(R u116 Z3108 116),Z4510⟩,⟨⟨Z1082,Z6194,Z1082,Z1082⟩,⟨(R u106 Z2172 106),Z7353,(R u106 Z2172 106),(R u106 Z2172 106)⟩,(R u127 Z3297 127),Z5127⟩⟩,⟨⟨⟨(R u1 Z91 1),Z5413,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1371,Z6576,Z1371,Z1371⟩,(R u113 Z2528 113),Z3716⟩,⟨⟨(R u65 Z452 65),Z5746,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R Z1548 u90 90),(R Z6828 u68 68),(R Z1548 u90 90),(R Z1548 u90 90)⟩,Z2859,Z4254⟩,⟨⟨(R u79 Z755 79),Z6030,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u102 Z1957 102),Z7197,(R u102 Z1957 102),(R u102 Z1957 102)⟩,Z3177,Z4552⟩,⟨⟨Z1108,Z6244,Z1108,Z1108⟩,⟨Z2211,(R Z7481 u118 118),Z2211,Z2211⟩,Z3359,(R Z5154 u100 100)⟩⟩,⟨⟨⟨(R u1 Z201 1),Z5462,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u84 (R u76 Z1437 76) 84),(R Z6640 u110 110),(R u84 (R u76 Z1437 76) 84),(R u84 (R u76 Z1437 76) 84)⟩,(R u49 Z2549 49),Z3767⟩,⟨⟨(R u79 Z555 79),(R Z5782 u100 100),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1629,(R Z6877 u68 68),Z1629,Z1629⟩,(R u113 Z2955 113),Z4320⟩,⟨⟨Z917,Z6102,Z917,Z917⟩,⟨Z2025,Z7240,Z2025,Z2025⟩,(R u63 Z3237 63),Z4688⟩,⟨⟨(R Z1179 u88 88),Z6310,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R u106 Z2269 106),Z7642,(R u106 Z2269 106),(R u106 Z2269 106)⟩,Z3488,Z5314⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z5362,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1287,Z6456,Z1287,Z1287⟩,⟨Z2364,(R Z7710 u118 118),Z2364,Z2364⟩,Z3591⟩,⟨⟨(R u102 Z291 102),Z5604,(R u102 Z291 102),(R u102 Z291 102)⟩,⟨Z1502,(R Z6743 u68 68),Z1502,Z1502⟩,Z2700,Z3874⟩,⟨⟨Z669,Z5869,Z669,Z669⟩,⟨(R Z1736 u42 42),(R Z6990 u118 118),(R Z1736 u42 42),(R Z1736 u42 42)⟩,(R u127 Z3061 127),Z4448⟩,⟨⟨Z1063,(R Z6164 u118 118),Z1063,Z1063⟩,⟨(R u106 Z2110 106),(R Z7276 u118 118),(R u106 Z2110 106),(R u106 Z2110 106)⟩,(R u63 Z3268 63),Z5087⟩⟩,⟨⟨⟨(R u1 Z41 1),Z5391,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u26 Z1304 26),Z6542,(R u26 Z1304 26),(R u26 Z1304 26)⟩,⟨Z2479,(R Z7768 u118 118),Z2479,Z2479⟩,Z3642⟩,⟨⟨(R (R (R u72 (R Z404 u68 68) 72) u80 80) u88 88),(R Z5715 u100 100),(R (R (R u72 (R Z404 u68 68) 72) u80 80) u88 88),(R (R (R u72 (R Z404 u68 68) 72) u80 80) u88 88)⟩,⟨(R u26 Z1518 26),(R Z6788 u68 68),(R u26 Z1518 26),(R u26 Z1518 26)⟩,Z2806,Z4144⟩,⟨⟨(R u15 Z727 15),(R Z5990 u68 68),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1827,Z7123,Z1827,Z1827⟩,(R u116 Z3115 116),Z4522⟩,⟨⟨Z1086,Z6204,Z1086,Z1086⟩,⟨(R u106 Z2182 106),(R Z7360 u118 118),(R u106 Z2182 106),(R u106 Z2182 106)⟩,Z3316,Z5137⟩⟩,⟨⟨⟨(R u65 Z126 65),Z5417,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1390,(R Z6588 u110 110),Z1390,Z1390⟩,(R u113 Z2532 113),Z3739⟩,⟨⟨(R u76 Z486 76),Z5750,(R u76 Z486 76),(R u76 Z486 76)⟩,⟨(R Z1552 u90 90),(R Z6834 u68 68),(R Z1552 u90 90),(R Z1552 u90 90)⟩,(R u116 Z2891 116),Z4272⟩,⟨⟨(R u15 Z768 15),Z6044,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R (R (R u102 Z1974 102) u110 110) u118 118),Z7217,(R (R (R u102 Z1974 102) u110 110) u118 118),(R (R (R u102 Z1974 102) u110 110) u118 118)⟩,Z3196,(R Z4576 u100 100)⟩,⟨⟨(R (R Z1124 u88 88) u118 118),Z6256,(R (R Z1124 u88 88) u118 118),(R (R Z1124 u88 88) u118 118)⟩,⟨Z2223,Z7577,Z2223,Z2223⟩,Z3380,Z5169⟩⟩,⟨⟨⟨(R u65 Z225 65),(R Z5470 u100 100),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1447,(R Z6660 u110 110),Z1447,Z1447⟩,(R u116 (R u113 Z2570 113) 116),Z3816⟩,⟨⟨(R u76 Z595 76),(R Z5786 u100 100),(R u76 Z595 76),(R u76 Z595 76)⟩,⟨(R (R Z1656 u80 80) u88 88),(R Z6899 u118 118),(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,Z2965,Z4328⟩,⟨⟨(R Z941 u20 20),Z6110,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z2030,(R Z7244 u110 110),Z2030,Z2030⟩,(R u127 Z3250 127),Z4708⟩,⟨⟨(R u24 Z1191 24),(R Z6336 u110 110),(R u24 Z1191 24),(R u24 Z1191 24)⟩,⟨(R u106 Z2280 106),Z7651,(R u106 Z2280 106),(R u106 Z2280 106)⟩,Z3496,Z5323⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z5368,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u26 Z1292 26),Z6490,(R u26 Z1292 26),(R u26 Z1292 26)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z7725 u118 118),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,Z3614⟩,⟨⟨(R u15 Z318 15),Z5643,(R u15 Z318 15),(R u15 Z318 15)⟩,⟨(R u26 Z1506 26),(R Z6752 u68 68),(R u26 Z1506 26),(R u26 Z1506 26)⟩,(R u113 Z2738 113),Z3880⟩,⟨⟨Z684,(R Z5954 u68 68),Z684,Z684⟩,⟨Z1788,Z7040,Z1788,Z1788⟩,(R Z3093 u52 52),Z4470⟩,⟨⟨Z1074,Z6172,Z1074,Z1074⟩,⟨Z2122,Z7286,Z2122,Z2122⟩,(R u63 Z3272 63),Z5098⟩⟩,⟨⟨⟨(R u1 Z45 1),Z5396,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u26 Z1308 26),Z6552,(R u26 Z1308 26),(R u26 Z1308 26)⟩,⟨(R Z2505 u80 80),Z7790,(R Z2505 u80 80),(R Z2505 u80 80)⟩,Z3661⟩,⟨⟨(R u1 Z415 1),Z5730,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1529,(R Z6813 u68 68),Z1529,Z1529⟩,(R u127 Z2834 127),Z4160⟩,⟨⟨(R u79 Z747 79),(R Z6004 u68 68),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R Z1839 u52 52),Z7140,(R Z1839 u52 52),(R Z1839 u52 52)⟩,(R u63 Z3127 63),Z4536⟩,⟨⟨(R u24 Z1090 24),(R Z6218 u110 110),(R u24 Z1090 24),(R u24 Z1090 24)⟩,⟨(R (R u106 Z2187 106) u110 110),Z7412,(R (R u106 Z2187 106) u110 110),(R (R u106 Z2187 106) u110 110)⟩,Z3320,Z5144⟩⟩,⟨⟨⟨(R u65 Z130 65),Z5441,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u26 Z1395 26),Z6608,(R u26 Z1395 26),(R u26 Z1395 26)⟩,(R u113 Z2536 113),Z3758⟩,⟨⟨(R u106 (R u76 Z500 76) 106),(R Z5765 u100 100),(R u106 (R u76 Z500 76) 106),(R u106 (R u76 Z500 76) 106)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z6846 u68 68) u118 118),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,(R u49 Z2920 49),Z4298⟩,⟨⟨(R u113 (R u65 Z847 65) 113),Z6068,(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨Z1980,Z7227,Z1980,Z1980⟩,Z3210,Z4628⟩,⟨⟨Z1129,(R Z6278 u110 110),Z1129,Z1129⟩,⟨Z2238,Z7587,Z2238,Z2238⟩,Z3451,Z5184⟩⟩,⟨⟨⟨(R u65 Z239 65),Z5486,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1471,(R Z6674 u110 110),Z1471,Z1471⟩,Z2594,Z3830⟩,⟨⟨(R (R u76 (R Z613 u68 68) 76) u80 80),Z5831,(R (R u76 (R Z613 u68 68) 76) u80 80),(R (R u76 (R Z613 u68 68) 76) u80 80)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6912,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,(R u106 Z2997 106),Z4346⟩,⟨⟨(R u84 Z953 84),Z6122,(R u84 Z953 84),(R u84 Z953 84)⟩,⟨Z2047,Z7249,Z2047,Z2047⟩,(R u127 Z3254 127),Z4728⟩,⟨⟨Z1235,Z6410,Z1235,Z1235⟩,⟨Z2300,Z7659,Z2300,Z2300⟩,Z3505,Z5341⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z5372,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u26 Z1296 26),Z6514,(R u26 Z1296 26),(R u26 Z1296 26)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z7736,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,Z3619⟩,⟨⟨(R u79 (R u72 Z334 72) 79),Z5660,(R u79 (R u72 Z334 72) 79),(R u79 (R u72 Z334 72) 79)⟩,⟨Z1510,(R Z6756 u68 68),Z1510,Z1510⟩,(R u113 Z2745 113),Z3885⟩,⟨⟨Z691,(R Z5964 u68 68),Z691,Z691⟩,⟨(R Z1814 u100 100),(R Z7051 u118 118),(R Z1814 u100 100),(R Z1814 u100 100)⟩,(R Z3097 u52 52),Z4492⟩,⟨⟨(R u24 Z1078 24),Z6184,(R u24 Z1078 24),(R u24 Z1078 24)⟩,⟨(R u106 Z2165 106),Z7296,(R u106 Z2165 106),(R u106 Z2165 106)⟩,(R u127 Z3293 127),Z5116⟩⟩,⟨⟨⟨(R u65 Z69 65),Z5407,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1364,(R Z6564 u118 118),Z1364,Z1364⟩,(R u49 Z2524 49),Z3686⟩,⟨⟨(R u65 Z440 65),Z5740,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1540,(R Z6819 u68 68),Z1540,Z1540⟩,(R u127 Z2847 127),Z4178⟩,⟨⟨(R u79 Z751 79),(R (R Z6016 u68 68) u110 110),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u102 Z1899 102),Z7190,(R u102 Z1899 102),(R u102 Z1899 102)⟩,(R u127 Z3154 127),Z4544⟩,⟨⟨Z1094,Z6230,Z1094,Z1094⟩,⟨Z2192,Z7443,Z2192,Z2192⟩,Z3352,(R Z5149 u100 100)⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u20 20),Z5456,(R (R Z164 u8 8) u20 20),(R (R Z164 u8 8) u20 20)⟩,⟨(R u76 Z1426 76),(R Z6624 u118 118),(R u76 Z1426 76),(R u76 Z1426 76)⟩,Z2541,Z3762⟩,⟨⟨(R u79 (R u76 Z543 76) 79),(R Z5778 u100 100),(R u79 (R u76 Z543 76) 79),(R u79 (R u76 Z543 76) 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z6858 u68 68),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,(R u113 Z2943 113),Z4306⟩,⟨⟨Z864,(R Z6088 u110 110),Z864,Z864⟩,⟨Z2002,(R Z7236 u118 118),Z2002,Z2002⟩,(R (R Z3227 u110 110) u118 118),Z4648⟩,⟨⟨Z1168,Z6292,Z1168,Z1168⟩,⟨Z2247,Z7600,Z2247,Z2247⟩,Z3460,Z5188⟩⟩,⟨⟨⟨(R u72 Z275 72),Z5503,(R u72 Z275 72),(R u72 Z275 72)⟩,⟨Z1492,Z6686,Z1492,Z1492⟩,(R u116 (R u113 Z2623 113) 116),Z3858⟩,⟨⟨(R u15 Z621 15),Z5835,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6939,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R Z3013 u90 90),Z4354⟩,⟨⟨(R u116 (R u84 Z1011 84) 116),Z6136,(R u116 (R u84 Z1011 84) 116),(R u116 (R u84 Z1011 84) 116)⟩,⟨(R u72 Z2065 72),(R Z7255 u118 118),(R u72 Z2065 72),(R u72 Z2065 72)⟩,(R u127 Z3259 127),Z5076⟩,⟨⟨Z1273,Z6430,Z1273,Z1273⟩,⟨(R Z2342 u110 110),(R Z7695 u118 118),(R Z2342 u110 110),(R Z2342 u110 110)⟩,Z3524,Z5347⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p17515 ok17515)
