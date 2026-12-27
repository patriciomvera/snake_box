import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H4_R1_H4_R1_H2_R1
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
private def s39576 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 8658067577) (lf 828743704423890964) (lf 90117)) (node (lf 12953329809) (lf 107214061338670) (lf 9002902918560800620594) (lf 12953329809)) (node (lf 58829979639883) (lf 8265006130714777223212) (lf 58829979639883) (lf 58829979639883)) (node (lf 66528037642313) (lf 122609640472658) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 11476770955) (lf 3522857) (lf 1062957273326649412) (lf 11476770955)) (node (lf 11745452199) (lf 123151745450019) (lf 8117477227315245695044) (lf 11745452199)) (node (lf 47834460741651) (lf 1080959575597416494) (lf 47834460741651) (lf 47834460741651)) (node (lf 7449927759) (lf 882810540257738772) (lf 7449927759) (lf 7449927759))) (node (node (lf 5570207763) (lf 3359063) (lf 7453367388276404027404) (lf 5570207763)) (node (lf 4362543159) (lf 7084387473004291375120) (lf 4362543159) (lf 4362543159)) (node (lf 104576584825608357357961242) (lf 9298239979323086733370) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 139104933028083) (lf 1004418177570586674) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 33537051025429) (lf 3441023) (lf 8117450179329202356244) (lf 33537051025429)) (node (lf 1597507) (lf 8264979100320919928860) (lf 1597507) (lf 1597507)) (node (lf 9445746397716005191840) (lf 9298140911126400680014) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 16980599003) (lf 1099000917913403462) (lf 16980599003) (lf 16980599003)))) (node (node (node (lf 1204363) (lf 17249018049) (lf 118758396985382) (lf 1204363)) (node (lf 100617059360903) (lf 1116999922186387510) (lf 1062950674377441336) (lf 100617059360903)) (node (lf 1941707) (lf 1008900880974118956) (lf 1941707) (lf 1941707)) (node (lf 1925227) (lf 666609717040283660) (lf 1925227) (lf 1925227))) (node (node (lf 9887652997286160605188) (lf 3424567) (lf 1098993766927073362) (lf 9887652997286160605188)) (node (lf 16174653585) (lf 1135026965952036954) (lf 9003056050843736145988) (lf 16174653585)) (node (lf 51132995624981) (lf 8855274924974350483510) (lf 51132995624981) (lf 51132995624981)) (node (lf 70926084186217) (lf 1044916484390510612) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 1946329107) (lf 3375457) (lf 9003074034455920082956) (lf 1946329107)) (node (lf 33539064487979) (lf 8265042144118633463824) (lf 33539064487979) (lf 33539064487979)) (node (lf 9224371956382669815962) (lf 963875879145603136) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 16712130803) (lf 118760075100216) (lf 16712130803) (lf 16712130803))) (node (node (lf 121506840682637) (lf 900827137522073616) (lf 1098997066267262996) (lf 121506840682637)) (node (lf 1026930679425286276) (lf 8855337961075482624028) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1892547) (lf 1117024657037197396) (lf 1892547) (lf 1892547)) (node (lf 68727329366077) (lf 1044950575089516626) (lf 68727329366077) (lf 68727329366077)))) (node (node (node (lf 1613957) (lf 3293453) (lf 828760197098307634) (lf 1613957)) (node (lf 90068884532266470469812234) (lf 927847081589628992) (lf 9003002001051137835064) (lf 90068884532266470469812234)) (node (lf 43435743043599) (lf 6863008546213539004462) (lf 43435743043599) (lf 43435743043599)) (node (lf 15772246187) (lf 882782499154460684) (lf 15772246187) (lf 15772246187))) (node (node (lf 5301739535) (lf 3522881) (lf 7231790286609372577804) (lf 5301739535)) (node (lf 12282388627) (lf 8264843985735028801552) (lf 9003002010946742485066) (lf 12282388627)) (node (lf 12618104422856248672326) (lf 1008906378532257846) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 2105585) (lf 990883183862710310) (lf 2105585) (lf 2105585))) (node (node (lf 5838921751) (lf 3309933) (lf 8117333085738890510356) (lf 5838921751)) (node (lf 68723839311931) (lf 9150666003643397701648) (lf 68723839311931) (lf 68723839311931)) (node (lf 12839492374438441811996) (lf 9150666030031676768320) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 13872528070710259515448) (lf 120952655151164) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 778263) (lf 85767544397852) (lf 972875387455815722) (lf 778263)) (node (lf 118211393151111) (lf 8265105201110486532124) (lf 118211393151111) (lf 118211393151111)) (node (lf 16443613413) (lf 9298240000213807661152) (lf 16443613413) (lf 16443613413)) (node (lf 1153060609606975724) (lf 134154915053663) (lf 1153060609606975724) (lf 1153060609606975724)))) (node (node (node (lf 900799099506311300) (lf 3522841) (lf 1062950676256882744) (lf 900799099506311300)) (node (lf 59926403964941) (lf 109964249694280) (lf 134154915053628) (lf 59926403964941)) (node (lf 16175079631) (lf 8855301942174068244526) (lf 16175079631) (lf 16175079631)) (node (lf 139104127639725) (lf 1098983321835044876) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 1224996691971784716) (lf 3195211) (lf 8117369110137863028748) (lf 1224996691971784716)) (node (lf 134152768077972) (lf 7084333429808762830864) (lf 9003056064037875679324) (lf 134152768077972)) (node (lf 136904298930391) (lf 9298023806540972556346) (lf 136904298930391) (lf 136904298930391)) (node (lf 16846315699) (lf 1004418177033715754) (lf 16846315699) (lf 16846315699))) (node (node (lf 6107144219) (lf 3424633) (lf 972878684514353172) (lf 6107144219)) (node (lf 1581247) (lf 6715398554930970476572) (lf 1581247) (lf 1581247)) (node (lf 778319) (lf 8265123239698251857992) (lf 778319) (lf 778319)) (node (lf 136904835801273) (lf 1004423676336767044) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 1826959) (lf 94563637493795) (lf 1098997067743658026) (lf 1826959)) (node (lf 13490512009) (lf 7084369473998944649260) (lf 13490512009) (lf 13490512009)) (node (lf 16040911047) (lf 105015306944562) (lf 16040911047) (lf 16040911047)) (node (lf 2105595) (lf 765688911594078220) (lf 2105595) (lf 2105595))))) (node (node (node (node (lf 90119) (lf 8658034801) (lf 909808497716707348) (lf 90119)) (node (lf 352291) (lf 1080971124630487086) (lf 990910677223440434) (lf 352291)) (node (lf 12175328513094792527882) (lf 900814489111822380) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 108807751488355205487820872) (lf 120955406614591) (lf 108807751488355205487820872) (lf 108807751488355205487820872))) (node (node (lf 13624369291) (lf 3309867) (lf 118760544469062) (lf 13624369291)) (node (lf 16040452263) (lf 131948912214083) (lf 972892981386952772) (lf 16040452263)) (node (lf 102157552558725185994768402) (lf 8855401021365870575662) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 16175194347) (lf 1004411578487455764) (lf 16175194347) (lf 16175194347))) (node (node (lf 5570453523) (lf 3539287) (lf 8707745985290935238668) (lf 5570453523)) (node (lf 8120639543) (lf 9150422809263519252496) (lf 8120639543) (lf 8120639543)) (node (lf 138003542139091) (lf 7896107289032050409536) (lf 138003542139091) (lf 138003542139091)) (node (lf 16980582645) (lf 1004423675128807474) (lf 16980582645) (lf 16980582645))) (node (node (lf 51129237020685) (lf 13086916643) (lf 7453376399873705295892) (lf 51129237020685)) (node (lf 680003) (lf 7379562406379015110684) (lf 680003) (lf 680003)) (node (lf 876647) (lf 9150666037728258162766) (lf 876647) (lf 876647)) (node (lf 16846250203) (lf 118760812568650) (lf 16846250203) (lf 16846250203)))) (node (node (node (lf 1089541) (lf 3162371) (lf 1098969577671262246) (lf 1089541)) (node (lf 126456052433063) (lf 927848738104918074) (lf 8117450199120411656248) (lf 126456052433063)) (node (lf 15906463885) (lf 8265105209906579554348) (lf 15906463885) (lf 15906463885)) (node (lf 7449960523) (lf 1004393985764278284) (lf 7449960523) (lf 7449960523))) (node (node (lf 95118293082253) (lf 3391803) (lf 134154915217524) (lf 95118293082253)) (node (lf 131953073684624) (lf 1117024662070427760) (lf 8117513257211776352326) (lf 131953073684624)) (node (lf 64327672045637) (lf 864791189650931766) (lf 64327672045637) (lf 64327672045637)) (node (lf 1657395039200723048) (lf 1099000914557960212) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 5704491029) (lf 3490145) (lf 7231871355800711905300) (lf 5704491029)) (node (lf 94905178124558541550665754) (lf 8265069165716397735952) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 53332555816989) (lf 1116998268757901376) (lf 53332555816989) (lf 53332555816989)) (node (lf 16577880279) (lf 1062972119954849848) (lf 16577880279) (lf 16577880279))) (node (node (lf 990879889489084564) (lf 981891930814890000) (lf 9002812839971183280166) (lf 990879889489084564)) (node (lf 56630687948871) (lf 7896134290838605381660) (lf 56630687948871) (lf 56630687948871)) (node (lf 1089999768121016514) (lf 9298140915524447191126) (lf 1089999768121016514) (lf 1089999768121016514)) (node (lf 114852675792889672658419772) (lf 1062972121699680338) (lf 114852675792889672658419772) (lf 114852675792889672658419772)))) (node (node (node (lf 4765048839) (lf 3440913) (lf 945853787410153522) (lf 4765048839)) (node (lf 102815948431499) (lf 963877535526600768) (lf 909834881834975292) (lf 102815948431499)) (node (lf 13893198023) (lf 8855256906177794457646) (lf 13893198023) (lf 13893198023)) (node (lf 68726792478765) (lf 945860934504169484) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 9731956875) (lf 3227973) (lf 8559955859918876213260) (lf 9731956875)) (node (lf 133602945163411) (lf 6715389541134645952528) (lf 1044953874899468370) (lf 133602945163411)) (node (lf 119311441748167) (lf 8855419040162426601526) (lf 119311441748167) (lf 119311441748167)) (node (lf 7852679219) (lf 1062972118746890278) (lf 7852679219) (lf 7852679219))) (node (node (lf 14429642887) (lf 3375473) (lf 7231925398996240449556) (lf 14429642887)) (node (lf 35738221912093) (lf 6715389547731715719196) (lf 35738221912093) (lf 35738221912093)) (node (lf 16980353243) (lf 8043708267617806041160) (lf 16980353243) (lf 16980353243)) (node (lf 136905775554793) (lf 129757338239036) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 1319063) (lf 981891931620196380) (lf 972878685990748202) (lf 1319063)) (node (lf 8486430125394151096454) (lf 9298140883638609985564) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1876165) (lf 122606687084582) (lf 1876165) (lf 1876165)) (node (lf 1153060609204256988) (lf 1062970465587028060) (lf 1153060609204256988) (lf 1153060609204256988)))) (node (node (node (lf 109960827576452) (lf 3490077) (lf 111059801817148) (lf 109960827576452)) (node (lf 15906218155) (lf 1080973874818842696) (lf 1062977062656868412) (lf 15906218155)) (node (lf 1974473) (lf 900815588623450158) (lf 1974473) (lf 1974473)) (node (lf 139104396091565) (lf 1004393986301149204) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 1187983) (lf 3342667) (lf 828739301277106188) (lf 1187983)) (node (lf 93696104730989123407757334) (lf 7895990169053459496976) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 123159866687688) (lf 9150485882748046737466) (lf 123159866687688) (lf 123159866687688)) (node (lf 68727597867123) (lf 990885382885965866) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 10537361555) (lf 3187075) (lf 9002839851673342902292) (lf 10537361555)) (node (lf 1581121) (lf 783712102706954268) (lf 1581121) (lf 1581121)) (node (lf 1827023) (lf 9150593976835685220424) (lf 1827023) (lf 1827023)) (node (lf 9187586568371679461560) (lf 1062957271447494724) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 2214830097) (lf 981891932693938220) (lf 9002839868166017318962) (lf 2214830097)) (node (lf 14564270277) (lf 8855256905078282829868) (lf 14564270277) (lf 14564270277)) (node (lf 15503777959) (lf 12818907196) (lf 15503777959) (lf 15503777959)) (node (lf 2105535) (lf 882782501905924108) (lf 2105535) (lf 2105535))))) (node (node (node (node (lf 77978150488493595035746308) (lf 8657969217) (lf 1044916486538067988) (lf 77978150488493595035746308)) (node (lf 15302230148) (lf 878307492667850806) (lf 9003001997752602951730) (lf 15302230148)) (node (lf 15772278987) (lf 9298059827641410191404) (lf 15772278987) (lf 15772278987)) (node (lf 136904835899593) (lf 127552476479583) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 15944059559947) (lf 3440943) (lf 945866981549686858) (lf 15944059559947)) (node (lf 12953444525) (lf 981902379597906006) (lf 990910678431400004) (lf 12953444525)) (node (lf 120410953375891) (lf 9298167915131978907694) (lf 120410953375891) (lf 120410953375891)) (node (lf 16040943823) (lf 945837291984273428) (lf 16040943823) (lf 16040943823))) (node (node (lf 14161191059) (lf 3473755) (lf 990910674673303564) (lf 14161191059)) (node (lf 8120705081) (lf 864770298930003984) (lf 8120705081) (lf 8120705081)) (node (lf 138003407855819) (lf 9150485886046581620800) (lf 138003407855819) (lf 138003407855819)) (node (lf 2023543) (lf 1099000916571226162) (lf 2023543) (lf 2023543))) (node (node (lf 85837127537679366701088780) (lf 138551552344099) (lf 8560199058696801173524) (lf 85837127537679366701088780)) (node (lf 1728707) (lf 8043645193033766928412) (lf 1728707) (lf 1728707)) (node (lf 942147) (lf 1135024762163740756) (lf 942147) (lf 942147)) (node (lf 2072701) (lf 1044946171204460618) (lf 2072701) (lf 2072701)))) (node (node (node (lf 9463472261) (lf 3252619) (lf 882798994580340778) (lf 9463472261)) (node (lf 7046897703) (lf 1008913531397734458) (lf 972892980581646392) (lf 7046897703)) (node (lf 1941725) (lf 9150566939844758159404) (lf 1941725) (lf 1941725)) (node (lf 16040960235) (lf 860285394758287372) (lf 16040960235) (lf 16040960235))) (node (node (lf 10537246853) (lf 3178813) (lf 1062977064535949416) (lf 10537246853)) (node (lf 1466419) (lf 6420169578360718196752) (lf 1098997069622706246) (lf 1466419)) (node (lf 12544308438262509879364) (lf 9298023804341949300790) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 16175194345) (lf 860288695038050342) (lf 16175194345) (lf 16175194345))) (node (node (lf 10537312389) (lf 3228003) (lf 9002758786880050085908) (lf 10537312389)) (node (lf 138001260109995) (lf 1080943082922999824) (lf 138001260109995) (lf 138001260109995)) (node (lf 68725987057749) (lf 9298122889031309770816) (lf 68725987057749) (lf 68725987057749)) (node (lf 16577650871) (lf 122608700391484) (lf 16577650871) (lf 16577650871))) (node (node (lf 270363) (lf 1135014318145765392) (lf 972886382303821862) (lf 270363)) (node (lf 98531217785703672605851654) (lf 9150512887853136592924) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7047258181) (lf 9150666042126304673878) (lf 7047258181) (lf 7047258181)) (node (lf 114852675792886373586534460) (lf 122610312216668) (lf 114852675792886373586534460) (lf 114852675792886373586534460)))) (node (node (node (lf 13355786375) (lf 3178773) (lf 101164197052472) (lf 13355786375)) (node (lf 837765199746654346) (lf 1008913531800387648) (lf 1062957271447273532) (lf 837765199746654346)) (node (lf 8781650092016033906830) (lf 837765193840148526) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 110016824881924623630630956) (lf 118756651819020) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 11745222795) (lf 3162439) (lf 7231889365801174908940) (lf 11745222795)) (node (lf 16443187379) (lf 7600833256674315042832) (lf 9003056058540317540434) (lf 16443187379)) (node (lf 119311441649815) (lf 9150666024534118629430) (lf 119311441649815) (lf 119311441649815)) (node (lf 7718199347) (lf 860288695306485802) (lf 7718199347) (lf 7718199347))) (node (node (lf 1261038684136980500) (lf 3506545) (lf 8117369114535909539860) (lf 1261038684136980500)) (node (lf 11658630518499585654812) (lf 7600833263271384809500) (lf 11658630518499585654812) (lf 11658630518499585654812)) (node (lf 15101304989) (lf 981894675970031688) (lf 15101304989) (lf 15101304989)) (node (lf 136905775325369) (lf 909834883244310596) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 1269911) (lf 1135014318951071772) (lf 1098971775351881770) (lf 1269911)) (node (lf 57729259987013) (lf 9150666010240467468316) (lf 57729259987013) (lf 57729259987013)) (node (lf 7047274535) (lf 105012756807692) (lf 7047274535) (lf 7047274535)) (node (lf 1056863) (lf 1062977068226936936) (lf 1056863) (lf 1056863)))) (node (node (node (lf 2885787659) (lf 3440927) (lf 127552476479548) (lf 2885787659)) (node (lf 1941677) (lf 963883583041880142) (lf 7748524331441874059332) (lf 1941677)) (node (lf 1974417) (lf 927837186387722286) (lf 1974417) (lf 1974417)) (node (lf 16980484269) (lf 860285395295158292) (lf 16980484269) (lf 16980484269))) (node (node (lf 1187981) (lf 3490127) (lf 882782497342455820) (lf 1187981)) (node (lf 135801968418983) (lf 9150368766067990708240) (lf 135801968418983) (lf 135801968418983)) (node (lf 136354476007624) (lf 1080966172667183162) (lf 136354476007624) (lf 136354476007624)) (node (lf 66528306045013) (lf 1098983323848310826) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 12550627475) (lf 3416479) (lf 990873288056471572) (lf 12550627475)) (node (lf 11806492703664705601592) (lf 7084369465202851627036) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 1585320401457348640) (lf 9298276015816687157320) (lf 1585320401457348640) (lf 1585320401457348640)) (node (lf 8389615731) (lf 909835982755938374) (lf 8389615731) (lf 8389615731))) (node (node (lf 532513) (lf 1135001672419213347) (lf 1062947375842558002) (lf 532513)) (node (lf 119310502109321) (lf 7379535393577343860780) (lf 119310502109321) (lf 119310502109321)) (node (lf 62129454243913) (lf 107761267105860) (lf 62129454243913) (lf 62129454243913)) (node (lf 2056383) (lf 118756652154892) (lf 2056383) (lf 2056383))))) (node (node (node (node (lf 1597573) (lf 17249050849) (lf 828753600028540966) (lf 1597573)) (node (lf 6912663591) (lf 963877534855512118) (lf 909828284765143096) (lf 6912663591)) (node (lf 15772246155) (lf 8855364991469339918380) (lf 15772246155) (lf 15772246155)) (node (lf 1080992019110461640) (lf 129757338468460) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 24740957921293) (lf 3227955) (lf 118761349775442) (lf 24740957921293)) (node (lf 16174817455) (lf 1135024766928781398) (lf 8560280149878373056580) (lf 16174817455)) (node (lf 1089990970752647314) (lf 7084387493895012302902) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 16040714415) (lf 122610043224084) (lf 16040714415) (lf 16040714415))) (node (node (lf 14161240211) (lf 3244381) (lf 8560280119092047478796) (lf 14161240211)) (node (lf 136902151184567) (lf 8855301925681393827856) (lf 136902151184567) (lf 136902151184567)) (node (lf 9224371956933029675210) (lf 8265069192104676802624) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 8121147447) (lf 1004410481391730744) (lf 8121147447) (lf 8121147447))) (node (node (lf 121506572230805) (lf 878301992559493136) (lf 9002956945263654748180) (lf 121506572230805)) (node (lf 11953940559313576148996) (lf 9298023790048298139676) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 1990885) (lf 1135026961187029076) (lf 1990885) (lf 1990885)) (node (lf 70926889558125) (lf 118761350226002) (lf 70926889558125) (lf 70926889558125)))) (node (node (node (lf 10000375941) (lf 3318163) (lf 990885385637429290) (lf 10000375941)) (node (lf 32438747504683) (lf 900825483422728227) (lf 1044953873154637880) (lf 32438747504683)) (node (lf 14832672909) (lf 9298167914032467279916) (lf 14832672909) (lf 14832672909)) (node (lf 16040943819) (lf 105012756185100) (lf 16040943819) (lf 16040943819))) (node (node (lf 1171471) (lf 3408193) (lf 6272559594774731063308) (lf 1171471)) (node (lf 11289920815357227327522) (lf 7379400270195359711248) (lf 8117513259410799607882) (lf 11289920815357227327522)) (node (lf 1761367) (lf 9150485880549023481910) (lf 1761367) (lf 1761367)) (node (lf 16175177961) (lf 1004411579695415334) (lf 16175177961) (lf 16175177961))) (node (node (lf 188423) (lf 3211625) (lf 7231889370199221420052) (lf 188423)) (node (lf 1126004372998078618) (lf 8265123208911926280208) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 12839492374438441861204) (lf 9298140903429819285568) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 66528440295481) (lf 115455096930364) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 221207) (lf 878304192388087836) (lf 1098997067475222566) (lf 221207)) (node (lf 127007486189767) (lf 1008892084881096732) (lf 127007486189767) (lf 127007486189767)) (node (lf 15906709733) (lf 9150666044325327929434) (lf 15906709733) (lf 15906709733)) (node (lf 141304224719069) (lf 129756868477023) (lf 141304224719069) (lf 141304224719069)))) (node (node (node (lf 13355901063) (lf 3375385) (lf 945857085945036856) (lf 13355901063)) (node (lf 1053944579064422538) (lf 1116998268757762112) (lf 1098993765584617532) (lf 1053944579064422538)) (node (lf 1695889) (lf 864786791604420654) (lf 1695889) (lf 1695889)) (node (lf 13429788193594314358828) (lf 1044940126306500620) (lf 13429788193594314358828) (lf 13429788193594314358828))) (node (node (lf 7600842263877932630150) (lf 3424585) (lf 801717703512834060) (lf 7600842263877932630150)) (node (lf 1515669) (lf 8855211853688846254096) (lf 1062977069904658536) (lf 1515669)) (node (lf 9076798002144061571222) (lf 7600923351756606799930) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16443662515) (lf 882798991828877354) (lf 16443662515) (lf 16443662515))) (node (node (lf 153935386247190) (lf 3277173) (lf 7231952420594004721684) (lf 153935386247190)) (node (lf 532543) (lf 8264916049926136627228) (lf 532543) (lf 532543)) (node (lf 1826911) (lf 1135017065582329928) (lf 1826911) (lf 1826911)) (node (lf 136905641107641) (lf 1004418178778546244) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 1237135) (lf 900814488306286627) (lf 8707746001783609655338) (lf 1237135)) (node (lf 128106595147973) (lf 7600842279266732589100) (lf 128106595147973) (lf 128106595147973)) (node (lf 16040927463) (lf 81372988039188) (lf 16040927463) (lf 16040927463)) (node (lf 1007711) (lf 1099008064269221996) (lf 1007711) (lf 1007711)))) (node (node (node (lf 5033385995) (lf 3375401) (lf 945863683014803524) (lf 5033385995)) (node (lf 61026049810471) (lf 1117005970372755534) (lf 8707755023276515573828) (lf 61026049810471)) (node (lf 16175079569) (lf 9298086850338686091310) (lf 16175079569) (lf 16175079569)) (node (lf 7584211047) (lf 81368088805396) (lf 7584211047) (lf 7584211047))) (node (node (lf 1204243) (lf 3277139) (lf 1044912086343712780) (lf 1204243)) (node (lf 9076653869361651925142) (lf 819734302656217104) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 67626072694859) (lf 9298140900131284402234) (lf 67626072694859) (lf 67626072694859)) (node (lf 13724936103172250681428) (lf 122607492366386) (lf 13724936103172250681428) (lf 13724936103172250681428))) (node (node (lf 14698373275) (lf 3539325) (lf 7305793440084505690132) (lf 14698373275)) (node (lf 12953526433) (lf 9297978754052024352796) (lf 12953526433) (lf 12953526433)) (node (lf 15101305049) (lf 1117005965339295822) (lf 15101305049) (lf 15101305049)) (node (lf 8255266875) (lf 990900776048754758) (lf 8255266875) (lf 8255266875))) (node (node (lf 6510092321) (lf 878304193596047406) (lf 8117450195821876772914) (lf 6510092321)) (node (lf 15638012041) (lf 9150422824656682041388) (lf 15638012041) (lf 15638012041)) (node (lf 66528037642341) (lf 111059801989194) (lf 66528037642341) (lf 66528037642341)) (node (lf 1958111) (lf 1098955284020101132) (lf 1958111) (lf 1958111)))))) (node (node (node (node (node (lf 155653) (lf 8658067569) (lf 81372987752468) (lf 155653)) (node (lf 15101075617) (lf 963877534318641198) (lf 8117477217419641045042) (lf 15101075617)) (node (lf 50033081278475) (lf 8855301941074556616748) (lf 50033081278475) (lf 50033081278475)) (node (lf 8121098345) (lf 14497079432) (lf 8121098345) (lf 8121098345))) (node (node (lf 13624254603) (lf 3162411) (lf 1098986070345678916) (lf 13624254603)) (node (lf 11745452175) (lf 123151745450051) (lf 8560199085085080240196) (lf 11745452175)) (node (lf 63228026200147) (lf 1116988373153251374) (lf 63228026200147) (lf 63228026200147)) (node (lf 7449927727) (lf 882786897200971796) (lf 7449927727) (lf 7449927727))) (node (node (lf 3422740499) (lf 3408215) (lf 7748515293456293724172) (lf 3422740499)) (node (lf 4362543159) (lf 7379535378184181071888) (lf 4362543159) (lf 4362543159)) (node (lf 104576584825608357357895706) (lf 9298276008120105762874) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 16712114419) (lf 118760075051058) (lf 16712114419) (lf 16712114419))) (node (node (lf 18143888187405) (lf 3506559) (lf 8560172037099036901396) (lf 18143888187405)) (node (lf 565315) (lf 8855274910680699322396) (lf 565315) (lf 565315)) (node (lf 843877) (lf 8855446074954330406990) (lf 843877) (lf 843877)) (node (lf 16980598971) (lf 945866978798223434) (lf 16980598971) (lf 16980598971)))) (node (node (node (lf 1597579) (lf 17248952545) (lf 990883186614173734) (lf 1597579)) (node (lf 127005875364007) (lf 1135014320695902262) (lf 1098979471933276216) (lf 127005875364007)) (node (lf 1663117) (lf 1080958476085788716) (lf 1663117) (lf 1663117)) (node (lf 7449976939) (lf 1004384090159480844) (lf 7449976939) (lf 7449976939))) (node (node (lf 95118293049483) (lf 3506487) (lf 120960775684188) (lf 95118293049483)) (node (lf 16174817425) (lf 1080987068958376032) (lf 9003074065242245660740) (lf 16174817425)) (node (lf 64327135158341) (lf 9297996782744185028662) (lf 64327135158341) (lf 64327135158341)) (node (lf 13577380161132323242088) (lf 1062954525352886292) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 5704425491) (lf 3408225) (lf 6272640663966070390804) (lf 5704425491)) (node (lf 67624059232307) (lf 8855337954478412857360) (lf 67624059232307) (lf 67624059232307)) (node (lf 1810525) (lf 981890277923520576) (lf 1810525) (lf 1810525)) (node (lf 16712130791) (lf 122610043519032) (lf 16712130791) (lf 16712130791))) (node (node (lf 121506572181645) (lf 927848735286345744) (lf 8560280123490093989908) (lf 121506572181645)) (node (lf 1630279) (lf 9150485866255372320796) (lf 1630279) (lf 1630279)) (node (lf 1990891) (lf 1135039055815114836) (lf 1990891) (lf 1990891)) (node (lf 68727329235005) (lf 1044950569250971730) (lf 68727329235005) (lf 68727329235005)))) (node (node (node (lf 1105927) (lf 3326221) (lf 97865662169138) (lf 1105927)) (node (lf 102816082665643) (lf 927848738507571264) (lf 8707908139066776682552) (lf 102816082665643)) (node (lf 12322848423038629232654) (lf 7084369475098456277038) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 9224444023324234301610) (lf 1004410478438940684) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 5301723147) (lf 3547567) (lf 7453151215494289850380) (lf 5301723147)) (node (lf 16308953267) (lf 8855139796094808195088) (lf 9003056054142271029322) (lf 16308953267)) (node (lf 12617996332616565440534) (lf 1080963973643927606) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 1990771) (lf 1004423674323501094) (lf 1990771) (lf 1990771))) (node (node (lf 12282159251) (lf 3342701) (lf 8560054943508725055508) (lf 12282159251)) (node (lf 33539064438813) (lf 9298239956233342550032) (lf 33539064438813) (lf 33539064438813)) (node (lf 15101305051) (lf 9298239982621621616704) (lf 15101305051) (lf 15101305051)) (node (lf 13872496543863466164280) (lf 122610311200828) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 778255) (lf 85767544659996) (lf 9002812842170206535722) (lf 778255)) (node (lf 127008023044231) (lf 8265123215508996046876) (lf 127008023044231) (lf 127008023044231)) (node (lf 1941733) (lf 9298276029010826690656) (lf 1941733) (lf 1941733)) (node (lf 1153060609606975708) (lf 134155385634932) (lf 1153060609606975708) (lf 1153060609606975708)))) (node (node (node (lf 900799099506311300) (lf 3375389) (lf 1098979473275912248) (lf 900799099506311300)) (node (lf 59927477723149) (lf 963880284506996808) (lf 1044956066809086012) (lf 59927477723149)) (node (lf 15101190289) (lf 9150449847353957941294) (lf 15101190289) (lf 15101190289)) (node (lf 139104396091621) (lf 1099000914021089292) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 149535729000462) (lf 3244363) (lf 8560090967907697573900) (lf 149535729000462)) (node (lf 1499191) (lf 7379481334988652527632) (lf 9003074078436385194076) (lf 1499191)) (node (lf 136903762043081) (lf 7600959380553625829434) (lf 136903762043081) (lf 136903762043081)) (node (lf 16309182643) (lf 118760074985514) (lf 16309182643) (lf 16309182643))) (node (node (lf 3959644179) (lf 3449251) (lf 8117396136133673811988) (lf 3959644179)) (node (lf 1564859) (lf 6862972507520915324956) (lf 1564859) (lf 1564859)) (node (lf 1843423) (lf 8855419050058031251528) (lf 1843423) (lf 1843423)) (node (lf 9445854497302812360920) (lf 1044942878508122180) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 8191210140627507527822) (lf 94563637682220) (lf 9003001993354556440618) (lf 8191210140627507527822)) (node (lf 128107668906183) (lf 7379517379178834346028) (lf 128107668906183) (lf 128107668906183)) (node (lf 16040911015) (lf 105015709597752) (lf 16040911015) (lf 16040911015)) (node (lf 2105591) (lf 801717708613107724) (lf 2105591) (lf 2105591))))) (node (node (node (node (lf 155655) (lf 8658034785) (lf 945837294735736852) (lf 155655)) (node (lf 417827) (lf 1116999921649516590) (lf 1098997068280528946) (lf 417827)) (node (lf 12175328519691862294538) (lf 8265042159511796252716) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 136905372803303) (lf 120955406639196) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 13624500363) (lf 3326251) (lf 990900778800218182) (lf 13624500363)) (node (lf 16040452239) (lf 131954482479188) (lf 8117513256112264724548) (lf 16040452239)) (node (lf 102158438002440724053245970) (lf 9150566940944269787182) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16175194343) (lf 909808494965243924) (lf 16175194343) (lf 16175194343))) (node (node (lf 10134659219) (lf 3359067) (lf 9002893890470824935436) (lf 10134659219)) (node (lf 8120639543) (lf 9297996761853464100880) (lf 8120639543) (lf 8120639543)) (node (lf 121510733439131) (lf 8043681241621995257920) (lf 121510733439131) (lf 121510733439131)) (node (lf 16712114405) (lf 1044940128856637490) (lf 16712114405) (lf 16712114405))) (node (node (lf 51131384569877) (lf 117660831105059) (lf 8117459186528457113620) (lf 51131384569877)) (node (lf 1614019) (lf 7600923335263932383260) (lf 1614019) (lf 1614019)) (node (lf 942187) (lf 981902372551442516) (lf 942187) (lf 942187)) (node (lf 16846250171) (lf 122610043666506) (lf 16846250171) (lf 16846250171)))) (node (node (node (lf 1409392645) (lf 3187075) (lf 801734201287524394) (lf 1409392645)) (node (lf 126455515504774) (lf 107214866645050) (lf 9002893914660080746552) (lf 126455515504774)) (node (lf 1810629) (lf 8855401020266358947884) (lf 1810629) (lf 1810629)) (node (lf 7449960491) (lf 860280996711710732) (lf 7449960491) (lf 7449960491))) (node (node (lf 10537279629) (lf 3440955) (lf 1044956068956667996) (lf 10537279629)) (node (lf 1080969475363537040) (lf 1135039060579942512) (lf 8560235114981610897478) (lf 1080969475363537040)) (node (lf 51132995510293) (lf 8265006136212335362102) (lf 51132995510293) (lf 51132995510293)) (node (lf 1657395039200706664) (lf 860280998456541222) (lf 1657395039200706664) (lf 1657395039200706664))) (node (node (lf 5704425477) (lf 3514795) (lf 7748380189865518874644) (lf 5704425477)) (node (lf 94905178124558541550600218) (lf 963849490866536464) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 68725718605909) (lf 1135012667535818816) (lf 68725718605909) (lf 68725718605909)) (node (lf 16577880247) (lf 1099000916973879352) (lf 16577880247) (lf 16577880247))) (node (node (lf 990879889489084556) (lf 1008913528579162128) (lf 7748515307749944885286) (lf 990879889489084556)) (node (lf 47834057990151) (lf 8043708243428550230044) (lf 47834057990151) (lf 47834057990151)) (node (lf 1876069) (lf 8855446079352376918102) (lf 1876069) (lf 1876069)) (node (lf 114852675792889672658288700) (lf 1099000918718709842) (lf 114852675792889672658288700) (lf 114852675792889672658288700)))) (node (node (node (lf 9597689991) (lf 3457297) (lf 1044932979212484658) (lf 9597689991)) (node (lf 129205167038635) (lf 981890277923356707) (lf 118760409694268) (lf 129205167038635)) (node (lf 16040714439) (lf 9297978763947629002798) (lf 16040714439) (lf 16040714439)) (node (lf 68727060930661) (lf 945832893937762316) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 9731956871) (lf 3260741) (lf 9002677717688710758412) (lf 9731956871)) (node (lf 1089973376620322962) (lf 6862963493724590800912) (lf 1098997070428012626) (lf 1089973376620322962)) (node (lf 135804250415315) (lf 8855446061760190873654) (lf 135804250415315) (lf 135804250415315)) (node (lf 7986896947) (lf 1098983323579875366) (lf 7986896947) (lf 7986896947))) (node (node (lf 14429905047) (lf 3441009) (lf 7453286327881157722132) (lf 14429905047)) (node (lf 68723839311917) (lf 6862963500321660567580) (lf 68723839311917) (lf 68723839311917)) (node (lf 14832853149) (lf 8265069196502723313736) (lf 14832853149) (lf 14832853149)) (node (lf 136905775554777) (lf 134155384815676) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 1319055) (lf 1008913529384468508) (lf 8707691958588081111082) (lf 1319055)) (node (lf 8486466154191170060422) (lf 8855446047466539712540) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1892455) (lf 107764958093380) (lf 1892455) (lf 1892455)) (node (lf 1056891) (lf 1062972122370768988) (lf 1056891) (lf 1056891)))) (node (node (node (lf 1138699) (lf 3522845) (lf 115457848393788) (lf 1138699)) (node (lf 11611234445) (lf 1117002671837872200) (lf 1099005860212703292) (lf 11611234445)) (node (lf 1646737) (lf 8265042160611307880494) (lf 1646737) (lf 1646737)) (node (lf 16175177901) (lf 860280997248581652) (lf 16175177901) (lf 16175177901))) (node (node (lf 88520417976457) (lf 3359055) (lf 972878683977482252) (lf 88520417976457)) (node (lf 135802102669479) (lf 8043564121643404345360) (lf 135802102669479) (lf 135802102669479)) (node (lf 136354476007638) (lf 9298059835337991585850) (lf 136354476007638) (lf 136354476007638)) (node (lf 68727329415253) (lf 1004423674591936554) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 10537361547) (lf 3219847) (lf 882786895388966932) (lf 10537361547)) (node (lf 35738222010401) (lf 9150368772665060474908) (lf 35738222010401) (lf 35738222010401)) (node (lf 1843297) (lf 9298167929425630068808) (lf 1843297) (lf 1843297)) (node (lf 9445854497302006923448) (lf 1062972120760156228) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 4362346525) (lf 1008913530458210348) (lf 882803388063383602) (lf 4362346525)) (node (lf 15638012101) (lf 9150404810258172526636) (lf 15638012101) (lf 15638012101)) (node (lf 9076870068535266164902) (lf 9127583804) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 2056439) (lf 891789701160681484) (lf 2056439) (lf 2056439))))) (node (node (node (node (lf 1106053) (lf 8657838145) (lf 1062930885047582740) (lf 1106053)) (node (lf 1368103) (lf 900827140072210486) (lf 9003056040948131495986) (lf 1368103)) (node (lf 13893197963) (lf 927836086876094508) (lf 13893197963) (lf 13893197963)) (node (lf 136905372803273) (lf 127558315212904) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 24740957888523) (lf 3457327) (lf 118760812904522) (lf 24740957888523)) (node (lf 11745468561) (lf 1008923977362178134) (lf 1044953873959944260) (lf 11745468561)) (node (lf 1089990970954113218) (lf 9150666020136072118318) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 16040943791) (lf 1004418175557320724) (lf 16040943791) (lf 16040943791))) (node (node (lf 12013723795) (lf 3490139) (lf 1044953870201847820) (lf 12013723795)) (node (lf 991289) (lf 7896071233846752313360) (lf 991289) (lf 991289)) (node (lf 120410684874907) (lf 9298059838636526469184) (lf 120410684874907) (lf 120410684874907)) (node (lf 8121147507) (lf 105015708975160) (lf 8121147507) (lf 8121147507))) (node (node (lf 85837127663781805736280084) (lf 878287698908119056) (lf 972892978165727252) (lf 85837127663781805736280084)) (node (lf 1613893) (lf 8265006121918684200988) (lf 1613893) (lf 1613893)) (node (lf 106994141370981130044981282) (lf 1008926169741606996) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 68727732084845) (lf 1062960569982378058) (lf 68727732084845) (lf 68727732084845)))) (node (node (node (lf 10000343173) (lf 3260675) (lf 891806193835098154) (lf 10000343173)) (node (lf 162734700691494) (lf 1080971125435793466) (lf 8117513249515194957880) (lf 162734700691494)) (node (lf 1810573) (lf 9298140892434703007788) (lf 1810573) (lf 1810573)) (node (lf 16846266603) (lf 1004400582834143244) (lf 16846266603) (lf 16846266603))) (node (node (lf 11610988677) (lf 3326269) (lf 1099005861554978920) (lf 11610988677)) (node (lf 63225878470707) (lf 6715317483540607893520) (lf 8560280150977884684358) (lf 63225878470707)) (node (lf 12544200348022960848916) (lf 7896107283534492270646) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 16175194345) (lf 105014501015590) (lf 16175194345) (lf 16175194345))) (node (node (lf 85771907383428) (lf 3260771) (lf 6567806583544469602324) (lf 85771907383428)) (node (lf 138001260044443) (lf 1116971880478834704) (lf 138001260044443) (lf 138001260044443)) (node (lf 53332555767837) (lf 8265123235300205346880) (lf 53332555767837) (lf 53332555767837)) (node (lf 9150697582724241866934) (lf 108864469516348) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 270359) (lf 878296495806578716) (lf 9002956955159259398182) (lf 270359)) (node (lf 98531217821732469624815622) (lf 9298086840443081441308) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7852630117) (lf 8855446081551400173658) (lf 7852630117) (lf 7852630117)) (node (lf 139105067245805) (lf 127557845901416) (lf 139105067245805) (lf 139105067245805)))) (node (node (node (lf 11208351879) (lf 3277077) (lf 882806691161735224) (lf 11208351879)) (node (lf 1053944579064430763) (lf 1080969471201902627) (lf 1098986069003108412) (lf 1053944579064430763)) (node (lf 1695945) (lf 9297996778346138517550) (lf 1695945) (lf 1695945)) (node (lf 13429734148749317144620) (lf 122610043158540) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 13892706443) (lf 3211591) (lf 972870987395973132) (lf 13892706443)) (node (lf 1466517) (lf 774698306382430224) (lf 1044956074325377116) (lf 1466517)) (node (lf 135804116164807) (lf 9298239977124063477814) (lf 135804116164807) (lf 135804116164807)) (node (lf 16577896691) (lf 1004403883382341674) (lf 16577896691) (lf 16577896691))) (node (node (lf 153933775552532) (lf 3539313) (lf 8560090972305744085012) (lf 153933775552532)) (node (lf 11658900736126696767516) (lf 774704903452196892) (lf 11658900736126696767516) (lf 11658900736126696767516)) (node (lf 139103322218653) (lf 1008916274136907848) (lf 139103322218653) (lf 139103322218653)) (node (lf 141303956283625) (lf 1004413780731969604) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 1269903) (lf 878297596391964716) (lf 7453367404769078444074) (lf 1269903)) (node (lf 180324806475844) (lf 9298239962830412316700) (lf 180324806475844) (lf 180324806475844)) (node (lf 7449927719) (lf 76974941528076) (lf 7449927719) (lf 7449927719)) (node (lf 1056831) (lf 1062977062656868447) (lf 1056831) (lf 1056831)))) (node (node (node (lf 5033271307) (lf 3473695) (lf 129751499767868) (lf 5033271307)) (node (lf 15906218125) (lf 981897981551394894) (lf 972886384317087812) (lf 15906218125)) (node (lf 16175079625) (lf 8265069182209072152622) (lf 16175079625) (lf 16175079625)) (node (lf 9298240007368016167084) (lf 801722103908155412) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 10805715081) (lf 3539279) (lf 909804095509331980) (lf 10805715081)) (node (lf 135801968320663) (lf 9297942718657935556624) (lf 135801968320663) (lf 135801968320663)) (node (lf 1794139) (lf 1135009369000935482) (lf 1794139) (lf 1794139)) (node (lf 68727329300565) (lf 1099000916034355242) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 14698111123) (lf 3441021) (lf 1044916484390223892) (lf 14698111123)) (node (lf 96718788228421268288241696) (lf 819740899725983772) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 12987084341976450695200) (lf 981897974504915022) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 8389615707) (lf 945864779774967878) (lf 8389615707) (lf 8389615707))) (node (node (lf 794657) (lf 1135001672419401772) (lf 1098976173398392882) (lf 794657)) (node (lf 128106595131529) (lf 837764094328520748) (lf 128106595131529) (lf 128106595131529)) (node (lf 7584161895) (lf 122608700948548) (lf 7584161895) (lf 7584161895)) (node (lf 2023663) (lf 990868892963012620) (lf 2023663) (lf 2023663))))) (node (node (node (node (lf 1138823) (lf 17249050817) (lf 91268592402470) (lf 1138823)) (node (lf 56628540203047) (lf 981891933365026870) (lf 945857082320977976) (lf 56628540203047)) (node (lf 8634058124478159274122) (lf 9150512896649229615148) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1117020816129425608) (lf 134153237495924) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 9887652990688889487364) (lf 3277107) (lf 990907375869984850) (lf 9887652990688889487364)) (node (lf 16174669969) (lf 1008926176385433690) (lf 8707854102468317904964) (lf 16174669969)) (node (lf 8929206034056095482002) (lf 7379535399074901999670) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 8855513644349823500462) (lf 990873288258060308) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 14161436819) (lf 3277149) (lf 8707854071681992327180) (lf 14161436819)) (node (lf 16711688377) (lf 9150449830861283524624) (lf 16711688377) (lf 16711688377)) (node (lf 8191345281055680184474) (lf 8855365002464456196160) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 7986896983) (lf 1004413779926663224) (lf 7986896983) (lf 7986896983))) (node (node (lf 121506572230797) (lf 864770297587589136) (lf 990910675210174484) (lf 121506572230797)) (node (lf 97926681115941660810297348) (lf 7600959364060951412764) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1876163) (lf 1080987063388209236) (lf 1876163) (lf 1876163)) (node (lf 70926889492573) (lf 122610043732050) (lf 70926889492573) (lf 70926889492573)))) (node (node (node (lf 1155205) (lf 3326211) (lf 1044928581165973546) (lf 1155205)) (node (lf 58827831894059) (lf 900825483422752832) (lf 1062968271664152632) (lf 58827831894059)) (node (lf 1062970471896088716) (lf 9150666019036560490540) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 16040943787) (lf 76972189777932) (lf 16040943787) (lf 16040943787))) (node (node (lf 1140973579) (lf 3440961) (lf 6567707499954620760076) (lf 1140973579)) (node (lf 11289920813158002606098) (lf 702640712344371216) (lf 990910678834053194) (lf 11289920813158002606098)) (node (lf 65426781003847) (lf 9298059833138968330294) (lf 65426781003847) (lf 65426781003847)) (node (lf 1974509) (lf 1004413778718703654) (lf 1974509) (lf 1974509))) (node (node (lf 450583) (lf 3178861) (lf 7305676346494193844244) (lf 450583)) (node (lf 1126004372998013082) (lf 9298140877041540218896) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 12839366271999406669852) (lf 8855446067257749012544) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 70926621122665) (lf 122609640030268) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 221199) (lf 878307490923020316) (lf 9003001991155533185062) (lf 221199)) (node (lf 127008023060679) (lf 1080949679992766492) (lf 127008023060679) (lf 127008023060679)) (node (lf 16443580645) (lf 9298239996915272777818) (lf 16443580645) (lf 16443580645)) (node (lf 141304224653533) (lf 129757339123820) (lf 141304224653533) (lf 141304224653533)))) (node (node (node (lf 13356032135) (lf 3424537) (lf 118759604944952) (lf 13356032135)) (node (lf 1417261) (lf 1116999922857476160) (lf 120960775323708) (lf 1417261)) (node (lf 15101190345) (lf 7896071250339426730030) (lf 15101190345) (lf 15101190345)) (node (lf 139104396091627) (lf 1044912086343999500) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 1187857) (lf 3457353) (lf 7231925394598193938444) (lf 1187857)) (node (lf 2007225) (lf 9150359758868735950864) (lf 1099005866923688040) (lf 2007225)) (node (lf 9076798002144061472918) (lf 8265006138411358617658) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 16577880275) (lf 1004410480452206634) (lf 16577880275) (lf 16577880275))) (node (node (lf 153935386247188) (lf 3309941) (lf 7305739396888977145876) (lf 153935386247188)) (node (lf 516155) (lf 8855211860285916020764) (lf 516155) (lf 516155)) (node (lf 794719) (lf 8043744296414825070664) (lf 794719) (lf 794719)) (node (lf 141303956185305) (lf 118760409915460) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 1564823) (lf 900814488306475052) (lf 9002893906963499352106) (lf 1564823)) (node (lf 110514274869385) (lf 783720898799976492) (lf 110514274869385) (lf 110514274869385)) (node (lf 16577798375) (lf 122605479723028) (lf 16577798375) (lf 16577798375)) (node (lf 974959) (lf 1099008066416705644) (lf 974959) (lf 974959)))) (node (node (node (lf 5033517067) (lf 3424553) (lf 118760410251332) (lf 5033517067)) (node (lf 61026049777679) (lf 1135020368882270286) (lf 9002902928456405270596) (lf 61026049777679)) (node (lf 1080987069697294480) (lf 963865983540953134) (lf 1080987069697294480) (lf 1080987069697294480)) (node (lf 7584211023) (lf 105013293056020) (lf 7584211023) (lf 7584211023))) (node (node (lf 1543675923) (lf 3293523) (lf 1062926485121630220) (lf 1543675923)) (node (lf 9076653869361651826838) (lf 8855256889685120040976) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 50033349713947) (lf 8855446063959214129210) (lf 50033349713947) (lf 50033349713947)) (node (lf 13724918087124272316500) (lf 882810542271004722) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 8043618171440365453450) (lf 3359103) (lf 7453367392674450538516) (lf 8043618171440365453450)) (node (lf 17248559289) (lf 7084387479601361141788) (lf 17248559289) (lf 17248559289)) (node (lf 15101304993) (lf 1135020364117213262) (lf 15101304993) (lf 15101304993)) (node (lf 8255135803) (lf 1004423676470984774) (lf 8255135803) (lf 8255135803))) (node (node (lf 10805813393) (lf 878307492130979886) (lf 8560172053591711318066) (lf 10805813393)) (node (lf 128107668906121) (lf 7379562415175108132908) (lf 128107668906121) (lf 128107668906121)) (node (lf 7584161893) (lf 122609103601738) (lf 7584161893) (lf 7584161893)) (node (lf 1958079) (lf 747678911131074580) (lf 1958079) (lf 1958079)))))) (node (node (node (node (node (lf 286725) (lf 8658067553) (lf 882786899952435220) (lf 286725)) (node (lf 1008911880453062800) (lf 981891932828155950) (lf 972892980178993202) (lf 1008911880453062800)) (node (lf 12175328519692063694914) (lf 9150449846254446313516) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 7584161865) (lf 14496628831) (lf 7584161865) (lf 7584161865))) (node (node (lf 11476787339) (lf 3244331) (lf 909835985507401798) (lf 11476787339)) (node (lf 16040452267) (lf 123158389325908) (lf 8707773037675025088580) (lf 16040452267)) (node (lf 50033618214931) (lf 1135002771931168814) (lf 50033618214931) (lf 50033618214931)) (node (lf 7449731119) (lf 1004410478975811604) (lf 7449731119) (lf 7449731119))) (node (node (lf 3422773267) (lf 3424599) (lf 8117450174931155845132) (lf 3422773267)) (node (lf 66524816023607) (lf 837748701165731856) (lf 66524816023607) (lf 66524816023607)) (node (lf 104576584825607806998102042) (lf 7600959383852160712768) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 16980549875) (lf 122610043469874) (lf 16980549875) (lf 16980549875))) (node (node (lf 51129505521677) (lf 3539327) (lf 8707745989688981749780) (lf 51129505521677)) (node (lf 581699) (lf 9150422815860589019164) (lf 581699) (lf 581699)) (node (lf 876645) (lf 9150593980134220103758) (lf 876645) (lf 876645)) (node (lf 16846315739) (lf 1004418179181199434) (lf 16846315739) (lf 16846315739)))) (node (node (node (lf 1597587) (lf 17248952513) (lf 1044926382142717990) (lf 1597587)) (node (lf 127005875298439) (lf 878307492936286266) (lf 7748515317645549535288) (lf 127005875298439)) (node (lf 14832722117) (lf 1116987273641623596) (lf 14832722117) (lf 14832722117)) (node (lf 7315742795) (lf 860278797688422412) (lf 7315742795) (lf 7315742795))) (node (node (lf 10537246859) (lf 3522871) (lf 127557845450856) (lf 10537246859)) (node (lf 105564794618000) (lf 1117015865977405536) (lf 7748542346939895201862) (lf 105564794618000)) (node (lf 46734814781461) (lf 7379562420672666271798) (lf 46734814781461) (lf 46734814781461)) (node (lf 1657386792662171752) (lf 1062930883168428052) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 46731190509587) (lf 3440993) (lf 6567788569145960087572) (lf 46731190509587)) (node (lf 67624059232299) (lf 9150485859658302554128) (lf 67624059232299) (lf 67624059232299)) (node (lf 53332555817045) (lf 1008911876090396736) (lf 53332555817045) (lf 53332555817045)) (node (lf 16712130775) (lf 1004423675531460664) (lf 16712130775) (lf 16712130775))) (node (node (lf 720662262378037388) (lf 107212048072720) (lf 9003001981259928535060) (lf 720662262378037388)) (node (lf 47834058006599) (lf 9298059818845317169180) (lf 47834058006599) (lf 47834058006599)) (node (lf 1925315) (lf 1135043453861691476) (lf 1925315) (lf 1925315)) (node (lf 68726792364093) (lf 1062964973599031378) (lf 68726792364093) (lf 68726792364093)))) (node (node (node (lf 2617368583) (lf 3375377) (lf 882803392626851890) (lf 2617368583)) (node (lf 96218878664843) (lf 105558753935395) (lf 9003074058645175894072) (lf 96218878664843)) (node (lf 12322920488879339945998) (lf 819750795330633774) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 1941613) (lf 891789698409218060) (lf 1941613) (lf 1941613))) (node (node (lf 5301723143) (lf 3178821) (lf 7748299120674179547148) (lf 5301723143)) (node (lf 12550824083) (lf 9150287701274697891856) (lf 9003074068540780544074) (lf 12550824083)) (node (lf 12618104422856248672278) (lf 1116992771199762486) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 8255348851) (lf 1044940128051331110) (lf 8255348851) (lf 8255348851))) (node (node (lf 14429642899) (lf 3211631) (lf 6789203541226405904404) (lf 14429642899)) (node (lf 68723570860077) (lf 9298275985030361579536) (lf 68723570860077) (lf 68723570860077)) (node (lf 139103322218715) (lf 9298276011418640646208) (lf 139103322218715) (lf 139103322218715)) (node (lf 13872528070710259417144) (lf 127556167467068) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 86441664369572614215221262) (lf 107212853379100) (lf 828755793951522858) (lf 86441664369572614215221262)) (node (lf 8486466157489772093634) (lf 8855419025868775440412) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 16443547845) (lf 9298276037806919712880) (lf 16443547845) (lf 16443547845)) (node (lf 1153060609606910172) (lf 1044956072647655516) (lf 1153060609606910172) (lf 1153060609606910172)))) (node (node (node (lf 109960357789828) (lf 3391773) (lf 107761266884668) (lf 109960357789828)) (node (lf 1417387) (lf 981894683016511560) (lf 1062970465587003452) (lf 1417387)) (node (lf 16174932113) (lf 9298023799943902789678) (lf 16174932113) (lf 16174932113)) (node (lf 16175177957) (lf 860278798225293332) (lf 16175177957) (lf 16175177957))) (node (node (lf 149535729000460) (lf 3260747) (lf 8707664920497642422284) (lf 149535729000460)) (node (lf 31339772796967) (lf 7600842263873569800208) (lf 9003074085033454960744) (lf 31339772796967)) (node (lf 136904298930377) (lf 8265042167208377647162) (lf 136904298930377) (lf 136904298930377)) (node (lf 9224480056519836713138) (lf 122610043404330) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 6107127827) (lf 3506553) (lf 8560117993903508357140) (lf 6107127827)) (node (lf 1564855) (lf 7084333436405832597532) (lf 1564855) (lf 1564855)) (node (lf 1827035) (lf 9150566955237920948296) (lf 1827035) (lf 1827035)) (node (lf 9445854497302812360888) (lf 1044942872669577284) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 1318945) (lf 107213927120940) (lf 8707908131370195288106) (lf 1318945)) (node (lf 119310502125705) (lf 819749695819005996) (lf 119310502125705) (lf 119310502125705)) (node (lf 16577781959) (lf 122607895642168) (lf 16577781959) (lf 16577781959)) (node (lf 2105583) (lf 828739306377379852) (lf 2105583) (lf 2105583))))) (node (node (node (node (lf 155659) (lf 8658034753) (lf 118757189025812) (lf 155659)) (node (lf 1417349) (lf 1135014320159031342) (lf 8560280139982768406578) (lf 1417349)) (node (lf 99740291233317385788735498) (lf 8855337969871575646252) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 136904835915977) (lf 122610311561308) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 7453250302387237781643) (lf 3359023) (lf 1062958372838277190) (lf 7453250302387237781643)) (node (lf 131403384971431) (lf 136352529055828) (lf 8560235113882099269700) (lf 131403384971431)) (node (lf 102158438020455122562727954) (lf 8855446057362144362542) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 16175194319) (lf 1004413777510744084) (lf 16175194319) (lf 16175194319))) (node (node (lf 10403094675) (lf 3391835) (lf 8560199054298754662412) (lf 10403094675)) (node (lf 532537) (lf 7379562399781945344016) (lf 532537) (lf 532537)) (node (lf 138003542139083) (lf 8265042170506912530496) (lf 138003542139083) (lf 138003542139083)) (node (lf 16980549861) (lf 1062954527366152242) (lf 16980549861) (lf 16980549861))) (node (node (lf 51131384569869) (lf 119859854393379) (lf 972888580119150612) (lf 51131384569869)) (node (lf 1630403) (lf 864776895999770652) (lf 1630403) (lf 1630403)) (node (lf 876611) (lf 1008923970718318676) (lf 876611) (lf 876611)) (node (lf 16846119099) (lf 990902975072010314) (lf 16846119099) (lf 16846119099)))) (node (node (node (lf 4630618117) (lf 3219847) (lf 828755799051796522) (lf 4630618117)) (node (lf 126456052375686) (lf 963877535123947578) (lf 972886383511781432) (lf 126456052375686)) (node (lf 1941701) (lf 8265123224305089069100) (lf 1941701) (lf 1941701)) (node (lf 8255266891) (lf 765688908842614796) (lf 8255266891) (lf 8255266891))) (node (node (lf 11611021453) (lf 3506491) (lf 1062970467466182748) (lf 11611021453)) (node (lf 131954281660560) (lf 1135043458626453624) (lf 9002956972751445442630) (lf 131954281660560)) (node (lf 64327672045589) (lf 8855301946572114755638) (lf 64327672045589) (lf 64327672045589)) (node (lf 132507192107241) (lf 860285396503117862) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 10182981046450943836164) (lf 3539297) (lf 972868788909555732) (lf 10182981046450943836164)) (node (lf 94905178124557991190806554) (lf 981863889644453904) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 51133398294557) (lf 8265105220901695832128) (lf 51133398294557) (lf 51133398294557)) (node (lf 16577781975) (lf 107764957872188) (lf 16577781975) (lf 16577781975))) (node (node (lf 990878240020267148) (lf 1080971122617221136) (lf 972885282792177702) (lf 990878240020267148)) (node (lf 56630687883271) (lf 8265069172313467502620) (lf 56630687883271) (lf 56630687883271)) (node (lf 7315726437) (lf 9150593984532266614870) (lf 7315726437) (lf 7315726437)) (node (lf 114852675792889672121417788) (lf 120960776134748) (lf 114852675792889672121417788) (lf 114852675792889672121417788)))) (node (node (node (lf 10134560903) (lf 3490065) (lf 1062947377721999410) (lf 10134560903)) (node (lf 102816082649227) (lf 981890277923381312) (lf 990899676335603772) (lf 102816082649227)) (node (lf 13893165199) (lf 7084387489496965791790) (lf 13893165199) (lf 13893165199)) (node (lf 68727060930605) (lf 1004418175020449804) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 11745239183) (lf 3293509) (lf 7231871351402665394188) (lf 11745239183)) (node (lf 1515699) (lf 7084324422609508073488) (lf 8560280157574954451026) (lf 1515699)) (node (lf 119311441748119) (lf 9150593966940080570422) (lf 119311441748119) (lf 119311441748119)) (node (lf 8255332435) (lf 1099000915765919782) (lf 8255332435) (lf 8255332435))) (node (node (lf 963870385950048390) (lf 3457393) (lf 7748434233061047418900) (lf 963870385950048390)) (node (lf 68723839311901) (lf 7084324429206577840156) (lf 68723839311901) (lf 68723839311901)) (node (lf 139103053766813) (lf 8855365006862502707272) (lf 139103053766813) (lf 139103053766813)) (node (lf 136905775456473) (lf 891820484734795844) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 1564833) (lf 1080971123422527516) (lf 909820588183748650) (lf 1564833)) (node (lf 8486466157489704943750) (lf 9150593952646429409308) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7449944167) (lf 14967046207) (lf 7449944167) (lf 7449944167)) (node (lf 1056887) (lf 1098999263142838335) (lf 1056887) (lf 1056887)))) (node (node (node (lf 1006739467) (lf 3359007) (lf 14496628796) (lf 1006739467)) (node (lf 15906218155) (lf 1135017070347386952) (lf 1099008059235991612) (lf 15906218155)) (node (lf 1974497) (lf 8855337970971087274030) (lf 1974497) (lf 1974497)) (node (lf 16980484325) (lf 765693306889125908) (lf 16980484325) (lf 16980484325))) (node (node (lf 9731940489) (lf 3440975) (lf 8117396131735627300876) (lf 9731940489)) (node (lf 135802102669463) (lf 8264925050528321617936) (lf 135802102669463) (lf 135802102669463)) (node (lf 136354006221000) (lf 981886979388637242) (lf 136354006221000) (lf 136354006221000)) (node (lf 68727597867109) (lf 1044940128319766570) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 12550643867) (lf 3375485) (lf 891794094777925652) (lf 12550643867)) (node (lf 70922862567481) (lf 9297942725255005323292) (lf 70922862567481) (lf 70922862567481)) (node (lf 70925010313249) (lf 9150666034429723279432) (lf 70925010313249) (lf 70925010313249)) (node (lf 9445854496202495295672) (lf 1098986074036666436) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 6509830173) (lf 1080958476085649452) (lf 118759201669170) (lf 6509830173)) (node (lf 13490495625) (lf 9297978762848117375020) (lf 13490495625) (lf 13490495625)) (node (lf 1908841) (lf 14966390844) (lf 1908841) (lf 1908841)) (node (lf 2056431) (lf 909804099670196236) (lf 2056431) (lf 2056431))))) (node (node (node (node (lf 1138821) (lf 17249050873) (lf 1098959682066612244) (lf 1138821)) (node (lf 3691372583) (lf 927848737836482614) (lf 9003074055346641010738) (lf 3691372583)) (node (lf 15772377291) (lf 7896134299634698403884) (lf 15772377291) (lf 15772377291)) (node (lf 9150666052579048063176) (lf 129755190984812) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 15944059559941) (lf 3506479) (lf 1044946173352017994) (lf 15944059559941)) (node (lf 16174669997) (lf 1080981571400237142) (lf 1062968272469459012) (lf 16174669997)) (node (lf 981902380672499858) (lf 9298239972726016966702) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 16040911055) (lf 118760074805268) (lf 16040911055) (lf 16040911055))) (node (node (lf 14161207443) (lf 3539291) (lf 1062968268711362572) (lf 14161207443)) (node (lf 12953526455) (lf 8043645186436697161744) (lf 12953526455) (lf 12953526455)) (node (lf 138003407855771) (lf 927847081992372288) (lf 138003407855771) (lf 138003407855771)) (node (lf 8121147495) (lf 122607895019576) (lf 8121147495) (lf 8121147495))) (node (node (lf 85837127663781805736280076) (lf 878296495001272336) (lf 8117513229723985657876) (lf 85837127663781805736280076)) (node (lf 11953940565910847266882) (lf 8855301932278463594524) (lf 11953940565910847266882) (lf 11953940565910847266882)) (node (lf 1892581) (lf 1080983764853276756) (lf 1892581) (lf 1892581)) (node (lf 68727732019293) (lf 1062972121162809418) (lf 68727732019293) (lf 68727732019293)))) (node (node (node (lf 1122437) (lf 3285391) (lf 909820592344612906) (lf 1122437)) (node (lf 19865075768) (lf 1116999922454822970) (lf 9002956965054864048184) (lf 19865075768)) (node (lf 1941645) (lf 8855446056262632734764) (lf 1941645) (lf 1941645)) (node (lf 15906726091) (lf 860288693293219852) (lf 15906726091) (lf 15906726091))) (node (node (lf 11611119757) (lf 3350935) (lf 1099008060578234476) (lf 11611119757)) (node (lf 63225878437907) (lf 6862891436130552741904) (lf 9003002008747719229510) (lf 63225878437907)) (node (lf 12544308438262509879316) (lf 8265042165009354391606) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 1974511) (lf 882810541465698342) (lf 1974511) (lf 1974511))) (node (node (lf 1237015) (lf 3309923) (lf 6789167512429386874900) (lf 1237015)) (node (lf 855786745484361882) (lf 1134986279256752144) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 68725987057693) (lf 8855419045659984740416) (lf 68725987057693) (lf 68725987057693)) (node (lf 2039929) (lf 111057050353724) (lf 2039929) (lf 2039929))) (node (node (lf 270351) (lf 878297595318222876) (lf 990910676418134054) (lf 270351)) (node (lf 98531217821735768159698950) (lf 963856087936303132) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 7315693637) (lf 9150593986731289870426) (lf 7315693637) (lf 7315693637)) (node (lf 139105067245789) (lf 127558315868264) (lf 139105067245789) (lf 139105067245789)))) (node (node (node (lf 13355835527) (lf 3293461) (lf 891813890416492600) (lf 13355835527)) (node (lf 1053937981860438154) (lf 1080971125838446656) (lf 118760812396604) (lf 1053937981860438154)) (node (lf 1843407) (lf 7379562416274619760686) (lf 1843407) (lf 1843407)) (node (lf 13429788193594314407980) (lf 990868890211549196) (lf 13429788193594314407980) (lf 13429788193594314407980))) (node (node (lf 11745222791) (lf 3293511) (lf 8560054939110678544396) (lf 11745222791)) (node (lf 2007219) (lf 7895981161854204739600) (lf 1062970472834891868) (lf 2007219)) (node (lf 9076798002144061571270) (lf 9298276005921082507318) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 16846332147) (lf 105014769451050) (lf 16846332147) (lf 16846332147))) (node (node (lf 1261038684136980500) (lf 3178869) (lf 9002812830075578630164) (lf 1261038684136980500)) (node (lf 11658900736126696652828) (lf 7895981168451274506268) (lf 11658900736126696652828) (lf 11658900736126696652828)) (node (lf 16980353181) (lf 1080973869248577608) (lf 16980353181) (lf 16980353181)) (node (lf 141303956283609) (lf 945863686705791044) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 1564827) (lf 878301994438541356) (lf 972885283060613162) (lf 1564827)) (node (lf 180326886875206) (lf 9298275991627431346204) (lf 180326886875206) (lf 180326886875206)) (node (lf 7986798663) (lf 122604942852108) (lf 7986798663) (lf 7986798663)) (node (lf 1007735) (lf 1099005860212703295) (lf 1007735) (lf 1007735)))) (node (node (node (lf 2885804043) (lf 3490079) (lf 134149546344508) (lf 2885804043)) (node (lf 1433647) (lf 1008919579315667022) (lf 8117459212916736180292) (lf 1433647)) (node (lf 15101141137) (lf 8855364992568851546158) (lf 15101141137) (lf 15101141137)) (node (lf 1957999) (lf 1004400583371014164) (lf 1957999) (lf 1957999))) (node (node (lf 1187977) (lf 3162451) (lf 945832893065166860) (lf 1187977)) (node (lf 7010591510958326464662) (lf 6863008529720864587792) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 51133398278219) (lf 8265105217603160948794) (lf 51133398278219) (lf 51133398278219)) (node (lf 112434676557187077582389332) (lf 860288695843356722) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 12550627467) (lf 3473789) (lf 1062930883168141332) (lf 12550627467)) (node (lf 11806492703664705601568) (lf 8264961085922410414108) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 12987084341976450695200) (lf 1008919572671791182) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 8389615675) (lf 118760544919622) (lf 8389615675) (lf 8389615675))) (node (node (lf 4362346513) (lf 1135014320024813612) (lf 7453367409167124955186) (lf 4362346513)) (node (lf 15638143177) (lf 8264979109117012951084) (lf 15638143177) (lf 15638143177)) (node (lf 66527500755017) (lf 108864470057030) (lf 66527500755017) (lf 66527500755017)) (node (lf 2023647) (lf 1044912088491556876) (lf 2023647) (lf 2023647))))) (node (node (node (node (lf 1204359) (lf 17249018097) (lf 882796795557085222) (lf 1204359)) (node (lf 56628003266567) (lf 1008913531129298998) (lf 118759604322360) (lf 56628003266567)) (node (lf 1663173) (lf 963864884029325356) (lf 1663173) (lf 1663173)) (node (lf 1117024664621465800) (lf 134149546344543) (lf 1117024664621465800) (lf 1117024664621465800))) (node (node (lf 9887652997286160605194) (lf 3326259) (lf 1044950571398529106) (lf 9887652997286160605194)) (node (lf 12953428113) (lf 1080983770423492698) (lf 9003002007648207601732) (lf 12953428113)) (node (lf 51132995625029) (lf 7600896327959819272246) (lf 51132995625029) (lf 51132995625029)) (node (lf 1974385) (lf 1004423673115541524) (lf 1974385) (lf 1974385))) (node (node (lf 7748434236364146507923) (lf 3342685) (lf 9003001976861882023948) (lf 7748434236364146507923)) (node (lf 136352328261814) (lf 9298023783451228373008) (lf 136352328261814) (lf 136352328261814)) (node (lf 9224371956933029675162) (lf 9150512907644345892928) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 7986798647) (lf 945860937456959544) (lf 7986798647) (lf 7986798647))) (node (node (lf 88521223348365) (lf 864770297789153296) (lf 1044953870738718740) (lf 88521223348365)) (node (lf 11953940565910645915652) (lf 900805693018800156) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 1925351) (lf 1117015860944044116) (lf 1925351) (lf 1925351)) (node (lf 70926889492541) (lf 990907373118521426) (lf 70926889492541) (lf 70926889492541)))) (node (node (node (lf 1220741) (lf 3178765) (lf 1062942979675488298) (lf 1220741)) (node (lf 90068884532267570048622626) (lf 900827140743299136) (lf 1098997068683182136) (lf 90068884532267570048622626)) (node (lf 1695823) (lf 9298239971626505338924) (lf 1695823) (lf 1695823)) (node (lf 16846250187) (lf 122604942229516) (lf 16846250187) (lf 16846250187))) (node (node (lf 1140973575) (lf 3473729) (lf 6789068428839538032652) (lf 1140973575)) (node (lf 11289920815357025861650) (lf 7895909104260166680592) (lf 1044953874362597450) (lf 11289920815357025861650)) (node (lf 47834326425623) (lf 8265069186607118663734) (lf 47834326425623) (lf 47834326425623)) (node (lf 17248952553) (lf 1004418176765280294) (lf 17248952553) (lf 17248952553))) (node (node (lf 712727) (lf 3244397) (lf 7453250299084138692628) (lf 712727)) (node (lf 35738222026797) (lf 9150593946049359642640) (lf 35738222026797) (lf 35738222026797)) (node (lf 12839492374438441861148) (lf 9150593972437638709312) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 66528306077753) (lf 14497079356) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 778267) (lf 900827138327379996) (lf 7231925411090868355114) (lf 778267)) (node (lf 118210990497927) (lf 1116978477548601372) (lf 118210990497927) (lf 118210990497927)) (node (lf 15638241477) (lf 9298276025712291807322) (lf 15638241477) (lf 15638241477)) (node (lf 139104664527069) (lf 134154915053631) (lf 139104664527069) (lf 139104664527069)))) (node (node (node (lf 7305658333200028598407) (lf 3473689) (lf 990893082218823736) (lf 7305658333200028598407)) (node (lf 33538124898317) (lf 1135014321366990912) (lf 127557845188668) (lf 33538124898317)) (node (lf 16174932169) (lf 8043645202929371578414) (lf 16174932169) (lf 16174932169)) (node (lf 16175177963) (lf 1062954524816015372) (lf 16175177963) (lf 16175177963))) (node (node (lf 1224996691971784716) (lf 3539273) (lf 7453286323483111211020) (lf 1224996691971784716)) (node (lf 16443187349) (lf 9297933711458680799248) (lf 1099008065946943596) (lf 16443187349)) (node (lf 9076798001593970114710) (lf 8855301948771138011194) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16577880243) (lf 891817740988891178) (lf 16577880243) (lf 16577880243))) (node (node (lf 1269787) (lf 3252619) (lf 7453313349478921994260) (lf 1269787)) (node (lf 516151) (lf 9150359765465805717532) (lf 516151) (lf 516151)) (node (lf 778331) (lf 8265105225299742343240) (lf 778331) (lf 778331)) (node (lf 141303956185273) (lf 122610043617348) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 1826967) (lf 900827139401121836) (lf 990910676686569514) (lf 1826967)) (node (lf 14564270279) (lf 8855220876281263800364) (lf 14564270279) (lf 14564270279)) (node (lf 15638257863) (lf 122606687682598) (lf 15638257863) (lf 15638257863)) (node (lf 909407) (lf 666609719791747084) (lf 909407) (lf 909407)))) (node (node (node (lf 9597722763) (lf 3457321) (lf 990899679288590404) (lf 9597722763)) (node (lf 11142328850567594852366) (lf 117660831105108) (lf 7748542345840383574084) (lf 11142328850567594852366)) (node (lf 1728595) (lf 981880382318870574) (lf 1728595) (lf 1728595)) (node (lf 7584210991) (lf 81370236289044) (lf 7584210991) (lf 7584210991))) (node (node (lf 1812111379) (lf 3391829) (lf 1098955282677465100) (lf 1812111379)) (node (lf 9076653868811560468630) (lf 9150404794865009737744) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 67626072629275) (lf 9298167921729048674362) (lf 67626072629275) (lf 67626072629275)) (node (lf 13724936101522781798484) (lf 1004410480989077554) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 1286173) (lf 3383707) (lf 7748515297854340235284) (lf 1286173)) (node (lf 17248559265) (lf 7379535384781250838556) (lf 17248559265) (lf 17248559265)) (node (lf 17248821465) (lf 8265105228598277226574) (lf 17248821465) (lf 17248821465)) (node (lf 16980599027) (lf 1044943972181205062) (lf 16980599027) (lf 16980599027))) (node (node (lf 12953329821) (lf 900827139535339566) (lf 8707746006181656166450) (lf 12953329821)) (node (lf 8560262138234951729288) (lf 7600923344060025405484) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 8121032805) (lf 115461539823698) (lf 8121032805) (lf 8121032805)) (node (lf 9445859000902036996286) (lf 765693309640589332) (lf 9445859000902036996286) (lf 9445859000902036996286)))))) (node (node (node (node (node (lf 548869) (lf 8658067521) (lf 891794099207192596) (lf 548869)) (node (lf 319523) (lf 1008913530592428078) (lf 9002956961756329164850) (lf 319523)) (node (lf 12175256455500754599946) (lf 9298023798844391161900) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 8121032777) (lf 14967046280) (lf 8121032777) (lf 8121032777))) (node (node (lf 11476885643) (lf 3260715) (lf 945864782526431302) (lf 11476885643)) (node (lf 11745419407) (lf 131948912214051) (lf 9002920942854914785348) (lf 11745419407)) (node (lf 102158438020456222141603906) (lf 8265105211006091182126) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 110620845065368920025317422) (lf 891794096455729172) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 5570256915) (lf 3490135) (lf 8560172032700990390284) (lf 5570256915)) (node (lf 466999) (lf 8855274904083629555728) (lf 466999) (lf 466999)) (node (lf 121510733439179) (lf 900825484228100160) (lf 121510733439179) (lf 121510733439179)) (node (lf 139104933028069) (lf 990896933328093234) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 33537050976269) (lf 107215269134371) (lf 9002893894868871446548) (lf 33537050976269)) (node (lf 614467) (lf 9297996768450533867548) (lf 614467) (lf 614467)) (node (lf 942181) (lf 9298167932724164952142) (lf 942181) (lf 942181)) (node (lf 16846315707) (lf 118760813355082) (lf 16846315707) (lf 16846315707)))) (node (node (node (lf 873778601320824964) (lf 17248821441) (lf 1062940780652232742) (lf 873778601320824964)) (node (lf 100067236438150) (lf 900827140340645946) (lf 972885284000137272) (lf 100067236438150)) (node (lf 14832722061) (lf 1135001672419541036) (lf 14832722061) (lf 14832722061)) (node (lf 7315742763) (lf 747674510333100044) (lf 7315742763) (lf 7315742763))) (node (node (lf 11610988683) (lf 3359035) (lf 129756868706412) (lf 11610988683)) (node (lf 131954281660588) (lf 1135030264486920288) (lf 972892981521170502) (lf 131954281660588)) (node (lf 64327135158293) (lf 7600923349557583544374) (lf 64327135158293) (lf 64327135158293)) (node (lf 1657395039200723052) (lf 1062972117538930708) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 1946329093) (lf 3473761) (lf 747678906030800916) (lf 1946329093)) (node (lf 67623924949035) (lf 9298059812248247402512) (lf 67623924949035) (lf 67623924949035)) (node (lf 68725987057755) (lf 1080969471202066496) (lf 68725987057755) (lf 68725987057755)) (node (lf 16712130743) (lf 1062954527768805432) (lf 16712130743) (lf 16712130743))) (node (node (lf 8117288054694580748428) (lf 963877532305375248) (lf 9003056024455457079316) (lf 8117288054694580748428)) (node (lf 56630151028807) (lf 927827290783072284) (lf 56630151028807) (lf 56630151028807)) (node (lf 1990851) (lf 8265123247394833252438) (lf 1990851) (lf 1990851)) (node (lf 114852675792889672658419804) (lf 1062964968028889170) (lf 114852675792889672658419804) (lf 114852675792889672658419804)))) (node (node (node (lf 4764917767) (lf 3408145) (lf 891810591881609266) (lf 4764917767)) (node (lf 129204361732267) (lf 107215269298240) (lf 891820483057057852) (lf 129204361732267)) (node (lf 12322920488879339913230) (lf 8264961095818015064110) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 68727060930667) (lf 909804096918732812) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 5301985295) (lf 3195205) (lf 972858892767887372) (lf 5301985295)) (node (lf 16308986035) (lf 9297861653864642740240) (lf 990910679370924114) (lf 16308986035)) (node (lf 12618104422856248573974) (lf 1135007169977679926) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 7852679251) (lf 1062954526560845862) (lf 7852679251) (lf 7852679251))) (node (node (lf 12282159239) (lf 3285391) (lf 801722101559345172) (lf 12282159239)) (node (lf 68723570860061) (lf 6420241642551826022428) (lf 68723570860061) (lf 68723570860061)) (node (lf 123709890977949) (lf 927851480038883400) (lf 123709890977949) (lf 123709890977949)) (node (lf 13872528070710125199416) (lf 129755190755388) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 1319067) (lf 963877533110681628) (lf 7453313361573549899818) (lf 1319067)) (node (lf 7896134315035445444742) (lf 9150566931048665137180) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 2007269) (lf 122605479125012) (lf 2007269) (lf 2007269)) (node (lf 1139548161054703836) (lf 1044956066809110620) (lf 1139548161054703836) (lf 1139548161054703836)))) (node (node (node (lf 109960827576454) (lf 3473693) (lf 108860778528828) (lf 109960827576454)) (node (lf 11611234445) (lf 1008916280780783688) (lf 1098999263142838332) (lf 11611234445)) (node (lf 1843401) (lf 7600959373956556062766) (lf 1843401) (lf 1843401)) (node (lf 16980517101) (lf 747678908379611156) (lf 16980517101) (lf 16980517101))) (node (node (lf 9731956873) (lf 3293515) (lf 9002812825677532119052) (lf 9731956873)) (node (lf 93696104730989123407855638) (lf 783705505637187600) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1117015867454570696) (lf 8855337977568157040698) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 2007157) (lf 990896932791222314) (lf 2007157) (lf 2007157))) (node (node (lf 6107389979) (lf 3539321) (lf 8707691946493453205524) (lf 6107389979)) (node (lf 1564847) (lf 7600842270470639566876) (lf 1564847) (lf 1564847)) (node (lf 1827031) (lf 8855446071655795523656) (lf 1827031) (lf 1827031)) (node (lf 9445854497302812229816) (lf 1062957277017636932) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 270365) (lf 963877534184423468) (lf 9003074050948594499626) (lf 270365)) (node (lf 128106595147913) (lf 8264961094718503436332) (lf 128106595147913) (lf 128106595147913)) (node (lf 16577781927) (lf 9127321660) (lf 16577781927) (lf 16577781927)) (node (lf 2105567) (lf 76974941241356) (lf 2105567) (lf 2105567))))) (node (node (node (node (lf 286739) (lf 8657969249) (lf 990873291009523732) (lf 286739)) (node (lf 1876141) (lf 878304194132918326) (lf 8707854092572713254962) (lf 1876141)) (node (lf 14698537163) (lf 9150485875051465343020) (lf 14698537163) (lf 14698537163)) (node (lf 136905372803301) (lf 127556167729256) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 1155085) (lf 3408175) (lf 1098987169857306694) (lf 1155085)) (node (lf 8781505959233624260750) (lf 138551552344148) (lf 9002956971651933814852) (lf 8781505959233624260750)) (node (lf 133605361377491) (lf 9150593962542034059310) (lf 133605361377491) (lf 133605361377491)) (node (lf 16175194287) (lf 945860935041040404) (lf 16175194287) (lf 16175194287))) (node (node (lf 12013707411) (lf 3440987) (lf 9002956940865608237068) (lf 12013707411)) (node (lf 8120705081) (lf 7600923328666862616592) (lf 8120705081) (lf 8120705081)) (node (lf 138003542139035) (lf 8855337980866691924032) (lf 138003542139035) (lf 138003542139035)) (node (lf 1135043461982863588) (lf 1098983324385181746) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 85835946946058649289785356) (lf 136352529055779) (lf 8117477200926966628372) (lf 85835946946058649289785356)) (node (lf 1663171) (lf 7896071240443822080028) (lf 1663171) (lf 1663171)) (node (lf 876579) (lf 1080981565829988436) (lf 876579) (lf 876579)) (node (lf 9298289549712696230074) (lf 1044946177043005514) (lf 9298289549712696230074) (lf 9298289549712696230074)))) (node (node (node (lf 4630683653) (lf 3227907) (lf 93467615658026) (lf 4630683653)) (node (lf 1035927981531652230) (lf 981891933633462330) (lf 972888582535069752) (lf 1035927981531652230)) (node (lf 1613965) (lf 8855419034664868462636) (lf 1613965) (lf 1613965)) (node (lf 7181262891) (lf 1004396184787566604) (lf 7181262891) (lf 7181262891))) (node (node (lf 95118293049477) (lf 3522875) (lf 1098999264485212252) (lf 95118293049477)) (node (lf 131954281644176) (lf 6346382602065745772560) (lf 1044953874094161990) (lf 131954281644176)) (node (lf 64327135043605) (lf 9150449851752004452406) (lf 64327135043605) (lf 64327135043605)) (node (lf 16175194349) (lf 1004400584578973734) (lf 16175194349) (lf 16175194349))) (node (node (lf 10537312403) (lf 3162467) (lf 8117315071340380995604) (lf 10537312403)) (node (lf 102816351084699) (lf 1008885487811330064) (lf 102816351084699) (lf 102816351084699)) (node (lf 68725718605853) (lf 8855401031261475225664) (lf 68725718605853) (lf 68725718605853)) (node (lf 16577781943) (lf 107758515421244) (lf 16577781943) (lf 16577781943))) (node (node (lf 990879889489035404) (lf 1116999919636250640) (lf 9002893904764476096550) (lf 990879889489035404)) (node (lf 98531217821735768226848834) (lf 8855364982673246896156) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 7852597349) (lf 9298167937122211463254) (lf 7852597349) (lf 7852597349)) (node (lf 114852565098911132447113276) (lf 120960775348316) (lf 114852565098911132447113276) (lf 114852565098911132447113276)))) (node (node (node (lf 11208302727) (lf 3522833) (lf 1098976174741028914) (lf 11208302727)) (node (lf 129205167055019) (lf 981891934036115520) (lf 1044942872669356092) (lf 129205167055019)) (node (lf 16040714383) (lf 7379535394676855488558) (lf 16040714383) (lf 16040714383)) (node (lf 13429788193594314408036) (lf 118760074739724) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 13892722831) (lf 3342661) (lf 6789167508031340363788) (lf 13892722831)) (node (lf 12416606357) (lf 7379472327789397770256) (lf 9003002015344788996178) (lf 12416606357)) (node (lf 135804250415303) (lf 9298167919530025418806) (lf 135804250415303) (lf 135804250415303)) (node (lf 8255332403) (lf 860285396771553322) (lf 8255332403) (lf 8255332403))) (node (node (lf 3825393685) (lf 3482023) (lf 972875385979420692) (lf 3825393685)) (node (lf 68723570745373) (lf 7379472334386467536924) (lf 68723570745373) (lf 68723570745373)) (node (lf 16980386013) (lf 9150512912042392404040) (lf 16980386013) (lf 16980386013)) (node (lf 136905775456441) (lf 1004411581708681284) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 1826977) (lf 1116999920441557020) (lf 118758664798250) (lf 1826977)) (node (lf 1646665) (lf 9298167905236374257692) (lf 1646665) (lf 1646665)) (node (lf 7047274567) (lf 14497079391) (lf 7047274567) (lf 7047274567)) (node (lf 1056879) (lf 1099000919389798492) (lf 1056879) (lf 1056879)))) (node (node (node (lf 1812045835) (lf 3408159) (lf 120955406614588) (lf 1812045835)) (node (lf 1417357) (lf 113262784577614) (lf 7453376426261984362564) (lf 1417357)) (node (lf 1843345) (lf 9150485876150976970798) (lf 1843345) (lf 1843345)) (node (lf 139104127590573) (lf 1004396185324437524) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 9731940489) (lf 3457359) (lf 8707691942095406694412) (lf 9731940489)) (node (lf 100617327796375) (lf 8855220860888101011472) (lf 100617327796375) (lf 100617327796375)) (node (lf 1117015867454570696) (lf 1008908577555513402) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 68727597867093) (lf 1062954526829281322) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 14698127515) (lf 3391869) (lf 118757188403220) (lf 14698127515)) (node (lf 11806208975238779568160) (lf 6863008536317934354460) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 1585337444088922204) (lf 9298239987019668127816) (lf 1585337444088922204) (lf 1585337444088922204)) (node (lf 2056315) (lf 1099000917779185732) (lf 2056315) (lf 2056315))) (node (node (lf 270353) (lf 1080971124496269356) (lf 990889780730888242) (lf 270353)) (node (lf 128107668906181) (lf 7084387488397454164012) (lf 128107668906181) (lf 128107668906181)) (node (lf 66528037642343) (lf 107764958429252) (lf 66528037642343) (lf 66528037642343)) (node (lf 2056415) (lf 945832896689225740) (lf 2056415) (lf 2056415))))) (node (node (node (node (lf 1204357) (lf 17249050865) (lf 765703205245239334) (lf 1204357)) (node (lf 6912598055) (lf 107214598209590) (lf 882806686598266936) (lf 6912598055)) (node (lf 14698504331) (lf 8265069181109560524844) (lf 14698504331) (lf 14698504331)) (node (lf 1117024664621465828) (lf 129751499767903) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 24740152582149) (lf 3162419) (lf 1098989368880562250) (lf 24740152582149)) (node (lf 12953444497) (lf 1117010368419266646) (lf 1098997069488488516) (lf 12953444497)) (node (lf 1089988771729391762) (lf 9298276001523035996206) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 16040911023) (lf 118757188689940) (lf 16040911023) (lf 16040911023))) (node (node (lf 12013756563) (lf 3178845) (lf 1098997065730392076) (lf 12013756563)) (node (lf 16711622839) (lf 8265006115321614434320) (lf 16711622839) (lf 16711622839)) (node (lf 138003407790235) (lf 8043708263219759530048) (lf 138003407790235) (lf 138003407790235)) (node (lf 8121147479) (lf 882810542673657912) (lf 8121147479) (lf 8121147479))) (node (node (lf 86322065875085) (lf 878297594512916496) (lf 8560235087493820203028) (lf 86322065875085)) (node (lf 11953868501719538221060) (lf 9150449837458353291292) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 1925349) (lf 1117012562409111636) (lf 1925349) (lf 1925349)) (node (lf 68727732019261) (lf 1099000918181838922) (lf 68727732019261) (lf 68727732019261)))) (node (node (node (lf 13221568645) (lf 3293443) (lf 118758665420842) (lf 13221568645)) (node (lf 1400875) (lf 1135014320964337722) (lf 990910677626093624) (lf 1400875)) (node (lf 15906611397) (lf 9150593961442522431532) (lf 15906611397) (lf 15906611397)) (node (lf 15906726059) (lf 1004403881369075724) (lf 15906726059) (lf 15906726059))) (node (node (lf 6346382602072256233604) (lf 3375425) (lf 6124985642184786214924) (lf 6346382602072256233604)) (node (lf 11289668611578869858322) (lf 7084252365015470014480) (lf 9003074066341757288518) (lf 11289668611578869858322)) (node (lf 12544308438262509764628) (lf 8855337975369133785142) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 16175177961) (lf 1004410480183771174) (lf 16175177961) (lf 16175177961))) (node (node (lf 188435) (lf 3342691) (lf 765693304540315668) (lf 188435)) (node (lf 1126004372998078634) (lf 8265105194513416765456) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 68725718556701) (lf 9150566950839874437184) (lf 68725718556701) (lf 68725718556701)) (node (lf 66528440393833) (lf 122609103093820) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 778273) (lf 878301993364799516) (lf 1044953871946678310) (lf 778273)) (node (lf 118211393167559) (lf 981870486714220572) (lf 118211393167559) (lf 118211393167559)) (node (lf 7852564549) (lf 9298167939321234718810) (lf 7852564549) (lf 7852564549)) (node (lf 141304224719085) (lf 129756869156972) (lf 141304224719085) (lf 141304224719085)))) (node (node (node (lf 11208417415) (lf 3326229) (lf 909828288926007352) (lf 11208417415)) (node (lf 1053944578930204810) (lf 1116998268757737507) (lf 990902974870536252) (lf 1053944578930204810)) (node (lf 1974479) (lf 7600923345159537033262) (lf 1974479) (lf 1974479)) (node (lf 13429788191944845590572) (lf 1004423672578670604) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 13892968591) (lf 3375433) (lf 9002776796880513089548) (lf 13892968591)) (node (lf 16443138197) (lf 8264916043329066860560) (lf 1098999269853921372) (lf 16443138197)) (node (lf 8191327264458147414166) (lf 7379562422871689527354) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 16443662547) (lf 882810541734133802) (lf 16443662547) (lf 16443662547))) (node (node (lf 153935386165268) (lf 3228021) (lf 828743699323617300) (lf 153935386165268)) (node (lf 1564735) (lf 8043555121041219354652) (lf 1564735) (lf 1564735)) (node (lf 1135030266232520860) (lf 1117002666804412488) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 136905641238745) (lf 945863680263340100) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 1826971) (lf 878307491996762156) (lf 8117450191423830261802) (lf 1826971)) (node (lf 180326886875204) (lf 7379481350381815316524) (lf 180326886875204) (lf 180326886875204)) (node (lf 6912794663) (lf 105013293678612) (lf 6912794663) (lf 6912794663)) (node (lf 1007727) (lf 1099005865245966440) (lf 1007727) (lf 1007727)))) (node (node (node (lf 2885902347) (lf 3522847) (lf 909834885995774020) (lf 2885902347)) (node (lf 25841409253391) (lf 1080977173353726030) (lf 8560181070686570725444) (lf 25841409253391)) (node (lf 16174882961) (lf 9150512897748741242926) (lf 16174882961) (lf 16174882961)) (node (lf 7584211051) (lf 860288693830090772) (lf 7584211051) (lf 7584211051))) (node (node (lf 1319057) (lf 3227987) (lf 118756651532300) (lf 1319057)) (node (lf 9076653869361651925158) (lf 7084369458605781860368) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 67626206978123) (lf 8265123232001670463546) (lf 67626206978123) (lf 67626206978123)) (node (lf 13724936103172250681444) (lf 105015306321970) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 14698111115) (lf 3506557) (lf 1098959680723976212) (lf 14698111115)) (node (lf 11806492703664705568800) (lf 8855256896282189807644) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 1585337444088922144) (lf 1080977167783460942) (lf 1585337444088922144) (lf 1585337444088922144)) (node (lf 8255332411) (lf 122610043633734) (lf 8255332411) (lf 8255332411))) (node (node (lf 6509830161) (lf 878301994572759086) (lf 972885283597484082) (lf 6509830161)) (node (lf 14564270217) (lf 8855274919476792344620) (lf 14564270217) (lf 14564270217)) (node (lf 8121032807) (lf 122608835166278) (lf 8121032807) (lf 8121032807)) (node (lf 2023615) (lf 1062926487001071628) (lf 2023615) (lf 2023615))))) (node (node (node (node (lf 1597575) (lf 17249018081) (lf 891803994811842598) (lf 1597575)) (node (lf 56628540137479) (lf 1080971125167358006) (lf 990893079265771576) (lf 56628540137479)) (node (lf 1810635) (lf 981879282807242796) (lf 1810635) (lf 1810635)) (node (lf 1117024664621449416) (lf 860268902083624972) (lf 1117024664621449416) (lf 1117024664621449416))) (node (node (lf 9887652997285959254020) (lf 3359031) (lf 1062964969908043858) (lf 9887652997285959254020)) (node (lf 16174817453) (lf 1117012567442522202) (lf 8707908145663846449220) (lf 16174817453)) (node (lf 64327672045651) (lf 8264979114614571089974) (lf 64327672045651) (lf 64327672045651)) (node (lf 62129856946281) (lf 1044940126843371540) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 1220629) (lf 3318163) (lf 8707908114877520871436) (lf 1220629)) (node (lf 1531963) (lf 900799095949033488) (lf 1531963) (lf 1531963)) (node (lf 9224371956933029609626) (lf 9298086860234290741312) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 7986667575) (lf 1004418177973239864) (lf 7986667575) (lf 7986667575))) (node (node (lf 121506840682645) (lf 878307490117713936) (lf 1062968269248233492) (lf 121506840682645)) (node (lf 13490495621) (lf 8265042150715703230492) (lf 13490495621) (lf 13490495621)) (node (lf 1990887) (lf 1135030259721961556) (lf 1990887) (lf 1990887)) (node (lf 68727329366109) (lf 1004423677276291154) (lf 68727329366109) (lf 68727329366109)))) (node (node (node (lf 13221666949) (lf 3244301) (lf 1098971776694517802) (lf 13221666949)) (node (lf 90068884478223274941366282) (lf 927847081589604387) (lf 8707854095871248138296) (lf 90068884478223274941366282)) (node (lf 61028197556295) (lf 9298276000423524368428) (lf 61028197556295) (lf 61028197556295)) (node (lf 16846250155) (lf 882810539720867852) (lf 16846250155) (lf 16846250155))) (node (node (lf 3154255887) (lf 3506497) (lf 666609714691473420) (lf 3154255887)) (node (lf 12550856883) (lf 8043483056850111528976) (lf 1098997069891141706) (lf 12550856883)) (node (lf 65426780905495) (lf 9298086854736732602422) (lf 65426780905495) (lf 65426780905495)) (node (lf 1974505) (lf 122610043371558) (lf 1974505) (lf 1974505))) (node (node (lf 5838659603) (lf 3260781) (lf 972870987932844052) (lf 5838659603)) (node (lf 35738222026781) (lf 9298167898639304491024) (lf 35738222026781) (lf 35738222026781)) (node (lf 12839492372788973043740) (lf 9298167925027583557696) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 13872528070710259515496) (lf 14496292924) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 188431) (lf 927848736091652124) (lf 7748434245155675324458) (lf 188431)) (node (lf 127008023109831) (lf 1134992876326518812) (lf 127008023109831) (lf 127008023109831)) (node (lf 1908965) (lf 9150666047623862812768) (lf 1908965) (lf 1908965)) (node (lf 9445872513900345131228) (lf 134154915668084) (lf 9445872513900345131228) (lf 9445872513900345131228)))) (node (node (node (lf 79174032212100) (lf 3490073) (lf 1044936277747367992) (lf 79174032212100)) (node (lf 59927477723179) (lf 927851487487967304) (lf 129756868476988) (lf 59927477723179)) (node (lf 13893181585) (lf 8265006131814288850990) (lf 13893181585) (lf 13893181585)) (node (lf 16980484331) (lf 1062926485121916940) (lf 16980484331) (lf 16980484331))) (node (node (lf 149534722342924) (lf 3162443) (lf 972875385442549772) (lf 149534722342924)) (node (lf 2007189) (lf 6715398548333900709904) (lf 8707908158857985982556) (lf 2007189)) (node (lf 123709622509769) (lf 9150449853951027707962) (lf 123709622509769) (lf 123709622509769)) (node (lf 16846315731) (lf 909832139498405930) (lf 16846315731) (lf 16846315731))) (node (node (lf 3959660571) (lf 3375481) (lf 7748461254658811691028) (lf 3959660571)) (node (lf 516143) (lf 9297933718055750565916) (lf 516143) (lf 516143)) (node (lf 778327) (lf 8855401035659521736776) (lf 778327) (lf 778327)) (node (lf 141303956054201) (lf 990899676537126980) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 1564815) (lf 927848737165393964) (lf 1062968270724628522) (lf 1564815)) (node (lf 15638012103) (lf 6863008545114027376684) (lf 15638012103) (lf 15638012103)) (node (lf 15638257831) (lf 105014770073642) (lf 15638257831) (lf 15638257831)) (node (lf 115457138689183988937637950) (lf 747674513084563468) (lf 115457138689183988937637950) (lf 115457138689183988937637950)))) (node (node (node (lf 10403029131) (lf 3506473) (lf 1044942874817134660) (lf 10403029131)) (node (lf 11142328850567594819598) (lf 119859854393428) (lf 972888583340376132) (lf 11142328850567594819598)) (node (lf 50033618231379) (lf 1008901980485746734) (lf 50033618231379) (lf 50033618231379)) (node (lf 7449960527) (lf 122605479100436) (lf 7449960527) (lf 7449960527))) (node (node (lf 3422724115) (lf 3424597) (lf 7305793435686459179020) (lf 3422724115)) (node (lf 1515577) (lf 9297978747454954586128) (lf 1515577) (lf 1515577)) (node (lf 104576584825608357357961290) (lf 9150666026733141884986) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 13724936103172250566740) (lf 891817741525762098) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 15944730714125) (lf 3408255) (lf 972885281584218132) (lf 15944730714125)) (node (lf 1153027620231119008) (lf 837755298235498524) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 15101272225) (lf 8265123242996786741326) (lf 15101272225) (lf 15101272225)) (node (lf 16980599019) (lf 1062958370959122502) (lf 16980599019) (lf 16980599019))) (node (node (lf 15100813469) (lf 927848737299611694) (lf 9002893911361545863218) (lf 15100813469)) (node (lf 1663051) (lf 864785692092792876) (lf 1663051) (lf 1663051)) (node (lf 7047258185) (lf 115457848500306) (lf 7047258185) (lf 7047258185)) (node (lf 2105473) (lf 801722106659618836) (lf 2105473) (lf 2105473)))))))
set_option maxRecDepth 524288 in
private def p39576 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4f96252907aa7c70d0c1a48cdea7c30e440888496a7bf1e0c19c53dda146128484c53db8c4e082412f88de927b205c49e437f90360dfa9ecc391092d4f5e1868a42a7ab00cc032532b8bbe08a2446d32b11194f4e05f827ea7a307ec2aa93cc86770d8c19d53cf86c61e0c19d53cd82da06aa9e5c6410116095a9e4c6970d2616a21cbc383072d4f1e104807104814ee613093b8a5eb4bd41fe53c5927220f29e1c7eb0fc21daa9e0c8030f554c561c3862f262a4ef29dfc02d27754ef6104807b04814eee2da839ca77316d43138383041201c4016824111060e72466c91f1199215648f8854a76f1af435987fca76b0c4c37d53b3870606249a888312763233c42bc8b510ad4ebe0208210a75b426c85784a320f94eae9d584ad094242829d5d09b094e42ba9d4c59d0b3e1e3a97cc5e925f14e9e3f887ed0fd6088c17e81d9051d4e961b0882704060dfa9d1c81b0f894e8633e835f017e09f29cfc80706e515d62ad880f0ae94c8e2d99322a73b225c428539ba70a20543fe53998e9e1d743fe539780f608fa44bc969112d4e5608d849a85cf0d74173535386b24d4a9c9c38d00aa035c1e642c9804e4bfc16482f8a72316fc9c7c26b26bd4e361ac880f26ae4de49c5c8b7271325f444641918ab615d40c89387924621964b88864a46f1c6491b53858efe1df42d4538386c20dfa9c0c7810a9a1f129bfc1610a054df633e86a8a6f319f410a827ea6ef22fc494c92b12514dce2df936584de4d7e01d8210a6af0d74180935383f20dda91bc35d042a19f413f81bf05d148c63bd8167065148be1b1878b127b1a243fe41af8aca0d8c3c687fc835b06b40e381ae91bf164c9bc8656906312bc415c0ff02591db62eb8049076503ae9af80eb20b51da63b687e30ed11646480897d10b116363cf865681d74ddc2e3923d10621b1c91885910b1603ac03580210b56166c2cc9353246e12a42c68395118a20ac46f893d21d6020c9ab922ea6a74d4c20f922ea6b34c9c462535381d6171c91e88310d8e48c42c8858b00d600842d5859b0b3216349a988c51056237c9abc40b09e6126249ec5c7247a20c42c8858b01d616342e1923b005a4dcc9ac4831a6ca03ac03585c7247a16ac2e49227070616349a988c5119220ac418892f127a20fc917808b0106472487582090c4e00b4130809b0b26036c2e7935707c248b249ec62501d61724913838300d6006c2e3923d0b56237c4978409087a4d5491685cf07a2164c49e8209239248743d080810cae098c87553558b3616541f083c8927b0e0c03580210b56166c2cc893b127a20ac41888df1192102c1ca84f309464d529bdc59326f324ec4b4892ea6ef172491353758f3e12b437e53718c4a194a9b7c17d0259234631382610ca503ae0758035106b03d402f40ef81de017a075c0eb009a012c0098f211e461724913802d005e43ac8b0826f01da109e05b8197033a078a075c04d0096004c2e3923d0b56165c7908f230b92489c2e1923b26de472446890eb04d6095c90e80eb03c605b4076806881d71e84028922d07a20e1400980eb016e06741cc91611192232c2578831106a109c49e89590c9e180c37f48d18b92489c2e1923b00a248b41e885cf070a010c2d58399118a20ac46883b1087a4dc49b9c26324394dc62d585c324760e6446488311232171c91e859b0b2e4d64312922f083613cc90e87a1083e48dc254818d0a7d4d662d585c326b248ea9b7c5c9244e170c91d862700a248b41e883850b8e48f42d5921d04be1e849b6c3990cae4dae464936392ba24f29adc7a10df9220e9ad88828b1b0f3c9b144278c4a48bc257858d0b16109c9a8923711961e7c9b4c83512b21bf29b3c73102960be29b2c5c324754d8e00d801520b64d8607a8062a6bf16fc91c535d91be4d6e4b488c4a6af006c00a9356a6b30e644648831127a195c3d0921ca6af018c82d5355893248c29a9c38326a245840108015072a0e64254802d246e43ac0d18132a6a316dc01784af07394d3e253810102594d36398814b09b14d2e0f681c50ae621b44be8920a6931eac071896f12e2211a429c94710a54d1e46f896910794d163a487530ff94d0e09e871702b24d063a2933f90be24ac4b2533d87f6019a99dc35d02761c6417493398e8a227c4be895e80d3020405b406780d2004c03346598e9a1d6c3fe465580ae08b22c2c6590b0a195299bc6250cad4cd61c583ef07414cce3c58336a66302041408254a65f043408581e28f9315a434c84508f8f1f1c3f087c891ab247c46a530da61a220a996c7df0d5225ec995c97d12914ca64b488dea64f20ac468531f800a000c98f493992d2220a47cc83511f120b64168938a64b044409953238f42195a990c02102654c7e19086c90579226e41a889a91a720b4469531d88aa13c298dc5bf04214c661c583a0a62f0f7c30c531588124c4e41c8888a623195c987c8df261b25a449d530b90061aa2473c6bf0c3120e641c88e6a6132264442c95d11094c1e402880f0c9d4c160729303924e212e4a7884aa60305140a48026a5ff051c0a18026a5fb1e040b7851ca5f702fc07152f980b608b297bc8a712fa25b21bac35906e94bd61e5845307994bce0e481d103554bc63f387e5071a0e3c22852ef8b5e1cf437a52ed8396074c0d552eb8952127491a52e987a24222973c1f906e5) (ReplayFast.packedGroup 6 0x16e430b5305a60a5162a10c1c5126d500e07086a72803213c4a953f9806202dc9e9c01b00bd4eee2db944aa76716e4a08539f876e136a9cbc77312554dfe06080e2a6eb20149b6c53528b54d5e457892ca6971eac2d987ac884f00e4213533b871e500a98ac20927f10b261b282c8a5cf156c9a5523787064db2657c717284d06460f68190930b0c2491b4573901615ca4c1c30b267526062d993748b1b16cc2c6497f86c6513a4bec55d284124f63bf893c92f701ec98a4971862650024b7c35f27a525ae1898cae92d30d649cf496387064eea4aec02f2765253e3179396925715749bf491f90264d5a418c02f10610ade10582b686ef0d641bb427d86be09f211ec209047909061048240847f082411f440d870e1032489c1f525f50ebe1c283ae87670e141d942e986ba0ba213fc35f04fd10261c38408857b082c15e42b984160ae2461c35925cd0dce1ac837286e30d641b8436f86b20dba1ccc38307310e561c18394873b0e0c1ce448b8712122a1d8c38507610ed61c283b4890f0e24243448987121222281c55d0a0511162b0844489ff157427f4871918621c2460c8c3118122be46188ae914b230c452488191862202430c8c310c1213e461884e838b24ac0e24869925621a2478c92b11e122d64958912909b24ac426485f9256217a008c8b5002122ce45a88b2908722d4421489d916a227241bc91f106d210648f884091f7247c47d494d929e2532477c94f11dd236e4a788da9127253c449487d929e21f247fc96311fd24164b1890491b3258c46c495992e225ba486c971121923f64b888fc915325c4454493392fa24ca41dc97d1075242e4be890a920325f448048eb92fa23aa453c97d114d227e4be889e928f251c4ac491b928e246a48cc95d1231238e4ae88e2907f257441f468792d61a1a497c969125d20a64b4882891eb25a447a47df930a1f7a4a2c97f0fbd24de4c187de926b26043ef493392f61f7a343c9450d0d164e4998592926324c42c9492f925e164a43bc9370b2521d649a8592838b21d40e2487390e60712438c877038921b643881c4907721b40e240119076004241bc837002120ce4198010905f20bc008482990520042196c35b06590ca61ad832886570d6c19545058aba1412280c55d0a0113062af84c0898b157c26244c38abe130a263c55f098d110e2b08442888f15842234407870e101a205c387081510161c38404891b0e24246545b8ab615ca2b7c55b0add15c62ad8570a87307e4a1c457786c615da01bc38b006d0dfe1b0837ea7bf0d8c9ef53d181564f429fbc39127ed51660fb8574a6a7204c9a953bd8c5e4ef29cac6e327294d461c19350a6ab01449aa523186b648c23b6c3850ed94cd62de9334a6670d8c99952fd8a9a4bf2147c367051d11462b484508a33159428c441b871e106a17bc36505ed0bee1b282fa85fb0d9417e44938722124a19bc363066d0cd61b1833489370e4424d4495872212521e5c38d079513762b384dc89b7159c26d44d98ace136217ac36505e90be61b282f8879b0e341e643c9871a0f221e2c38d07890f1e1c683c689330e4424c44d58ace135226bc56709ad16062b185808a431594290451d8aca147228dc5650a35147e2b2851ea8830e34a2053ff8b864ffa9f4c39127d14d362b3934ca6cf0d949b3545782aa5156492885b92c6216a8dcd2f9045a177c1fe486f90de0712896d12d2371514e017839aa8a304b49d8839a90f7258c43d49079256241a450c9631141513e1218334a89b05b40d2544b8df651261cd9131919a256a895d12b22610a0e1418085810a0952a23c85512b551162f385df0ec9198e32d86630b51510e027805b07f9510602d85e9079950fe3c1877d0595034606a80d1004d0e6e1c1839aa87b00642cd8210a877168400f822aa873156c4098572a86f0cfca1b51ada35a129c251917ea35b464c2579288994b0c3465251ab8f0215343e14ca5860e329224bc391092d44b68d684af225944aea1c912b095e46aaa1cc4a7094644a2a1bc53327c550d601a93eb0b2a0842a19c5df263650c6009822ca85f07ac19f942d82be064aa15c4a7251550a625784a72519509e405855f284211fc485890d12fa25c449089030ae606cc2625425901614cca0981ed284724b40c9886b918621aa9f1c1f927c550860b3877b08fe14022bbc783066d0e862ad8576806f00dc1d0541f8ace158c273541d8bbe186aa0dc28104ca08ac00d8250a83341b47f881872019505e34586890b515056492896192c62582a09c55b03da14cc2b9540fa81e504c0c5818d1fb9504e80781871fe550462ef8616a81f400c7f3818920dd50362e1827104214ebe2e493aea817469494e84a5259d125e3718496a8132fe45cb8b85067a2d72a03c16b014606928d7c5670e5a0eec26d5131a26246cc25291aea80b3aa47d584a51edd49668bb9259094a494a24bc11b092d500e1fe8449079950061868a5aa7c7156c409857326ee0dd25fcd3e3180a0cfc5fc53ff807609cc10853fd8b42007c116433986c60ce29fdc035009e017a9fcc62700e2164c11f8937111722d44454caf861a0c1c65753f7822212629fac019003e017a9f9c03302664fc600e805ea7df159c2b184ea849b0b2c013824d27db05d419d53eb809e08b29f4c5650ace124a9f3c5e70bc61ff215dc20b0575)) (q (ReplayFast.packedGroup 6 0xc8475682d51d961f043d08b98ac430c0475987f106c61fa41b28b6f06420d047568b792c3f0b543e0561d841a1fc41b187e906ca0d8416f82d905a63b2c7588ead1d6650341328ec70f823aac3d0832119460c04670561b860e32c2b0cd52b013d585e038809eac2b0c8431393c6ac270204128561189924f82b05c6d10212122a1f8c5c507e200da1f9c3f32c15583e36486faac1b03d4152560b8b7a00dab04c36706c203d435f82acac0f1b5c9fb560586ca0d9c0278226ac0719f4353560186b61dd449955ff902253560fa94d48dbb1b8436e47ad8eea1eb2afec0c72a4156660fb80c12b320e82afdc0ab03f606aaafcc1f32bef055442d8925074151ae0bc878d0a39032e402946a819303240658026abeb207caf455f3a95a0ddaaf8c15f2bdf1dd419455ed8e5e0bf2af5c8050a4e516aaf4c1ff0b0103760f48921124e20ec425817f01b955460fb9550abcf1c7c0a082e8abcb0d3c11c9506abc714d40ca55e1827a1c5c26255df914222aaaeec925124e25844a687450fb61a8a452c8a51259576e97f802705820be2aecc67b0d4d575e297852d1b3d52960f681610a525294a2d461f83da187aaeac30b2b89574e185813b0e320ba2ae8c18b031a431aae7c5270a6a2d5aa42c603290957360a584dcab971dcca3655c983e60562ae3c7170e81571609d95c0822b046408a81e2ab8718141ea53cd83564f340b58256ab83202ca75c1f329d556fe1b1816d03c556f60b6833aab7705bc20a851eab7305aca5ec0d32979561e0a09586a95307e411c833d0ef6059ca54832b115222e2adbc63704a956d60fc94a8ab671deca6854f78a9253daad8c16d27bd56be2a981ff279956b645b8376aafb074c141833a8c3f057c3bd8529065655f40ca461d8c3a165430f552783ee14c4a9355ab83d214cca9355a9818207a49bad3752b4f4c0c070553faa7e0382ad2c1f72b47538c07155a18ab604f4a2f83a0a9d307bca74559f83da4dd2acec85f1145566e0198060ab331114acbc8ef124d565605a93ccab2714c4ac8c1f328d5563e0a584daa8d7516ca3587aaab1b030405f8c76a8db2014a36558b87220e3c28d557b84724e84abd832aab1305b40d455878e3e0b9aac2c41702ee147aac1c80303d2193404c9402ab0321c4479557f82821c7ca10547da8fa038aabec869115955ee454888eaaf3084c4b7486d90b621b2a69d4d30f5555de22384450b9e54642055575842608caab9c09b2ae3210c467556f8fe21f12ab6d4dd06ed55ae3c5824b067555a6019944f004d559e930916f095e492aab2d44f00bd558ea35945aaac3216c45d8376a97f1e04a5f553183da04a4a989412aabf05bc2a381aaaabb165c12a555b8efe095aaacc90d1245555e0f780e2aaab0dd40ca955390d222faaa8c0c101c1553e34e82acaa9b013c01341398b7e186a09bc139026e0aec44d8832aa0b057ca82554b911a1a9aaa4c16902d6009aa82c3472a09551e09d8158aa8b05bc0d55543909e23728d5d1ab0352550636b93e085df078c177828eaa7f212c439553d90f608d2a9dc60528e954e6a7380e2aa6f05b49e7553583ee0e82a99c3a12a6351540ad551b8cfa02fc49089272712212c4a693a12a360382a97c7e30fd61f12a96c6572a57210c4a15529816a19c40d682df0f8d549ea869458aa4b1e0c3e255238e521ff2a90c68508891b7636e87fcaa3f1a1413e551d83fa4f32a8dc2610d4d52aea5588beaa3320e443a5517805a027aa8ac7810a8a1f12a89c0bf0cfa500aa65c34d29951a0e1a38682aa231fcc147550f900a516aa86c9272a17212c97d55098ce21e0c40c854f0f89541e0af95058eea0caaa81c63704a554062e29318a9ff201ca7ec3750f5a53ee4ac88b891b7236c49354f991e224daa74d4e901c953de3c094f582de52faa79c13529e3047c0a954efa9221a9aa76c1f729d70e84a2a8158a9d30564a73c85b1091539607294e3a6060e82a70d3891089537e1b994dda91e0562a6dd2ff05f553660638446a9af1e34290471d82520552341c77502be0d6c29a880503da156c4908923114e21944ac832b0652064c0ca87ad0f564d2c03886270d9203fc329893b1272225c497823f05761c743418932a94719eca5154d586ea52b407054d390d625e2433c19510ce0382a68c1670a05533e207851aa99b04f40ac54cb900e0dd2a64c16f0a3d531e33d8444a98b17a41e554c382c214bca60c7730a0552fe207851ea94f529c22254bd88260232a5dc40f297305e43c6851ea96f04a40c954b58fe6136a355c15310c22452352c6ab0f9e1a92a59c1eb296320441ba54af847209f2a56c84d117d52ae49483a0a953204c1ba54a787fe10eaa52d3870329528e0608444a943212c071549fa9221aa2a4ec94d0d51526e0af8194a9330e5489886fea92f19ec1d28446a92b23044a95493861a0dbaa48d4810741523e42f88bea91b0e941ea548b82c21dcca44c47f0a01521e30294858cf61aa2a41d45b290324a44a8547fa802038aa3ec8eb108951ee07a8066a8f318149be54778d0a09fa440c88112a551d60719473a8021aa2433c84b10cd51c647c88caa8df1dcc280546da8b61eb4a35c959124551a6a2c9467a606038aa32c8cd10e9518e4458876a8c324cc490545f90762482a2ec09901c9513e025804d03c520de41b8874a84f) (q (ReplayFast.packedGroup 6 0x1140084e8f8b2e39ae2d1870e9ccb0d8c1b283611932328c1a68b6e9c930fdc0334e1f90522142304c4a30739086e30482d31dde3b2c1668e6504363c5c73b8f1d1d463c4a10dce65059a182416a82d31dde3b2c1398207043638fc7aa8e811e5a3ac41c486c704763b5c4aa8627125e17449b98f62843709cc103838304363a3c70f8e7b0d8e128c75887a11cd61bf43138955125e4dcc2e88e9e84370e0c3f486450fe21f041b287f71d6a39243638ef71d624dcc3b28eed1e8a097c3d0823b04de3b9c4aa8c3f04360c145f64ef79c723a8e751823a9dcf0d941b3836118ca0c0c6254e499f424dcc7244eb5846209ca751cee712b5399616a836706c239841378e651c35182616a86091cc24ffc7ec460985a63bbc76583630fd21fdc1b086e70c123ad47518e5d1f4a00bc25781010d8e0b347938f4726e609bc3b28ef71fa13ad616993ff1d6a0b3471a4eb5839a075471c81a504e20bfc37383630fd21fdc1b08eb51cb21d9439e94089d6b0d9c1b08eb49def1cf45fc86fb288e04b2304c6091c7d3bbe77785af0b6e3d8c9b98e3e9ddf3bbc2d882d51cc24dcc7eb4eef85aa3db2773c8cd26a13b7e313865297df0e749b586528477129c363935a843709cc103836306ca0d845f08bef043608ec4974ecf80a20182758c2671c4939c6252839c9bc30d9c1b082ac989f189c2c6485389ea102a15ac07308110ace31386251dda590c7c7427390a6581415a8e71189e0e4c13988531ba200ac6eb964905660b7c6f086271c361b24b1e825b1bd2338e1908eb0993717249b24273856a214cb0282731c2a10b4627cdef005a3742139c8532c0a3854139963c8c134ffc7b342b58c12214cb1e82b504de0ace1b1836710a60d94114859d044e006c12c8ed72c7a09c41b1836710a60d94114859d044e006c12c8ed51c565924767820b2c6a3b741c296331dda096c2e587f10fd207340ea8eef0b5a10ac20e8ee70f8a06ac76f818d0f4a18945c38b790566237a15ac8532c0a0ad46f78853079e0d9c1b282290b2a089c0099318905b585444488412c2d0ad610488532c7a096c1b383650452172c113804300265924b1a882d1ce25034783869d054211b423484571dee313c1908f471e6638e42d68627070a01c432982b51275313e1b1836506ce0d845818cd71936313c6728ce30d0a25bc9c5891e9def1fc43f481cd03aa3bda783c8532c921fc43f481cd03aa0d9c1b082ad01b611ac22c846f1f8a4e3477bcefb1c623bdc786842b0f8a06ac783818d0f4a2e929c6c20906ce214c1b282290b96089c021963506423d1c7998e390b5a189c1c280712c8a20f415ac829056a24ba7e2c36306ca0d9c1b08cd71936313c6728ce719c6031c9c64e7190a609bcb1e482d90a658f4b198f632cba214cb2496331e1658f412d836706ca089c009940d1fa23d14b0a8889108210acb0b818d1f891826b1988532c0a383c42996052c6a0d8c1b2836706c216c46fa8399119e210c1138229003616542ce82592c7a4d9412d86090d3a0ab406d8ddf2c8a3742304c85306ce0d9411383630452167400d82592c0a377c1b3885306ca08a42e596352c0a37d42d88399118e20b430487350626214cb1e825b06ce0d94114859526ca089c009940d2c920e6446289392cd259ac73882d91dea3c4cb0a8f269ce33a8c73d96151ce159ae70f82d91c6959a610488532c7a096c1b38365044e010cb248399119e210c1c1966901fe00440388e3506ca0d8418e56699c623bdcb33c1872c2d599636b93d8acc70c8476b48d591aa21d2b30c883073158f61b283672c7937d61e88df4ac7b58f41b28367044e597e0098210acbb09bc72c565b84da5882b2cc1091051595e01983f700c1595609e95c72ca74cfc0aa565186023312b27c5c10f7a1c3ab26c9470df5592e2838492ac930d8c1b28367044e007416596478b3e08a2b22c0710135590e1b183672c8319040458258ac7f241c49b563d8b2a08a2b1dc627125d58ceb198852ac730d941b0896aac6f158406381c4ac6b0d941b385e900b608bab19c36506ce4caab18c70909e158be0289360ac5b173c1d7562b899258a602883caac4f01ec317840aac4b01cc04f561d8992584e2bc84e8806f17141f68036a66b1b5c3874ecb86c60d94763c11b0dc60b2a762c57909e13ad635c82a69d6700fc99a4eb18002000c12093090579214eb1288529d5b171c1084eab8f4230fa732c0ed054938961b183672c252d2e12982510b2e005410848539c4a214c758961d06c607340ea836506c23acc7558ead05be39940d2818716922d2c5a68305068250243848b5e9d5b58747128eb31d56214c75881cd03aa0d941b08ead1cca06940c38b4906022d32756cecb2c3a389475588531d621fa43fb803d1d6a3b143b2873d1d593ad6b0e931a9d57098c12e8eaa9d5b0d941b08c0506062faa429d61d05b60b3416c8eb31d963ab473296251c4a214c9d78eb490a7061c36480ff070612bc418885110a6225c46582bd277e0c84755cec72c423aaab12d61d06ce0d84b11c0f1054958861b183672a05587610793652c394ed636480ff060e0aec44b895527695876b0e8e651c4a08343f883630fd207340ea940d04ca3b1c75981a51d56061cb1196211d620b6c1668ecb0f823ab43d08321170d588e7598ec70fe20d8c3f4836116f6) (ReplayFast.packedGroup 6 0x147a987f91bf5001601689090c4a001c0028e130b5a5a3c2158f4f1eb20b7c7b786c711be1e8479847f98b920e2cb4787f90fde07843f3856303ae1fd42b296af05be4ebc16982650f821b9404686430aae16a4097954d0bd5242616c82df0fce1fd43b28f2903ba1f9c0e787f505a64e0c17c896a915f1cdc02387e70fea22bc16f82d90eca4fbc7dd48af801e10ac1318e130b5a011c39b89092d1e0b7c16c8f311e763d2c78a84f70d8e128c39e88ae97532ef404c8b329213242412d93ae921300b47b582631e611cde218800e8c5b3eac39e8f1e8c1318dc12b44f78fce158c2b387f509ee0e64b65876289ef0e64b6984f68adb07e4409837726ee50e227bcf5d1f8618247cd43abaae20e62023c00f1d1a011c2158e85005a384c2d883d1073210c4753807311924d8c2b18565075605f42ab879109ed0eae2188ea71d0a00b470985b107a20e6446788430756027a023c00f008e003c7468e891c26023c2b181cf03ae15942d8802d030a0e642188ea70ada1e442c7c1a50aad15b646493630b6213de99b83ab84c639fa0c2c5670ad20f3c1e380511bb5011e2158e84801f384cb618f8b1d3a3a340078e99008e3a24b4e8dda808f3aa474e8e85095216bc016839d118a4ca4039808f039e075c0d38047081618b4314858f0b16101c1c385670aca0f4422084f7030a356c1fb8dda830b12a42d7802d073a23141d58185105113de7548e9d1d0a12a41e8808f039e075c0d38565176e3544b60846b01322cb20c2c13f095216bc016839d1196246c4a38dc70ace15642b28e9307224e5473a8105030a1c5cb5a4185898a24244828871126a06142b6853a808f39a425485af005a0e744658947118a4c9c1c38dc70ace15642b284f509ee3a4c1c893951cea082c36496d90e6e1cec4978629080224dc4838ba9098213141e8804707612ea62b185670ad235f42948ba89cd3159c2b485d10b9e39a4a208e88adb31b24b5ac6f50f4639fa6cbd6b51b2d003e7548e13001e3a62b5acd9d0a522ef2007c5af2d6a3a4c363849f07d25b6474485cf001d5b662b38569078a172c007c00f085a189475356b58ace15949f484950b32005cb584f8bada25b0cb6c8f8b2d1e59d47e187ef0fce15947cd849f09ea10b43df96b51f753e2eb3a8f8aadc70fdca3d56e190b20562ac0d5810889121624283ab10515b7e4368152ad3b159c2b4969cadbb005412b56db81825692007c4f5070e214c472883911f221d4007848c9e9f159c2b485d10b9e3adca208f4eadb3023c01e940d08755b5e02780649f03159c2b48ecd28823e02b6ac0f508f55b4e2b18567079e13ba784c2d31e113dee2b385690ba2173c76194411ef55b0e16f96c2ada33ec470696cf8ac6159cb66c3f709d15b2e1e784e8ad9318dc33956c7a9021a9ab61d68b011e073c0eb85651d3a3a340d38e9309ea5b0c5db849d1d0a59d474c56c3ad863a72b60c4f50ac61594b608c1f16ae14cc61656c189ea5b0475385ad0c4a214c994893b266e5b163d28e7ead835b04b61c18d1cfd5b062b18565176e2f0c298867117914c1eb0b957112c512ee46493631196246c983853b0a72079c3cd84baa60f07cc98384baad7f1cfc4b08934ad7b0c1c1868ca89f6b21c449685709c273ed4b5e83f71c255af62b1856709d23ed2b3ac5630ace0fa4274550783e6202ca2d890fa82a1d12457d64d1195011636488570b6e0e0c41880ff0dfa1bec0f381612cea0af415d852f0a020d1c09d890f122a228445788712ba60114a8356bb827a07cc402945728b55ae631288f711f2238c465840b0002258ab5bc59704ad5ad63cf8d98ad67171401f96b187d24c62b57c5670ad25aba9b4d36911955abe02883db078d313e1308c4ead5b168c24d56ab8ac615945df8d990a52367ab54c5650ad25a9e045864108355a963c88556897712f425d8441087e5082062c01b016d030e06180c510515a8e2b385652d09511ea2386fcaa3f031ca8f56a18cce11eab4fc4350f895a761f29680ad3707b46d4d69328b5362e2b385650a4e14c46c54d918ace15946c885251b515a66408867b03ea5a5ea4e8376ad2b203ca2c9693a9021aa2b48c83f105d5276a4e88bcad1f159c2b29688ad1b1cd49f7568b8dae4fa2b44c11109295a1ea25873509d55a161c893949bab3754b41c03528195a0602883c6acff20642a995e8acfb2efcb3dc527176d59e63c68179067553f6403877329f959de3128bef8b6a2fbab3ac6cf0eea0af2a62c05b298959ce2ad85310dde15cca0a8740ace320743b5539da73a0af2b37c11527b159b618f825690a701cc429566b857a4c249c656698b161232b2ec5dd07912146096848d11ea2142b24c313268558f63c08518ac6b167c1165633887a4f1ab02c073013557360b78520aaab1b043fe940989e21c9427453c780e610263128408847708ec0c3895b10aa4d3a9c6c62704c24f1a9c5c7830f814b8e2bc92e2a6b71fac3f193118e1a1f027ecc7312b993f160398625262210227d2c24902ea0cd27d0d47107393e3e15e8831068e1bf26e8d6091ba13c760f595549e270424368848c9e1b58dc49b4f07801a0af277bc6270cad33e667c8cfd0a522e1a777c947127d227615e889d10ed22c615e889711613b9e10a8b6e92cf20343a089671d4723041bb4075901a0dda022c20700ea)))) (q (q (ReplayFast.packedGroup 6 0x233c44b88571baa0b5477c8dc91c65375608086d1060e0aea6ddcdbb105612ec39b83d10b6217b471b80050056163c080839b119e215c78a8dc9830e04b2415c4bb2d1639342f6800500561cdc1e885b10b1e0e6c467885705aa3cec780818710551b3640594a48977171c9b240798bda003c25d8ecd0b1e1cdc7218eb707a217b46ea85b10736233c42b8df31d7e158c2b2812d02fa01e49f78ec30e12155a25dc58f0e6e390c75b83d10bda37542d8839b1196251c70c8ebd1d7e1b1c73140798b1e1cdc7218eb707a217b46ea85b10736233c42b88c511ea4ca470c8ebd1be637242ac8e291cea3aec27a8489091a162c366840b080a01e421a84bb1d9139d62c78e430bda3adc6ea873707a216c41cd88cf10ae108c714cdf31c520624096485389ea59a44294e43acea3afa70ccebf1c32390c1f48eb69c8738641e785670b1e3afc2b185ed0b623754b4593e91d9a1b0cb434e198b1e3afc39b85ed1c023adc2d88dd507a2380475b85670ac6139cb4593e90e6a3b34361944a9c03159c2b293e9092a166400b93189be7159c2b2810101fe3af4b428eae9bab00bc007458f8b1e17b46f98e01023e158c2b385651baa390c25794051d9a3f0c24a8e1927d1390e2b185670aca3adc7ac849527d23d7470cc01d0b3e38626eac1dd0ace1fd42b28dd51d6e3d641c89395092a4fa417c801d2c6937562578dd51f8538066f9858f023e07840ee81d70fea5a2c7ac8ebd0956171c7cf82db1c0200d402782d50422047417c93fd044e009c1229365083e02326f9c58f023e129425381011d6e3dbc5dbcdf30b8e11f40ee81d70fea00d402782db05aa084479882f91dfa04749fe82270da2009c12293652d063b6c7218bb71ed5163e21596750b1e5a2c7d884ad1f85163e7d884a11f3510e62b181cf03ae159421c858e9cdf1f042ab4e698042106a6edc5c900825ac239bc7371bb5398eb4686fa8e6f1cdc75c8e5781ea4fea39bc3e10e6d38f625386fa9c5f225c105892f057a1884b364e23809e03be01880ee9c3308b418b84ea9bf700d4b6b4df7805e0e6c462889701fe574c15d4ddb8ace15a46fb94411bb937563f385630ace1fd43b284ea9b771d649f747378ace15a4b40400f801e10cc39b4d5b87a23d7239bc0051c460b643f387f505be1d9439b4cf983ee4c1239bd3ef1ca518b610485ad2c75003e3f787e7001e1f1439b800f0c5a0b7c67c8fdb1b763f3a67cccf90f3e1e8c7a44cf99f961e847a1462d8e6e003c0028e130fce1fd467c82df05b21d943168e571f963f3c792873d187e356c9b2859726623bac12f8f429ab73c940ee87f505f63b0c66a82e51e1118b63f387f505be0b643b28e130ac6356c6ea968f1bb637ec3168dc30a4a36926fdc4f51c2637ec2118f969bf71cf424f8da49bb73c7c21184f51e3537560e782d90fce4e0c16f85651b7a34e4b47862d061e3cac24f8d989ab7158c0e781d70aca398c71b81ab0e7a370c6de852917a933e63f78563039e075c2b2826f04ca395c19d8e2f035638f467c832105a638ca484cf9509ea3ea239bce9d001e3a9c6ad8ea90f3e1fbc3f387bf000a388c01d89091d3a3a9c0028e23039e075c0d48e7f0e6e097c73780f100d11fe63fc8bd28e6f158c2b2873716bd356e0028e230076171c1088909800a09bc711400f800a003a37ac1090da22272007d3ff1ba900160028421001d061612e818d013d003e0028e131ab61bd448496a91cde16b42128e85005a061400783989213384c6ad86f5000a5aa47378e9d1212189c13085ad005a0614b6292369b8f14bc3cdc5351b251bd66ad8005083e1bd2007c62704c201c4016800e8deb107470985ad2d521e6c6e38eeb1db60e0cb478ee1093a4efc46589471bb61b1c37a4ddbad520b7c77946f58f3e1bd26e3c41d1c265a3c6e38ddb05be3dba6edce13083a5a3c6e38dfb0b5a39a46ed82df1f561b441698f109bf7384c2e885cf05be3e026edc02d0706189c1308209126224bc46f883f118a585c29b93be9b8f189c10485ad1b8e0e0c6fd8f7b1f3e128c3639465277d371e3138261041216b47ac8f4f1b8e3d823cdc41d1c2616b4b548ddb2d1e0b7c3cd8edb1eb23d3c7b08f6f041209843138dc787121e7c36388de8f371cd4b5483ff2da61e6c779873d05b23b4a3cdce191cd2189c1308071005a16b42b185590aca15a491b8dc707321e6c3ca8713118a233c464893910864d8c9c6823f2c2e5914329835b0a5e14d405f869f1afe53e4a904e6985be3f3a70cc261005a5a3c39a8dfb1f3e5b4c3638dc69bb75aa46ed8ee51eba3ec46fdc3830952313c9b593be9bb70b7c7e14dc78c4e08242d6838307322314464892f26c617bc3294dbb8f4a3d2a6adce192d9e3eea484c41d1d0906160c283d11d1122be46788432c891fe66dd85291b811cde61c8529186513de1ce8047aae2027a007c5630aca356a002c00f008e1cdc45780051c2624242d6968f08561fe416f84f71b8e232c7c28f97128e0b6436384a31e364bbc3d08f369b8f003c0238737115e242431280732d1e10ac3fc80051c2616b42b1856509ee356e46788c910864d8c04f86571aa305f4b5247f99c2616b43f787e70fea3d4c7a78f59070e0b7c7b786c70ff20b6478c87650e7a1f047558f30976f0c84b3547f984ca3cc476d87a127b500160478029005a) (q (ReplayFast.packedGroup 6 0x1d1eb808746a36317448d8574f83ce2e4ab8fc5a12e3d5d3694e92e107a24ad2ba5c601215558d603f807d03c5015602a83c8898f1c5c1d29635098d5d2631d8254ae2329745218a49148e26ec51288010dde158438b9710ae8f0afc9ef974583a20be2ba1c01504a95cfe185973eae2b04a429b88052e293e063ba83451f01532e18894caae5f0c444b453e9ae5e216273fc55b27d239fab65c52902c24b9a7c2c5352d963e12a65c349025214b4a6557419a0e04a45c4573f9002079c09486ef2ca55cf627884daae7700ec034542582525092b9cc30b14215cde17388a3113e24a442f895f0ae605542568740ae6707bcb99559dab3a579ab9ac2152bcd5676ace95c8ae670e9409e94d911da216c46c890502a60f4c25284c2ae63176430c572f82c220eab96c47309d9532e0f394cb06e525a609481f1069a14dc4b494cb917622fc42d88692995594e09d87192ca516462c895e093cf0e441c68fd913cd5cae3338e0cae530be417b814704555c9e0ba8254ae4b0f7426e57238276515ab90c4e11dc95c7e2d2869aae3b07cc7ca571b8c6219cab8cc16d2e2f0afc19c5415a82a1d0ab8ac1e728b62494491885b10ca532ea658154ae271fb43f287c0ae2358043ba834712da1eaab87c55f1e861dcc4868944ae1b176430b570ba47a15e492057098bb21852721c6951c855c1e5ad834d18795bee40086ef0e81515629981290ae251540a95687adf65a1ab82c2db0f815c0e01c8132ae030e441c684d4adff0e4437185a893d727ac2d456fd85860be2a2bc1f30252515ca0956fb8e2e24044af87448e8f4c0426d47438e8e1f343a156f982de1262b7bc3410eea5bd637787aaade7152428f56f1842a44aa39bc7370ae1508e0f6853328455a7626d969d09a95bbe09d8ebeaddb04f4a5f56eb915221baab1d5630f595ba61a68b58adcf1534a645691ad22027ab29d6530e81508ea118570adcb008400e80d8adb30afc9b356d782960bf2b69c14109895b3e18c8764ad974e1ca2d4737a70e1cda9bcc60126f15b1640794eaad872014298945aad8311fc26240cf83f6033ab5ac59102b15ac629a834d28095abe09d830b2b960282b4ec14509315a3609d94eaad0f04f4b365685857e4f7ab3ec2bf27be074417e567582760b9ab39c1ed29370d0ca4d566f8a3e14640b993d8acdb0e94b34c717098d597640783a0ac7704ec0aa5637901e15bab1ac1bf088d5856997814cabe31c641858744abc721b40aa55d7902653aaae5d33f02b156ee3d287a1248156863c98932ab27175c1da558f82f205c424c55719016557e0ac933f0e8155360a582faaa6713843b55521abaa2b5aa7cc01d00c14ce699c95e6a9eb227c17454a7925223c42b783a10a4606d4a5354e583d60d344b454df921a22e2988c7610c39056e3f687e52621055e0ad81b302ad532e0dc8192a97f07c4a6f54a59016243aa49c05b04554d0638c93411ef54ba685292e920f5423e84790b307a2420aa45d1831d3a469aa2ec71902765082a29c80b289707cc1d040c58026031246bc3a5291a131c48088d691b7236c1d0537990124de2a1cc71f283b0e942635405a8724ddc46153ef8e7a4b729f4c77b28c14f6e01080b6a77f045424d490f921e0e82050c7190e890276050800101390f9e1f380512cb94e561fc8066a6f31c643518745266325844a54e1f9c3e04b298ac1fb03494c1602883c8a5fb1b2407f82bca5df1e8c85652c9825a003404f52bd81fe10e291bc01b04a91bd61c486f49fb75a2cb37482d84c620b27e7c1f32a653f2e0f995a09f7707bca724fb183d251727d4c26126290b262d382c89f3f16d491b4dc98a4a37220c2c071030939c60178e709f2b2004b39423b8b6608ea7c5c5272b953e160f695e29f032014ac94f7b83de551a73fc1ed1cfd37562948dd487e316c41f84d91805a0e726c5cd8b1b213dae2da93369ec30d7cb1b4f5384be58526facdf51bdd3d3e29495d69e8714b4a454f2b83de524a2b9c55b0ae53ca61af93789dd709847754f25869252ca78fc3472be13c6e2a595ba9e3307aca654f1583fe557a788c549297d3c262a594f49e030e0c9df494f8412253a461c81311853bf601a931a9de7159497e4eeb80e2189c11f4ee58e62563a770c5bb0eae0feca0e4edb8bb2176c3fe42e78e320b9a769c2432cf13b36a2d9597088d3b2695e92d309ea4b22761c16f0a393afe18395c89d7b16842cd86149d6f1e1475b4ebb80b20f1a75cc1d10392069a75bc16f091e152c28e4eaf8a961262755c5e107913a9e02a81e29d3b12a425791a29d1b0b3c0d440cf8ad2033c0f14e8983e2055273fc52928b523de48c88f69ceb14cc8cd4e63991e02fc59e4e4d818222fc42680e29c871a442d44e378c9a200c3534e33818219ec2234e298406209c2c04e198102095a706c7e50fda1efa6f9c1fd270537b633d96949bab058439b4dc992fa55642b84dbb83da064a5dbc1f72bd51cde0f681948b1f202cae344398d920aea1f8c3d128a501e61f88e5700f10fc670387372d1601e42f6800f05be163c1f88f5902022eda1f8c2df0bda003c0ee85630ace073c0eb87f507e20b6c16a82f909d61c2421c81a91b7637b4706818b060e2dca6ddc5630aca3c54792818b105759f45dc4737897620ac6dd873707a216c42f6800f0b1e00bc080839b118a) (ReplayFast.packedGroup 6 0x2044c07584d80b66132c27c7250ec961362f483c8b0971cb426d461b8b3a165c30d46db8dbe1b6c3fe58498e521ff436f84dcb08f177c11652f7a5ee0caac22c6d50da61ff2c21c1e9069e02640ca58418ee614ac3d3583f861a2044af9583d83ea038ac1dc12f02620342c1cc1f5067a0dd2a3bc0c728ed3c8e1a697969e433c8c79081e28c1f204430758378e461c842d4583586ee06fc45d885b304560ce18695d6aedb1984bb6583190420c6c6f94663903a198c39087010ec94cc69989798b05f07d406088110cf651d2c16c7170e8960ae291856cb05358149a393c6abe707d4af980e2b04f04f438b880d06ee22ec42d890512c23a24af084a70e8159a609e9668b04b52449be582383de0562a47d48f2f256076306981cb043206c18d978ab03f203ca9a581d8c224e12446c603101202fc9be888d1e51606e1f08eceb0331f6c354581786224d4ac0ac21505d1604e39284da8a7f12b49a889190a7d60462db88310d92511ac07c67d017e54eac06c5bd2631602e09880b1035960261e29757300f17943fe58059db61852c01c5c926315a663029698b0034f2c1475511aa220bf2968c1f506e94b0e96192e109ea4b42bccc8092f315ffe94c84a12519131e48388f1098d39ae2e08e6b0ce55ff636b8492aff7167c30a51a7a34e4a82bfcc67b29295fde4ee8026afeb351c6ab8b1f1aaa341c3019698afe716542ce8672afe3074c0d457ef8ce21f1abf6c1cb03a602a498a9239026203224c1c60713055fae3198672afd324a4a29579b90125e6aa4fc67d1012180c0f9949eafcf1c243e354ab83f2204ca55460f83f252aa305c60f0c164e12bf2c0791c255f8e2dc859d0c664e6430b569b901e5a6a66ccb8b19b20d1c68f578386822f4abaed7832eb95f8640788051a855f7e6d98dc10a5e2f2abc2cd6b1a1a0d345cf53ed8c0a1a9211dc02b047532be2928cae849309249f6577583de5dd2b7ec72b2df959d61859674a9b31a14a6c56e78f025b9aaa6c7312a99524e2f494929e371e2478d55818ac25602242c38509092276105889c85df0d9c1774137827604daa94c5552a514bd6bc292f4af475e8cb2e4eab88963aaabd5c6ad2f5522be4578398afbb00d4b6357db846621ec45d57d7910208d234dc5d90d3521f643e885caf9334945c685291a455ede1ce853912332464464415b81ea056a881c4a722055c166288c59067e2da28d3d2d1094a469aa24c5b7005e12bca2486fead8f170c108415b8d6a11bc0ad563788d613c2b0fc80f2d8e58da0adc15b053a1fb43f2846b2f921f0438496312e0a587c3f687e50f820a4cbdb561f8fe6587c17b896b20b55edebdb85e300ae5f5ab82d7c92e095f660638f288bc7178c11457d78fe60b5417c57d5860e32aabe9c30719595f463179463129d520e40794830d4d5f3e0c3882c9d4720440f88ea312a55f3615f8576af9710ac1fe57c98ce2056abcacfd909d5056ebca97052f7250f40ad57c78bb25f162df8618a02f40ec11890169fbf3fd41188fde82b7056c1535027a16208c481357ad8b7e5c32b0fc7ed0fca587ab82c7ed0fca5c12bcad7952f7218c43f687e5054e1a5c33684310f8650f4bd6579588625e52a58c5790f855256a4a94b0af8711bc27857c19fd60f447fa57bf8c0e18146d05495a92a5e42bded78718055eee254849d21415ee6100837e906f012441b515fa2b245a4251915eaf6f178c1155235af6e12bc2529234af6f48ac2539224af6b15240bd504981fe040482457b3af66401480584a320295ecebd984af094a4282bd9d083094e41e2bd8c4dd09d55ebe36386fcaf5b1c142d4473783da1cdabd5c5d92f5316e430c4da9901e36a2146c28d2e915e9e01784af27755da636386f68dc71b8cbb4552d8c4e0984038952d01355e86bd08b8917f60d0c66b574f83e25d3abd2c7ed0fca1f12bd1c80f2d255276408949d29655e86bd08349067e2fc2bd0cb4f067a2df2bcfc80f03e653baba7c1f32e9d5e7608a8494af0f5e1c5ad833d17055e6eb2e86012d255e6630086a8aec35ce4bb05755a32a128c8c05423a8465d545ca579782c214a46dd5423972a349c69a8d3b02c2508abcac7ed0fca0b6c3e1579390220ddab9cc3112e715e4640886a6a90358dca4086a4a95752ac9a9578f821e04cabc6c80f29dd39d60948e74ab6b07e440983a126ee56d2bc5c7090ec95e263848766af0f0d2419f8bf6ae4f15dcb9393deaf0b0e341c583fcaf075e0c1a0834d17015e0e67e833f179d5e063b981610a5e14020adc7ed0fca1f040ad870527914d5eacf93572a095dfebbf8341069a2e12bbfcbd5067e340abbed77716395dee37785310195572e26e8a48ab8f04f4ae595c6a96f14dca5b536d90024db2bbcc6010e2e04f446b5777aeee2adc1a38b00aeef0d041a68ab4a5c74b8c96e577583e2079c55b57738a4e2e42bb8c1f907415dbe33893a2aedb19bc2d4576b92b21e9abb4c11b09315d9e2a287beae8b0afcba28338ab270124ac9576583ee5292bb1c1c905f548e609781a4a45b48b491c83d1244d5d8652d83031441558e29a956291b7236c1ea557183e655c2bafc80d06e55d765c98cdb068e34fabadc34116f90cb69ab832cae1316ecb8457598a5236e2babc5e107895d560948d26aea7350c5ca834719b95d465cc85291a7132ce09e813b1965))) (q (ReplayFast.packedGroup 6 0x3fc75885b5070609cc1038e4f04c601cc0c3809f107a210c41488cf00860e6470183cf30d1087610e84a31f323b2c78184af1d2a12a47d686e70c8a09cc0ed87f103be1fa40e681d50f823cf41ab8e4f1d62068c77182d906423c841728e6486af08742518f991e7a1e847658f030b6a098c1ab8f872c863b8c77b930d1ea50d5e10e84a31f323cf4131802d0f423b2c78186c90b6a0e0c13982070c4a3f1446f8f9f087a172c2eb83cf1eea4c14701421d8b6a0e0c1b18367043a3b8cb208f870c4a3ac4727802d1e0201cc46288cb2652251c20593c7087a3ecc74a88f50c4a09cc1038dcf06ae087c7818ecb1f321b1c080848b2f5e13e4242892f0df61c5cb3487990ba658fa10fc897040e1b2407f892f1052087c21c4fb384e6081c1698f030d9224bc2eb85d11eea3ecc1f38e02843b4c7c10e8f98a63f3b2c78186c90c4e16d41c18273040e548c72793731f6617443168593118a226c1ce931f1e79548e7658f0327720c8479e421dac523c0c364847d0212548c10e8f0126ca393a10ec6270b6a0e0c1398207118a24e449785d11f664dcc72780711dd608740168828ac53189c2da8393070609cc10382d31d96086c74a8f99005a01c478081010d8e23144148939125e087477555239f321b1c25181db0fee13642ca95230b7e3ecaa91c5b5070609cc2e8862d118a0e5470183cf07a258a47ba48518ace548a0dac6dd059503962c3885081bf037c0da80e4b197202445d88bd12c22534c0cd8190e8963261ae813b10e123f60e88338896f516c25b88fd1245631e40381610a5e3c72affc0c12bfd63163c188192b5f5a7cad758c383ea51f6060947d1c656306a2d95590a0562fe38487830f8610c43e058af8f064e8ac53d7f3284d59ae410966384024e0ab11c821315d5856c2787692c1b11a427452378452089c2ce9236abbf20846f9526d8aa238a28e8d26d04c24742935c60324d5558641098a6a703577c174442982de5b9c2a69381085206aa972c6e70f854a9e2aa87c6a4e715540d65235842a02fc33e896f29c2038a8afc3152a993db618d8f678e121da27b1c3190e4e1daa796c67d101e5a4cc0f4f17901e546cc0f4efb8a12124a773d23522bd260e10a89829daf1b8c7ec4e3f88fe57826e5c157188307c4ab0490fac2a078a411c5b50b6216dc972436d861a35021b5c59d0b2e185a180d2a724e50ae62d0859b0c2d0ade77294932a9909e61b388230d1e1ff20d9c72705f10416aa481a48207243c77d81b31b9609cc1b1835706ca0d9c1b083011e2e0b947408e3f1dce09c41328c411e5a3d9c76b8c991ea60dac1b6827904ee221c44d82b70572041408186cf0d965082773c3011ec63c5a740c26f2c450c061b08367121e3bec16c8e8101fe0b6c7b686c906020a961538471054937be139836306ca3b9a180c90f1df609c4132826f18823d9c76b966b1c7d06ce18081b3059a3bea0d9c36706c237bcb0683011e5a0b647408363039a07541b3826f188206cc71f43019e2e0c044878efb18823d8e13982311bde3bf47b14c4184ca598c796490f843637bcb418f67121e3cb2180cf1706c60d941b3836118820c0462654f58056061c04f4f559086250c991490f86c60d9476382d505a63d547b6823b1d0106ce0d2818716c50286405860706120854050890f12be06cca7a58bdaeda1f02c5dc03d263562e610480711051600e0209802906f081c41b58b781ea0aa2953d2b109464a9a246c6c70919481e903915509464532903c4af094a481ac5ac1fd035162ce29a81ed01954ddec0f93772f2525f6295897cb1631c9426a49038f9a1f2c23f84c50a02243448158af86364e0a9f4d3e902a962b61b386970ff962ae0fd80a9035505ce0bb817292f325e43d458a99e823cbc2558e7caebf0b5419c46358f1218d428f54fb8f5653ecbaf58a7863237cac52c2ff2749628e18a93a4b14305e43c6833892f325e44608374b13f3e9c2528f68a73f1c94271939eb13b24ec76f54d38a6e534ca5b589b8b8a16a2c4cc199026518d61c785c10c6905ce0b98026b12f31cc1498c16a6830c2c9a05553aaa60dcac4ac60b0ff9624e0199324b123076426e588f8f021482a6bc17929ad62362ae855b1b251e263c287890b51622e01f9318b1131b8c9b358878ac215746b95321802a4c82c42c5610ab635d2c41c2932925620601e8210b0ff00ec05b587d89523ebac3dc18911ca61e648d853a8c6b18d42d4586d805a61849ae8398ac5713247b8440d9c9661b47228dd30b3e39441f2c3e52c5501ee2b0855d00f618bc20658778abe156c67a8c29068a36ba0b1d86302c66192c3ac81d30e71c943b143db80a20f6c0325871803a04cac37c55d0ab6152c2a88d60b0c315842ae9860b0db392c7108e452c223942c35c4a930cb15742ad9864890f15742af86c7090d61a601a806491ef15742af86c7093e61a447b8486b0d315742ad879f093e14e2c33c01d27b151c62ae855f09461b1ca388962b0cb1e7c29c5471a8e2121ac31c5610aba1894202562d8ac2157cb16586180e6101ac2fc1890a7512262ae855f02021222c2ec40702c74ca448b4077927201dc12081631051616e2aa97eeab6f09b4adb58598c4a102ac2bc67b0a665a6a328c7a10b661942be8c2092fa1615601a804f00c5614e1b287270ff959260f79648b0a3) (q (ReplayFast.packedGroup 6 0x637c5db58ed8a4615c2c74c54729dd5e6ebcd8a5a890304fc24084c4b1cb1c942709700976f63745218a550cf6267c06098e514ba200c5db8a5103de54ec2338a3cb1cb0e3c1c898e931ca293ac74d3f5133e2954c6e8a43018263a452898ed298e23cc4279556b1db29542cd85a10722153c2338a3d0c32181485598eb89ea4272c74d8e7149e07dc071884b124e51642928a46b1cf0e3c1c898e58f02152428c58e38a9653bac6ec69931b96386512877329ae293a5dbc0c103ee038c425892728b22edcacf8523149e53bc4dd58df852a50f2c6ec38d071e035c22858db83a207240d458cd83960a3ac4ad8cd312963661c5839131a54a2e1c5839131ae4a2c2539180b1af0e341c892cd07a24aa4252918aa59b4b3425291a2b1ab0e341c7868d08a1634e963929109464b5ac66c6bb319963461c58391258e4a44252919ab19b0e2c1c7843b319a166c9af58cf816a10eac66c0b530716256a548025003204cc23896d7879e007c1c5801900c254fcb2a907d094a403ab2ac4a1093a4012a9fc38b0722402c84d84ab20f153be0b7958aa953271490cd45f150a48640f7846f13494866a2f8a85243205740b68a2b06b605bc53f855d2a7e06b408f845508de29bcc3a89a501825b7aa2fd53f243205bc53f855d02da28ac1ad81d302ba52a44d281f729d25b5c52394ef151e149cb2a834513ca0a7c545987528be5162a77c1f7307219143338a8b101e53bcbc8c38d071e19d433d845114dd5b5e90c81d329522694a74953f307205bc53f816d14560574b6b97910ce22a3ac1cc38b071e10eabc8c81303ee1574515835b13ca60e445f987503895b5e0fc83412ca952a6a5489e52a7e48640b78a7f02da0e2c1c7843b0ce22a3c2938a2b053a291c1a093e2a95354fc0d6921902de29fc0b68a2b038e166c2d2838b071e096ca548a47054610ec33982d906fd52a61c5838f03f2204c19e94a914020a6c5458375117a253421d864508b25e4433d8a6eaca75544a70951eabef1914a01553f81e2269490c81d329d2023c0b78a7f0aba05b4515835b02ba61d40f7953ea9d30e341c780bf01825b5a90cd219011e61d4afb8a852ca6291c9d282ff01e253a44d25653abee2a1490c808f2ca62a3c23680b52bf6115454589e5134a29bc1a595feaca757dc54281ff0352047c90c98952ca610d43e3565383e20e341c89652b12b57dc542881108da2a2abc1c81b03fa5e0aafbc1f330ea62545239831316a2a3408f8313101657dac4ad83330eb0e341c8813b027a5d4a3e4c0d70f915e0e7468df2a433562c53f92f3035a06ac0f281fd03f607fc52389a5150a48645159783151e149c2b682ff06220c0c5468a17304b0afc0d95783950a5a149ef8783142e0b5c18187c3102e4ddc545565587160e3cbc15219835607fc54281e52b1629fc1c5838f2caa48645479783887619147c55219acaa06ac0ff8a8503fa291c40981fb134a06b4ac58a7f2432616c4f29839117e24a4a9a5219871e0e4438482dd151a0c44a02921b09ea4862b2ac1ab03fe2a140fe8a47102606b40f2811f071a0e4419e834113ca2a3cc2d96538dce1c2454683112ca65954ba9ca171fb229f2b6bca6f0f922802a22c72705ee5114b9456b582d204bc0d456758c26138cc3a48a583e64db44529674acd30c4c5ea565b86825deab21c3172db159063fe85111cc958fe385876881431c64050562986821eb2ae1c60711b551b629a81ed28d955ce40a952389d21daaa59c089083552b631886330ff94fbe09d830b2b914e2e2838556a6f35d4c9bc8b83069a34029bcc33f2f054c7e3f987e50ed54c1638087070b514b669f792d89ec720847b14fbf90364e2a7dbd19f095e4b727d9cf01005a55ca26cc72509b13eb601783989f331b2415e4f0784ea524a0c0c18101fa04b2120c3211e0e09027c3c02f095651427bac13d2d6a59a279ed65d124a2364ae14f038c0a3b8e40798249d971cc4b6b4eb18a0e1b8a74ac2db05aa4d9a740c4493099399636d84989c9f1afc30e4e038dae37be28384989b9f499c257924c96db52b406f4b63867e52ca358c30b26f1174e12f8657261a4ef227cc15f068e065221bc8150d626252172c3032a8d087605a81aa839b07346e78f02839b0874081827303b61fc40ef87e9039a07541b287f706c23cf427c82df05b23efc790876705ca2d8c21b8fb70f821e842e94b6384e607340ea81db03be13e416c8f2105ca1fdc3f482df0ece3efc79e87f106ca0d847d687c30f46174e66a830f196113e62428e951e7a087408181cd03aa393c0d2818709f24ebc1388fbf1e7a09cc3f887e906ca0d9c7db87c10f422de410a8b6c89f33a5479e8e4f030e07340ea81a504e6076c0ef836506c20b6c79082e5061a2dc210ecdcf1e06174c74a84f9011e08747db965b1dc60d8c0e681d506ce3cf40d28187064237bc5b14dcf83b6077c3f481cd03aa0d943fb836105aa0b34790876712d5174e27c821d1f6e596c7718f3d04ba0b4c781832104e6076c1b181df039a07541b282d91e420b941388bde89f308747db93ff1c9d03e607c849886af12a46c8421d843a3efc1ab82d51e050d5e1ab848586ce0d8474043579c9e00b41ab8ee3043a3efc2428f3d030e0b7c74a4485905a3cf21abc357005a3ac47274357843a3efc16f8f3d06ce0d8cb208f871d2a) (ReplayFast.packedGroup 6 0x607c33d96929377096c1c6838b07fa1afc23582af320a0aa24cfc46b055d261e1c5839112f746b494b91a1094a4b2a486c7eb0f8123be5118fd9153112fe14e943c84fb0d741af89f6814312fc52e991d176e27ec4778a43018e1a144868a5104fa26ec0f6897b0ab602841af838d072205842948571124223aca6c883b074a04d4524847109ba2954392979a91df1164050427d814223bc25f8a5d014209f49e88a2484fb2edc4fd80c70d0a12fc52e890d14a20284238991914aa1914338880f13ae08e4aa5827c92f702842358a3c921b11bc0504893b1221142050cbb7055a2edc4fd899f017e12fc52e835f071a0e4440b897b1126148c2aa85490a9e26ec5278a5103d205842ae845708d2290c51e98ed124223ac41d8447026a0e9452485671fb2137450887eb0fe63ed40508a5a9127291c25f8a5d0cce25ec5db89fb133e02fc1af838d072258f4c1c846d149e294422b84690aba07dc2928a43147a224c4dd857102c22484475883b2a5e111c09a83a52b95224e047899f097e29745db89fb0046169405a825513ae54dcb298239144917561c78391311d12fe25f89bb2c06152c2ea47a783ee03822ead61f11de587ca2280db149e1e9ca89890d0b661e84322889314a220142ad84bf23162edc4fd835f130e0e041c5838d07221a14063967514aa19343238a4708d61bac51e856f294e248449b88eb0e22111c22294970baa292449884dd107e04d404e81f3107613ec87a567588e2587ea89889314a22014b0f56038f4e580ca89c89314a212fc4dd85230a4e63c2486c7a70c8a224c5288805176e27eca89889314a22014486961f933e07dca2d892710962edc97d89fa921b291c3d3864511262944402855b097e26ec8c58bb713f60d7c1c5838d072251142388a550cfa24342a58a4f08d6116451e8a430ade529c4928921126e23fc4758711292e531c52484dd026a07440f9883b262a13ec08f84b4ac0719144498a51100a2edc4fd9513b072023ca229513133d511625f80ab13751e9e523889314a212fc4dd960329de293c293897b100a156c8c58bb713f60d7c3d38f43ab4e24da3d3c89314a212fc4dd960329de293c2938f4314aa20148c598f514b615bc4908923121625643d386e7312a28f4a2296751491580e4bd8f4314aa224c52888050ab612fc4dd918b176e27ec1af838d0722148c2a58a4f148e580cc7787a714b61b9cb0f89251242216c4858933288a29247ec96ef1421511640e8bb70e3e25f45088a25062e0afca22561f8a46224c52888051e862954a2d81f708e2267ab01c5231126294440289772b4f24a42b75513817e4a960fb95a728b53d0e7a18bb713f619f425f961f13753d0e4498a5103e6224c52884bf137653bc5278527176e27ec33e948291272edc4fd8893121a11b452a88031e861914237899f28fe580a7a1c4bf137611b452a88030aa2224c5db89fb307211bc04780b5133e275c3269512912707bc44944bf9e86294425f81e9112512feb8784bf14b620048c5897b176e27ec1af98f51e862944c70894511523c7c15887df02be24341c7839110e204d49528a4902822844b888a4f0a8614643f5943b05f95c465db89fb06be12fc52d98f51002462c4bd8f4314a263843ef970f02be2434438991f254a0c7c0be87910a5e5c42c8fcf4308aa2942c70c56108aa290ab87c1e723160e441c78a2529ae293c0b084bf14b62004c7a8bb713f60d7c4bd855d0fbe243443892a514925c3c52352a5871a0e447ec813b1421462e1c783910eea63827a1c97b097e296c40098f5176e27ec1af838f0722156c0f6853528b6248449489372c0263824bdcbb713f619f43428a5508ae290a486cbb713f602fc063899f11df116452144bf897e294429a81ed100a0e3c1c88a4711de535c512815f068e516c4918865296d23be52384bf14a207b41c68391149e21ac5248fd9142204eca2a486b8a6a07b44028f432ab2516a25fc46d14aa63945248a470a6e21ac52784bf112711bc4cf486b82fa291cc728a49004a00641c684550a86290c2338133147a04a41d2918a897f05842ae81e9176e27ec05f867d10060d7c1c6838f07223d0c23f970f12222434435886f112623bc1a384bf274238cc952834f12f56476c738a4e8a8b1514b1e591b89d2502426e4bb7976e0a4ca1e561f8a461544b0f8a50b2330e2c1c780ab0aaa10eaa3ac809018219ec301947485d70bac1165917827a53aac8ac38f0722289ca6b8a64b2270e341c8813b027a644650e8fd91525643e32286a6b21b19343d6590b93323f644d35331838e4e0a959d6930add4aae4d689a10c02268c33d838d072249dc1d289a71fb226644d0860110124cc4af8527787160e341c892b324ee12749554bb7b20a2edac84d909154a203c55459099012202c551590783fa0dfac82c2912879640e4048603268164065558a3714f62a845568a230cf620241ad81670ac203043bd945d83de5172c7fc9b71fb2271ac7ec31b274963ee40486032c9158f61c783912c7963e633d978c8d071a0cacf5583818219ecac156d7adae14dc29a8a84adaf271429889ca937b2714b6b89bc90d7245443594b6b1ef138c3929700b1eb0e341c887190e2e28447ec8a489f6b614c3928a11149205047da58f3924e212caa858f1a9de293ac77c54b149e291c3779840976f))))) (q (q (q (ReplayFast.packedGroup 6 0x299a353d90908821a9c39c8459131619ec33e8a6f13fe32bc2928bb731a20c142b6498bb21211041c68391131626bc4e7c7170e325d4a4d7c35b1cfe27142aa92189317642422085250c064aca39cc77b0aba0d6c22089a5195e631c38c873912662484a2947398cf619f44d198dd132d1a9e0b3877b0aba0d6c22081f7303e248435387171b921ce2353d81f12421574220838d07221a9c53e8fd9142e1c6439cc9330cf619f4a228a6e8d4f607c490890b03ee15743c885253182140424189af13161a9c38c89330cf619f453898dd14051a9ec0f8927129a24840fb8381141624cc35396950e2a18942fc873911be4ddc78b8bb7312926bec0f892d124207dc1c68391135e282c499871109ba04d443880bf0182273a505c67b0cfa273ec6898dd312926bec0f892103ee1c6449986750cf619f44d78bb7060a4dda4d7d81f125a07dc1c6838f13fe114405c98c8931f19ec3428a088de70e341c887170e325e22220ca21154a11044c78a0b139e1bcc4d7498f94422a94220892710962edcc6e8a79131e26bc4e7ca212c6e12f24c7c1f926fd1bce0fb950c888328845528a8d08822a7c292908b321215ba220c44131c6273a220ca8d14422a94c738aad0a620e441c794d7146a1dd4279908b1552290cc84898f07020e2c1c681ed28260d1c0af89211246032cab18f85114e23ac43286f30dd6191ca82942d097a01c427884a7095e114c1fa928d24fa49c453c84412aed422e5108a9788d213c425e4a6b88d213c2510c46d08ce2a342d3859b14d63af4510870f155a422c54f98e9139e14dc54b8025071600641c6974d02664a2a845ca21155a169c2cd870f1d7a29ac546801f07160e341c8852b152e5d34c6c928b08de595c9d64a2188aa29e45108a978af212f2510c5451d7a29ac5548a43003e00641c6839108de422c0308a211fb22a5a845ca6b003e0e2c00c838d08de0184a78907d21160f4485554f188de26bc0f780c102760d742a28a9f0aba2a3429689cf318a28d40b39581107613d442c94f12a7d5d9630383092ec9224e1c6838f07221fac3f68892b23b1d043a1871932090b9e4d5954b0aba58f444f883b323a0b9c0b382b12b6228c2c8fd907014159b649088eb124a2414b3683a5037e110ac8ec9cb2c7a26ac0b0954b1075644603082b893f30d6c1af89f8b217079c0f78992b13b0e341c8871731393c5e0fb8f16b20b284c3008a1eb1ff0e3c1c889332c021dccb0158f583ee519ac79d8f314d2261450958f38c0e4df4af88a1eb1e30284c77c8251be563b655298eb32260e341c8847108d226ac27781ef1fb2557c1858a1cb1d70e341c887170e326442bbcc13d14e12a5ec768a97074a5de41c68391211613d48435779953a5de454f4a9787222a5c54a8a910c0263acba558ed871e63b41d28a97152a180484a58ed871a0e3c84258e186225392aa5c0c1017e552aa16c347285963461c68391142a3f6453858c7871a0e44c8548ef871a0e4409e813b11dd163e405838d07221d042c7989d8e3223bac4ac38d072227dc7ec8a02b1230e341c887170e3263fac47c335066e071c3f093829e1b1a147865839b02e0282bcdc0b503595e265488fd914355daebb58922aec30a8c4d55711903e1602b87c7830f8559d61a698c6acc3201caf9563d86b20d7c5db8a06ac3f0e94a6c56039536535c51855cb90221aa2ab6c67b0cfa552e53a98dd140d544e06089a4a94f15544e5523583de48d2a22d8dd14014ff633e8a7694a30bfc52853d78e4e1d9a9dec773100e1eaa78ec0991e394c2601280190265462e0eb87fc949f0e2c1c88a4f31a212842559288949f0e2c1c7839122fe46348c9919b09ea127452750f58d760aba849c72705ed42265db8a009f6b0c8415e9309277929760b6833494b763ccc0f4a55929e24e4c4e4a51a7065d82527c38f072229fcb1e958b29de146454781c70fc21604b6b4a49a6c63daa523c4670aad261e34e843d08f512f625e80f5057112f69fa82b98572166c1c585a1071a12f447392e891fb0afc17b82f50fd623f225ec4bd27fa0ae45249021214a08c44c3905a897b291c2cd8019097a292485285b104624084a1d9365281a09d41408ff1214e40dc01696611dd5292615c859b0b42239a25ec38d21120ae41c88fd914c6426425e905b062a0c5c0508a6b03e22034ab6498785b20b6c4c38a60948f0e2c83d4a438cfa19ec53c98dd141528f63f587e10ecd284640a97888573119c15c45d59022268c33d81f12d2d0ae61c6838b07fa1afc2ea8a11176e028450482b9287620848108215143e0c643939763270528461c6838b07fa1afc2ea8953154527ee14e89bb8142254e4099771125a230418693528bab0e341c583fd0bda1afc4dd89fb1422175414e82930142281c408937d12a62304439c1f1061a5e4a2eaca11071e0e444d581ef147a1f443e9881110062edc5538a07017e555cc89884b2132424c439815d09f6175454d4a3d942226ac51e836913560e341c583fd0d7e0ab4c6e8a75018260fa51ec38d07160ff42f68bb7140e19f405f86a912a2289642695569423203ca25838d07160ff42f686bf137627ec407838d07160ff42f68927129a1aa433d867d125a23042358453134627fc0fb8bb705224f5cbc949fb8b4e166c2d285a113de119c235845313d626544ef89d7901e) (ReplayFast.packedGroup 6 0xbfcc7848c3b1d62004ab6893512c2224e18596fa90db63ac37788010eea0d6c2d3859b0b4a168448588b512da24dcb7b87ab2ada02841a28aa3053e27aa3bdc7df14de569c45f89370d0a28045db83410ef51f7ec6e845908ae28044d28a8b303e19f4a304777871a0e447ec86f189d612f2192c3230bf211041c68391151e27441928fd9153218a45538caf31c62a82314c46f08ce21b2192c44106b617e419189d1064a288c3148aa731d22a84378831f08da11bcc8089b08de31574c4e98dd08c228345558a0b10121f7c430846311de0c2cc1189b08c53230c2fc8a23064627441928441313a2a3c1ad855b1016224c55081670a4a131c490890b12665344280862914f663743bb4629890618a429284c7124a25844c8838107160e34342867b0d0210fc5068aab176e0cf418289f50b1e19ac37884a311be49e2449c4411016156c2fc832313a20c94c4e835b29de224c2918a7b0ade2484496893311821a145069817176d230e2fc8a23064627441928441313a0d6c48398e929de2a9c291855b1016224c53d856f124224b449988c10d0a230c50648938bf20c8c4e894ef088263a4553880b0ab6148c1c783912b9a0c94c4e835b31ba224c506856f097a2484273893308ba19f455549078bf2288c19189d1151e11044f28aa7154228844f48a0d120e282e342867d14f6118455549078aba0c94c4e835b126e241c4d78a99097a137c4c18a6c93d36274c6e8bb714f60c144f488b706e127a62ae832506b624cc33d89e893cb17e4550855d14460c8c4e8832508826274547835b101614942638921125a24cc3bb88c111872edc3bdc30511851dde5058a0c898f202c2b74325871e0e443b7877b2b9a2a82191c5a70b3617e4387831f06b61104012801f004616941c585a10722057c3bb8a8f098e2794553880b03da516c4908923125a21944608a3514862edc12c8a0d14e20b2c511822f0646064c08f96f086470e2c1c88325064646f48e184a3237d29c63bb85f914862edc50680a10882279455381ed10160d6c54784c728b6248449688c1146a1dbc1c783910ef62a8429081d3038e4e2418a8a71064a4e0c978951f14f529c63bb85f908822a3c4f28aa702be5092521c4410bf21ddc4f28aa703da202c1ad8a8f098e516c49688c1067e0c3c4614a3583da202c2ad989d06b624cc5058a0d176e0cfc1ba4a0b8d0a19f453d84571555279622085f90eee282c4f28a21901227a2505c38f07221dbc3bd8aa10a8614624f2c5f90eee279422a8a7a93cb17e43bb89e513d311b455549e58bf21ddc4f2846f136127962b084410bf21ddcc4e835b0cf6057c0f480c111de5082263d89d071a0e3c1c885230a5a14cc5508aa72b16146422a846d03a21fac3b78a7b155613742b0867b10122a642338937098e29b23bbc17d06b611041c6838f07221dd440087770a465b5c297853708de11b453f8779134a2a2cac5851908aa07440e987eb14de53a4bc884dd0ac224dc53e846711e2525c53047778eee1de422088010eea057c1ad81e730ea27944f48a01140629bc5058459017e2692505d2e7140b11545424a038ac23c324f4d87503ce1104c6e8bb714de63842b088bf038a0a4ca8949e58eee1de41a3844110021dd40af835b13ca27a450098dd176e29bcc708f1d0ac222dc4d28933019a5e4414d8a8a93d361d40f3815f2bca22b44348f613086268e537845913491dde1a3844102fa169c2cd85f90e1e00941c5801907221bbc09992588bf3639c2fc846f0bf2119c3bb886d803e006427699108eef17e41ad87770ef6268c23684671d7a153c0b3855d08820e341c88fd913d221b44f7c441134a2a2cc818a1693d329a44d08a13101219ec060945c90db007c00c8061087a0d6c95580c103de273c50f813b061621b47bd49cf87160e44300974b20fe127484e49bf87160e3c33898ce935319ec300932c934717e423789a908aa11044df89a308ce59fc23684ed14be29dc25c88090c024d04c6849a98eee17e4220801f07160e3c1c889a914de14b42a7846d08ce29dc75e8a5f0c025d2c76492992cae635a4d4c4550bf126363f592e50e81262e0f897928ef311041c68391139d1dde2208777153a202453f85f9071a0e44237854f08ce11544d48ebd14ca29cc3009277074a2a447ec934114351dde23685f9952e11041c68391321217e45458aa3153a32bc2928a951fb2287c3bb856f124a248449388a112c24e244a68779176e28243428a7708a663ca3bcc719060a50143a0833d067e1b9c4f7985b13991dde1c68391195e2a547ec8a1f0e321dec2ad85250d4f0d6c7a145f9b2121e441ad844107021a9c53f898d15361bcc2ad898b14e6637422c8a05135219f40fb981f1e2e3cb4490978d0bde17e449987770ef2237a4c5c55b0de60d6c1c683910cf6262c9c489330ede1ddc3bc89e9139207b40af9413125a50dc5db8a05018e3f2cc64978893d319ec4c6879113d25dc449688c1124e25340fc838106ea5e34354833d0bde17e446f49e98aaa2edc0508a052ede031ca5789e8931719ec49089492826607c4e489a9321e6462353d90906b611041c683910aba1dec0b386a731d62a14ab68937120e262c50e8fd91c7e2a4a4c5c55d321255b422098eb126625243ef956d140611ac4c54a039356552c0f798c8935f11fcb69498baf32)) (q (ReplayFast.packedGroup 6 0x18a47ec970109be163e220838f072211b42bc8ebd320a4b0a27ec467322913ee7de85791f990c061c5838d07220c042bc92b4898f041c22086ef1002059433f856103620e3c1c88a312c7a63aca6b8a9b0ee61eac4b9896d12c263fcb7d8685140e0c3c5db44b5820e1104377880102ca19fc2b08797097a096425a963d143a230cc768aa2896b041c22086ef097a096400f85a1096a2edc050822f274a169c2cd870f064618942bc81070b4e166c38781b107160e341c8929d256a4b3ca0591bb0b6a0b3c10385d70dea484225ac259020e110437785a70b361c3c1b49739063a5c2a12cc38d07223f6412c838d07225e5213ed2b508624ada0b2c1650ad61dda0b2c441020e163c29884c7124a25840d881650d02283a0b2c441020e163c29884c7124a25843408391071e535c083858f0a62286c0b28bb706d225c42b641658b4e166c38784fd0882202c2c781070a62131c491895930821dcc49088eb124a23fc494892d0cfe158400f83810b420e341c8827d045e27dc34280c72bfa536449b840308021c4438b87130e2a286426e813503e621c427d8165096212d48d985b5005e20da2c7c4fd0882041c1c8838f036228dca6b8aa10a4a131c49289610b1e15ac2d3859b0e1e0e341848a231fb22a6423f84eb259513f622081070dde0e441c781b1146e535c5508525098e24844758925120a24b4c4e880b0cfe15841c686ed08d611a44d88aab03ee030433d94c709fa288c7ec8e3f153113f61ae893309fa6322376c441020e1bbc1c8856b071a29b4376847113621de47ec873f14451de6536867f020e169c2cd870f07160e341c88a9909ce0e94180473fb13a5d92376ca6d0882041c1c8838f036228dca6b8aa10a4a131c493894d0cfe2aac33d97988cff1bb433f84bd08a613c2376c67f020e06c4220838f072229ec5148a7529ae14c42638a73124a2484482896112161a04c68871708fe13140dc946e8d031c64449467f88860f3c08385a70b361c3c0d88441071e0e44236845514ee3af453d8a290c021bbca6b92db14e615e4961444388ce115452f4107836211041c783910ef228ac54794d7100229fc2ae877310da041c53787df1409041e5478391071e06c451594d714fe1dcc2208801020e21b41c8838f036228aca6b8a7f0aba1de4220846d08ce2a2c4d48a60820f2a3c1c785a70b361c3c1c58a850ef62714a2f88ef020e4a1c92484310f424a12083c8ef08822a3c1c8838f036228aca6b8a7f150a149c263892111d6242ca6081bb08861dcc27f81070aba20043bc886d126619ec54586810cfe24944b0898907021cfc37686e9125e21d446288fb072a59b4245473f88822a3c40087790e7e11a41e88a6091df2a143bd89c508822a3c1c8838f036228aca6b8a7f0a4e131c2ae880112421dcc3bc886d12661a14500945f0cf62a2c340867f0b4e166c387838d087e23bc4838a6b2561241e5db81f9088220044c483810dda1ba449788c52b860e52477c38b071a49ec92384310f4249e23bdc391071e06c451594d714fe15742208a8f10022a1429384c712421dcc3bc886d1266248c432890b0b4e166c387817d272e155c3bd486d86b20d7c844477b87220e3c0d88a2b29ae29fc2008527131211041c0838b071a1a0421f868524ea4ad450086ed0dd22edc4978f23118a4d4239cc38d07221ce425484a325511ce61c68391255a127495a46f18e321bc2353c38b071e0e4494092b909464b02191c38f06464b02182c719060a1d022fcc2552a6d0dce1c68391145a3f6450743258fd61f0a191c579257d06c60d8838d072218a42368fd908de27bc2fc81b106461544237838d072218a47ec846d0b4e169418f98e90f1e07fc2b18441064a20043ba835b0dde0dcc5db80a106c2209c23384551d7a4aac49a971f0ffa1c44528991d12ca257c42f89330382608a1b9c77506d20d04b9c81f10dde20041b994fb117614ac4b086f32df50c8e35385f907160c942208323138a1bbc05083410b4e166c387839126124962353c025003204cc1918369176e26d44e285a70b3617e4387801f071616841c886a7136e08bcb7846a78646169c2cd85f90e1e2714220838b07220c541898ee684b3119c27641b184b20c8c2208325139627144838bb7136a028437796d710021dd439c86a713660d14bbd87ab03624bda39cc32308820c944e589c5120e2edc4da80a1047226cc353c29f053a2734a93899284b30c9435394ef04b22a1454d852b10d9096635383232952110419288010eea169c2cd85f90e1e0c7c01280230b4a1bbc29889070eee2edc16582592422478c19095908de30c2cb8e46a78a46110419288010eea0d6c3bb86a70ef22a1450b855b0ef51a9e291854b0de21ddc220832510020d6c1c683910dde21b42ad8907176e028435387110e321bcc26e89f702ce04d40f98f8128b62754490829f1076287c05f829d0e711a9e29188ef0ab620043ba86a691df241c0508bb70a4620041c6838f072219d4477893508a207642b784dd124a1f8c4b096fb131f0bfc6f94935931e4ff44ff48ef91de241e3ba81f92cb523be050829f287921b619284410dde1ddc40087750b4e166c2fc870f06b60e2c1c6839131d62a6c50e855d02ce21b4a6088c31546115c53a88ef087e63b418048ef90021dd41ad8935126625844b696fb2dee) (q (ReplayFast.packedGroup 6 0x18439a83810c4a24bc4aa86fa8543006400f80db00c61684011859b07160e34829905507a2239c82f4155804652aa032c061062e0e341c88fd90046018425e815505422a5409e806509ca2a2c55188130ada515c2918525139a53bc54e40658046007c2cd838b0b4200641c68a6900ca1864263c4c720a50a860aa82a100c217e4083943b31ba4fd41c683911fb211a42c784fb80460e2c1c6905309f641522c7ca63027a163a2fcd3f5026a0764c6a84690b1f07c4011838b071a414c82a815910ba212c27d8a5f26fe268227dc3d10d7e417a23bc2d52e510a862a2838d08ca008c00f80190542279c4ef847700ca13ec4ee454584b650f227ec0232bad13ee1d29054898f41541e8905e82ab01840aa80a0896b114423d44438a6a5a6a13ec9a103ea204c1d0827d124e297c42598dd122627f2220c80f04f910fe41093828047008c1868373897e0282191d84f09d21da2011d3f500450c06c7b80608047008c15c42e7902a5e2a011c2ff00460b9c18680a085cf01841b4815590422edc0aa425983924e0a011c2ff00c20c345db80a12bbe008c4fc825900c2138cc858307141e28644cc8a1713ee26dc2af813d017e057c09496de84fb0304ad14259a87a0964a1d82ff00c20c340508821053e0c1cc7e8df32706642c0e4810713ee284c50e8f03143d09661868bb6836353844b741658fda1f0a011c30d004505569c181c92876041a011c2ff176e028403088211be6008c9c181c9060e50ec50b81078e4e0bea011c2ff004601840508821176e0e441c794d7004a007c1c585a1003204cc9d2938304b2155c0e48a4f020e04a48ca91810946502c3ab92cd304a08bc118912e820f009400c813300460e441c794d701424e942ab8a4f00c220849c1820103ca2edc4e889b51392272c13e89932d86138c4928921138e24149c4847f027a13143ed871f12de26dc10988fc804701840508821176e008c2d287832706071c19d825504d21c243e0406185ce0e441c7815529ae0c040b281f30882202c0308025071600641c6810702662714c4882590ae6249442d89610e8246b42758fd927de26da083c301020e06c42aa94a88363055408395b105621e0c1c8838f29ae05940f9844103625c641918a1b117e14944948572864705540b681072b62059422085552f0660e20d8c1f310161c6409d973682ab0c040b281f30882202c030810703620e341c88a2b13720c8cc738555145e14942b9892510b6258421f8155023e293c27584b931b60dcc26e87190fc6263221fc10708820bfc188991e860311040b2880b020e06c41808a2b2826639c4928a2f120a0c8ca2b830b1c7e0dca191c1b1027604f41b9430187220e3ca6b844106460c4418084410622059453f85290ad90c8e1c8838f29ae11040b2880b176e0b9c180886d14fe61d450096cb017e031c4d1430188820594405953085cf0c4c220416580c2041c0d88441150a28c4b1e991331ce2a6c18089ab03de552c17380a110360c8c0b282ff06164e0c50e81c72d090c8e1738bb7036201845188107004616944e594a7137e17e2173c061060226acaa581ef020e639c54d81b114621e0cc8984412c7a2a14406831102ca272cb8c8a1d05ce56b20b2c55d02c90c06030810731ce2a6c2ae99132c7a06c45188a850882169c2cd85a50b4211649e88a751396079c094816106020c44af180c7140e2034a65829313d50c06030810731ce2a6c0d88a3127a2272c0b08a850252079c22c8a750aba644cb1e8bb70142281c40d8201018e4e0c17f95e284b309642928533139109664e5852d15350186314846f00c2137c25e4061820e153c030416582524fa2030c10703621104012801f00460e2c00c838f00c22684513846d2a12110c0f7816514d202dcbfb867b018209f4404843b013257da030c46d0c52007c00c806104b20e341c88fd9020e151422080251d7a27bc1808165026609f40948323153a14b4807432387161804ba5849d23050c060d883010881096608381b10882007c00c846f0a9e11b42338ebd00c20964c628a2b144e0c064e78a3284b318a400f8019020e11bc233806108da153c1c683911fb20094099825884fb009400c813313790966a9f89ee82cb1e0c40c85532b5d041e0b28107154e11041c683910c5211b47ec846f1556288cc8189b0820f041c0d8827d060214dc263825904fa11b425a867f036211041c68391153a18a433d8fd914361ac427e430184b209f408384410dde1bb212cc4410cfe158440087730b4e166c38781070dde09f429584fb096a61044b68301064610fc49987190d024b5c12c84670b1d1a0622085a70b361c3c08386ef04fa14ac25a843125c509f625a810708821bbc40081650cfe15842d3859b0e1e06c41c6838f072228c4b1e98eb29ae2a6c295984104fa25b4c7f843f0d4e10c496244b582ca041c0d8838f072212d42959603096a041c29587950a6e110437788010cfe15842d3859b0e1e06c423684671d7a645426386f3153a19ec3008fd52d7d131e1c7839129ae63a44dc44b5820e110437784b5098e1a043b986ed88ce169c2cd870f0362007c1c58019071a6454236846f1d7a0184ba6857905711a062d3859b0e1e041c22086ef098e13ec191867f060210fc400856103620e341c783910f5625b449987110e2e1c641b994d70de6) (ReplayFast.packedGroup 6 0x1f943b2493d8b5224f430a49b983de51fcbcc49b78bbe16ec3a99345308a18fc2d449b58bc2601a4d9c80b03e6570a00cc019260926c600c976c935f0064c4d4635803218d24d6c01931791e2600c878882e700640b94105803204124d5c0192a9126a600c97ec934f0064c0e460b8032182a331c0190cc5269600c983693470064c1d49a18032536a4ccc0191c85032600c80c8932f0064aed499580324f224c9c0192ad1264600c9416849b0064126498d80324e6a4c4c019270925ce00c92fe92e3006498040278032009a2d4c0190b510f8e1f1861892cb180cc65495f81fe1b2444e493783aa462a41bc1ed106d169e40385a68b1f0d342c74447868a111a49ac8072c5124ae38c9764923f07cc781490783ea614247dc0c1307923be18b982491cf204cbb848c38dbe3bea449c7812de50d5e2db835690e300d410842798ac609e2436c8132fc1034600c80d0808b15740224837900a558a3efc1e728a904de10581368f63079ca5b47af8dae3f6a164c72b05911ea60f3936c8f2f0c2c7bd479582d248e23bdc7eb05f91de62da864e8eef2064a8a457583da15d23a5c52912551d063c093a28e7f05bc2a598aa8ba718bc2e94739805a585a37ac0b50de707f4aa246ed8c061aa2220c1ef08811ac6407867b28e65542353c6050d0307c418680228cff11b4157462983ea5e4a2fcc1d9051d17560fa97f88b4f0d0496845a5861a57ca2d0c7810f85166e05a8f148b1f14bc9de454585ee0bd43f1825889fb200c32687a889f707bc0a844bd8d7e185a223c8033219110e349828e886f1ec43e587ae87230c546f9438f803210da1c6c1e71e3e14d445689292a1d0e2e3f587e326620ce21c0c3a511d6240422387db28390dce26494c4860319ec01142a785020a9a167c74b0eaa1ff214dc4ab094a48ca10cc7f30fca1d8a0aac1cb2fe10196167833880c714b429b85331b6d01860f681eb03d22c5a012c4f11dc9008e4089696803f41941e890708033006423780248033019400f8019004607c4c898300804b019400f8811004a008c03198dd00c2268452f80a1818257ca030c06331ba019400f8019004601844d58a7503ea3934bc9406180c6637400f80650046018430285d480c30184c728065003e008c0fa97931176393442d97793045018e00f83692a9e019200fc37301420064030831b274a644c1c04019804a1514032806100322774031801f13a619f40aa80a1063660c4bdc89b313ea18142214063804a151400c89dd0432007e0aa8bb6803300942b580650a8a1a740118061003e166c1c585a100320e341c789fb02aa2edc05088210c32018c18d938308f6503413781e5087a41847f2905720a6415482f965d005a60a41e8829a804b0e4401289ba8723009405084bd00c213940f8991300ca008c180d4dd2f2500962a284bd00c2139401185a7004a166c2d285a100320c044f58a85063660c414e89cb02664fd4094900086030da45db943b06020e4225fc1f1291e3a2223ccea32b9511962db839a872301940118061101e5a34a758135027a286418c81068703019401183812d8a26aa1c0c065004607bc0ac885d10b6212c49280e32cba552a15cc80f2bf10a8eb2a900e854354e4c11429baa1a27f213ed059094a400210cc065101e274c4ca867d017e07dca9d4141842a4062032c27d00ca008c150821906020a6c5db80a105720a8c4cc89a7132e050410a959c857311ccbb0429b86020ae4232829b08ea0e0450e8a07042a0e421c0c02303f24d4c45d885b0702533450c43818046551a15cc06127ea0ae4272815513550866150827d003e0194030838b00320e3425f84fd08f2266403182b909f61d643b08155211e26ac1c0857904321ce44d2447988ca0a6c23c858f02aa28722c7c5f9042a163a2fcc155140d163e0aa8a070723008c030838d072229d4a3b889110b62284af38a930e4a137409a81f102b113f6011806114262684232829b14be27f40638685042a09fc4489389114222dcaf3891f14c6639453344bf814212fc15189a0897f02845db801f0b4208b4030838b00320e34151899900c6265c15c84fb042a1d8480f902507a24072150c2a114d209f44d68065143e008c030813b097e028427e81f115460564c72846310b22a5453b8901287112fe13e84bf13590a8613e89ad00ca287c011830108ea163a13ec0db27ea09f423482a104fa018415c84e50602008c2c7ca9515461c7c0a098332b922edc42c8a09113e6052150c27d00c20ae4272830100ca008c50f8a19143a04f40fb95c910ba1174425937f142909f606d801f00ca018400c8063057209f45098a1f09f61aecc6f858f13ee02fc011806102aa57cc50e88070af25f9c511427d8032007c06d806300ca16841168023054229a413e9019042a637c4fe427d8032007c06d8063057201843ac827d0b1f0c6c050427d8032007c06d806300460184012838b072209f40fa8a6731ca298c5308cb302b21c7cbd9885902662404c7489af14c90a8600c801f01b6018c15c80610b360e2c1c6839105421d643b0908f070208648439365281a0b647f59067211a08ec80343818b360e2c00c839120f24d94a0682d91fd24194840823b2009086600f80650b4208b41c883d1204a4274103821909460e0485886bb15150e061c8909d09461b1c1c790950b6e)))) (q (q (ReplayFast.packedGroup 6 0x26de00289b6936b00144da493d800a24f21c7c005071d0b3e00282ce94eb0014a564a73800a5902538c0051cc9243e002890e8cb3001432c41b5800a06d2537c005315929b6002979c94d30014c244a67800a6012532c0052c691b6e00286da94c70014c224a61800a602252fc0052fc529460029852949f001476d4a43800a4eda51bc0052aa91b7600286dc93270014adf4115800a04524c6c00513250bbe00282ee8ffb0014a274427800a109a3fac00527cd1efe00293988b2300144c64569800a4d122b3c005245d1596002932e8ac700143fe41e3800a078a0f0c8012de907760f5833f2aa650ba0ebc0050db64efa0e7c9a50ecd05fe0028059079101e600287b30f6e197c9f385a8808b207c2709872801f03f40bf812c800b294400283cf0fea0e4c2b4856700f25a047bb8d5b1485001603c81e103ba073c0eb8a3714a20f841fc8f771c2601147cd8005001e5f9416d87be801f158c7e14005801e5b4400284331ca5158e3fa84a30b620fc446788cb10ae251c5274045946e01e452883f91c260f847bb8dcd0fea158c2b3856508fa5a2cb4796a31f863a64782802f095e0fc436488c5119e232cbd3889710ae251c39e8045257a20c4aea813b03ce369c2c8815894a328dc1fb8078949f1fd4257802f001e5b442b18565269e3544bd74a439446384a51bd47b00f128d62cf85990c3128b606088d4939b175c49747f5945a01e42b185672d9a3d7215ec6d105791fbe2cc86168fcf19ecb4d40798ac6159c03c84eb1c0d01e603c87f50fde1f9c3b287670ac6159c4e643398ce20aba03cc0791c260ce470340798fde01e41188de48fdf1fbc00784312da11fbe16d8a35039e0b643f74a35801e10ccb684a3387ea18723f7c1d7034a003cb6887ef0fce158c2b28e6e946316c47384a2f8042095a516c00f08565b42515c261260d214e99488f510a528a635c98a6944f4d4446288970d924af42db935111960c2cb264a2381ea4e52510c5df0c31287e0c48f86943b5ab420d4a19805e04b49d88396891b6164006848c942b1b244f74a0f8dfa162c9914a07958e2afc2938ac09213281c5d247d38b6200bc1ce406584e24eba007c00f00ca1f4c2b185670e1213aa032c00f00ca283cbf281dd1c2607840e781d70f7f08c47904065801e0b6c50a85650ac61efc03287e7039e4e0cbe4890904261fd40ee82fb1432379450dc30f2ca124264848a198d7e158c2b483f92da924266ee800f0b76242450ac00f0e121f4a509c01330e1283e16d800e92131afca0847bf8fde1f4c3f385230f8a003cb4587bf141e003cb4587bf09560b7c74947bf885a128424e800f05be3a12007c7e70fde148c3e9800f0f7d1f4e03289090fa65aaa484c5630aca018c48485250a562f3a484c5650ac6018c5e485311785003e4848a1914265a3c50a84ad001d285675484ab1429286624f849d142b10b47b74a139f5612a4507c42d1eb1242603285230fde1f9c3e987c32d551f4e03285630aca1f4cb3d8bb88fa7158c2b28dc68f4f030433d864d2805003e74c800f1d52127c2548e931d0a0fbc700455988d20aba19cc75707ea507a032c523039e075c2b281ab016a285448480650672309c2938c1e867314c42928c3280cb075c29181cf03562854484808f2bf615942b480650a6214946c08a1703ee030419c855907410ce640588131b7a60c469c406583ae148c0e781ab035228544848d8b142657ec0328527166a15a46bd80c103ee075c0e781ab011e1f9c19c8df31a56239c2acc92710961e9a19cc1d7027a073c0d4811f0fde156417f8e8d141e0ce43e98cf302ce578a032c7ef0fce075c2b28d9906960d14691806519d9284eb4785651e7610bc21184351e623cdc7a4849d09ea5ae46cc8f130f3e3be416b8f4a9213075c29181cf035602d42b185651212286c50c842f08463cc45098f369437158c2b38565185230b423f8c20943328544848a190a46073c0eb81a90fde158c1a58345143613d42958a1d19de5aa4ade4a1b8fde1f9c2b181d70aca34cc67b806580ca37ca484ca150a46073c0eb81a92d1e06ac05a85631e76286c2178423086a3d6448487a51b3e12a416f8faa94371f9c2b18565185a36dc1a587a31a66286c7d54a1d8ac6075c29181cf035602d461081a90fce3cdc3d1834b1f2e349450dc2dd1be528662b185670aca36bc6db847f1b3d285e59685311675285629181cf03ae06ac3f787e72d3d284e27a849d1b25283e09e95f8941b126436b877d0f85282e2a895f494132014a764a07aeb62e22502c71f2da5096618a838b2e8a0be43f082588ccb208412c81b28cbb197433285a89403197c33689a493ff0c6cbdc49fd802a4f4a4fdc0312ac927e638587030b5127de36485b30f42189c37e89551272225c12049f58202129424549ef8b6e12a43cf936912c527ae04c937493d320f4b0b49e78e4a1d9a4f2c80f0d51277e05f88d493bb3bdc987962693ab2194c2149d38b7219ca02cc0591d4d2746308860d0b51273e0bc878d2e2d095604c94d48117022c32082548ef75c6415f89730ef527361fa84e8939724b44609816939310d40d6454d83fa206c0b78ef30a9a46aa4e3c34927c526c64d8824b26b616a24e2c0af014625c2055c0ab262923560fb9468876323541d849bf8bbe177402e8026937b1e043e049bb8fe6) (q (ReplayFast.packedGroup 6 0x2e923b1c7eb0fc21d8a9adc719027655c29a7c7f30fda1b944cc4a2d983628b461b47ef8b3e1fba9a2c49d25954cfe1a68cd6a67319f4bcf533185ce5fca997c5990ce54cb6302860717a14c4e95084ad25314bc640692f0a613088c2d453079d4e2682982c01727e14c063018b84a5ff253c9899626a5ef07240d247f98ad61fe203cc66d00f109561a48254a5e30c44b7652e58d0a5cca971c1f1304d3a162388e84951f00bc547400f8056003a182c80d06094b464089486a56312bcc084a2b805a28aa3c3c78725613806135973a978b20245e24aab84da38020bbc17715554b3e40d970ea593202ca094665863219923fac2130fe94b162af957ea587079ca694a0386be280a960c8092bb901de1048076a57f2024a424a558b6a295278ec3491e39297e1c397d08c6318c452f52b986262c6a94ad36704465bfa948d13f095e4782654d291252e12b48bf4a1ba496475494b929513ee47da184ca1b19520c24694528f92e60be279bc4a11e6e4a3a95bc59d003608aa95ac30d062634f2959c3031981045e08b81e2a5630b1c19b52adac0a54ac9b852ab903a1d92954c2c506694a766cf8cef06823492946c1291a514a2e36d8ceca50f0cfc675527b93223f0a0bdc9bd02f53cc63058fda94e3502c798942b1515045608a8a70a4f32014bb5945a81e70ac478f40e781e6039c0f1485190a2158a41bc347106d49de5a78c1118165ac45fd5275902e1f1290cd2191801421e1149087044d49c660594ab17f549663c18608a48f264c12b52398f02158a917c6631c7d1c760f3871ca4335ba461c51cb825e04c401351bf827a46fa8e2cc11069a2d3a8dfc159070221628ded0710462406a1b8c80d06e146ee189830d1809198e331872305cd46ce344868b13f226ea8d6c21304521fd613987f4a3333084ae78c2699c70754671450f8b3e4664287802702e24ea28d5c1d1011a25ca487c9ab121d469624b897aa33305dc0ba878ea32b14d45ce518b8aca04ca8c3c8052d1929a610a94768e5b29a4c2585a887771cb41dd4bc98a4a2f228bec56b09d50bf617d82cd05f944be009801b2aba0842889c5950b3a5d0c10850cfa19e097c874510f8b2a167c3874ce186260c346884b878c7e094a5bdcce1170e2dec1a28b98a18b18fc2b1508d862e362c74a8727062e548a67bc00519ee078a530cd8b309e2982845c26304be4352844c3c5078e421e2ca965ea06740cc131825d239540ce9108261238940967a58e5304c2399280fcf4b1cca098c00f500782961cc415f82fc970f0cf41a58b8699c30d241a7834319c13fae02e89aa9fb7205c3e04fd583de2b027e6cea705f13f2e75382fc9f87190c2d44fbd810e095a3c5c78b0f0e27427d5c5b91f0d3e6e2df935e8e8b20243a24bc5901620046e047f98ff214d42938bc48ecf1fcc3f287669e471774c25456786c6158c2b38f2283b71fdc0ed84da9f0b1fac7c24f978a6a5dca7c3ca750ce53e163218ea69f0317ac2d44f778cda197c7534f6f8db64f627b0d1130e7a445a53fc82114fd3d7602982269eb33a9c2b14f4baf823fa27a4c727062e0b9a7a1c4311c513cee3fa822c9e6f12ac5454f31951612bca054f238f0e16a2428c8510e5a16a2790c4af222d3c5e278984f09d10eee1dd85ea9e2b14942988d38942f285c292852716693c4e25284af221d3c3636d8f05822a4f62781d0c12196128c8624efb9df612ac256922a9df748a425792409df312a48b14ef39b3a369429a8bbc9db72f542988bcc9d9312bc25692909d7b26d41e44ea9a02240141e890069d4f1cbc39585a89d4705cc28f4e998c7a158a749c5971c311d7e404880b1acd1d463a8875f0ac51b86370878e9d1b26246e64e8582b65c6a73fcb9506863372738d21d24ba1cf49304e6fa88e04b2732d0b121020f448464e53a06240cc1e8903a9c9b26943b2401f803e419a721c7c30fd617ac4c44e3f9b9a1fac1734e1380fe02da703c73314e938062e196c89bcb165411642eb8bce0baa6eecd810ce52996398814b14ca265a6e6c7091b9320543e04dc7845a26ac4b981e29b171fac3f087649aa3362c6a88b889b170d2c1a48ba4833706840cd81e29b0326942c84d5b8f6e298a6a8c34f1a2533de26883c6821f043c01344c1924a2484482890b0982130c3ea81b90a0104760e981d9023933ce4b884dc99db1e2428c48558056215442092c899c71fc428f4cb392e2135a553c719154d30ce62f8d192fb232aa616cce3105930a628b8bb6983f1accb984bb78c7a106a28ac515126d2cb6199825692635f6c1bb48e38f12147a246c5b30c4a0e1c27a86c71262164c47188f90919105e0b9841701192ab641087669557105c28d4aa982ea05c40134aa7842a0c2499c49cb9396514a552d6790dc52a8e0f98f3c9543202c0fb95c2953f07bc18694dd0c51096615f8258953b20642a78580953714dc0f04a99932a2a5e068828e81170a04045437387ba0dca029c05700a6078a54ac42b24a12a4eaa68496952300d47564a8f895e20c49d88464951b065c0f14a8b95162a348cc84a922f92a3624e849f230d2a2ebaa91a4950b202caf8933f27dd29fe39396ce94fb1dd41a398b294f7030433d953a94f307f4a264a438e4a138c3b546d38e1e016436986d514850166bfd870e800b001402c4a77800a55924fdc00513f5) (ReplayFast.packedGroup 6 0x52a44cf822f04a2377475d8ff119724bd27f8c31315b53aee1898c3a9bbb10fc53293af07fa17a4a2191b9045e03ac8e4922704224d7c01e90eb22c201c497a80eb292609d426b8e95252a48f43109351110608fa65cc3a3076e0c4c60d81ef28f9267e21f822f133e207498f93c314a2416c96d843f133e59c4391881d263e4f0c5288299045229924cfc22f133e30568dd905a933f10fc117829908d2416c53293af29264ba41898c0e8ab3095c00a931a887f4ebc2ac899f01ee1afc9b6861d045e4c6c2df97c7002a18644d285df087e510412b905b25b60afc17b4aad97f60c3493b499f8d7e4db430e822f055e0aa423d907b3062267c3e4841f081e428cc5d85bf201a4e5c2559198933f1774be2455988a611acc5d822f0bda1afc4cf83df055e60c42ac905b060e2ab460a8c2116b204a480645598c1a1c94c0990cf03b21562556caad1dca2fa24cfc46b045e267c82d4c1583e65974493894d13ca19ec60a8b5127a6304a556cc3518562d6c9e98c22933f0c4c61b8c3b15b6110460d45158a2a078a2acd47305520abc55689f9225e110a129ca4f0b5108be11782531972267c3b4963f0e125b2421a8558933f32e41178253039a16e4a5a87671d76506c6ee9433133e4efa75dc253045e32e40e694b50ece16e4a6a941b0c6e377265ccebb04a244541178cb91d7609449b991149d7729949b9877a879b3a9c17d422f879a094411785588bcb55341e28ebb0bca0bea1e6c3cd14c908be21a822f0ef52996532905a845f094c1e6935f01d61654532822f214e40dc12f906c94cb299481043cd84a6073430e97ad263616fc00a94110c2e0f34c53846b05520abc1bf881b0396293c92c828e879b3e6c3bd43c98d32444a129d3af07921afcb3887270e4a1c8cb1f87691fe2084400983cd07964ba435d905b222a329414c82529fe31afc1e48cb9a9a21da21e4c6bb0791299611890a487930f243bdcff1214e098c8364567860e0c4c65c43c98d7e4ebc23881cd26be00ec2ca80eb079211a42b382a519c225ac9748221298a1cc45328997014a08122b3c471104a0a646f980c504550f269af80eb0b2a53449ff86bf275e11a43bd86c107924ba48ef43c98d821ad41e48df3054a25ac2b3828e879311c406284570791477e047847119c237cc21984570f8e0c4c95b477ba6be165c01d8471010201a412b98ef0ef625aa88ad1152726477c12e925ea727098c13091cea22b434c88a825f21ed4ade6a78d711ad22c94ad48ba2a227035c1474b4b88ae0f122b3d54d03b24e4c39782fa88bb444c129438b9fbe3f92129cb4b0d821ad42e382d50716159a128c281246e0a9412c8253256e09421c5cb4b07160a921e6c3fd08ba0f329e7c37f038e4f3a91bc281246d1cce2b189b50e6550c6a1896c6a9b73a9c17b54d78b7e5042a6ad441104259ac9c198cd0551534eb94932aa9a3171c9af52438b6216d492154cb805e4002a5bc26320a152d62dd87490ea61c247c3424f849e0aa2a0dc61d26da4e5c4e9512f8c7618fc2b450ef95263b1a867d41f290d08bea0d82a705020964897822ea06740cc86790eea95f00fcc065441855e510415254ad8c9a35aaa3ac1ef28e95106074828e8dff0abc22f94408df30fac9b645878dfe161c37c54a9852e117c15b83cca94f641c157548f8cea5e8aa45c2852e91521e97c86553025267e410899ea90b14bc59c547f860235d226bd34d25f2135426b85e70ca951ce1b08367054951a632686a4a8c30adc113949304520524c25545f8c0a417aa2ac82128a951762ee8618810b03340425455903a0aba2accff120da097481b421984321562a28c47508e60aba2acd47b01ea156210cc0f50431513e5dc8d25067e33ba5e4c0630a622f229fed3fd19be0d1c6a2421984ca00d49fd805f009a012c10c831d059a5444a274e4981fe04049024219806a017c02593fb04ca0b6c7248a2304320a3ca27c06708d20ab23b1c7090ec637328bfd17f232612748cd532f8b464cbaa23cd110c06343aa22cd430a4e34d2a1ecd131a1a149c6854e23900a5b6a018c0311c462a5aa1dc0d1088550e63388667055d50ae019819f033229daa12ccef2b66364aa0fc4e31dc9507669f864d1801505e2719812a8172ffc2b68c209bbb16e43068ddc96cf19f433d8b66a80b203c4018d9ea8034604882818b21814ff6bbf8b96a30306340c39180a7eb00b4c144f598f6e1ecc7ac53f1b142155a97bc1d125ed4fbe0b98520a7d30bfc08396bca7cf1e2428e4f858fe63e1279bced709d52fae189830717d5045e01794508227044c08b4e7faf0e39fcbde4cd5860e3352545c7f70fd21daa538ca71151612b479b53e38fee1fa43b253d9981e180c60653d3827a1f7a9e8c5c114ea1ecc3394bb78f6a1e045db843a8a2b145408a53c9a6fe5004aec5313902a1d9274ed48b1d3a4c4a91cc81b24713a6631c8e989e77294479d53bf86ca1c9c53a472da96a1cb29dbc66f1c994e6e30386051a813a76a458e9d09564b829ccc8151c994e5e4d28a10a38b47145fd5395902a1f0a7acc3651eb14e16888818723354c269ec897a998b0c4c1838cc4944f12bc5134247848e4c229bbc727132d0db6189836ca6eb0c1c666536d8b3a165c30c44118e5e1cc4753841107994b6e186830717c14a4e949919d095e4b6a9b4c5330a62))) (q (ReplayFast.packedGroup 6 0x2ebe32293ff175d469e29a8c20a2573b9c8d382312255390e21a83f70862114caaa864504e22ebe867940f175d2ec640d8e42975f2ec4a7481f310160e84405831315322b0cb6d8bae82af0c4c0ab5563a2be13aa5d8cbcd17622b129e9c1d103b24f4aaafc1652e355576874818d031642f2aaad3ff04e2433caa9c43103594f160389617278a08faaa8c271055d36f64d581aa9b6b36d429a85291b7943a68ab921f031243a2aa7c10b09b948ae975922aaa974d9c27555498aa206b2aa3d2cf0c1155168d582f8aa7f18dcb939502aa731f241545537945e158aa99c36705553fae97692f31fd606aaa91c59f0e565ca23fbc7e30fed011e0168046a75b0f7c22852f5a5ea4eb2a8ad06320a6128c82c533f9fd23fbc2518ff8a5175df4bbb8b0b067e2b1a046c16b0119338e2cf8ce3251533b67318dbe894f466c96b84a7258d05ce676851b044a05ca6e1d68902de4cfa50bca171b85544e3928746a50f12b494354f9802e53e228ac4cd09961452a7dc7190276557aa78c05107c23aaa84acd550c06355a823c3d1208d4216842909507a241da533c7b30f6e299aa77d0a909464262a76c13112e2502aa74cac1179651d45d64bb183ee2ec4c7c8bd0a9c31f5ca414ef383fa04126e1cef3165d36d66da8dc29de72cfc2958b389db73bcc76d85330a6e370a487c131121d53560ff85512b2952d60c38a18a9531544bcd53dba7b6344a658cca319620cfc5bc545da816284aa21c5e709b902be05180af004d4f6e68693db17114cfe9f096890b3e238a943c4a922d545de8bb84ab24a533660e981cb034924264849287267e0c7c1a3890898f3343c6b7834d17412d9e33d867d19b22d9c1a68c789f4b0cd40e88fa4978b2f14402880f1b8905963f281648227044c0da43258fc60c927accf59063950a623384eaa84f142c536541b8b725172a05c19f0332078a9fec31909e14f6e41b8cd6a7a702344b853bf949e509a9cbc9890f854e4e0c39118a68b632c4c544e589ca13841e35311952e0ab2986c6db27c13ca679498d2a50f4a1c68952f5af7641e424f9082a58348641564f29a58212a479452c1a68a4a5a95bd6790dc60cdc19a86df2b1d373e6e79170a52b180c352528982de146a93bcbcf0a562f0a25ac42109692a6630192c08f0f1e1c1628a98a48b0fd4988523faa1a607a91ec3f7247a0862629cc53042a328a3fbc7eb0fe61fdc428523d853a019a917c315043148661e492f90f913ca624f9288954b2a94763488d977a2eec5b98b69111a2aea731cccd191e398c79451cda4ee194a8e2c343069e33aa8d3d1a72852465c2519182a3672ee404c8b2ea207021c5964a2f8c7e0cc451781b4a04708c48114f13802e0084b5b82109e073c0c78991032215461ea618d32a28b48648a28d3f069e2e4a8a2c34b06922f3a4f5c1f713d540a6313862523993ade15286b5051d05fe78d8eb70b51034e00281e302fe034c0134fa59f4a0cd40e989be9fe314cc2b64de9802e4f6a5b8c7252a651cce1838b70899f133c3994d518db2424a532cd51238908be236822e85470a8c805479d899629ca335d30d11a108be35f8a65103a08bc849872705aa1d92117c6bf14ca08bc3fb82e706c2378c7f8866b1bd23aec3ce90269fe351cc1174ca7835210cc0d243b987720efc274497986062d22420cc07295630e2117c6bf14ca2074117961488bb56ec92287a3247d09f64038978845f1aec532822f0d7e48bc13e82d508ba3aec35f9027237a1e763ce884099330c341838c98908311c422b830d060e2bdc65596db194d117612d86bf0d3a09bc13282df20c2414c828838b205a16d403888d11276250449c88411ea653d48a2427d845e1afc5328703245e3ab4a6882df002e0e2c7f89053247a1174c0585231d5e09f4a054ff1a5b6409c5f0c26323791176828923d243252ac5f09187180d08be35d845d045d2f7e8598231205108be53286bf103a613c14f960d045d117635f8a65236660c414f822f053248bc38582cf256e11745c391bd26ca4a547f8830716920d1c5ef52b9969e0d1c5f852b794ca0a7c38586bf053211745c3906120a64144816936531020b54a65838b20825f3c800445d853e0a6416a845d311d477e6f48e1b0f4238528b4d00d095e42a2790cf21218d43168ef89629df33bec8ac8ef922d1389671290c51c314a567ef91bd04ba405a5f7c02d17dd299635f846909e2299293bd36b073146ae0ec91aa8dbb1b7453182e0a4b3202cb6d523da0a24184131838a9a070d0c6814b85869e0d145c251dfa6d61de26dac52f1b6909261248337058a0cec01381d103a601728dcc2952925466618683131a51458636d8492a25f0c3495c405b80b62682889d77f27f9433e01e96c6a06f181461d4ff1860e2fb275dc30d2c3532e623782ae955b08bc2378aac8bcb61342f24c1588ce1872556c22f274a19fa4cfd137217e09848ba46ff84420a9221fc3bd00b908be60a843f0ed21c24b1f93c3263e07341178a65275e08449af82d505be004c79d88210dfe416c96d81b31d2a07440e494c5034a4ba455646ff982a10fc53293c3039a4c7cb1f821100263cec4108769275e267c1fe91b91d2a1bfa60ac22f197230526eec6990f92035cc004cb9933e10fc1178cb920b63aec852860527b132e621f93af14ca510c1fe85e92372) (q (ReplayFast.packedGroup 6 0x60d4af9401980321ad45ad401980322d7433a9259169e5e6423cc94b0c0221ec231c3130469006600c8b590d2a11e42318b5088f300645ac869309c22d5423c85ed0d6a2d6c92c8b4f0cea04f4a4688d711b21f344a586a88d2b00645ac869309c22d5409e9259169e2abc0f7869516a20e06060937f0702211234ac6b50d320aa2349c4790bda1ad400c8b590d262abc0f78455155e2d6c33a8b51305e4dfc5a6884d1c522544354854f10062d7a349c01908de2d6223cc6950d262d1c3488b5100322d6492c8479169d1a5600c8b5924b22d3c95786970d2a2d1c5a8847988f22dc45aa8b5325ca4cb62378aaea55f27e43f287f30eca11e617f86b516b649645a7867506362d343028478a4b3119c00c8b58a363203c345d491257d1a264b78b46803315ac8d8868b155e1a245ad868d003249628d8c56b23622d6c238868d00322abc92ccb511c47388c5af51b18d1211ac557468b88e22d6c4078675169e512c30296928d1307ccc0f8927109654349bf8b470d322d4200ccb5903e611c434686890d162abc5a880c123622d7400c80e31096249c2b885232e5546c62389259155d422623584ec9f0f0bdc36c85a89c87269c6e44e078ece5c321d5c02d0756545a679c72519e52ec66188c3f29862d7202cc5bb00b122662d988991136225c9b1859312aa193c2f786f68c37186c234836a9527019c55649d38a8e57a23fbc6ef282a5b0a369d3e125e918c659280991745175e3ab83f50da50bf635f8a3285d72a4c552426d86ce09b423882ea84db135413696c7002a182416685c32d924f7c0e8878305b60a5c2188281064a4e5417e831c89ab0bac13886bb2a650baeaaa827105d61adc318861d13a60c6ca1c42eb85d6555403344cf8bae46c495742eb85b610d435d932d04e21fdc996857d0af215fc267955504e20b6487a82a9050e0c6c14485c3059a4ebca06801305d63e1c3c884ed0a2a1352267c6bb265a09c426787f7aaaa57e2267d32d0af209c426785c32abd133e996857905b209c487a831b1c8610b422a84cf0f2219b45d882cd2112132426ad5cf212a56b483f904b216640444ae8ff4899f0b64138932d0af215f487a83150636390c22a842d035a5fcc99785c3155616a47c384cf1c0e132cae784d5173a351c6ac8b1f1aaa560c60444d5aade3aa47a5801f030e2d4a0a2c7f70e5a13549e9814514e54cb613886bb265a43d418d8baea65b0b6421890f5063606b49c2932d214957e687a831b09e14f2e97c8f5d03a2604a99bc79f0b0e3bbc99b51e5a116479294fd3cb087549a6278972509d5479688f926904ba47928ecc2611fcd257e27890a48c5f4a7c9519285230a47f48ec83870c5e0c844af55f79a96547c63555dd90165772af1cc230c023092ae8c1fb035604bc09880c8a70b578cae89384abc745bc87b818924b557764078c3aabb707843ea96faabaf5c1c60148e391265fcc47155cf94e215e44bd55cd899a3c128dbc1872211175e2e785d7236d0326064940aab973ef414755c988d6600aae2c9b507951eee3de87baab8701ccc2c532da65a2e8c3018ba0ab7b189c95c5095af7e425276bced726cd3896ade85330a622d7a49bc93706663892adfc52d1b71486e90d92230946485aadecc390a6e2d62addc7c70aee5ed2adcc5c5311556ce914829b22c5406e80d823120a1408e81190aa8a431e3429055b193124e52ad7cc212b6a2ffaab7d56f003d51ae61a8601186d1486a35841f0a4156b6a0791a3241a4b849589298aadf394c12e8f4a82f73efc0bd553f8fee1372950c823253f54fc95085b3253d54fe2d685af25454dae3f4956ea57316cc32b936b26a12a9e3018aa6a38b54fcb644b7da57247145d2834516f94ae695c8c10a7b356846b45037a7b2181c81b54c5a98a0a3c1e49756a7a31e8473245138232144a50ec7eb0fc24f42289c0890a262872ad3c7bf0c39511e30098caa7374e6ca2355a18c0e180c6b3559d83121502acad75917a1564634f95a09a0707c40f78b1697ab075cb72849a970b2e146818bd4ab1720141d05581962a2c5c2938b1caaff04ec43e4f979f2e5d4243ec23510fa05625facb5918720d1c5fa5571805a3f72ab6cc35187657145f4553386c254caab4c5271e2a348aa7fc34b29fd5596a398f86aaab1aecaaa827106360aba703c361062a381a319cde92e05133e31984cf14e929be3978a6eaaab0b6c35d8baeaa8f0e0c1c2926eaa6f128491254e98ab6157c2b08d7ca97300644d28a6ea9171c9caa254798e062742112c225132d4ede18697d4823b0a3c08e8a96a767336404647bb8cc21eec9db47a790061e9a086c10d31314dde18b937693ef097c4fb52e3901e51e2962c31125c549de05295b8978b15ac5e252458d7e49125b8c81f16e148e61b0923898530224614508d8fc24232433c1e910cd0ec61c283b094c34f8c530450f8b3a143a246c49f09191b4e2dd86d297930d7496246358b8218d2415c82b179249da7a1c6770cf224ba5d7c42d086209c41578baf2d8e2aac00a9546975f09c4bee82a927660f24aaa82af1c863d0c2188baea767522c13882af062a390c9d992f92fba0ff2a45c2711c865f745564ea7a91654da6e1c9470b0d36d6a5c87812b0a18225e6cdc30b324f825e3cdb5179a2f542938bc69c87119c72145f985863a9c17d89950bf1) (ReplayFast.packedGroup 6 0x4a435550e79016568a865d5792a99413e2cf859d153a16042a1878e9b874d446e188caa06b08bc14a93ae9f7746ac7c282fa9e1f1164c264e6f830e0062714c0f52069388e1ee984c9ab748bc9f54b6d87ba3a02441c8831dd52d7e18b81b296b30e6441f88c887cb0f9482742c987ea2ab2123c20f041a0914164824687cb03d45af921307ca2d648f44b5fa4162d7607a933c96b34fec11891a8969f11a4c01426d802a09b21f2c3e5169e413a136c26d2b6d2d5613293ae87cb413c90a8f0f006a47cc1f2825b04be098c10882d92386439c2cb80811c3203b4c3f816d16a6068453b4b53b16a08621f2d21516a647fc51192130b5a47cc17f82d916aa023c9b2826f01da16541f288cf119222cc9b189fd086661fc953921102fa1e9456e83550c5216121f2d1550fa63eb490383d124160f949004b5585b2455401a91f321ce061c5a991ff1446484c7878b55042200642cb92f716b22d6c12b8fbd01ce27f25adca7904312d662d691c300e20eac5abc3cf28f52d5691e920a96a7288c90985ad23e617249d782d926ca09948aa90e7238600ac0c38a090f4a10ac9084b51a45e089a5a7d47b01ea55525a6c0f52cad20fe0388885107e4d8c9c6809f068e3bda5a4c053308d2d1eab88398955f00bc01690ca8c532db43144a9f87ba13c24e2d6e3045d24de4e292f692330884165490d8fc624323acc2652621154e4d38dcc84a71ee43da8a6304a506ae99383b482d3074c0b489be80ab11b402a40b1a98a1f2202ac45508ce06ac02a967f0afe20642a981ad035254bcbd2816912325e6c05889370eb2272654b82a88eb30154b3f857f0aa606a40e981ab2f4a54bc9b598db103261343ac851509b91d66b3f855303561f1c4e4875909d927262a980552f36529a48cc0550aa603c40d641ab8aa6272402ac055084206aa214d5cd03c5109e22a96a683570154b3f857f1032154c21487c508461dfc0d5845529650f0e48c839c80ab0154b3f8553078602d454f43c38ce20156b73967f0aa601548678a9e81b301cc1d5405588de11542338553086a02949b587c72a5e581c557803912e2137421380550786268c06c4aaf8aa610d4b3f87c708ce1c242764a9f8f8e5acc21d4a09ac2e54ac77b49798cf619f463b4913879211ea356c1d302da572a32dc8170b761ecc32d86ad1ab6094a46bc16129111fde5488aac8a07142408a42a1b0620aba023d4470c5100661508b5900322d7c40281f312f2011c5a78503155e1fdc2298b508fef0a845ac80191c45140e14b850316ba20840238b4f11ae2d6c1508b5903e62d1c3fb85ed12262abc5048b49153e0854b2e89251142579c18d8a4316a9282618c966a9227235c5ad801916be0a845ac952716a51fde46b8b5b05422d640f98ee3168d140e00c8b5f11ae2d6c30182a116b207cc18987f716a5011e46b8b5b05422d6400c8b5f100a07cca25892d1182011c48f89131c522d1a023caaf05422d6400c8b5f100a235c5ad944b124e2534425892511b20f3c30285032aae1a947dd83d71e0202ec0234797900a1e5c50448d7854211c45578b5900322d7c40281f30742249c4258953169a0a6446b47cd924e06fca5044738d9203fc737401985422d6400c89531699006623982a116b22d4c00c92e516ba4cb42818b57169204ecb77830710b25a3444f87cd05d2085414c8b4696af206c528860b1e91140e5a78aaf05422d640f98b5b101e607c79e950d14f61814490892707462d1c5a897a31216212c3e487d72aae0ffc20781bb16ae1494281532d88e64b945ae8aaf10360a845ac801908d22d6c407981f124e212caab81bf29d60c1c5a48a51134e3d22972c31308e62abc1508b5910162a9eae08797837e5692239c2a116b211c45ad880f0f2e2d3ca25892512c22a9c9728b5d09e2180423995f116aa2d2477283a315454b9655392af8402588a3cbc797154f0a845ac81f308e22d6c4078979874224b44608b4d12270c341bb479784021e5cb118b5c8f2f117c5a882a116b211c45ad868b901e07cc345447385422d642388b5b101e0a5cbdc8315168e2a9c5a442a1a65a244cc528797168e02fc0f7847316aa04f415049138f2e2d1c2398b55027a2d344bc8aaf061a608c42e884b12250506995830702812a7e1838b488f2f4abc5578797169a11cc5aa813d061a608c54f885d16b6212c47d92e4a55f1e5c5a6897983e211cc5aa847116b60c344c588bb10b653323cbc79708aa2d423cbc29916b61e5c14b8aae8f2f11cc5aa81ef0182038c42288eb292e1e5a239c4730f2f119c5a7468986320ada239d32d08e62d7423681ef08aa2d6c2708b510d122d341018a9d16be200c53d4689b1865a641d1972112f111ce3448b4f0f2e11cc5ad47978d122d3c23a8aaf08b651d45a846898d121e5c5578695169a4abc5ad8299168e1a14972c46116a14abe55783cf0e6a1a7430099031692019c30e831324b30c5482f479788e22d6c300867d168e1e5c714c29716991e5e18893448d131a24557847116b65e644a5887b08e22d6c30084628d1307bc34a8b4d0d122d24c81879716b6217414c884b11af4bec5a346898d2a2d3434488818426457a344c695169a0f3c39a8689017e2d1c14c8b5b206e5e64189888104651a2634a8b4d03de26e40718b5b108a0a649c486888d2b07bc40683110d27)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3b4700816d16a606844fd468b85b21c4412d82db14520b349d78f9b26be1a2c2ca875f04be451c364900322d60e0c5148d5b224e17443168955110210cc8b848818b6612a43cf86fc8ebf096c16c871126be16547cd868b275e0b6c51485b3059a44dc89991390f42082c36483831ffa356c89185d1084644f43128593128e46dcb7192908e2319144cf825f04c642e2345d17304be450a300d013209a42d4547908088f311ac0124201a712227c4c24025a55e11bc22c829708e21d7c23c8025191a31d4649880b03e6181c18989b329d65a1ca5283a3026a3224388973c804b11e43af845908e218046c48dbf0402547c448889510b623c4b7794d92c3e33441d180251b61080672784590ebe11e430084711b1236fc0f9829d187603a407880f5040208dc11c8cff2cf24ebcab783a329b223b4475885b1242264caca85708c0311e43af8e4f01e203d414e84710c0230d43038ff518ce42c4838826904ba40ea300c75f0c0e0c4ca29953d124911e63af84591c9e03c407a8297053a220423c868b0c02247c5ec945306263fd46338a9888f31d7c44086011012393c22c80f5052e11e463989830626496465e44798ebe220423c92be91031d7c727845901e203d414b829d0c0a25e46c28c371fea319c9f6894b11b252344408dac98cf098c83848819b0a323c4a5894910f64e247da9477110233324bcc60512f24fa23afc29718ce353c3af8c6f267235a23afc4710ebe353c633829708b24a544a58951129222844b088f1271247643018d4b18d60c4cc16898529b2357465a83a30049476663393331a9f0a7414b92a908b211c46a68d6718da4dec6b64c67853a0a5c954845901e203d42388c671a9a359c6368d6d28a624849c493b098cf116407880f5052e4f5c6338d4f03e631bc8ec951f112a24a4b2e4c678c061a2c7718c66a7d307ccbd153d788b203c407a82971a9635a495f894927124764afb53b1aa3e476612f91d8a6f7514c490938928ee547c10a823926d732dc12c8ce6a6674a54bf48950a55311c46058c0d17ae40dc771c1f31dc540f612e903c932729e4a798992a39b13c4556427f8cfa09fa7dac307042a08ca376c8090dd93dbe39a858694eb16a44c48a750f893d6607880388d3703fc3648fb48c670e24319463b8c761a6a46bc5b526e114b629688d68163035c0584db58ce236d2517c7e1145d33de40c8f5896a314c467b47f785b61fda027c04f16a105c60b892a89a0707cc6814a8d870e551a134c47104d112160ce848515191e763ce8f6ea38b16d48e64bb78f662eda844d3e92331105e00d84168e5b076c3964db58a9236d2517c7ed145d13fe3b9852709fd15de2388269266615dc33946f58a961bd27c0c54f2fdd3d663c0976699ef07cca87475189e22a4a31bc7cd2b810cbe40488031ae10b1e24f900a84d303d413482c704db09b4b6342c784d22ab413482c70c120054b6342c795563d643c182c7103252c2163cf5921120d9c142828115561e0c3a88297058e0c7480384ea858f42247ac8367050a0a0455587830ea228cc07b8269019a18dc2e190cf05c210c42358459065e0b1c1928cf71f011d4631b86590ea2170c9cc50ed9a8614d45ca5089955609a484450e9aaba43a4876818722c542267ac84312a064b3c1524f5981ea170431b82692d921c2484491c5050a0a5c7ac51c584d242242e082d1238942269b582690b825b2438487b70f66588431b885121122ab29b5c5c104d25b243db9663050a0a929a7d7b905494d1640a94b92731469e11c83430c3d389600c8e25234e309a996c31b055946868d0880b101a34328d0cd691026344280ad3c3263e190a514d1a12dc640523b8c26504a101de31680770ee250823a6c74d14514bae1f59802955f2abc5ac5241883e1f22919c4e130251a363468a36a45712e4b055229835a0062912c9712a7d1fe63fc97dea06b14d4a42498da69e1142319c20b2cb100e613780390c650a8600c8c2718262b4cad48c2080730b641378485032e067401c89fb155900e69b982d904de00e415098ef05510a8613780390549068e0a382f4810708bc1544039825e06740cb8485010626340cb826f05b200e4041819d090a04bc0138053206a0a840d1427984f248ac920427984f248cc251922884f34bac24f9224834712140cb819d0072020c4d181e312e250a42764083833a12140cb89a303c6068c16982df0102020c52e827926ca4ffc2cb85990f8e1e3cae6928884f30204137819d090a065c4d181e305a60b6416f932d051e4d942ca865526ce0bcc13c82af30624cf69d284ea84f34aac13c84eaa65b02044d1812f05b209bc01c828913914886a08836b29b533561898cd480b31d5c02c49c99d6e37ccc7787e513913ade75b82ae88bb1174911921f0f3e4882988c54b035913de01684f6a5cb062c90ac4ab242700bc09693b10739299e2e0865b14cd18562dc97f30e9a1852908d7090b761b5c4c8455989e61b8a0d7c115035e15627dece191f7a0692905d37100e658627d5d803045d1d363ad874d1f551a6e142869aa36f16dc37e5185a36e4612903c62726f63b7a900c2c32a4547fe2df8a20a3e709d411551e990420c649eb4e3d8d8e38f28e1c27123531c24721ce431c7d1d8e2a98762926307c4408860512614556109954c8d5704f40f3852d11ae) (ReplayFast.packedGroup 6 0x78c1bd8043260a27f418d85991dfa4a8400182ff08a65b8c233956d02f605f40d68a791d5e095c4bd82979c92045c50d417ba54200640bd82972ace43dc0c483db24d60a848f643db945a2b6a150d24b0d9203fc105802b07063eb49dd88c5112e20a495e80912a410a5e00c818702520a82100c067245e2f8c17f8471181a086418d8297206e303c5eb8235040221e2136d47b01ea00d4108859703420b6c9d782cd05b208644fe826d04ae114cc508b5b1f7e5a9c523843a84db0684b719114834309c42e18003059a0b6c16c84d504d215dc03293ff2d0611e421881ad281e09b40d0907520ca3f9c821895d20dd09b68188fe1207e40ac4ae9038834300645bd825d0f223fa47f192b11ff105c60b88fa481cf09d4114400385b20f6c001901303424ffc16c955305b20b3407383db0b8609c4a068013008209b42e984d50aee11e4bd090028bdf11e4a2045d3879e3aa426a86bb08f23aac787944087df4c045c143dbadc6000c16c9683233d03e69c7826b1d25039e07380f90d7218740d0c46b2aa903e607386b90b7e0c6c18b827104da03e4a1995551d0a510207cc6b92f5647fca2040e7a48a000c16c919e809f0fbcc01400385b60b6451480e7000600b407c89ef009e0f6cb7181a087b70b6c16c8a2901ce000c01680f913de013c20f919a8343107c80741398b661bf48988f008007000c16c8fdd2dc6431a073c2d90272000c86082db1452039c0d082cd217609045aa90b88273013c20e82d902725b8c802413982720b6416d8645034228a43d0800307b6107c02743db835a1f1c6549181177d04e620e804e81f30b6c16c8a29059a1b2402780f9083a452207cc58b01ce0b6c16c8a290b6606843d082cd00061b2485d865712822334363914d0d86013c0168357073245441e78def003a61a47ff404f85b60b6451482cd009e1b248a796e31ffd013e16c804f231a5b8c804404f85b2000c02780e705b628a40d082cd0272430485d889f01f104e616c804f01ce0b6c51485b303421e84312865712760b347e2843d027248bc07a83db10e250d49aa85d3229244a48bc820b0d15174e0168f9f079e019a1edc2d90342039c16d8a29059a099491e914f048244fa09cc2d90006013c07382db145206841668fff0b661e843128657127e251c37b8735128223341c3820b0482237c2e581390ee20d547fd85d120210d562df84bc82731e842d9913911da2d1c2f783cf0271013e16d82d914520684073804f06aa09045aa8ffc86ab0b6c16c8a29009e1b2410580410006068407385b3059a0f6c1f98b5506aa430c8c8913d2312189c7a983850b9e518a1aac6c904161e842d983870c4a090446f85ef0b9e44ea027cb5505b20b3407381a1000642ec8a582db145216cc3d086250cae24ec49c91330ba63bac13a8355224a013c7ff435583420c7c16c82cd000642ec07382db145216cc3d08657127624e477589431166191421581ad0f8e45440c6835506d208547ff922f196123b6899913d113e44e2001c4330005227e1c186c904161e842d986251ed6237c49f89470bee1bda120c7a10b66189c77b893b1272225c12045efa2a646448a180818642174a001c42305b60b6451481a10f42039c2d98645059a1f1c44f826b010227cc2f785890b1618948a5918f193625c48bd86fd13de000c4aa45ef913e4e4416d82d9145206843d080e70b660b3432b8941127e23344a385ef0d9245448a988ed19364522476c2db05b228a40d087a10b6612a42fac3950c0e161a2f7c0e705b60b6451485b303421e8432b893f128e227c9c886450f8e09ac4f989f10dfa237c37b8c9b1d3a17d42f78c1108d230f244fc2db08460b6451481a1059a227c64d88ec84831b2412048ed8f4216cc47689710ba60c848a484a922a125c68bd84a9231d23b68a084a92271227e21182db05b228a40d087a101ce16cc64d889f0d9227dc37e913d227229244ab489f85b60b6451481a10f42039c2d982cd229244cc8a591511dee27744a0893f09e613d44668947229a0e5444083cf0d863ffc07a94f90931000e0018e2e83430684a3d82d9034222461fb916e8ebf0fb4c01471187b2600a345c3851399068616c900281cf0b6407381a122e649148b741a185b2039c73d868b04b6400c43885970e22068470c471185b2039c16d8a290d16400c5aa916b0b6642fc016871107320f3c10c802500cd1c4616c80e705b628a434582cd228e082c36490030ee2449c2e88b5522d60e0c2d988c5119624bc4a38649236e5b8cab340e78d16096c16c8263275e51cc07390c126be165c70c81a12009039e345825b28e6098c16d82d914520b3407386c90e21039e345825b28e60b6413182cd01ce1c4685d935f0b2e38640d08ffe81f3432492290c681cf098c345825b05b2039c07c8efd1f363f7207cd47305b2404486480ed13fa4d940d096b681cf1a2c3b8825b275e0b6c16c8a290f42098c16680f91fba42dc01a88710ba2165c2cc80e7021303d44fe40e784b651cc12b98a102123c0cac78493093225c4073930482130e0c12d85b30dfa25544ad8e2f119a000c4b140f987061a2c3b8825b28e64ebc16d82d914521e842d982cd26be02042cb859904ae0c7cc5081a11ff6174408480f90c4a108c80440f9870603e444e410994525ecc80586fd021238bc4aa41a185b2)) (q (ReplayFast.packedGroup 6 0x24bc2f9864e83af06240c5814d21e243f487d8a1521b106be0d7818b031243e20d7d39324c5017635f805c829b00ac043405d80ba17742df931680bb16fc9b2805c828b2aec55a8abf158a2b046578abc826f41b485487a1214d0176975805c820b3bbc2c340ab8b664cda043c02f1fd1017635f81050eba1d3c3b08317063601742df8137010e0844a199473054a004c00b80cd08d603dc9b697c703c60a3c0a681af3161021e0828761026e0b643ae800305b6021c0e6897b07b611ac07b80e92f8e140cad34087826e0174132820d05b202ac082875d0ec20c6c04382ff0b7e17b4235936d2f8e075c0ed814483af5d3c11a887f1252217ca668d8d11ce348209bc1050ec20c5c18d808700ba17b416d82d905fe340c1578de1265a02240eb860d08a604dc5a48289290e08143df979b1186148c4bd84ce826f04149968087063602240eb81a1079e0abc166825b0ec21cd42df800f00060b6c16c8257132a1b0c09b956707b6107c2ba8297095e3edc79085b5155d04de12d850f054241148418fe9026e40c2150c02f072e4eec46283e5207e3fe485a89391ea5095e082932d010e0c6c04481d70c1a0abc166820d1bc21d743a787610b7e0b643df8759023a1e24010874722c1075e8ff891283ab0ab4044828e820b07542df86170bb61874a0897ad0fde0dac043805d0bda068400182db05b20bfc0eb8361062a0694519846b08a6095c106837906f609941488a4f028a0d841508bd512f6041444642a1820a22344bd850907b504160f393850a46230c4bd81050542145a2bad1c123aa434c8e780ff252252d212bc211002a005c12b82a9051e076426d9309222a308c6128c1d31f62b4a0d2c1fd0349145eabf8cc28667203c95241d78b7e50441b582cd063a3f2c0a1861d0b7e5044bd6846b055e08343ac41d58c3a0174166833508d6075418a808883ab068430e82cd3142017419a81d7010e0b640ea831c83af10ec22996a683ab29e49ef93f0810f021c18d8c14810f305402e82cd08de119c0438335011309941574087a3fe5f1c2df86190ec211bc3ae82af1bc24cb4ad38265051e072c827405d8342071c0e881d303aa017400a801b0042021c044816b082e4c6c21d86bf248a0ccc18d83173026611c0eb846708de5f1c3ac41d7a48a1afc29181a105b6075cb8985568a1f286cbd3926083af0c6cba7875d0bda0b6c16c82ff03ae25ec28b405d8d7e07540e981d1038e16fc2f681a1059a0b6c16c82ff06660c6c3b0874f0eba017426d8e990b464db4782843b131a11ac233897b0a46340c267433383aa074c0e881c70b7e17b40d082cd05b60b6417f87ef0c2e5044519861d235e57b4235846708a63c1418e897b06660dec5274333985210ec29181050542330caea8d9a854320241508d8d2c922cba150c1f32f461f6ca8341059b3a36846bc8ded166501760ea81d10b7e17b400781a1059a0b6c16c82ff063626943b0875d0e5a0a843df85d30b5227442ef81d303a2017439681d5038e3c144bd833308de1164614843b0a46143c10681052e9e145e11a887f1252217ca668bb51b1e15d46c6450f965a5102199c1d303a2017439681c70b520ccc54e85810a1e0834157433383a6074402e81c703aa3c1423d898d083e145c3e3878f06662aa41068eb68ba707542f68a350db61e14235846708a625eca598d030876148c267c5d30ada133c6cd45d39a06348409e887c899f15b4a3f42a183aa074c0e385bf0fda1764be385a908a61b9428994270875003eb71817b04320a74150800f00cd0a8615082d905b60b340d0817b0432099414e89fd260a00d41b0837900be012c100806704b6000c0be86f52f365b8c26783cf07da392450c8a1a801f0fb410c817b041e0a741509365053e0a4418d922f05b2003c20f938511190a8616c82db059a06840bd8219053a0de403380032dc60a821a8c8b106a10a86132820f053a27f4982803506c229dc02f804b0402096c15086f52f36133c1f6897a899f29b475787290e8d0a8623389fd260a4d9426783ed054115de25384ad09424b2a150c2a112f64e2c1ed44cfa4e656ea21ccbc528b501d60f5807487b732a476484ab25ad0c9e3d085b3141d04e609c858b257104de0c3802b01fe1b24190939d0259003e0bd820f04b6068400182cd05b60b649b282650542286c1c1802f07b616dc9a888c5119e232c4648939112e4ca442b8843128e4d8c26790f723da497c92a91cf2c2e4f1c007960501fe1b247cc84392c1e40a495c8edf00e6253c19381e90e32200c09b8a02899f4d444658947119e210c42b88c5112e00bc1f090df2cce47021f0c5b701fe1b247c743db87ca49848f092dd222e0c849dc42a1aace0a5c01784af1f6e3c8494897cf07c90a5e8fb929724fe1a6c8ea426d8b6a13da100c03500a220d20bdc20102f603b401a82110b32165c0d082db1dfa4ebc950922f286a000c16682d908465b8c219806727f208644fe9305079e0f840be81fd16a656240b78257093229c42678e49022e492c317825f23a908060bd80ed2dc60b6c16c93af086600d410885990b2e068477e92a100060b3403393f9043227f498283cf02fa07f45a9958902de095c24c8a71052d05ee1368b57040211a410c837906c20b6416d82cd034200d491793af0422165c1368b57040203d402f804d0096) (q (ReplayFast.packedGroup 6 0x68403683e924bd001e0d082db0102148c3e38195000612b403682d90f3e001c0498c9b035a2efc0c483e921ed024e0ca879f03420b6c29187c7000612b416c808783162efc64d81ac800f0654040879f0b66000c256806d00ba003c0d082cd05b60b6400381d7029a11cc8fd81db23d5001e0018081059a0684007805d032a41940c5879f0b6612b42118007208902060438081193610cc9264081810e326c0ca80930b5e021c0d08003059a04548fc929b0f42108c940809f01020c7c07c91d6822b10cc043409f8c4a0e1c10586c911324bf2049c08700ba326c2199298810f0174001809f010e06bc049842b249d024e001805d035e06540d082cd030e441c871821f223d021e04f806d05b208d408a819501261e8400181870b5e0b3416c940121b6082c07f86c9083e44041c38625010e22642e885cf257a433487f82e325f108d604f8235001e419211ac06d05b204561f4842b2709024e0d0800301262a5400181a101260b642159184813f065403681a100060b6c16c809f022a11ac234846708a60fa420e842b0f8e06b496a87a117662f4c5638bcf01820ccc10292ba843f16cc3d08425221a02045aa90d4822b01b41f4842b24b5027e0079065001e3fa4007806d079e068416682db05b21804001805d032a081404f9283083e4a6204fc003032a081413181a105b60174950800f029a1e84504823b020601b416682d908d611a404f841f23ea49f410586c924fe0f749378a8d0b9e237c31091d304ca022414182a900320de41bd82850a96045204fc09f23f10816131862500e64c8ca9594f483b7148c3d287c7087606b4235846908ce114c1ff8ac717a62f3c5d9869f0d4256620cac2cd05b60f9403683cf00ba003c0d0800320ea42d40ca908307d242a20cad0b30b5a03fc7d688cf10864b948578433083e3fe40ca909704c601cca8b40fb895e0f82049c0930316061c88d4093a1f606249324087841622741a188de80db003c001980301f601b4043809320fa419421981871fd1021e0158087086641f2049c1a1001e600c036908105b60b3400181a1001e0174c0180fb00da420c95082d90126493494c91f90f42082c364809f08464a041c38625010222648eb92fd04d60c7c70c8597271d027e9269105035a098c416801904ca475a049c00f300601b48328433001e600c036809304c63fa2049c41f08660b6c166800f300601b4841809321b647d403986251eaa027a049c2db0342003cc01806d21061e84120809304ca40c2049c2ff00324a9c2a88c111872210418d831508f230fc5f6892b15b901b607d800f05b601b404982db0006068400780fb00da0b341f281db216a00bc16c8205035a499c88e8263105a006413291e2840b0b6c00181a1001e03ec036980303b642d420f8ff900060b3416d83e501fe082c017838303420174950800f05b241d484b826300e613dca8b83ab2f6620f4854908f265220a426493c7008610f41e341db812641d40cac1871ff1024e21990ae80db0e0c07d81a105b60174c0192a1000612bc9a888c5119e232c44b8857128e01b404784330846024c10586c910624af497e83e12c1e46dc7a0926324ae499438c873b03ce189427c8205125d024e0d0800326a2232c4a384af005e0174166920d241e47bc90187a10c4a161c30190c480db000c9a888cb128e233c42b84af01f6068400782cd05b2076c03688310126436487290df0f423dbc7624093800612bc9a888cf10ae00bc096800d1062210c00782cd2a2e024c13190428127003c0d082cd209901b600193511196251c4678857118a225c25781a1001e0b34036809307c241ca049d1f1030e4392036c2d9059a000c0d0800f00ba600c07d81db083e4d444658947095e00bc16d92a105fe01b404990d921ba438c3d086250b0e431439a869d2129024e001800f059a061c821406da6a2232c4a388cf10ae231444b84af005e0e0c10580ff0d924af497e83e12c1e46dc1ae871903ce04ec3cc806d0c9224bc0ca809304c2087c9c09504832b057c0ca8e3b21f20816431809b8b9a5802036c79903ce057c03681951c7643e487988632b2259da036c1e70eea057c421838300da02440088deb20d241c405e94210d3e59da036c15f01365914b02806d2a0a3cd4b7541dba6a223249b188cb128e233c42b84af03b6503c41841dba41e47bc87080fd84c60c9a07dc1a105b60174c0192a1001e000c16682d90a46081407d814d035a10ec1ff81db09560e7490a88cb01fe040407e894712360f94826879f110214fc2c385410d8a1414aac945283b7053495081db095a08d492891fd0f4611ca11ac4ad029a1e7c239904483b70f94929910b2546098c416801904ca476a07dc20503420b6c02e98032542003c00182cd01f60f9407f9215210503eec0182050846076c0d082db00ba4a8400182ff095a1e8c11a802f073a233c4658857128e246c09685870a8203ecae0423580060684007805d30060b6c95082050846076c25687a3000e0b340079044800f082c95884730d92001c37e908120ee41fc4a389f70c4a40c42c985d10ee240720edc1a105b6003c0ed9074840b068416d9803001e000c166818b03ae108c83a81a1001e076e839800f059a410c3cf81a105b60174950800304161b244c0895512b6255c466936326a2493c92483870c4a) (ReplayFast.packedGroup 6 0x116e023872d08b631c2396c6dd15ce51d464144638dba0aa2023cc8318d21b74573804718e20304aab884910f6181c2314047808e31a46418c7f0dba2b9c55083a31256311430381f7101613c418993431dca31ea023c04708c23202394cc5918a25c141a0805519090c3e1a58349190a01545b440479906011c62c93a50dba2b9c18a99031889011e36e8ae718d2320c18780468dfb3b5c27446dd88d611c436e846f0dfa254c6cd46fd8dba07c418686dd08de1bf4a558d528dfb1b74bc988bd129a22fc494846f11ce4b4422c8d748def18fc16746dd88de11e42388d271a4a07cc22c8d150cf65e8c23586051a0d1b6e32694828d8b0a4c556469b88ce600a346cda12b7e2f422f5d52f0bd6196a345c66704d611bc19c468782be0ca22bbd4390f8d0b1e9d58a29058e403a253c577094e28a424f91928cff09ac237867e86a3074423940938da20d42036c09300d9196e0498a74819f024c067465981261a32329c0932315193e049874c8c2b024c30a46498126299a129c09304a518be049865a8c5b024cae845d78126175a311c0932b89188604993ca8193024c064460181263a9a28ac0930a29174e04993be8b9b024ca76459381264c322c8c093121d161e049945c8b0b024ca0541138126044a2bac0930f39066e049819a81a7024c0694569812628ba2b2c0930db9158e049942a8a83024c50e453f81263a6228bc0931e75143e04988508a0b024c75e450381263d7226ac0931b01014e0498052899f024c6e34079812601e2002c093000911ce0498a768853024c4fd43fb812626da1f0c09313690f6e049893c871f024c1c742cf81260b3a1ecc09314e50ece0498658836b024c0da4389812629b21bdc0930db50d9e0498a6286cb024c5274363812628da1b0c0930ff90d4e04985908667024c2b4432d8126159218fc0930ac5078e04981e285cb024c78642e3812610a2166c40f0f910ace284843a85434f748bf429790563d3c031879b1b310a0e15886e704f7047c08a42778a6a07b4acf938709f109ce70c929e84d7209c101826b05b64e0a135c54f0f8e095e4138203270611bc26a423b84460a9211ac1f105c9089684793d1003d087e2f3822484373aec1a38c9883bf079cb1d41db8dce04520ebc7050e1a16a20e6d8b913d106be07f92148343024c26487ae82f7103c22841398f4204e209fc2632645045600182e080ef400c4488049300645aa024d00303424fec8018a23200600d40d0917300920f3c1e881148093449c8b99003009242fc137813e809306848018035303645b40c091750b6a00b41cc88c926c6233c42188c5264e449c2e890031cf239f402483b302f6098403b417ba26e099409fc23102f6455a03bc939005a17442da83830c4e234477587392c8a18b4c5c8ef70d3e1a8413b81e90e3604fc03b41a181ea400a0cac5bd0bba0f6430c4181ad06400a08acecf22d9040e9a782a881f70a9423c82a8800f001c8f3825d2241027e39e8a288127027cc01809281f3310474440c3812220a204fc09307d20fac1f68003151658e46f1409b80660fec0614093812609c4a394093a8e6024c04d8e0f0136000c75a8de28137026c049810305be0b5416d826504de027c7768e591e8a3f4474f8f0b005a5f3a04fc26f006a099412d85b101f600b407c8115013e3d1a08ac273022a08c477a41159d6a3c9cbe78e7681f709cc1188e3481f309cc1188ed0818753e4099409b8136086c3f487f10f8209cc1b1836506ce09bc1328e391c6239747308e2b0f420c84629409b84ca024c08188230136030c07c93e32c723c9a07cc3610431030e01a825b01863bb41598fd71e8a4c8c3d0893b2b7a24e474f8f5305a63c2a061c02d04b60d9c1b0809f1daa3bc43d080f5055a1a742c28941119a0e641e783d11d9e3b7204fc0f50c4e09cc2e8802d0706081c1b1836506ce0d84156869d0ca6481c8e2893b0d860f3c1e8893929f23b3c04f409b820600b4049882304b60e0c13982071c2a383c6ef8e1b23be174431395bd1f3e237c6eb81cd1bea1b0c36396111bf9024e081827304261fec0ef8361012651cc1388265039a1afcb0482fd03aa1d5c06d809a813f0b2c7998f531dfd026e0168ddf1c2a477c2da952c81274dcc6e840878f6a1ee43fa40818bbe534a036ca4f0ed501762649664801f0e240808e1e800f097c13190d68007000c003802f032a020404987a1095e01b41e7805d03420b6c4118fad1196251c8db858b218a512416682ff001e021c4649363064e098c04d860321c610cc906409b8f42512401784af1f5a232c4a391b70d8a23249b1832704be233c42b8181123622cc0c585411396514c196835281270bfc001800f00ba01b41e78195000e068416d88230102021c1669042810f3eb44658947119e215c4629329112e231c01786c901f627bc0438f4130c6107c79a4087895e1b248db87932c1e200444b92bd0e3204ec54781e725fa057c07d838320e2021c0ac832b10b2026c31640878e320d7409d80ff041600bc1c188ab115a22a44508961038a25146fb95f10186173434f862304f61a1a040c1a1001e41cc03683cf00ba068416d80071046000c7d688cb128e233c42b88c5112e065400782cd01f64132003c00f0342001c84081a105b6020429187c7032a000c25682d901261e8c0434093800e)))) (q (q (ReplayFast.packedGroup 6 0xb400084d51f263dfc3b084a9083e3f2226ac5b730da00b417988c511964c9c48d962d1ee2107cc358f78885b10b41fa83f71c2110b61e786ed0b6e61b421685610ab6119c232c4531ae90f2e1e786ed0b6e61b41ee84650795125620f8fc688cb1bb4216d87d083e3e221e5c6ed0b6e61b4016800108ca232c7dc8f89123661941bdc41f1f5d00063768001085a0f2c1bd44058a160b8a1e5c5b7079e19142b0855b084211a4218846b08ce114c3a2986d1f1a12a46ba437b9eb600041b1c3f71be101ee1bd859327ee132c284831e800310b400087990dda09c421085af086a390403d8e8308623d7cc3088e511c223e448d88d306c63d5c24f848686c7170c0c58f4d1ebe0d8c1e5811109321e24a6498931be10f2e2b0855f0b960ed402193d51be10d8e2ae855b0b46166436f8df1312605f429e87910ce611b4357836283170444b0884c90316167c2d18599078a12542258ce309aa15f427340018f3216bc21086ed0b6e00043c9986d094612a421887471f3a10147bc96110992167c1e58bcd142510161e88fc716ba382a000c7990b5e01ec13884350dda388400084a908090006000840588623952004c0f51ba500062b0855d0abe156c00088c511964c9c99488f51236101c20284870a7200242c48e4b0f220ed40c58e44800316dc2b0855d073a00042038e3b11ca1e8c48d874c8f3316bc21684350dda10c47ad85b730fa1e4c72845af80f610b421084350dda391c7a88e8b0b5e10c47c645af8aba156c1ab84a9118a232c47a891b090e14ec7c1817d312637e20c5d6110992167c5a5932e80f710b421084350dda15742ad818b00f63d44257879a80f71bb421a8271084210b403d85af03161e643dd807b0b5e062c3cc879c8f5f15742ad985e831715742ad8e41095e10c49a88e551196246c29d818b1c7501ee3df87af1c82391c72d85b90d6e10c49a88e55118a232c994891b00f61d3471687912d911ebe3df855d0ab61ebc7a8879b88624d447c6879b11951efe25787bb895a10c47af47af8f3a16dc3c9479d8aba156c218986130f63d7a3cdc18930f11e662578793b0c24d746c8476187a211943aed3592c591d3e270881f13cd1d362ae855b0a711d1e25484af1d351d163ee8561036e070c3e8855b1652500c6c146ed8dda387239dd3c7261e235a399c02d05e51bb6b718fc085e716d41cc42ed85e60bb41174659aaae539c0a9448f81ea123a2f7ca0105cd123e24785ef053a118c2358ca50c0a17bc247829d08c654a475d880305261164235846f194a4edcb5e85310ade249c4a692e30d5219ec1868c568bdf123c07886590dda3f7c2f7902708f22f8496d45ef88e209a42e18e850bdd1bb632c848f08e20bfc23c896b0dda50c42f393308ddb123c91b92f90cb203c496d93af204a11ac6524659891e50cc23882ff155a07ec078847907ea4db432c98bb26365134b6e4659af8e5102247c4790dda1964149949301e211c417f89a9041e0834235846f091e4c6451092e919c21da416f82d525ee06ca394c07100e638a2376c65901d20bfc556845908d611bc711848f83f613a476b8fd9091e05bc17146698a961bf232cc45905fe5534078847108d611bc2f284e90cb2187467095c925d1196617f810721260b4c97b4629861a344a305c30d0e65118e238830d2fa511863dd8709064a0b9a102d0912142427c8058fef040a41aa187d3a5055905462cf93f6808f05441878151008e11842318307188a0e3e393838f1e91118e36e8c810552011c2309623040631fc40781c70e12054417f86dd15ce07bc8e18c69060e29ec5518c4518e20e8c8f48f110df91186023882102a20bfc6f98c8505fe011c5b48307188a096462893a518fe0e3422dc2b10cc90c3e1868c5882a30c3c62c86dd008e0544033845b0636416a22dc1510dba011c22d8c7f15ce1e5c642830f18b20cf4c0f8c8103de13a4a048461188a3dec42e884b26fe31c432c860b3041118618c954d29261ad491c8ed6867b07bc492892710b6212c0ac81bf2aad054622d8c7f061e31640a88b6908a611a46388c81067a148c29a8529190a31f43c0976f08c50cf636e8ae70182116c46a8c7e82a3116c63f830f18b21b740a8833d08d20aa219ed5290dea1bb20a8c6dd15ce07bc22d8c7f067a516c493884b124a216c023830f18b25584622813b0c52023cc8b8c7b02a24dfc08f8460867b203c19e46298dba2b9c22d8c7f19f20cf2230cc7125ee4e7a22dc45b0dba2b9c06081ef008e119c6349557237e21244228c7b10b623ac2368c811c66608c1d1813524650c3e36e8ae703de0c3c1b788bf109a19a49bf845b88aa31c219ec46919010c3e023845b17b60d2c19e830f190a314463f87090f0660ac9ca445b88b622fc42688bb10b60da436e8ae703de1184640873b18fe1ca40718629037e023c0a8811f030e2da40ff944c8e771184640881108b622f44a688bf12521b7457381ef008e516429182712fce32141a095eb0f4a314463e95d9297631c2230c4610cd352ac63f446188b622fc42686dd15ce07bc9bf846118e1116e1b486dd15ce07bc023898b06ee4d4c640880718fe3214187872917b61e0c3348dcc808f116c23480468e5b10bc1fe46ed990a149c63e445b9902320c189845b18fe1b74573981f124e253449289611906180c37687db0e89) (q (ReplayFast.packedGroup 6 0x10361f8845908ae114c01b83930fba15740db81c30fa2156c21d840f092a35821ecc7250eaa0f6426e4407805e00dc1c980011d4a627c2488fb900ba175c7bf83d11fa50fc62ae855b0ac235fc017931087b72e7c560953b17950f0e2b084531afd0ebe0048037005a0f4429c43959186188a0e0cea51f920f2c7c94037838200dc1e79802838307046f84363ae360b3c73541c196ae00da067c4a1091100de067845306c600240178037019e07042b0855d0ab64c446bf436388ce033a0e0ce8308ce15842ad845303822eb20d3c54702de07fc0d340cf805e00dc7418009019e0d8c7af818901f90d8e2b0855d06c611542a18d4886c7033c2ad8037005e3a0c0048b9f0383061c79740cfb0de00bc2b0855d019e07fc0d3816f08aa3522067c02f1d7215842ae81c30fa2156c6b08d4b02de033c0d38b2103fa16946864037805e10ac0d6803682c761849a39624806f00dc00440fd8ac2156c07e846708a62eb201bc00102c600dc6ec41638856000401b8e0b031203f41f48e0481fb15842ad8b9b08aa2e7a004c0091c4200be16f8000801300040048e551ca203f472d83f50bae1d5c3c886491cbe00bc720869b09e100be2ae855b095600bc2da97b681fb002472a81631c8a03f472084ab00f5058e6e98e5107ba002472a80010abe156c01b8e4109561f4c46288f50912392c264968108aa3632004c00908563902004c009000212940178e4b1ca21b5c2bc81631cb60fd42dd85d70eae1ed43dc84e706ca132c1ed41638af200042d88431083e397c7239863265223141cc83cf07a2374c72294f10992230c16784e680f70f443ae83f0801310ac720802f083e391c218810d1cbd0006004800100f603f6c0183e91ca10026217800181fa01ec00086ed038239047b48f5f0012058c2118f50801307046f880fd1ebe01ec72080090dda12b424f8f5b1d060e547ab41c1801203f43768363038212a4251874730fa382c7ce8395acae624c026804b090907061b1800901fa07041ca80391d350e5600080fd1f9200bc08683ae838300043768395005e070470b96e31f710e561b1800900723a5cb718dd886c71bb42db800901fa01ec0008e5f1caa374c25488f730ca0d8c48b891b005e4c9c4658395079e6154713844f08190026078807b00110ebe2118f8c838316dc0e0437b87ba00121b1c6ed0b6e01ec0008e5f1caa07061e19864821b618c9ae896281fb01ec00086ed0866107c72f8e411c8e16cc312986311c24ca446988c5127603f41ca8dd31c764c8c12d8efd1cb608041e88e4481fb01ec0008e5f0dda128c7258e510af238ec3d093230a0e097c2648e2d1c8a1dc42278e2680f71bb408685b300f607040169471073a1e4c465891b30ca03f47c1841f1f3903f6376810d06c601ec0e0802d0b660e74465891b30ca231499380fd06f6001420f8f79089e382c6fd8ec081fb00b42d9839d0f2623249b188cb128e03f479a41c1880e0ebc7a8807b021a0004376856103823d7c3cf9865123624fc6278ed9085a109c67b840f1af510b6c46840f310907060e083af80f61bb40868561278e239448d986506c6600c7af85610aba0ebc2a184551ae50ebe2ae855b1b2615246cf87a11e5d026e6cd953b165d01ee1b186ed075e01ec04d987d30063d7a04dc07b021a026c37641c1883e3d4204dc5b30ac2026c20f8f891f8a1e8479f409b84c63cfa03dc6ed021a16cc2b08407085a135403d841f1ea23f141318f2e80f70d8c21684d50af21bb408685b30ac200b4a3884af0a0e144c04d841f00f63a2c7e282630091026e2bc81c11ee63a4404d85550ac215742ad841f08b215247c18b39178602647e2409b8af207042ae855b1ad636dc1e8854b08b237fc04d8fa28a27158420f84c91f063f141318f388a0f15742af855b1b5e15246d3444f8ac2157cac9407b8dda12bc1b1842d09aa15e40e09613099201ea0e0c5610aba156c6c385491afd01ee2bc841f000201ec2289713036e07040e1855b0cb2116459f407b8af213c40db81c10386156c074844f00f6205432c8b3e89ab0ebcb718e0a885b1bb4216810c892b2ce4243d53b1b6510b63d096e31bd5101e1b19802875f1bb41b184a9075e12a4c018f5a875f0d8cc0196e31be104361b180010dda15842ae855f021a3da47dc83af08563f2424f84ad1f4e3a94c45841d295e16647c98fd32c2201cc2038f7f11c2173c46983b500862d3470b43af800204347b4842b1f920ebc00086ed0ac215742ad80730796101c75288e511f2246c243853b1f4e05f4c498e16879701cc2b0855d30ba1eba1d7c41d1f250436000810d1f7100162648449078e53a4289857f0009043601686ed0b6e00040868fa709463e84243410d8002385c07a86ed0b6e0d8c1d78fc90af20f2c2578ea53126566c019810d033e0d821e5c55d0ab61e4c6c985071f250ebe00086ed0aba156c1ab84a91196246c29d817d0312624c752436380020d8c1d78f691f720fd426a8fd2875f00041f68e1686c70d8c1f483ed1c090d8e1b183f907ea38121b1c6ed0b660d8c12d83cf0ac2157c2168f65005a0f2c179986d1efa23144648f91264e4d8c1d785890b1a1252216c4d51be20fdc7ad4363885a16bc1f483628b5f10b42d745638ac64fca2d7d3af1eb510b626a842c8a731d7417944d587960f3c37685b730da) (ReplayFast.packedGroup 6 0x121e9d28059090b208478b4475a01a4f9484c40dd81ba2eba025c04b009a161a227d24108f511362ec84712f89112e26684e880b7006c02d4449b1621b5cb4e41058f420414328440d80061032216c22126ed103623486bf0d8211b425d8322880f1d946c583f18e4e46b21edc33d0ae10f2e56d952115910f0e5039035167614a459f43b590160c4c553402588ea00921d7d8b715590e5e83e965520f10dee2dd83650c3109563fa822a82ab171c0aa41c385e2179c116801d036905560e188170e1201542aa952f24ea0954a9282d731b605541bd8ec7287e0b4401095290c024c1475b8aad25f25ec21bdc5550386205c16b98db0db254bc32d825505a208ee17d9529047509560fe881b05a24e0a0e2d303303d070e1689907038354a415741bd88960f120dbd907287106863de8435031b0b7c0d640dd8f661edc31785d28003000406e4181800258020b1c00110dd043e00081c4821b000441d40fd800224ca067c7050e1a266204dc10f251d01ee029822c80b32ebc2784051a50e45da024cd8b0a2d00de22b8b9a805f09540dd8f1c8017002c6b58b9f0a6e354a005d369232a3562004c5bb06ce16a2002c75705f900060009365000900062e38000800b016420f802f000a3a5c0248005013600bc004856108aa002c0d38051174d002e024800b000a01640048427006e01460c48fae806f026c01b80091e02232c48d855d0ab614ec5158ee88017001402c84211f71001604d8059001200dc016855d0ab601ec0058051031214ec48b891b11ea232c0678f01072e0f3c21080591efe00147d34051805e3a1c0288dd88017002401b8059005e000407e800b1d4210847528f0102c62312005c009006e00b42b0855d0abe156c0c4853b122e247448d932710ae232c6c88583076a002c096407b81360164017803700123a6c70580511ef201ec7e38181264e10844628f011f9101461fb80490afa0164000844900a23aac9aa84e50a0a0d9cc4387810e1d026e01b809b09563ebc2528f9d021a3de40c680fd1f8d063601b809b09563ebc2528f9d000201242be805907ea1d5c705921101ea53e42ba41818002113c7058ee11d81026e017803700023a6c74b849d1d22043474380fd1d42026c48b8163a64e113c6ec8ee11ccd04361bd805881fb00dc2d88009005a0f443ae83988137000401780371d363a5c1c9855d0ab6175c3c8853d031a62a202cc09b005e002401b802d000215742ad80fd1f1a3a2c7c48189095614ec48d88cb0fa63c041cb8f911f260f3c02c40fd813600bc0048037005a0004c3088e52652246c46280fd02c604341cb81c1079e060402cc7570d6e192402c4181806e00243c985b1005e3f1c3d78ea082c701242bf80090136618499488c5005e00dc00081811d36127474881a11d4216c4c368dd9079e0f440b18e868343026c01b8393034200020c0c09b006e0e4c00084ab094a3e740c08fc70343175c1fa87570c9210ea0c0c0490afe026c01b80010b623eb470583cf07a23de40b1c4c92d0211340d040fd805e00dc0048faf1d2e12ac3d7409b8092150c04d80490ac2157422a85511755026e0248579005e3a5c1ed8008809301242ae855b013635842b08d7f08b22ce40db81c30fba1f4422b8486813715742ad83c300931f742b081b703861f442ad80491aea114c22c84570136354a024c1810a9210c4017800100923a9474b85d71d420ebc74382011bb1012607e8049006e00240c384a51e7103f602481810a9210c420f83f1001200dc01685610abe156c5e08bad01fa2ee45e7840708ae2f2c326848502c612947c1404983021524218841f07e200042b0855f0ab611f40de804917822eb407e8bb9179e101c22b8bcb085a01642444049800206042a48431083e148c0048037005a1b9c3ee87d90fa2156c02498851b3e115c6cd83cb030e1eac4ba894d1e6a04343c985b10d450f2e0178009006e00b4745810d1d4901260c085090a1600042a48431083e0fc401780370012156c0948e8b1d4a6184474888b05aa5d7c0248e7304c63d4c5fa82651cd906f60c085490862107c1f88009079e114c07e81bd07960f6e0c38f3e879700bc01b80091d163a942da986c837b53a400084e30b8e4cd20c0c037072606042b084570ab60fc45d6818d005e0f6a0c0c3f1006e0e4c00083cb04b61034a5d8453081e116421d85c10a82238cac2851903a6182436b899908a20f840de84d31cd655944108b7b030106f612d87d9037a157c2ad8cf530ee2cdc6d580b12af6321a1f0c5c10f6e197c1f085a8881b0fc42b0855b175a62140c6802f006e0e4cc5443cb87960fc40178037072615842ad8459175a06341edd8a931090f2e24880370726103423d840f08760fc43ee81b703861f442ad8181031a0f6a0c0c02f006e0e4c0048f35030262a41e58f40881b0fc42b0855b079e114c07e8c1704e210320c6c02f031a0022248c009006e19141f8802f072615842ad843b081e2eb4c4298a9031b061c0c68e9a881b00bc0048ea503123f221f8c02f2aa60fc422b845302fa00dc1c980010aba157c2ad840d083e152c2aa986f1b4e36cc6db8d93090a129421685d709123f4cc4f83d109923dfa244c009006e00b432681631f223e0c1d7962a885b002401b802d1f7210b47c44485805e002401b802d1d163a94216c64d02c5))) (q (ReplayFast.packedGroup 6 0x249442d81568e570c2c0ef471d80321cc43928be9187604ec185872b180601d445d885b0e3a308a395c73117d21c9400c872304d630d2391cc3b061604ecaee945718451c361358c0283d7006461e85371806201caeb81eb17ee0a0e3ba942d1e3e0a0c3d54707934a1daa355c7730d551bfe78c94df29851bb63ef81bf11a91b7e0df87de8db714b43ea823a8db314d4341809909f11a3e3da8556864325ac18e80ea857b53bc83d4255979a4a220fcc1f903ee2c6a11ed2d901d5041600193af05e61a74556822f04a209540828ead05aa0b7c3848017047a09d4152908726ce4cf2082c255102e000c9d7822f04a20bcc34e8fdb137a3f9c3be8fe91fee3fe47f0873d0c4e097c082933f095e4fdc7ee4255857a000c9d7822f053217b44128aad27064e940e48255080e29aa12ad08700063ab416a801305f21fac12a42bd80064ebc117825105e61a7415282750d1e3ab416a82df002e08f67f48ff71fce3f847f18fdd0b62189c12f832101fe4b9452a823d1fe63fb44438e0311360af47f7468f85e64ebc00182a5045e1a3c12885ed0d3a3fe439e8fe91fee3f9c7f087a10c4e097c0828c3f267e12bc40e984f0b263f72360c2631cdd0bce206846d14d6000c23882f28d67555caa183d68c172054305464f86164d6a2c1c08f0b05070e3f181c2887f052421f406d8e4601b22f0c30d126105a60e8816881db03b49fc4417802a105a0dec0030c9d06862f081bc82ab06840aa405b8026016a31dc6b30c751ae610492068d6f097c41f452182f21482357c4af1b8518b63f0904e84a716ec129416982d605a2123c003048d1456316931485cb145417246a3919a0d5a339c6732346460c24e91968ce75ffc25592cc8cc727acacf81bb13aa248a32ed7472f9a1cbc39589b08cb72014a9a436186c220d232cc34f03da14d432686db0fae51b2328c81b1f7e556c3e0464f806a2ab2324c775258518be2ca859d0446536a311c96b098d182e38394b88c131acc004460181ea4c1225fc4bf180117d66b5856d1a25176635c864e89974e9426540818e4e0afc47e9745052602049e145d79422205438487eb0bb626b22e9c7271341173e14e8aac8b6f03fc909425d8b6e40ccb41902d04ba41422dbd0332d063f922d7c5e51dad169619e9534837314d40dc4589901a20246014583823e148c0c492288afb4c7c4b545619f0a5512025c3f70066012c9b0455f8eaa1ee499a455d88f6104c228455b810e443a29ec4212a71143e06e93a508a6132a06ec81b0b72143c13882a90cbe10c406e860d134e52e4ad8450f86fe072c9d297ab283612d2265c66d0a7a11e433882a90cbe206c2ad84cb0e0a2652265c81b0552197c2ad87b32972143cb4184ca8ab739345d7453d88f25a8229dc1c903b24bcc329453989e203aa28bc1f300c22e4a0dcc1b9029e36ea123c221048d0bce2348a9281d70bcc82d80eb10e10bce82d8a230a7248ec82d80eb04024d948758517244e48b41794539ad06416a28bc75f20b50bce2da802d05e6145c464825b107e487228cd4ab1a25145e13291c88437086c305429bab660a6ca9b4513815e4bda166c2cd08f5143620e83fc8a1713845054125a7520d92061c02b024a030a214c0ed0851142639e908b25bd046608c96f88a0f2f141d045058a821edc1b383e089ab00ac7f340699bd201a454b43e38fc23b0a1e8c50507a210ac8ac43d18a0a0f44218916687a314141e8843321790f468ab8263005a0e4c2829001144645941e882f309aa232c4648a91128e4d8c51482e10f420c9c7b583e31dcd141628290bd0a124564016850b22ce16d48ab82630a0d142eb4190008a131d7c80045078a0a42f48b1915721d206b43d280191412099489a4505886a14121e8c3d1200208048ad4505a2ce09bc9b9916508464574312842f22b2458c2da94d114523be43cf85050ef2181430194988a0b250449f88cd128e17d2272c8cd1b21135612d827104de09948b39157217a44d42da8b5889a707f4ac443e39d6245721a8c10d2dc10ba610a896f0fb60ba2178c5dd07c50bb62ee836502f64ea2052c7490a7e002202fc05f014a09bc16981ad08560bfc4e2805f014a0b4c13781ad25ee0bfc35f91b905e2083c16a82c313224aac360831f0af249a42848f36814b4ebc17f89c505fe017c16980a5035a4bdc16082c305aa1afc17892ab08da3abc93440a580be0b0417f98ef00764d9415285970d1e034470c828f05e20884052899680bf0bfc02f82ed08e200e4a6882e085db0bfc9b398ef0d7e135497b803d05be072423893af06a20bb495584d289ab0bfc9b398ef0366134e275945109d9017e17f9367041a017c0a381b32e5a13aa02fc26504de1aec17f805f0b92135202fc47100be0a5417f81b7045e134c11587eb27520be4aa2850d25e5135626a841d1f09135617c9545084a4bca269c295045e1b0412a44cb89d62ab2250c4a12626198c48644a18d723cc211dc13d2d8106de17f84a1036e1284336865f0cce08ec38482ff320e54a4134939908d65eac5109440894308ec24fc5552fcd08ee17f9529093e1554c83980b099612844d589972bf6029497981ad2dfa0be411d82d7055e197495344cbaa5e068419244a18026006c37f89a0893f0bfcc83896a870304f40f78380892b1934a7f449184860aba244cefd1559) (q (ReplayFast.packedGroup 6 0xdfcbdc86951776366c67881c71662009411c83430132594c30f8d771e22365232ec369054a54a432e8bbb19e2349c19f82ad061a03d48284695888a011ca948bbb03ce0a749d28b311b3602fc32d90e71b41196e1bf81c910364e9414e87092386121408391e9137a524c37e4445888a0a4469344458cba33c418686dd2a522eec19f84451b424bc48288d8f1cae55322aec15d02be5a14678446188c238fa222c7092386127c7a4423384660d4e36e8b1084671afc69385ed01b60d4c692823307d6114c68a867b018237b435889e50a46023c4a888f1088a0ffcaa8843a84671afc06d8353046611ea1a9c6bf1a4e17b423384551a0e345433d80c106a60e04aab8d21108a213427088eb12a238cc98583a31a56604c0e48a9c84ff1f2c3eb86a88467036c35f82af08aa157435f861d03de17b41568047017e038c424884d10b621ec4a88fb504fe08cc109865b26fa203c66094cd063255346c6465b9986533418c954d1b1d09fe2f681ef017e038c424887b1f6a21344a8884b124e21149c48a350c3a09fc6cd865b0ae2368c24285232fcd09fe17f85ed26fa09fc352880f280a084c3228cc12fce175caa696128abb1afc23d861d05221a6406b869505fe5af418687270606349c6928d0715460e8c2ae820d132d1a562f686950d7221cca9e88ba8d7352ac6cd46959a4e349440785a489eb1bfcbc084f529f9033626480cc8cdf2f5c6058acf1822198e05f81f328ce562a288c5750a2239a2330d66b0a1e390a304c6bd0c11182e0f381f31fa9127e2438dc90f8e153c51e844f0b7e0bc2243c48701ba50e2243c65f093e19c4154860b090e1da2305c7b30c15127e15782ad0cc219bc9cc87b326890ce62a6849f0cc6641c19c4663893e1534aa88379063219c415480550aaa11ec21a84210cbe4f3490c449189220f222d0c2710ec5001e2d0800721f9174e41087068b43001c8e84589a08e412a239c1d3039611ca2b9c42308a11536333849e890b0c6c38480dd0a1e12147b644f983d2567c9c386d887c714d433143c78ce21dda1e2c12726964ab21a9cd291372341a192c7210b32167c98983531d1a470cbd543118e421b92181c013003608844d0428d8cf6203cacc427d8ba65af211dc63f220507ae410984e82eb3eb44678843030e53d4006811682af138c3b440cd878a0f1c2cf986680f30c94218890c804b009461580cd186a07cc0ab871700f230f46118b51258a1bbc3788f95124a300c5f482ff120a0964af0823b17ee11f46178a7d003237cc2a583e280f3308c0ba80cd186a055c4058735004a30ac09e92c509d6300c40d81eb0a9a1e0400c87230f861f14a2b8e7517d21c1403c8f7705fe0b5c17b41eb82ae009461592c518061cd406684eb02ea30d46178caf08fe14945fb92c72ffa4b3a0bac0251856055c38b80cd186a07cc29185490ae6308c6178925120a08ea0abc0251856033461a813d187605d441081eb003209f461e815717ee0a342918549184630bc0b0890328262494490890512161b6a146c7830e121f0a0abc27d187a30ec0f5801902ea20840128c2b019a30d409e815f02ae1c241468c23120630bc2a485a082af30ec0f5801902be0d6c13e8c3d02ea20840128c2b019a30d40f9813d13fe588c3848ad9038e0a34a2d92e7124a24840608905121630647888157185d0a3629185290f861e04617427d987607ac00c8175019a30d40f988052b3e14d44908923114e21944ac827d02be0d1c3ba8f1f14fa20dc27c95050f624d2c36486fb1dde234213ec0251856567c492885b027a2fdc12c8ebf17d107aec188175819a30d44a98c02819b033414641578db6308a066c025185611bc22a8ad907023062012c15715b2033461d8025076a30d20abc15708f2300a0abc02506d2055c6018c35091e52aa066c025186a055c4a99831180500960ab80cd104e01540ba84e103d6009456c41eb984630f461d86ef100207bc0f5839117d107ae18594fa82eb055c93680cd980607c40ab8055187a308c066834117ee05d461d83110dde259c38c8be9057e401c1538a5c82eb142c0ab40cd82ae015461e880703e20dd445d88b912c2256406681eb02ea30ec40f89d3185e4ef4373874f05fe0c5c5f4813b297d07ae066815700aa30f440381f106ea22e44ac88bb12c2138461d81758622576a066c15700aa30f440381f106ea22dc9c488bb12c207fc4f6852b185e05bc22a850b183230ec18886ef2df61d0c18287d50e261c545f4827d029616b40f186b92a3e2f74066869515b1055e00c8157187a05d460181eb17d20c0c4b48c22851b119c60641eb851a30ec0ab8c3d003205d46018f191172256445b88a7117e21a4611964303d50a360ab8c3d003205d4601972f184505d60ba93a502ae30f400c831506362fa461d973f184505d661a8c230032055c61e853503ce2d4409489251246216c432942d17ee0064094825917d20c1c0ef41578032079c0ab8175180663f44ff8c3515b2308c29987df0f9a15c20bac369197230d46118ff1286e0bfc1818bf72db22fa20abcc230e5e30d461d80190252055c5f4830b0e56216c45d80750e19055e3978c35103230ec38e801903ce05d4c518c030b1239fc1ba88bb10b6055a0bac7832d0a59f4be6831f02ea0a320abcc3b003204a40ab472f9876006461181292592) (ReplayFast.packedGroup 6 0x22dc453832b2bde22e44ac9389117e22d440881f515022a0c29184950f5a4f049a586470d921bec2a58955284a24e47a1892f129e085c4b741279a4a2cbc2d388b7114e57bc15888b912b21dd403a81ad0a46076c9e0410f8376555a081c00f1a4a01d404b8cef165e2ee45b188bf109a037c5dc809719de003c6928075165e2d8c45b88a70206367c78f82b12a0a08dc45c8959289e023c08789350baa0a5c0c48d75000601dc207803d29164b02087d1b31842023c5dc809719de003c692807516c622dc45381031b3e3c7c1589505046e22fc3ba88b912b223c4a2787350c8a192c3238003041e083415682751dd6221c4a3960f0b1e364c087840f0ac24b02087c07510220d645978a81150635d433d95ff0182527407e80710d9655da081c00f1a4a01d404b8cef17722d8c45b88a7117e21a4a278103001e0aba081c70902be19c4bf78dcd0a461dbca17827b0651025e597809708a635d4060800f165e3494c1f8074812f354c03a800f1a4a204459781f5120e29ec0238d750922084c2f0400fb1fa60c4185800f0206011c1488c212366037c424885b012e33bc12c8cc1060e3dea04bc30b31fa003c08180470522308404b8d53306246cc03a80df109a2544423886517720c6c305949b0a46043c6cf8709090e1f1a087c64d27d9040ec7e9831001e2ee418d830b0c16208403a835f0cfa02fc08194051b3e4e0c0e4980f1aa6049c6778347021e36349cf8a43282e138c1f3906c824f0964184410384ea63f4007831b0552040c66082750636470c23080670281043e3ba815f027a2f240878cc1115a03cc3324097b1fa60c400791b30616182c03a80971b3e1e9c232409786361112007c07531fa60c41858097008e0a44093880f0c16607c493884b2db6038c06f81bf01322e9c03a830b303e249c42598fd30620c6c0078097008e0a44093880f01be53ac04c8453060e2e745b98aa307460b3476b4127901e182cc0f96db124a249c609885b11b2212c4a680e301be06fc05d80bd02a600644f089e3012a114c0908c09105218149f688c51e020f5a04bc60b247d003e18598fd3062182c03a800f247e011a007c30b00ea203cc7e98310c16208413a8291001e006460e89e313c204f4c0f99172db624944908927060e304c42d88a710962f9434c815301c6037c12c8a51024e04840dd80bb017a061c5f9876f106620bc194832b1136221415d858b047d003e148830b00ea203cc7e98310c1620840e289c113862ed409e981f322e5b6c4928921124e0c1c5d3885b120a229c4258b730d32054c07180df04b229440dd80bb017a025c5bf876f001e387c26280ff0fb60ca4360978c838b0c2c03a81c51f610d36aab81bf02a50c2e1858b3500ea63f4597880f30622aec1a68ad30522011c33e83511656567c492892111420d6c582825915f20c1cb9a435b914e0d1c3ba81810d0e1c7c158866515f10d46c7e8b2f00ea0d345698291008e247c58f867d10420c6cc188abb06162cd429a860b148617b46d4434db0622aecc7e8b2f06162cd432c807486170c2c023983131fa2cbc30580750e120c6c3308485163e1f1c79e83a3089d0c2ec7e8b2f00ea0c6c18591c3123e2c7a185c27502050aa618d865b05510c2691a8cc083bf0a4402340758dba01d469381df0473000c9d241df8dba01d4693834d0472368c1858da106122eec6cd81df0dce193a1a6c2391b460c2c6d0830917761b745988a87198601d4693831504b233c41a3815f0eea0d346c7936705620ca445689290f524e946cd434d82be0d6c189880103d21c5c09e94cd2c923dd4ae3835110b2181c2fb85fd0dd202f406088a703020ec4315950484730c2c36e80751a4e08e466186dd00ea349c6d095d504d6366a11cc31504710c2e36e8b3106122eec0f4834d1b360c2c693831b08b6368c3848239090a330c3e383070a460f6a22dc30b1a4e0d346cd86dd16620c245dd81e907c6567c61189270522212c97d8046888b1c24330434d8dba01d4c7e8d2686130c241a643c589d203aa184c3091b460f146aa86dd166211146cd845b1002368422a850b1aee0e046c7445b888a366c1e286dd166260c4c518da1198642549a04445888a368441083091b461b74598898f0f2d11161848da30dba2cc4189879686130f1436e8b3100aa0ce46cd8da110160c24693990705fe1692184c36929560bfc11c8308878b0f142338d9a878b0d342298d770dba2cc40f7937f1096249ca2998311b410dbe09d82e8869b349c185c6dd00e9077e6d086dd16622a1c5448d9b09f21ea4678892504b2216c66188a50616077c13dc2b104f5064e3b9880703e205841a6852f0dfe59d427a83c5032501d618686b9061a0da41b78bbb00ea116c222884b117a53921b7cb31061a07d402a8da3100e0ddc45f884d06dd116e598836f91f611546bb4075861a2cc40fa845b109622f478c836f00ea0ddc6d1833f1b421ffcc5f8cf088b7037c59844459662349c1868da30d720264611950919e20cfc22a8f2b1aee22fc42688fa847308e436e8445055e08e422280250dba2cc4c8398a304b20dfc5dd8d9b19e2071c0e4855d01320d0cb7e861f114e18d46ca86cd2462116c6d0463590361b74598878114de3c446bb80c110ce148c9d186350f85187e36e8b31108a3ec211cc0470cba349cc8398a304b2))))) (q (q (q (ReplayFast.packedGroup 6 0x6b40ad92f703f61e54001848f0862107c23580e9015207ec149817d08de03ac12998830cd2646c114859f0455094e12d95c901ea0e2c829826524861ca41d5416b891e02a406481ad0862107c0ad80f504b605f4ae481690bfe181400183d120c23f9482b814d241505a6001905e82b702a406492f708d611c407a80a9041a14540b497c4819311ac07a95c9015208340fd8795052611bc001815b09e20494274851501920b7c1698b5f02d6132424782790db905ae0b58cf31fd6591c08c415b8006123c0754113898e097493840f7800601e640a815b0e1211bc03c82e7063e0fd43c184e901d203dc129811304f65532089c1133176045213dc70900f20b9c23891fe84a7056c03c831f0f061e04a9482532a9a620c76b42538226083432982e0849f03d4247906084370b7c9504125800611bc27880f701d20cb407a821b0eb60294098847105a64c6cbe2826530b61cfc7d28124843711bc274844b026204d408f80f105be14ec20f843127a61dc413280f108f2572423780f5091e0e2c36e90610436098c90d424b9b0619346c342498d4e19ec33e9896847f1c94224422b880a126210dc471004a0ae425f421782664c94aa784ea83b7199c23580030a1e50e20e7c2711559071617c8fcd16be54bc74741b386e222ec4b08304832b26ecc278592827312bc09c4171a946565ca2c411b88e200945e983491a8503be071884510964e24493843919d9033e2ab841f27dd02ce2a085c106c5020e06785050a7900ce0198a131069013e77e800300120b2430e4009904202940598003270607240e580ef00120a4414c91ff2f8a5f1c08a8107051e15a41b240099042000c9c181c90012041c2ef822b0026013c14f931a809f000c41093830392002408380ef23fd002600180ef28f659ac004804f2656020a027c003053e03bc9d2966b08f64db4a3d88212706072c0e481c70166029413282e104de16fcbe2820d297a073c4df811b009d03be07780a501660452077c17100060294309966b016600240778ec723d2138c24b41718006029430986110c1a20849c181c72cd602cc004878b067605c4b7f824b049d05c630980ef87ea25ec00740b38b7e0b6435f98bb04ca09c441093830392577cb3593a5007a02940049325001e013c51e8767039e3ca4056c41f0c85013e1fa82f109d24db4a9f4009a75e0a741f980ad0856000c020829f00122d540ca82e1009e0a448f48a3d2656092476384a7001d02b618d8eb3104216f414f80090df2073a053c64108850296002800301d6002416a80ac8013029400481c5001216ec35f86170bb618741f580050fde0dacb8682910166288ca088003320e206c129923906ca0dfc0e48f23079a03bc010849b014e0b7c9c282a1111903be00486bf0c3a0fac2299373176d02ce001800501ea173a056c6bf0012000c2dd922112d5029600180050911002635f8009024e1d4c05680032706071c9d280a50366577c14e80ef0dce05c41838ccb16ea1c24a3c8ccf001e55ac4018c9f02be02ca0b8c009024e02b400193a52bbe03bca3d830703b62dd2004c7090b7602940d98003015a0a749d287532706072c0048c1f0c32071c13282d5066a0bb423d4009815a02940d9829d001e085c30681270ea602b400193830396071c0f280a50366577c14e80ef0e921b9c2f6821b02e2523c00441718bda14fcab58171060e08fc5bc8ab32a4e2d8211fd857197e29f464e421b8dce0c1c5bb8cd314fa51e4ab58ca0842f02940d982710aa5076e00282df26e650620b8c691275902ce1a38648815b02940d98271014a0ab42359803014a0ab42dd81b302e211ac30c84590ea60dec002846f015a03d42f681db08761ed4092873f0165076e3a98171014a0ab40d9846b06f611642378c29083e62ac38480f5000a17b4059c0b320d905c605281b304ca16ec0ed8619014a0ab407a81b305aa08340b841db814a0ab43c5833305aa0cdc22f863a8367000c00283ae81df1d2400180ef014a183423b40ef800616ec51082d5212502ce9bc8b6727d25d72052c7490ea6000c00285bb03b603bc1998367014a51ec510861926da2ab436282fb0bba07240ec828f04861c243c7862d059902960ed80b3014903be4ca82891aa102ce00180050e920c0c0778aad0166029c21689a0814b076c51182d500060014556860d014a1d2417b81b305120fec10691aa814b1d243a980030b76029429f82891f0d076e00285bb05be4dcc3fb826505260a440ed82172f8e28840ea81d319b20b5419a81270e12086c8364217800a1fdc13282df047e085c145860d0b760ccc3c4875306ce1d2400287f705aa083408e849307be112211fc5bb0c1a00143fb82650526076c14882df0ea6611c1449487003a0ccc1b387890936049cb5e83eb08e9049e0018126842f110ca3c41db80ce395c01a9305287651e20e2c5bb221e3a3c304861683830a6c1e84141945640b2093c00501d5040e149849e812f040c04b800f0381025e04b8cef001e34945978d9f0b4e22fc426810f001e3494597809719de367c2d388b912b222dc4538775253a040c03a95ef0562049c0a086e7007204520a0c4fd016a3082093c09719de367c007929d1a4a2cbc2d388b7114e57bc15888bb10b6040c39a8075024e047c0a092f316be3304959813b09f5050667787750b4e) (q (ReplayFast.packedGroup 6 0x1d40ee8ba1025214cc0f98b5112462194a168ce704b20c1c65b41dd807e06ce00195df01f30c34687403f9ada0784687880d03662e84001807519c204a496280f907a2357c09d8cb72db24d9c673978f05ae0cfc0ee803f242e12a491141e183c20c4c6b641e180064e940018538836735b41898d6d00ea000c11d8d6f0dde03ac27684f1274a343c0f8896703661c641a08cb72db2339a0d9c1ff00ea1bbc001837103e2259c0d988b711721f5465b938912b207840a5954d0a56084c6b1816f08aa078c6a69477050e31b211dc1b700aa14e20f3d4ab1a1d058e16f807681ef2e846b1978108fa1dcc6a6823b1a1e01d42968d5f02c60d3c01298fd01ed058e0f3877302c21ec4432886912ee2a6c6b684e108de4d3426c8b23196e04d4060835d02c508ee5d081e71e32008c45f8b23109a4dfa11ac1f1100e1e441b48c7906ea22fc5d089292b3e11546b3422b86760cd416a8d8a83f7097c12041cf862635a20dcc6450dce1e7c3e38bbe8327107c83440f18b6a233c47489430e660f3c078416b879e3a0400f415b82b641c20b4c0230ac5056eb71925c816f0034035936f016d050675194c9018904963358eea81cb129408080e5022d03de6b6829d16460a449d28c6d05fe03dc18a8cb681ef07bc09d82152ba6228c42f815881eb13ac07540f38006073a010c021002a2a5c12282ae81e3008c9e3898726e103a601182ac81b745a483d40c7805a22ba054d4e124f1021627780ea80f313c497440238006008c03c846f010a11ac01197b900f21c24ae480f508e21874054408588d658c203cc00308d601e2040c7331fc901e6040807900465ee4ae480f508e2187404280a981d625ac67092e908b21792042c46f010201e4278408188d6008c07a8aad01ee5f0a03cc02301ee0c942eb802301ee3d9a011c0850526031c18680c700f211bc23c974f0102008c06d80e908d6116405485350cfa203ca2d8da9124208c4302938928ee3412074c91f08d618a206dc0c705fe01e423784792e9e02040118b6518ca0c1c62180db189a5b644e78c5b18ba21ac36e40dbab3e248c4ac88650a6a0d1c41b877502be0e34a1693c10c961ec49da40c788d601e423c80810046031c30780a90a6a14cc69540c78046020403c84790ada02a440795310db902a65b2891f17110206011807908e211e443680c7010215b45ca953100e902060118471015211e4436807908de5d3c23580c728b6248c432808505fe118c1868d43172a02040dc87df00e90206238937901025b6427440c788e2254c87640a988b2008c2388bc5010a01e4ae4846f01ea0a74ba7836d0152036c6308b951a3614d434280c71d9a0e8c00180eb1466131c2358d0e81b75ac44e58bd08153350c4e58dc4804711e422c846f004634640548d3f100602141498c5f01b60bfc9db846b1a1a18149be894b129223649c4948d28ee455469640db88de317c401846f08d6343430297d726f9008e22c80a910e622f44a688b727120c34237808504b611ac01182491a95008e23580a9004601e423780f525a25e1406d8c6b14d203c465a40db85260212011c0a9004611ac2378d3d0c0603d4238861d12bd008e03c80a9010a11bc95a974f08e2036c011860508d64f6206dc46f2e9e4ad4bc9867d01b60a4c64740db88de4ad44b240a988de11c469d80792e9e11c403c846f1796370418694e51172256445b88a7117e22d443488bb10b6021412d80db032636cc23580e9299a36ac11a8ccb139e0c5c9b380f319f50216235847101520094042846f1b8201e45e5834f03ce11e469d880706ea22ec42d830d01ea03a411a8ccb01e30c5c82840e988de11c418680f51b7e1874ad081688153021403c846b08f211bc238845901d203c433d80a90c0a1a04a0e40f18496305a074c45908de4514ba780e910220dd4a4a88bd0cf625349f68d4a81d311bc8a280f508e2343430280e92fe65ea483840e988de451407a9072810b11e40748079024a021432c8535138e11c41a7846f284611c409280e900f2021432c8535138e567c492885b2dde32b408d89cf19b902162388085172a193407840e980f211e4074814112a62e620a0c07908f211bcba7812508e221b41d08927125a25344608f2508d6344c30289e50cf6116468f4125824a254c23c8c06824b01e400c8471004a567c29a892d11823c6423c846b08b22fec5fe86050fcd046e41b959f1246219429a967304c24d5a078c46f2e9e1164078811b0cb263e468f411bb1f22ff2078d8f9171503a6238811b2b6a350a054d4ad181502161a595b480f303c4054848f000611e403c814102b603d4556808507ea093c23882a7296e0e2a042c0a9000603c423c848f00f205040ad80f5155a07ecae4846f08e213a42788085049e03a407d82a7050a0e2c36e8263024a486c16f82cf289a18fc7de4125899a078c08c85a30d59021607a80a900062ab423784f10282123c0fd95c908e200149b6844d0eb602141d982e50476078c0928ee70db9056e07a8aad091e07ecae4846f08e2009423592710c0a03a482f80a5146a1b74a8a811905c50506054848f000603c423c807901ea05f4ae4847104ba41848298fe5205a03ec016862704ea4f1203cc0f5155a11bc238846b04d213c412e8079004a49c430a945e8193418482981411fc902a60b580a90192) (ReplayFast.packedGroup 6 0x157c02e8fad119e210c20f906900e658940be801080bb0f3c00f805d099200741ca40118c4a2314464932926c6102c7b584f32d490006063807701560b5482180ff20da00e47f3858320de15e4610802315a607dc2b889e120a200b4010815b0b620e4c1c18de7029e032c83580f70736045c4678091000202f400840f7879e587400f40cb80723f9c2c1906f0af230840118ad303ee15c4491895905aa410c373802102b616c46f386d101ee0f3cb189613083e309c25c9069086e032c4fa87732d7103de07f802d0736045c4628091000202f431940c7a19e41cc828802102b602ac01c8fe7072646f43b880f7008240ba055c0391fce096c055902f04c241cc2109069018e41ac08d90cf00ed046e01c8fe70042056c51884a502022314429811a818f00e47f380ab205e0984839842120d2096c828802102b616c406388c52652589c27990cf00ee062c218906f281e06bc16a9042831701dc83a8a270dc6410a0b5c4ab023710c483740c780723f9c210802d0042056c2d8839307320e741e7801f20da10c40c5906f095601da055d05100421dc48de4039818e00840ad800320a2008c01c8077086610bc8379065015612ec83a40ab8e7a02aa063d3ff20e502ae3cf86ae8043000c82885bf004602949b986bf20ea02ac7f390730b66031c83683f505fa0bc4be28c1f26da002483385cb055a022415781d5070a09d4010849f205e08340ec8fa9260e42243758eba818f1afc2df8a2107ea41b2055c6bb04e2013c021c023055d01062d682610c4e082411b86050be6180c020810520ca16b42f6808f02350106350869f0c0617cc30285ad0bda09840478627046e379c05586c90d961b3c83a80fd12da0b7c2e3807709aa03fc063906500060104828842b237a107402140c79f3e287c3d540ab8006180c2f986050b5a17b413080710c4e08dc8288231237a02ac832802d018e1ccc7cf83ab111e231445489391e3e4e32055c5ad011e02aa08dc00320a246f4055c41d015504161c194650e6502ae2e480410856010e7f39069070e40bc3138645041241bc0828275008641d43cf848d0156237c4ee906b095a1b0c27993f700ed010e83483871fce40bc16f82d500ee503c821856109aa03fc1138043039904163138eeb25fe222449c893b0cae1634297852b20ea21540b140f9a0a2008c07c907301ee2d3c82880f920e603dc0ad8105083a41a2082cc9b1fce03e483985ad0ee240bc9b8893b12724ca477593c704ea10f4187847b07d241b207cc6bb04e2009207bc771205e056c32280f71fce09bc082802481ef189c0ad90650b6200b476f91c512760f3c0b5801f265241a4b19984c818f16b4302869f0e66031c4b7888281432074556967127860a541f8406781da2ab201fc31d274e075a01bc5892089002e2368067007e008c0058b0d1a1a02840db81e68017019c17f98ef01ee1a74011800b006e2b3c00c8c0b13b6276427c825917e100de005802301f22e7c55c88052db600da07cc00b004603e4590811b04b22c0a07cc00b07c63ec442282590532229c67295e518d5002e12c80670626002c675838f19d1002e033831301ee002c608838f181d002e011806701ee0c4c17f8a9301f22e946b58b2716fa057c04c800b0e6d03e641282ff0d7658c44de82990942359463781cf174618c48d340f7853e00fc0118b0d1a1a028468195291a2603dc071884b124e2d4468340f780462c3405f80f680cf019c01f802301f22c3468681ef03ba34442a681e79a26201422b96db1a0903e603388250721019e050829f01f2028401181e7159e019c00c41e78632103412e882505321ad45288b8706621992033c0a101f20c6401180670e4e10347f282990d6a1afc04c866f08ae55cc91c85ae81f3028414f80f883bb18dca2940f98142008c18a875081ef0a5462a40a1804600fc28b8b0d01424dfc22b8d04814300fc5c48d0d1096249cacf94531a260e3c688403f80460da401f80f705fe0284bba846d164203e442588bd06ee0c5c8d040a181ee0bfc01f8369004611b459084571a9603040509661234215346b540f7807e0da407b8735101a33842368023164206ce0f8869281f34dfc22b8d4a81ef00fc01180f708da2c8207bc03f03ea03e42368d690a9a0c346b59661100e03da07cc03f01f211b46b440f981f200fc1b486bf08da2e7c18682e71aa6002c4b485f481f30da43938ce10e6213b4075403fa95600fc1b482ff19c21afc39382e6807f0c34011881301f215b4298869d08ae00fc0508d4681f32c9c0fa83690c521a4a07bc377037e537201fc02f08e22c7a017c03f01ee00bc0d98ba0805f03e4001817d005d03de07c800303ce00be01793a51a1d00be0ee8d6f00ea2e8429b80f7100e008c0178b2283cf03e42a8803f3062343c0f881dd1ade201c1bb88bb10b603e4afa84e1299a357a0f0c0a516e103de01281dd1ade000c07c93a51a1e201c0f88075061a0ddc45f88b503c22e8463c82350a6e03dc2a1921e83c30c340ee8d6f100e03e405a9549023e372a0eec03f0e12077407c846f0a9e15da0eec0f931fa00fa07cc0f9007e000c075940903ba07846b7800905cd078607c8d6703ba07845d08075100a5c54a2b834702764daa0f0d831007d077607c81e71acd03e607c8d67007e000c41081dd1ade1c24004832283bb))) (q (ReplayFast.packedGroup 6 0xc412d808301661aec001806507e20164278803101061aec12d815700b100c602c808300ca1aec018827109c602cc1a0403184e201640418003006202cc1b88f16806300c400c80b101bb07b40f482f68163020c0188e250d76009432280b11812302c6078c110dde02a2058c059010602cc0188e250d7619140588c2128d630dc61c86ef08624b82058c0250c0a520202cd68301e500c613886bb01f6020c35d932f00620d24c18964f00b20f7ca3d40598d76000c02c8aac80630194058808307d61aecbf9800301ba5c6c0bf816503a60d240fe96b5035a00c455641d38d764cbc097813127ee135c54b416581061aec0abc06509c602cc02c40dd8b82019400185b902ae0f7a058c08307d61aec03280b105120a1c2108435063a0dd404683c1239606b201cd277007102c600180b10fca0a2c6f9836481631aec14781d3134662d402140838666000c1bf81cb0d7603742f7881b0cda10c40328083272e05941a08375077e0c72041c6bb0ce2020c1fd406580ca076c13880b30fed019613881db0d764cbcb4183cb0162000c55690cf00ca503400b8431093629c400784ea83b7076c20286710556102c1ed42ab8ce20aac336865f000610c435d838f273256c40b285dd0c1a0dd2205c1db09cd101633883fb8d76000c202804281631aec001827101f6010c1fd80b1080b037426540b1881e114c6da80b087f709c421886bb08424cbc2e197eb2cdd0fce0078bfe87e307ac02143eb8d762aaa1f3c47f01b10f8613885d880a301446e743df8d760d02111c22301d10f6e001835885571aec00181cb01ae0dfc15543cdb1ea607a1e5c27106910f0e7b090ea81671aec059438f8d761c043d983e1071d0d6e1ad8c0e876724dc26e43b18a965e6a04fc09f07a10ebe42c885b12162494a2d8d3f230e2e4a168d7a50bd500fe1688709007e03a21cec3bf0f91008e01183ca816f008c05b414180460502077c02301dd020e01180828737008c239400f8046003a04bc023012d0e5601184868673008c19c41f9804607e2187c023061d0e460118ba880d3008c034438f804614f206ec02301b90e16011844e859b008c166437b80460f0a0aac02302a90dd601184b480b3008c02c4371804651521b5c0232ee9051601181448113008c04441d5804607521b2c0231d6d0d8e01189c886bb008c3ac435b804618c21acc02315250d460118d028697008cac04349804643d21a0c023175d0cfe0118a16866f008c7314335804637a2199c0232871031601180c48663008c897432d80464a2a195c02330fd0ca60118e00864b008c709406180460182191c0232fe90aae01182aa863b008c23d430b80462672184c02313350c160118adc85ef008c56b42f180462b32176c02315b50b9e0118ac885cb008c58342e380462bd2164c02316110afe0118aca8577008c58042b980462c2a157c02315d50ab60118ab08553008c56f42a780462bca150c02315c10a760118aec8537008c568429380462b9213ec023161d09ee0118b3c84d3008c586425380462c9a127c023159d092e0118ae28493008c55d424180462cd211dc023166508d60118b188413008c59241e780462ba20f0c02315e1077e0118ad483bb008c57f41cd80462d120d7c02315ed064e0118ab68317008c561416b80462ad20b1c0231565056e0118ac4829f008c560412d80462ae208dc02315f9045e0118b4081ff008c57d40f980462d0a07bc02315dd03660118b128197008c58b40c780462c6a055c0231579017e0118ac680bb008c58e404180462c5201cc22d0e62265a010d4931dad004613e9198801b07843a74001800241946ed906c8003000c8368041015600840ad85b100723f9c00082d305aa01dc83a84af0022503c909800d09ed00462bc802102b6107c83480cb0fa50006000820f041a0104055904300be031c835932500723f9c06c906900e6031c835802102b616c41c98077022a12ac83785790abe01740088fac81b303dc03b84ab01b103de16f90750952036620f906e818f128c252816320e9017e02080ab20a200e47f3802d00be41d416f807701fe031c4678857025a503c2bc8193019700e47f38073002300442189072818f00840ad85b1007236447f3405f80723f9c010815b0b621cf4b0784e512b50106828802102b616c401c8fe7008201dc02f82d320860b7c83a80c70e7a583c83786a312b5031e010815b20ea1cf403b80391fce00b4010815b0b620e4c16990430d92583c9dd8955079e03dc47a9613245641aa02fc04100ee05f4055802102b616c41c980391fce017c83a84a3095241ac83780f70332067c80d8053239601ac1d5405f82c601060be80ab0042056c2d8839300723f9c08f81ad0082129483580f7083e03648344041800205f4055802102b616c4020907505aa16dc8214041823e4144010815b0e7a1b9c01c81ad0af2148c0118115008236745999199237a03e44ef81de808300e497b90511fce00840ad95df2d7a422415f805f00ea1dc4138902f008241ca000c0ab20a200e47f3802102b6031c03b858320de41b42bc800120ea1cf42578c250196577cad740cb80462b4c01c8fe70b0641bc010815b00320244218841f0fa641cc0089068800341b40638077015600042e380391fce160c8378579005a00840ad85b1072605ac252907320d6) (q (ReplayFast.packedGroup 6 0x141a1c2c00b07090b3600582cc877f002c34643a78016535a1cac00b07dd0226005808883ab002c0ea438f80161fe21bac00b24410db60058e068273002c09c436780164e6a1b2c00b17890d76005944486af002c51a432380160c8a1a4c00b10d90d0600597ac863b002c18e42e580160b9219cc00b17050cce0058cfe864f002c63042f78016346a17ac00b179508d600582348317002c0c542f380162e52174c00b19590b5e0058d4085a3002c69d42b380163372152c00b1a690a7e0058c92822f002c08b40ff801603fa07cc00b01f103de00580f68533002c6504295801636c2130c00b1919097e0058b76845f002c6244229801636e2112c00b1b7d082e0058cc8840f002c66841d38016294a0d0c00b1a5d06360058bd28307002c5e841578016350a0a6c00b19a504960058d008227002c64a40e9801603a207dc00b01f503ceaa5822c8087002c02140c982fe206c36a82d08143002c064407993123f0a036c97305e900de005836c803f114c98e400b88d21afc001801f08da51ec8e680370016007c14f896a806f000c00f846d0a71002ea3d800b3006000c22b85e5003e11b403c401f803e0c6c35f801f053e007c14c947b103a4ebc1178183080d007e22b947b0006600c117984d0d7e00dca3d8003300608bc3b883390d760284079806d194a089416a82df003d01b605086bf103a1ad4a3d8003300608bc3b8846d02ae044c14a8407235a01b41e240f39d760202050c03700061afc23681570e4e59c49558669031901b6113822900261654a8080f2806f1afc0928295103a1ad40508457309a01b42368003041a083c2039501059e423407984e8803f055c35d8e651ca6007c7a58ea9006e0534be7412582061afc050877128f6115cc2681570d761a749d782a504ea00045328e651ca63d2c360812504363aa2050d47b00063eaa036c6bf00da51ec00180a08313000c3b44185acde0a5a036c0030d7e1ad420e881d0ed24f0c1b385c500da2d540e940f3903a0d9c0ab86bb0452089c2ce80130036007402b922501e60acc24c4183a10e05d616a8664817b02f4071415784de0bca09fd2f90c45049e04c80e081e3010c76980e8819b055c12d83488193002407440b7a8f60202042c081010751ec1fb80ea81030204174905281030204830843120ba0214831808120c202dc21a8fe506ae233c421802d07d6020a05bc08120c21a2c0184085810a020483082df07a212ac218905c810b021482e808108624182042c085010210d48304085824e417c2d88fe51b22232c48d88cf1086020483080310ad60b7c1e8959d03121e441f5902d04ba1ce2041c001030a40b2040c081016e418a040c0831fca0324040905d09520212064c263000102160418fe5005a020482e896311924d8c2c6858b13dd020e7ac8082810310cc20f90570c4a02040418fe505be3c0483188c926c60322040c08108660212040c0830b6a0e0c2198fe5016e418c20f80eb20ae189416990410002082c364826301021e841e78fc511be10f41d380cd20a9032609f8000816f0b7c041408581d60e4ca8a8127083e415c7f2802d010616d41c18579010a0f3c263800104c603c4421962502fa02dc3c88fc5087a388c117831c816f049c82f90590c4a01cc2ab84f305ae616482093291072082c368893b10ea17c49b8408580020206041808111924d8c7f282df20c604fc3129057010a12a417b4085810223249b18fe501060b7c83182631196251c19340838726020c0428393030502163b880c881070f4482985b5045e020c831812720be02dc7f280c9010a022413280010d82098cc1895e302e9020e00083d120a6020c0d08fe48307060c0d0d373016d060e1e890530976418c2579351119623244a3936300020c9c12f8771205902de82980b71eb209bc1e894d1095e418a05bd01920be174410390530b6a0e0c7ac826f0076108c1e894cb29a2415c831862512c623144679329125e215c36486c7016e410482c855930b102160648fe520a600b42da84af094a12ac075906320b2417409386d7010a0e6446293272652060c25c84c920aa1db43b890188307124cb2584f32b86415a042c3cf098e15e404240c99fca414c816833320c6049c1a080c9094a12ac075905920ba15e40c18081079e131c042c4c9010a230c0d082ce830700b42da835c81930d048298fe5205a0984313833320c6049c82f80710b6a19147808bef277203247d988c511921a840c38183031224e49b18eeb1dee02fc3ba9348868340b47f29053005a16d41a08f0106bb232435b80008683414c7f2902d04c216d41a0883d12761ce477b853706ba4174075888b083e15e4078905686830f4419990631fca40b449c834086bb0f441999063205a3f941a0c2d720823d4c0004333a05a0d0419983d086833f94829808300010cce169904103f6000217bc41f20b90ba6c0183e901d50aae27883588517212442288a127120ba212bc3a328f9070e42788612aae06fcc1141038e12000c25081c3072a38fc0048043020603a20f6c4e109c60c72050c0a1045d076e1f3804083a71aec93d41c380b246a20dec7f3038505fe0ab93a282cb08340de415784ae00c209cc35d008503ce1ec9812816717e4a6d40b1861a372a041c2630271019637b89f880b3119c018c03100b2020c1f0403180b2) (ReplayFast.packedGroup 6 0x16c415180e52092485484d401b80b2096c045825d083e108407d828900860b7c16998bb0f8e001cc47801b1be6026c5098048813700045c2873d23c9006e02c825b155a2db49d7808b084262ec81298810b2e165402182d3311e0b7c003841f0f8e09741b88001013608b400d841f04b6010c2b38cd508a61e841a2834f0f46106c96f86f30729026e02c825b3176022c21082df000e09741b8800100860df43f182d3311e107c3e3803d01e603ec143822101364d9c6de8417082605c42848b8482930b0caa540f384b608e4021407da21e03ca033cf5926be00ec2ca825900ce0314194832b064a08b419d807d0fda0a3c07d4067a9a204541628003274a09649af85990b2e00ec03384d3306237cc3f080fb2afa09340cd814909d505c61c7837b178e51d41da98fb1af905b634c80d70ae5019e033816d00fe0caa033c003155a019c0fe842880cf000c033413f852e155c851413b987e0ed461c412787fe069c2a38254824310ac253411da69a2a7c7ec411b8f424bba048c6470c965164491895910ca248448588eb2f2e37543b99781298600ac0908091278238f43638955265223d449788290812122c1d68e328213048cb4840ed82760a2a070c47f098100460088080819309d407d40a788ea036c11f97fc807f153c01f406d8012393a02cc01128f500fe33f826f0cfe1a6c338877700b200fc081846709da3e0400288190f8a1dfcbd2845504d610eca3d82db041a0b7c16a8e950a2203a408e896b027e0704191403f8cfe19c43bb869b007e01662138267087500fe40c867f0ce21f143bf8f8103ae20642c0867f0ce21f147c0826b020600fc16a80e90c5e016201fc77f007d01662bf832080ab0b5c0268d3d03f2203c02a8d4500da2e5cacf85351242248c453886512b2016466f91130505016605380551a8a031c0268d3d00da2e5c1f18058814f0b5c63180c7009a34f40368b972b5634a2036c16f00aa351406382d7009a34f4018854b1a5214c4a2c8925124e23fc4a6806d0cf605c471b83ff180a146c05a847d08760e4c2598083823e5e6a036c04d1a7a031c16b80551a8a34a42989459124625642a580311a3a52ec2078cdf088e301405a843b08a6600a02ac04d1a7a031c16b8055172e53dcb738d1d07fe0a3202ac04d1a7a031c16b8055009a15240ae82d71a7a203c0fc80c700621f1c3738d290a6604a40c884b7011e0e4c21d83ff081e0a3468e405591263c441ff8d1d02e214cc694404d809a115468e8467018e07bc16b8d45100619ec060953b1a2101361e3804d19be01545cb815f018e07a422a8d1d01822fe4602809901c2211c432928d031d013606382d70f1a05e422a85431a3a147c06083ff294623cc427804d00aa54245cb8c0503d2049a026c2d708aa347406381790f1a150c28f83ff294623ac4a4867b1a8a38dc602804d067501667698c04809b031c16b82370486318c9d0889511e2528c01ac4551a39004601a801105b6020a01ac31300220b54026826f0022171c16d803507ee0b7c03693a5014a0a4472b85450402042405380590b4254a4662937501de021c46a89df037e1f7c5b54087860e081a02cc3f7006a004416d85c7009a09bc16f806d014a0a4472b8545040204240538265274a016406480ed26ea07cc0778453010d03be183811a81db174c20f901481930fdc01a801105b6171c026826f05be01b40528e570402042405391b504624b4a053d3a500b2148c0d680c9052e148c76d87030ba64f0ca898415030901b6008804d07ee00d416d839b0b8e395c13280e9014a075422180b30af9013654880118022013400183f7014e3bf402c823d006603b403683c30d8239c2053c0a707ee00440018efd0ebe03bc72b8033010a4a4c118912c81df0044026c003006a08442cb8e570212180441a804301f603441b1804d03fa491a053c3f70022000c77e8769006a016461280fb008621c49d28597014e37cc0fe87e506c2395c35640a79b3a08ec03a8bbd07220f8c67c8da50a461d046cb409f847601d423384531b3a11046bc406d813e4672008c3f7006a000c1cd806d1cae0044007876703a9004601a810904020fdc0018e5704ca03bc17082eb1966083c1cd806d04de016405381a30022092623380f483474e9466280f4814f01d47dd93071342167431c80a70fc624340ea830f008e37cc9c1841f038e4e149f38bb904920a5c4ef406d8006099407783f70ebe25ec95b80350346395c08490ef00d9068e3af897b154a0452077c2d304de1d7c01a83f71cae08043008169006620d497992ed0006083c0d180ef274a577c6f986f303fa1f8c26d80f507123ca466240ef82720db498f8320810f56340774079932a021c140807887b7096c02143d980ea35ec6cf8a5b04810cbe05b864d005d035606a80e884a709d407440b7816e18a41e58d6b314a02da0d9c909000102de05b81b3005e0c6c197825303de00bc18d83151ae232ec30196ae8367094c0178d13102206ca1e5c3d9079600bc12981f72cba0f3449281bf10b6054c6ac812930622e921ecc6290a310f2e12983b51ae103c612d80fa8017002c078403f801600fa1e2c00b07e5088e005822283db002c0f6402f801600ba077c00b01dd013e005804e801f002c0074075801601d204bc00b012d00960058024861f002c18743c18016)))) (q (q (ReplayFast.packedGroup 6 0x345c485511416142c05a94d508aa51ec00a8d091fe6335c6828e090eea19ec9bf947d279221141d485b50c8e03f438d8104801b00fc23380b7001a14dc683400d88ce01a401a83db17f6341c074817d007e02dc401804d28f604a404585430132342c684877302c2011437392c31212090c95b806700190116270839301b60114a77835727ed022e1c9900f05be00f499292f4806b119c0458d1100d2031c01f8d45100607bc53d80348117119ca3d808a814f0c4c040408b862601e60018080809b119cc01808b00f201340348467018a41fc302826903de0334b888d0708aa150c6828257014d0336302900503fe5d02062c0790116013405280db0465026e15e82328117119c04594af009a01e483d408b811607fc02684670af6026cadc8188813701e40348467007e41fc83e8605008603a405b8b890a5e342c76981b2811701e40269711085641ea03cc46728f50136233947b00d2119c03c808b002b09a40f7803f016e341c29585371a162e2422a8d0526fe51d4422804d002a23ac2708bfb294602d40934099807e02dc2a185511a161aac5c4408b88ce022a03cc46700f2022e2bc980320f901e603480790c0a0f5c22a88d91296022c13e867b2615022e034860500f20f5c46c894b28d22374430884f08aa148c233930b01be19ec51f8a4103de1acc05e81bf0176054c68a800500fb04ac084407980d2181401f805d0d66030422a8d1e80d301d403c846728f601a41528543007e055c851853705e6282c7278367214901e622a82f708ce00bc03c807d09c20d9a03ec46728f601a4152845505ee150c017803f02ae01d400282f303fe05bc03c84e105ae00dc72786ef010242cc16e8ca680f308d41c081a0800b14dc09490ab201e393c0028357295e07b4369406980ea119c01f81570a5651ec0348e4f06ce429476290aa80d3119c017823500d206841c0845505ed01a6233947b007e055c29584e12146003417f806708fa00fc0ab823503862454505978105e5019e270947b085611d416e82bc8017002c1594065827a04a40a9403b9da60aea00fc1ef0699004e1a981932e4606ba003c25b0086000c01d801f00b20004003838b04c6004a01dc03b01e1013e1f4843a8077096c01d800700ca01a43f684230866050400b8467009e4dcc02c80cd29a2383414b902280cb000c7ac803b000e096c1ed81fd042237cc2cb87e50d5a10cc0d4404f8006004400bc25b0006005c1ac404980b2409a00bc0150e6a03cc27840158006600c003801707b620849c181c9020e577c004825b002a3d640338335009226ec0da81148093005412d94d0802b01e412d804f002a016400b83db00120124066901f31fa03ec142806509d20ee40f6407980b2005c1ed800900922084c7e8f16809f005402c801707b60024066901f10424e0c0e5825b009e03ea028c2cf0d1e0ee43c4404f9042001c1e4828f0886298434b89f8809303343bd401784b6010c00193a504b60aaa00ac059002a0f6cc7e8003007e0cbc7278012802b005c081825b0086000c00f8014802f393c00b80030029005e0248d69002e0824017825b0aaa0d6c67c40499ad2005c1ed820903ee00bc40794592a3631bc12d93af1036033400398af063a0f24139863f0f89005e6ab8d690a4a14cc6b28ba30f023c2418e401580b20cbc009c0cd000e409c830400781e600c400a800704b601649d7804301f610ec00f828700260b641699881155a165400b822d0caa161a00bc07f2a95004e12d80fb0512005c2cf85990422000c2b2801302ca0dc40a4822c802f00c400a800704b601249d7843b0a46010c00f805900062ab4819804f002e01e4028807f011601f4b34408b834a37cc97b81190fc649a203fc17514fd01f6018805900020d145c0833902d633e4326903c80a30164028834f0001014602c80510686000203cc0310876040c2a4933d31120472028ccfd024a0ae404c8cf8802f013c02480150062016412d8003155a40cc00393af0876010c07d8017059604542e38ead00f2004c03e95df00a200041a1834f060e328a028c00100a20d141838b7880a30c1c5b7401784b6005c00e8de50421013e02480150062096c0018043000e4ebc21d967914f24f3c2ab404984b6094200dc31301dd0056219825b01f60a24021801506fa019c25d8f59022a06f418f81fd06564dcc06280030092080c02c8aad26ca165c9ff93af011e1f1c370817706e605b400d804f00a20f62027c17107a23bec1ec401b8f8e11740b88000802b096c07d82870086019c9b285990b2a12ec01d8f590866005403f83252d6a045448c84ce802b096c7ac80fb050e0a249b2859509761dc403d82ef0229001e211800304b6010c00f841f01e6108402c808b155a097400d81ad002a1f8c3f083711036013c003809b0676074495b9268809f096c021801f002a0dc440d8059155a03cc75682d5002601f200fc25b009d005612d801b083e06b402c808b04ba10849d780e50002503c00a82d50f8e001c08d9668802b06b412e805904b62ab4021988f022a3ab400a801f02e30c4c5c2401fa746007c5db40e584b64ebc021841f01ca003c02c82d5309e125c97a40e58206016412d8aad16da4ebc0458421204a010c00d841f01f60a24c4781150aca3ab41678017005215d4007863d0f1e19cc279940f072e) (q (ReplayFast.packedGroup 6 0x249c4a6892112160f6c30293ed2f4619ec014830b0612017404e8039107a4ca47a193c709fe120c1a940298c0a5e8c33b867b0ade249c4a6827f124a23641e683d7037602ecc609517268e0ad200fc00502fa002c006834907b609a401781ef17f60f2ca1e8d0b303e1dcca868c55063a007c01d8647005209a467c802e805310f4c0f950d009a63041ff82b50f9223a444588431dd65894014962f04ca40e42159030809b06ec1e6403b800a00bc134800d303e249c4a68039063a10f41ed8bfb016a07bc018978d015219dc33c803b009a4a6c6ed92d4809b28ec51c841f0856341c94286eb2a320ad201dd1090856446a01cc5fb0c961a9200fc269005e607c493894d003e16c42da86a4803f09a4017877303de05f467c83ab00de01ccc60400b801a0d2401d96db003e002c22982f680170034005803b003e00e41a496db03ee0f6cc0f83cd124a06fc42d854b08a62ff4041815280730d24b6d84531715007e074800d069200ecb6d81f700160e84493884b01c602e401c8b8905e62e2c79e86990746007a01cc015000a00ec006834903ee0e84493884b01be023c07180b9124a216c07496db0062010c2a5804d05ee1a642078f09067a5bbc0bd843b05fe0ba4388803927850136002831d000a00ec006834903ee0e84493884b01be023c2a5947b1e3603a40b780e3037e02e4492890500621a642078f09299e05ec21d878508fa0e8c79e84c3079634241ce84c9135e04da01fc0bf079900ee005800d069201740c980e907b60bc411a8309001a005400280311da60aec01d83cf016a152c229835104fa0e8433d98f912425e8c0c0864b0c8e17cc01f83f709c6013c1a980d90a621c6c7f98105083a41f201fc00d00b2428c2988352807708d4134860504d20d4403388da801700341a4800500c2002c11a805d2b3e249c4a6803b04d2181446d92e307460b34150403b801a002c02e959f124e25341ed82f1046a001403080e908a609f433d98f913ca0d4c11a85f300ba192c13a830b00764d5c53e804d04ed002e00683492db6001403083a1124e212c07180bf0016055c68f8c65081e114c3e480b70746181446d400b801a002c1a496db08a60bdc29a86ed1a29002e0028061001a0d241d089271096038c05f81bb01be02f44918865124a23641ed803f0016019430283d3064e019e1d182cc80cb00bc5fd85fb0be6341c62a8a3b02fa3b4c66b93db26ae013453e400b801a14d404a817d07b60e0c2d8800b0c0a28e45fd8c550732341c46280c31b763b4c484400b801a0f6c0e98683001500fe00685350692001403083a1124e212c07180bf2db600fc18e80610742249c42580e3017205ec1d188db1a0e00bc29a86ec809b1bac7d4403f8cea5a5417b8699064d007e002817b063900360028015007e00341688d0d0c0a032c03081031a7e200c53d8d19301e317c04b80cb1a1a040c69f853705a2200c030817d009a0e8c3e482cd07fe34cc1d794c31222212c00f404d81960f5446e884f10c2007e094801e801b001400a804d000a0b4400a803f08a6032c68c80c100ce01841ed8c012aae51f44248845108e0e8c42d938910ca025c29b8065025250b46968cdb283e505cc58800d18660744371897e80cf018406584e3012e34b4aab94e700c901560818014809b040c69f403f800a0b441ed8c01002a2e4c0818d3f1006032c0f78031007e3434a3d860514f6603c68c8c5f009a0bfc9db8039026e02948524039802a1c9c181800509d255341408223041a00e2026d47b00f100fe00280cb03de0b4400a803f08a634649bf947d10920e8c42d8153026a04f4a0b8d2c807f001400a83db18022e4c065809703de0b4408f803f126e4e7ca0b82571a3100fe08f80051a5a00fc45183db180200545c98103019607bc0918055299a004442c8219062e2404485800119560134ac38093140901560028d2d07b6300400a8b93276e00d45af84970062016413782d5058e5ecc212854b040a11fc699403f800a0f6c60080151726040c69f80cb03de217c45a94cd276e00d44778cdb007e025a026cd3f023e00fe4be83b11a6500d60a181470a250056002804d1a7a00d400a8453007d013601a880f03e65974492892712c22534026860306266062026c03503e65974493884b124a216c1ed805514ae29640638d29017a34dcaab852501be06fc05d86ed00fa054a022c453148100fe06594751a3100d6002823505a20ed416b4015800a51ec1b38e4f12bd003676980e8800b00142338035008a51ec00a8069001a181402683930a16115403384ab0952127401f90112166550484e403f86ae02943698a28800b00d4022846728f60054034800d0c0a013400290a5014a08cc25490a8800b115401a804506d6119ca3d8069001a181401f84e100ce0264045805d000a064a04cc035001a011422a84e100ce119ca3d80690c0a00fc68f80051715022e53d947d074a200c698406786a634841c08d14808b119ca3d8069001a1814022857921490116233947b0a8600d4026839306ae029402284930af2026a022c0a50a8600d40268467008a08ca00ac069001a181401a804d08ce51ec855804306ae09c4856801509c2428a00ac0a5215e0e4c01f80151a564bd425793e1201d00563d08000801b00d4026806908ce00fc1ed8269016e28e40f78bfb1006) (ReplayFast.packedGroup 6 0xe69908650806f0f7499284e3264200c410b92250fd61fcc056400d85220094006880300023f3c5fa400b800600dc015854b0332067c01a804b0072002c04040398086083c16982df011204bc09880e901a2138c4dd8d8b2d12075418880530b22472c317948b083216a201bc5510aaa06640cf8131025e05f401a802b000e0f3c025983109d6000c1699367006e03ec5f58211275e03442ca85ab0b9a01ec035838b0756414a01bc17d30620b7c27582d326ce067c9c187e50fc206641488265041e140c275803500560eec9b38031000e0f3c025838b07d2107c10d86430b521b0c01b800119aa405c81386270f4230b41f24037a0a60eac0388073238d00d61fa802b806a03a42bc802b1346161427484d1070900ae01a80e9008615e4015801f0206155c18e80d7081e10cc13283c9082e486401e842c806b15e4015801f0206000c274806d2bbe20840f5855727061c0c38581cb063a103c4cc805108a100ae0018579005613a403684f105be07aa015c11f005500b61699366805700bc00288110161009e41080e8803f004c11c83cf28f6005e002830d00f100560bd8ed68027004c30380168027004c07480fb002a181400bc3cf1c9e51ec4af40158062089414f8117017e07dc071884b124e0f042b8881b0a461f143c082290a5254a40c14013879e005c0098225004a0a4400280372955004e1e78017002a007c0098027052200a61868004804f18141e78017186e0bb440797a32cba3cf453d87d7124a248449383a3079a306c46c890b109625343e482cd037602ec1eb80df27da0ffc61885b50e96630429284f6803f0f3c00b801500620a0418e8089052230dcb2e8f3d12420e8c00f4015802a0a440f88004803f242c3e482cd1bba0e141ff8423315e54745d84015986e07dc17640138c0a007c00a8291186e0bb4407965d14f624940098c1a803f20441bb94ab060222ec6c2801390f655d41e4400d82760c12005c0430016003401b8ce10c0a51ec72790a4801b003400594a909e1003600582ff025e04c44b5800d09e213b40ff859b0e6255340a58ed700b617a44d580d2801b002cc01800b1c9e0014a3d8ce1006e0cc40fa896b05fe4ba41d185e508aa3cf495a400b87b646ec4b5800d025e04c4005819701460674057897301aa078a005c013001a04c41ed91bb12d60bfc00592f325da03a4138805905a6083c132856105f254441ba822108221432005c013001a0f6c8dd896b00160bfc0b480e9026204bc0688585028e25cc122808d05a6083c31784bd084a4cea009c00d12d6002c27580130af204c407481ff1b7a0fdc11083dd1fd500361ed91bb00160034a5484ea801b0034009c3db016a46ea006c3db237606b44b582ff006a5bf48cc81b70016083c387811508564692005c2ff07b646ec4b593670016137c08e86e305a60ec2005d367058255349a68ee5056e0ef405782d3041a091c0d680271d624eca002c055002600341a48005003e5d3c0058f9728b6249c4258029173200ac6954029803e002c002800d06925d3c7cb945b124e212c0098029172200ac6914029802600341a48005003e5d3c0058f9728b6249c42583db005a2e3401c83ff00525b6c5c540398ee6043cc604029ae9e516c179950d16ca249c42587c9074603845c783b7171200a406f402d801a0d24002801f2e9e002c7cb945b1242242ca6183870026249c425892510b6005439a802d00ea2914aab8cf9037e054c0c380911f1500b60068349000a007cba7800b1f2e516c0098927109600ae36f80e2802700341a48005003e5d3c0058f9728b6248c43289211216005402e804103265e040b0835303b61ec4196964300260c1c0d7401f803e05f4005800d069200141ed802d00560c2c18482f100ba01041a5856f124a248449388ff11d6242c4a68039016a00ec229827d0cf610044f285f301d209d4022804d06a6013c43b8a5f1086027404490d0809f120c37584b0809b0fa421583ed2145011601583db05e202d40028015001a0d240be801f005a01740058041069615bc49088eb121600ec1c98353079e114c13e8403124e253401c83ab0cf627942f98275008a51bc24181db14be138c04490d2808b0d4c0ae81670576090c4bf92b705a60b54781403ba98206eca63845304f900ae015802d001a007c22084531a3d00ae005800d2ad200b4006801f001600ac1e680c108a6345a015c02d003e00341ed81f7303e249c42580bd1242242c0be8453079a06ec0df80bb018251bc0228a3f303e249442d81f702a633e401581012d2100b600f800b001a08d40ab82a503ee57ac493884b08a64dfc17b401f803e00140be800b001a0f6c016835d06963c54c0f8605124a249c1e688d91096253405d83d701be09b49f6402d803e05f4005800d06920f6c2b78925124e2364482884b129a00ec1528d390082292c5268605007207dc53d80bd01be5e8c1e68f3d07ae1f6c33c80bb005a13dca8b9691107a12040d5403b801a07cc00683490ade249c4a6884b003e05f41ed803b01be08d417892e3016a0a8400282350c0a003479e83a3070a3fcc8888b5d223100ee00683490ade249c42589211216249446c83db007608d40ab877326fe038c17b80b9037602fc05d98c10a020c9c1ff869908a20e8c1ea83d30bfe1cec27b84a324f100ee00683490ade))) (q (ReplayFast.packedGroup 6 0x4e9413882e105d6009c8958037009e457c01680f509d641b403590a6806f331400840278006007413282e105d6083c137827107d203ac0138bdf009200dc9c284a70372408a013c003002e007413282e105d6003407581211989007600b804d1e0e011401383fd003a01fc00b804d008a009c78383fd003a000c9d28e9509d500760018017274a017402a80e7003a015c00685e70b3e1654387855b24d2206c0254027808a005c026800304e2009c1f480650b8a3d8c387837f05aa10ac0e481c4804f01142e28017009a000c9d2827107d2039c2cf859d1e0e084c2e9872d00be5f2c028870f0e824e1433e98af004e0512022c017009a3c1c1098003274a09c413282e1008e0ac403483fd09d601bc12c8f37008a0044002867d0626009c0ad827b05920e340e6406f9e0e01540738aa500ae510a034c3e904e2005c00193a5009a0994170820f041a01a4783842b00be14343e3849702e604fa034c0471e0e01540738aa5003a015c2cf85e709ba0b2c2758fbf0a4204fa021c01b007b01a4118803b862600ec01e4005800a010a036c04900023354035c7a117bd01a633e8026805700ac0084067809a005a028c02b01d5011e13a8050804309d4010400584ea0012020c047008100f613a803c80cb09d490040638f0e0102030c0b30081017e13a946080bb09d42f1405b8512010202ac275044d014e34c8040802f016400b402783de009a016c075005a180c6d240519042101a010c0e903fa577c9d280fb001613ac10e816f0041013e1bf890d2ec5012e91c8a0c804f06c497d400581d2012c18d8027000a45f2025c027000a15ac2758009001a03ea013c0e9009e009c08b804b063603aa013c0e901f601040f980270206012c042831900a5012e07d82ff006300240064027808203a400280fb009e07cc14a813d004e00ac12c83330062060ca94836529c64bea018c0bf06be07cc0af810d108a4bea013c005009e0a5409e804103e60564a85885c800b009c4a98004804f012c01880510636009a029d2fb1096249c076814d2bd6567c10586f504bd0146018804b00a21a24081804128f602141bc86212042085407f879702990146410872505fe009c036876a809700c40208953000a040c028804b060e03fc331814c80a307cc01884e300a215ac08193fd01f24d9caa695df0562524c0c5838d1dae273c1724051808215ac97d80bf12a6569442280050f9e4e249fe90ca8063013c020856b006207cc08b92fb1092211442588a12712249c028873107420f0447385710f9e0014291896f2f4a1f1c10992391d9605541df4051822e00ac1b78206804f1c9401c80270ed5013eaea804f008207cc40583a1124e212c97d80ff1396001418983150109013e3018ee30081008618a8020809b0a4402040218042457a023c3852155003608193a52bbe0a4413288212706071c115882127060794020807f001e0034023804d16a2249449388a110964bec0c58163123e085418395e7025a290c055404d85ea053c91a8b74808f017c5bc92350319003600788212706071c03f8059001a0b7c0ca8769080e362c78b800b0a3a0fa4031902304f10036094807707a20c1c00683470a6e0b8c64f86ed0531010e1898224808303a402098fd0206010c6488113101e011c04283192d1a312a023c0410206010c18380471895010e02080e90086012e18d808480870134074804131fa0bfc18395df008e08bc5b08043188d011e0748041009e01fa020c04b0082323c025801f08ce31ba020c04b009a03a40238c9701f654a45b580410a4614a40bf8781191501060258041053d011e2b5804d00960a7c00f804700a22354229958c80a303ec02580e90a6a149c5b586f51915013e026804b0bda028414f8e4f009e323c4eb845318ed013e05084671c9d013602580e903c263f414e80fb02060a9c02780090099013e29a8527055a1bd4157404d81d2012c0f098fd053a07cc07b804d1b521814125804b03c203dc07498fd053a203c02781e7322e0c1c03f82a8809f03dcc7e829d101e20842718a431ec60bfcb4682a8809b03a402581e131fa0a740f9804d01ee203ca2d892511b203ec12d869f0cf60a4c229947b049642ac55183d70856107c21983a3210a4fd47fa404d81ee03a402581e131fa0a74407945b124e2534a4193ed0cf6092c22982928097013439a804b003e011a025c04f1012180c02680e900a20c4c0088315009501461da8050802b0edc00a4051809e180c0748313150a004418a82a8809f013407b83b504c1013611c80e880970a749a08c46808f31bc12583b518d501162a48740808714d4020c6ed008d00f67968336807702fc5128894807300241fc8029010100de1cf84251f7500d6904925b25ae4b540fd91dc805b01d46cf8f2d0481002e219800a80570c4c043400d829a331c0ee8c4b2b56333a005c00d007200ac10782df007a000c233800b006a284c992802d007600ac233803709d500b6015803d001604cc085932505be119c0188103121a49a2006c02b0006119c00580070096010c006855702064cf40168beb0101003601580392cf215240018467001600d4025811f007a0b7c1698a13264a003401dcd8b019d003607d804308ce001c275936717d6003201cc02b08ce00c40058265008600f416f82d30072155cc508f130265) (q (ReplayFast.packedGroup 5 0x14511802c800b000417e80170012000600080590059000600b802500020034002810306fe004cb7181f3001e072c0058027004646c4ab1801b00b60052005c025101e0042002c00d000a004c00c800b004a009c0f991b108a6006a00cc01300b200040078025303e249c425880f2aae0ed404096db017200bc00e8053002b0054275400f814e00a2002c059001a0004018802b002e60c400c959f1246219429a8033006a138c0078005025250b4b5d801f060e09640104035804a00d40054031801a005cc188019006600c201ac6051e7a0e8c0204031806a005c012981f124e212c492885b306200641a68129006100461da96db08a60072006c01700b202041838313002201fc006403586d2005a000c001019100ce00080dc806300041e240238002008a012c001004900660008018805f00045f5402d80022ab2015c001060900a60008c0e804f0004176402180020b9a00fc001057d00760008c1a8037000414d401180022f9a006c001186d002e000824e800b077c000c059000602040018001274a00a2000c00b000200a40268005039e00bca4f803f0411002e00f8029000b000c018400180020294006800300164e940088001007217b402683a705a615140024011801a000c000826500210016002803b0035004601c83a7022a4bac1fa82eb12f60c4c04f400d800600041fa80ea801700040018039001a0044107820d04ca186c1a0835504a601840ea81390bba25ac0ec811100150046000800300720e9a006c001014a000c01c811504ca083c10683a70c360d041aa825300c207542ee806312d63b1c0ec800baa7e0922000c059002e00040fe8011306204c400193a5009a37cc3f1800d00160084275826f25e636f437992ed077a10fc26e815101cd003600b80013062000c00893a5009a099416982df041e09bcc8382710dea00342a2806d0101003616982df0262017c78380f52f96143401a80050ac200f419f4001802200cc00b800106360032000c01105be005c001801104e2096c00e8265041a0b4c2a29325010200045ef806d0092405c3c887c70b6607ec77b800b127e251c189976924090076001801100ce0834509932123e6087c02a401180b2004400b81fd280e000c6f987e3009a577cc8393a504de0834779801d05aa4a3c015804319b2443c07a80e7087d007600b801104de083477992f719b2000c6f987e32bbe641c9d28271003a0bec21f806d01e90076001801700220b8413781a502de06b46f987e32bbe4e940268f070dc65f2c1d984ea802301640018017274a013400e800d004e0b542a2802b00860042013c017003a000c0068265009a) (ReplayFast.packedGroup 0 0x6005c9d280070002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39576 : (runProg 6 (evenMask 217) (s39576,get4 s39576 0) p39576).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H4_R1_H4_R1_H2_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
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
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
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
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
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
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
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
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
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
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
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
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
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
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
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
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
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
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1619 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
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
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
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
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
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
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2470 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2519 := (m.upC 48 0 [52, 32] (by decide))
  have Z2520 := (m.upC 48 0 [52, 16] (by decide))
  have Z2521 := (m.upC 48 0 [56, 32] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2528 := (m.upC 48 1 [49, 32] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2532 := (m.upC 48 1 [50, 32] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [52, 32] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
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
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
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
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2979 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2982 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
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
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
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
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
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
  have Z3191 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [63, 53, 29] (by decide))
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
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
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
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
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
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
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
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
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
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3930 := (m.poolC true [31] [16, 32] 0 1 (by decide))
  have Z3946 := (m.poolC true [41] [16, 32] 0 1 (by decide))
  have Z3950 := (m.poolC true [42] [16, 32] 0 1 (by decide))
  have Z3954 := (m.poolC true [44] [16, 32] 0 1 (by decide))
  have Z3966 := (m.poolC true [59] [16, 32] 0 1 (by decide))
  have Z3970 := (m.poolC true [61] [16, 32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4005 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4161 := (m.poolC true [13, 41] [16] 0 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4273 := (m.poolC true [21, 35] [16] 0 0 (by decide))
  have Z4275 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4285 := (m.poolC true [21, 41] [16] 0 0 (by decide))
  have Z4287 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4303 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4309 := (m.poolC true [21, 61] [16] 0 0 (by decide))
  have Z4311 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4521 := (m.poolC true [31, 38] [16] 0 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4525 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4533 := (m.poolC true [31, 44] [16] 0 0 (by decide))
  have Z4535 := (m.poolC true [31, 44] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4541 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4545 := (m.poolC true [31, 59] [16] 0 0 (by decide))
  have Z4547 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4657 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4659 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4661 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4663 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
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
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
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
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5934 := (m.poolC false [43] [30, 46] 0 1 (by decide))
  have Z5935 := (m.poolC false [43] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5985 := (m.poolC false [3, 29] [30] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5987 := (m.poolC false [3, 29] [46] 0 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6013 := (m.poolC false [3, 45] [30] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6039 := (m.poolC false [5, 18] [46] 0 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6111 := (m.poolC false [9, 20] [46] 0 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6125 := (m.poolC false [9, 29] [30] 0 0 (by decide))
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
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6279 := (m.poolC false [18, 45] [46] 0 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6335 := (m.poolC false [20, 45] [46] 0 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [29, 34] [30] 1 0 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6511 := (m.poolC false [29, 40] [46] 0 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6515 := (m.poolC false [29, 43] [46] 0 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6582 := (m.poolC false [34, 43] [30] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6685 := (m.poolC false [43, 57] [30] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6697 := (m.poolC false [45, 57] [30] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6705 := (m.poolC false [51, 57] [30] 0 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 24, 43] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 24, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [20, 24, 43] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [24, 36, 45] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [24, 40, 43] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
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
  have Z7770 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h4 h12 h20 h44 h76 h82 h84 h88 h90 h94 h102 h104 h106
  have u4 := negOk (f:=f) (i:=4) (fun eq => h4 ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mp eq))
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u18 := (R u82 Z864 82)
  have u24 := (R u88 Z1182 88)
  have u26 := (R u90 Z1288 90)
  have u38 := (R u102 Z1924 102)
  have u40 := (R u104 Z2030 104)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u81 := (R u113 (R u82 (R u65 Z847 65) 82) 113)
  have good : Claims4 f s39576 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R u63 Z3265 63),(R Z6736 u4 4),(R u1 Z4 1)⟩,⟨(R u79 Z792 79),(R Z4344 u106 106),Z7604,(R u79 Z792 79)⟩,⟨Z1885,Z5369,Z1885,Z1885⟩,⟨Z2664,(R Z6008 u4 4),Z2664,Z2664⟩⟩,⟨⟨(R u65 Z226 65),Z3515,(R Z6846 u4 4),(R u65 Z226 65)⟩,⟨(R u88 Z1156 88),(R Z4657 u106 106),Z7744,(R u88 Z1156 88)⟩,⟨Z2087,(R Z5491 u106 106),Z2087,Z2087⟩,⟨(R u63 Z2823 63),Z6130,(R u63 Z2823 63),(R u63 Z2823 63)⟩⟩,⟨⟨(R u1 Z415 1),Z3716,Z6993,(R u1 Z415 1)⟩,⟨(R u20 Z1399 20),Z4838,(R u20 Z1399 20),(R u20 Z1399 20)⟩,⟨Z2318,Z5706,Z2318,Z2318⟩,⟨Z2992,Z6428,Z2992,Z2992⟩⟩,⟨⟨Z677,Z3883,Z7133,Z677⟩,⟨Z1659,Z5134,Z1659,Z1659⟩,⟨Z2503,Z5831,Z2503,Z2503⟩,⟨(R u127 Z3153 127),Z6600,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u127 Z3297 127),(R (R Z6774 u4 4) u44 44),(R u65 Z28 65)⟩,⟨Z960,Z4464,(R Z7641 u94 94),Z960⟩,⟨(R u104 (R u102 Z1953 102) 104),(R Z5399 u106 106),(R u104 (R u102 Z1953 102) 104),(R u104 (R u102 Z1953 102) 104)⟩,⟨Z2700,Z6031,Z2700,Z2700⟩⟩,⟨⟨(R Z273 u38 38),Z3575,(R Z6873 u4 4),(R Z273 u38 38)⟩,⟨(R u88 Z1224 88),Z4708,Z7767,(R u88 Z1224 88)⟩,⟨Z2143,Z5595,Z2143,Z2143⟩,⟨Z2870,Z6159,Z2870,Z2870⟩⟩,⟨⟨(R u12 Z460 12),Z3758,Z7036,(R u12 Z460 12)⟩,⟨Z1452,Z4864,Z1452,Z1452⟩,⟨Z2347,(R Z5732 u106 106),Z2347,Z2347⟩,⟨(R u127 Z3045 127),(R Z6474 u44 44),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z712,Z4012,(R Z7166 u44 44),Z712⟩,⟨(R Z1762 u106 106),Z5154,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u113 Z2532 113),(R Z5850 u106 106),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3195,Z6662,Z3195,Z3195⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),Z3378,(R Z6806 u4 4),(R u82 (R u65 Z71 65) 82)⟩,⟨Z1048,Z4523,Z7684,Z1048⟩,⟨Z1990,Z5431,Z1990,Z1990⟩,⟨(R u113 Z2745 113),Z6063,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u15 Z309 15),Z3619,Z6891,(R u15 Z309 15)⟩,⟨(R u90 Z1264 90),Z4764,Z7814,(R u90 Z1264 90)⟩,⟨(R Z2210 u44 44),(R Z5634 u106 106),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R u104 (R u88 Z2905 88) 104),Z6279,(R u104 (R u88 Z2905 88) 104),(R u104 (R u88 Z2905 88) 104)⟩⟩,⟨⟨(R u15 Z531 15),Z3816,Z7078,(R u15 Z531 15)⟩,⟨Z1504,Z4901,Z1504,Z1504⟩,⟨(R Z2374 u38 38),Z5750,(R Z2374 u38 38),(R Z2374 u38 38)⟩,⟨(R Z3094 u44 44),(R Z6519 u94 94),(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨(R u15 Z737 15),(R Z4161 u106 106),(R Z7418 u44 44),(R u15 Z737 15)⟩,⟨Z1809,Z5179,Z1809,Z1809⟩,⟨(R u113 Z2572 113),Z5870,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨(R Z3225 u94 94),(R Z6687 u44 44),(R Z3225 u94 94),(R Z3225 u94 94)⟩⟩⟩,⟨⟨⟨(R Z189 u76 76),Z3439,(R Z6827 u4 4),(R Z189 u76 76)⟩,⟨Z1086,(R Z4564 u106 106),(R (R Z7726 u44 44) u94 94),Z1086⟩,⟨(R u104 Z2064 104),Z5461,(R u104 Z2064 104),(R u104 Z2064 104)⟩,⟨Z2788,Z6098,Z2788,Z2788⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z3663,Z6967,(R (R Z377 u24 24) u40 40)⟩,⟨(R (R u90 Z1337 90) u94 94),Z4802,Z7850,(R (R u90 Z1337 90) u94 94)⟩,⟨Z2274,Z5662,Z2274,Z2274⟩,⟨(R u113 Z2956 113),Z6328,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u15 Z622 15),Z3860,(R Z7113 u44 44),(R u15 Z622 15)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5089,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z5779,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3117,Z6556,Z3117,Z3117⟩⟩,⟨⟨(R u79 Z755 79),(R Z4285 u106 106),(R Z7482 u44 44),(R u79 Z755 79)⟩,⟨(R u104 Z1851 104),Z5341,(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨(R u113 Z2632 113),(R Z5978 u4 4),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨(R u127 Z3248 127),(R Z6716 u4 4),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),(R u63 Z3269 63),(R Z6740 u4 4),(R u1 Z8 1)⟩,⟨(R u49 (R u1 Z830 1) 49),Z4360,(R Z7623 u44 44),(R u49 (R u1 Z830 1) 49)⟩,⟨(R Z1894 u38 38),(R Z5375 u106 106),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨Z2668,(R Z6013 u4 4),Z2668,Z2668⟩⟩,⟨⟨(R u65 Z238 65),Z3524,(R (R Z6851 u4 4) u44 44),(R u65 Z238 65)⟩,⟨(R u88 Z1162 88),(R Z4663 u106 106),(R Z7754 u44 44),(R u88 Z1162 88)⟩,⟨Z2105,Z5496,Z2105,Z2105⟩,⟨(R u127 Z2834 127),Z6136,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u1 Z426 1),Z3724,Z6999,(R u1 Z426 1)⟩,⟨(R u20 Z1403 20),Z4847,(R u20 Z1403 20),(R u20 Z1403 20)⟩,⟨Z2327,Z5711,Z2327,Z2327⟩,⟨(R u90 Z3004 90),Z6436,(R u90 Z3004 90),(R u90 Z3004 90)⟩⟩,⟨⟨Z689,(R Z3946 u106 106),Z7137,Z689⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5138,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2514 49),Z5835,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u127 Z3164 127),(R Z6611 u44 44),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩⟩,⟨⟨⟨Z35,Z3317,(R Z6778 u4 4),Z35⟩,⟨(R (R Z965 u81 81) u84 84),Z4484,Z7648,(R (R Z965 u81 81) u84 84)⟩,⟨(R u102 Z1960 102),Z5404,(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨(R u49 Z2712 49),Z6040,(R u49 Z2712 49),(R u49 Z2712 49)⟩⟩,⟨⟨Z287,Z3591,(R (R Z6877 u4 4) u44 44),Z287⟩,⟨(R u88 (R Z1231 u84 84) 88),Z4724,Z7783,(R u88 (R Z1231 u84 84) 88)⟩,⟨Z2153,(R Z5601 u106 106),Z2153,Z2153⟩,⟨(R (R Z2884 u24 24) u40 40),Z6168,(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩⟩,⟨⟨(R u12 Z472 12),Z3762,Z7058,(R u12 Z472 12)⟩,⟨Z1470,Z4879,Z1470,Z1470⟩,⟨Z2352,(R Z5736 u106 106),Z2352,Z2352⟩,⟨(R u127 Z3056 127),Z6488,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R Z720 u94 94),Z4032,Z7331,(R Z720 u94 94)⟩,⟨Z1782,Z5166,Z1782,Z1782⟩,⟨(R u113 (R Z2540 u81 81) 113),Z5856,(R u113 (R Z2540 u81 81) 113),(R u113 (R Z2540 u81 81) 113)⟩,⟨Z3199,Z6668,Z3199,Z3199⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3394,(R Z6812 u4 4),(R u1 Z104 1)⟩,⟨Z1057,Z4532,(R Z7689 u94 94),Z1057⟩,⟨(R u104 Z2004 104),Z5440,(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨Z2762,Z6078,Z2762,Z2762⟩⟩,⟨⟨(R u79 Z328 79),Z3635,Z6898,(R u79 Z328 79)⟩,⟨Z1277,Z4786,(R Z7834 u44 44),Z1277⟩,⟨Z2217,Z5644,Z2217,Z2217⟩,⟨(R u49 Z2921 49),Z6288,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u79 Z556 79),Z3826,Z7097,(R u79 Z556 79)⟩,⟨Z1514,Z5075,Z1514,Z1514⟩,⟨(R u102 Z2382 102),Z5763,(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨Z3099,(R Z6528 u94 94),Z3099,Z3099⟩⟩,⟨⟨(R u79 Z743 79),Z4172,(R Z7429 u44 44),(R u79 Z743 79)⟩,⟨Z1814,Z5186,Z1814,Z1814⟩,⟨(R u113 (R u82 Z2577 82) 113),Z5890,(R u113 (R u82 Z2577 82) 113),(R u113 (R u82 Z2577 82) 113)⟩,⟨(R Z3229 u94 94),Z6695,(R Z3229 u94 94),(R Z3229 u94 94)⟩⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u84 84),Z3456,(R (R Z6831 u4 4) u94 94),(R (R Z193 u76 76) u84 84)⟩,⟨(R u88 Z1106 88),Z4580,(R Z7730 u94 94),(R u88 Z1106 88)⟩,⟨(R u104 (R u102 Z2068 102) 104),(R Z5466 u106 106),(R u104 (R u102 Z2068 102) 104),(R u104 (R u102 Z2068 102) 104)⟩,⟨Z2794,Z6108,Z2794,Z2794⟩⟩,⟨⟨(R u104 (R u88 Z389 88) 104),Z3670,(R Z6971 u94 94),(R u104 (R u88 Z389 88) 104)⟩,⟨Z1366,Z4807,Z1366,Z1366⟩,⟨(R (R Z2290 u76 76) u106 106),Z5670,(R (R Z2290 u76 76) u106 106),(R (R Z2290 u76 76) u106 106)⟩,⟨Z2966,Z6335,Z2966,Z2966⟩⟩,⟨⟨(R u79 Z645 79),Z3866,Z7117,(R u79 Z645 79)⟩,⟨Z1606,(R Z5095 u106 106),Z1606,Z1606⟩,⟨(R u127 (R u79 Z2447 79) 127),Z5784,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3121,Z6563,Z3121,Z3121⟩⟩,⟨⟨(R u15 Z760 15),Z4296,Z7577,(R u15 Z760 15)⟩,⟨(R u104 Z1855 104),Z5349,(R u104 Z1855 104),(R u104 Z1855 104)⟩,⟨(R u113 Z2636 113),(R (R Z5986 u4 4) u94 94),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨(R u127 Z3252 127),(R Z6721 u4 4),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R u63 Z3273 63),(R Z6745 u4 4),(R u1 Z18 1)⟩,⟨(R (R u82 (R Z913 u81 81) 82) u84 84),Z4428,Z7629,(R (R u82 (R Z913 u81 81) 82) u84 84)⟩,⟨(R u102 Z1900 102),Z5381,(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨Z2687,(R Z6019 u4 4),Z2687,Z2687⟩⟩,⟨⟨Z249,Z3539,(R Z6857 u4 4),Z249⟩,⟨(R u88 Z1210 88),Z4676,(R Z7759 u44 44),(R u88 Z1210 88)⟩,⟨Z2122,Z5505,Z2122,Z2122⟩,⟨(R u127 Z2846 127),Z6147,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u65 Z441 65),Z3738,(R Z7027 u44 44),(R u65 Z441 65)⟩,⟨(R u12 Z1413 12),(R Z4852 u106 106),(R u12 Z1413 12),(R u12 Z1413 12)⟩,⟨Z2338,Z5715,Z2338,Z2338⟩,⟨Z3018,Z6448,Z3018,Z3018⟩⟩,⟨⟨Z693,Z3970,Z7149,Z693⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5143,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2521 49),(R Z5842 u106 106),(R u49 Z2521 49),(R u49 Z2521 49)⟩,⟨Z3177,Z6619,Z3177,Z3177⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3322,(R Z6783 u4 4),(R u65 Z62 65)⟩,⟨(R u20 Z979 20),Z4500,(R Z7673 u44 44),(R u20 Z979 20)⟩,⟨(R u104 (R u102 Z1964 102) 104),Z5410,(R u104 (R u102 Z1964 102) 104),(R u104 (R u102 Z1964 102) 104)⟩,⟨(R u113 Z2727 113),Z6050,(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨(R u102 Z291 102),Z3598,(R Z6881 u4 4),(R u102 Z291 102)⟩,⟨Z1235,Z4753,(R Z7790 u44 44),Z1235⟩,⟨(R Z2157 u44 44),Z5607,(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨(R u104 Z2891 104),Z6246,(R u104 Z2891 104),(R u104 Z2891 104)⟩⟩,⟨⟨(R u90 Z502 90),Z3769,Z7067,(R u90 Z502 90)⟩,⟨Z1491,(R Z4886 u106 106),Z1491,Z1491⟩,⟨Z2360,Z5742,Z2360,Z2360⟩,⟨(R u127 Z3063 127),(R Z6496 u94 94),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u15 Z726 15),Z4048,(R Z7365 u44 44),(R u15 Z726 15)⟩,⟨Z1788,Z5170,Z1788,Z1788⟩,⟨(R u49 Z2544 49),Z5860,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3203,(R Z6676 u44 44),Z3203,Z3203⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3412,(R (R Z6818 u4 4) u94 94),(R u65 Z118 65)⟩,⟨(R Z1070 u81 81),Z4540,(R Z7695 u94 94),(R Z1070 u81 81)⟩,⟨Z2029,(R Z5447 u106 106),Z2029,Z2029⟩,⟨Z2775,(R Z6083 u44 44),Z2775,Z2775⟩⟩,⟨⟨(R u79 Z340 79),Z3642,Z6936,(R u79 Z340 79)⟩,⟨(R u90 Z1318 90),Z4791,Z7841,(R u90 Z1318 90)⟩,⟨Z2224,Z5650,Z2224,Z2224⟩,⟨(R u49 Z2932 49),Z6302,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u12 (R Z586 u4 4) 12),Z3831,Z7103,(R u12 (R Z586 u4 4) 12)⟩,⟨(R Z1521 u26 26),Z5080,(R Z1521 u26 26),(R Z1521 u26 26)⟩,⟨(R u102 Z2389 102),(R Z5769 u106 106),(R u102 Z2389 102),(R u102 Z2389 102)⟩,⟨Z3107,Z6539,Z3107,Z3107⟩⟩,⟨⟨(R u79 Z747 79),Z4188,(R Z7443 u94 94),(R u79 Z747 79)⟩,⟨Z1821,Z5190,Z1821,Z1821⟩,⟨(R u49 Z2598 49),(R Z5954 u4 4),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨(R u63 Z3235 63),Z6702,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3463,(R (R Z6836 u4 4) u94 94),(R u1 Z200 1)⟩,⟨(R u88 (R u82 Z1115 82) 88),Z4628,Z7735,(R u88 (R u82 Z1115 82) 88)⟩,⟨(R u104 (R u102 Z2072 102) 104),(R Z5481 u106 106),(R u104 (R u102 Z2072 102) 104),(R u104 (R u102 Z2072 102) 104)⟩,⟨(R u102 Z2799 102),Z6118,(R u102 Z2799 102),(R u102 Z2799 102)⟩⟩,⟨⟨(R u104 (R u88 Z395 88) 104),Z3686,(R Z6982 u94 94),(R u104 (R u88 Z395 88) 104)⟩,⟨Z1382,Z4811,Z1382,Z1382⟩,⟨(R (R Z2294 u76 76) u106 106),(R Z5690 u106 106),(R (R Z2294 u76 76) u106 106),(R (R Z2294 u76 76) u106 106)⟩,⟨Z2979,Z6346,Z2979,Z2979⟩⟩,⟨⟨(R u79 Z656 79),Z3875,(R Z7124 u94 94),(R u79 Z656 79)⟩,⟨(R Z1628 u24 24),Z5116,(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R (R Z2476 u40 40) u44 44),Z5788,(R (R Z2476 u40 40) u44 44),(R (R Z2476 u40 40) u44 44)⟩,⟨(R u63 Z3125 63),Z6571,(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u15 (R u12 Z764 12) 15),Z4309,(R Z7586 u94 94),(R u15 (R u12 Z764 12) 15)⟩,⟨Z1859,Z5353,Z1859,Z1859⟩,⟨Z2653,(R Z5991 u4 4),Z2653,Z2653⟩,⟨(R u127 Z3256 127),(R (R Z6726 u4 4) u44 44),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u127 Z3293 127),(R Z6767 u4 4),(R u65 Z23 65)⟩,⟨(R u20 Z926 20),Z4448,(R Z7635 u94 94),(R u20 Z926 20)⟩,⟨(R u102 Z1907 102),Z5394,(R u102 Z1907 102),(R u102 Z1907 102)⟩,⟨(R Z2696 u84 84),(R Z6024 u4 4),(R Z2696 u84 84),(R Z2696 u84 84)⟩⟩,⟨⟨Z261,Z3557,(R (R Z6869 u4 4) u44 44),Z261⟩,⟨(R u88 Z1217 88),Z4692,Z7763,(R u88 Z1217 88)⟩,⟨(R Z2134 u106 106),Z5587,(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u127 Z2852 127),(R Z6152 u44 44),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u65 Z450 65),Z3745,Z7031,(R u65 Z450 65)⟩,⟨Z1427,Z4856,Z1427,Z1427⟩,⟨Z2342,Z5728,Z2342,Z2342⟩,⟨(R u63 Z3025 63),Z6456,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z704,Z4000,Z7162,Z704⟩,⟨(R Z1735 u38 38),Z5147,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u113 Z2527 113),(R Z5846 u106 106),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3188,(R Z6654 u44 44),Z3188,Z3188⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3326,(R Z6789 u4 4),(R u65 Z66 65)⟩,⟨Z1025,Z4513,(R Z7679 u44 44),Z1025⟩,⟨(R u102 Z1968 102),Z5414,(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨(R u113 Z2738 113),(R Z6058 u94 94),(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨Z300,Z3615,Z6886,Z300⟩,⟨(R Z1257 u26 26),Z4758,Z7804,(R Z1257 u26 26)⟩,⟨Z2189,Z5615,Z2189,Z2189⟩,⟨(R u88 Z2898 88),Z6260,(R u88 Z2898 88),(R u88 Z2898 88)⟩⟩,⟨⟨(R u15 (R u12 Z517 12) 15),Z3794,Z7072,(R u15 (R u12 Z517 12) 15)⟩,⟨(R Z1496 u94 94),Z4894,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R Z2369 u38 38),Z5746,(R Z2369 u38 38),(R Z2369 u38 38)⟩,⟨Z3080,(R Z6511 u94 94),Z3080,Z3080⟩⟩,⟨⟨(R u15 Z731 15),Z4144,(R Z7391 u44 44),(R u15 Z731 15)⟩,⟨Z1797,(R Z5174 u106 106),Z1797,Z1797⟩,⟨(R u113 Z2568 113),Z5866,(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3215,(R Z6683 u44 44),Z3215,Z3215⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3432,(R Z6823 u4 4),(R u65 Z129 65)⟩,⟨(R Z1075 u81 81),Z4547,(R Z7722 u94 94),(R Z1075 u81 81)⟩,⟨(R u104 (R u102 Z2060 102) 104),(R Z5457 u106 106),(R u104 (R u102 Z2060 102) 104),(R u104 (R u102 Z2060 102) 104)⟩,⟨(R Z2779 u38 38),Z6090,(R Z2779 u38 38),(R Z2779 u38 38)⟩⟩,⟨⟨Z349,Z3654,(R Z6960 u94 94),Z349⟩,⟨(R u90 (R u82 Z1328 82) 90),Z4796,(R Z7846 u44 44),(R u90 (R u82 Z1328 82) 90)⟩,⟨Z2238,Z5655,Z2238,Z2238⟩,⟨(R u113 Z2947 113),Z6311,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R (R u12 (R Z590 u4 4) 12) u44 44),Z3847,Z7108,(R (R u12 (R Z590 u4 4) 12) u44 44)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5084,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨Z2401,(R Z5773 u106 106),Z2401,Z2401⟩,⟨Z3113,Z6548,Z3113,Z3113⟩⟩,⟨⟨(R u79 Z751 79),Z4273,Z7451,(R u79 Z751 79)⟩,⟨Z1847,Z5319,Z1847,Z1847⟩,⟨(R u113 Z2621 113),(R Z5959 u4 4),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨(R u63 Z3239 63),Z6710,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩⟩,⟨⟨⟨(R u1 Z212 1),Z3508,(R Z6842 u4 4),(R u1 Z212 1)⟩,⟨Z1142,Z4644,Z7739,Z1142⟩,⟨(R u104 Z2076 104),Z5487,(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨(R u63 Z2811 63),(R Z6125 u94 94),(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨Z406,Z3703,(R Z6989 u94 94),Z406⟩,⟨Z1390,(R Z4831 u106 106),Z1390,Z1390⟩,⟨Z2312,Z5701,Z2312,Z2312⟩,⟨(R Z2988 u26 26),(R Z6408 u94 94),(R Z2988 u26 26),(R Z2988 u26 26)⟩⟩,⟨⟨(R u79 Z660 79),Z3879,Z7128,(R u79 Z660 79)⟩,⟨(R u88 Z1649 88),Z5126,(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨(R u104 Z2491 104),(R Z5821 u106 106),(R u104 Z2491 104),(R u104 Z2491 104)⟩,⟨(R u63 Z3139 63),Z6587,(R u63 Z3139 63),(R u63 Z3139 63)⟩⟩,⟨⟨(R u15 Z768 15),Z4324,Z7593,(R u15 Z768 15)⟩,⟨(R u104 Z1863 104),Z5361,(R u104 Z1863 104),(R u104 Z1863 104)⟩,⟨Z2658,(R Z5999 u4 4),Z2658,Z2658⟩,⟨(R u127 Z3260 127),(R Z6730 u4 4),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R u63 Z3266 63),(R (R Z6737 u4 4) u94 94),(R u1 Z5 1)⟩,⟨(R u79 Z794 79),Z4348,Z7608,(R u79 Z794 79)⟩,⟨Z1886,Z5370,Z1886,Z1886⟩,⟨(R u20 Z2665 20),(R (R Z6010 u4 4) u44 44),(R u20 Z2665 20),(R u20 Z2665 20)⟩⟩,⟨⟨(R u65 Z227 65),Z3517,(R Z6847 u4 4),(R u65 Z227 65)⟩,⟨(R u88 Z1158 88),(R Z4659 u106 106),Z7745,(R u88 Z1158 88)⟩,⟨Z2089,(R Z5492 u106 106),Z2089,Z2089⟩,⟨(R u63 Z2824 63),Z6131,(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨(R u1 Z420 1),Z3718,Z6995,(R u1 Z420 1)⟩,⟨(R u12 Z1400 12),Z4839,(R u12 Z1400 12),(R u12 Z1400 12)⟩,⟨Z2319,Z5707,Z2319,Z2319⟩,⟨(R u90 Z2995 90),(R Z6430 u44 44),(R u90 Z2995 90),(R u90 Z2995 90)⟩⟩,⟨⟨Z682,Z3885,Z7134,Z682⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5135,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2509 49),Z5832,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 Z3154 127),Z6607,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u127 Z3298 127),(R Z6775 u4 4),(R u65 Z30 65)⟩,⟨Z961,Z4468,(R Z7642 u94 94),Z961⟩,⟨(R u104 (R u102 Z1954 102) 104),(R Z5400 u106 106),(R u104 (R u102 Z1954 102) 104),(R u104 (R u102 Z1954 102) 104)⟩,⟨(R u49 Z2701 49),Z6032,(R u49 Z2701 49),(R u49 Z2701 49)⟩⟩,⟨⟨Z281,Z3578,(R (R Z6874 u4 4) u44 44),Z281⟩,⟨(R u88 Z1228 88),Z4712,Z7768,(R u88 Z1228 88)⟩,⟨Z2144,Z5597,Z2144,Z2144⟩,⟨(R Z2880 u40 40),Z6162,(R Z2880 u40 40),(R Z2880 u40 40)⟩⟩,⟨⟨(R u12 Z463 12),Z3759,Z7053,(R u12 Z463 12)⟩,⟨Z1454,Z4865,Z1454,Z1454⟩,⟨Z2348,(R Z5733 u106 106),Z2348,Z2348⟩,⟨(R u127 Z3049 127),(R Z6476 u44 44),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z715,Z4020,Z7167,Z715⟩,⟨Z1765,Z5155,Z1765,Z1765⟩,⟨(R u113 Z2534 113),(R Z5851 u106 106),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3196,Z6663,Z3196,Z3196⟩⟩⟩,⟨⟨⟨Z88,Z3380,(R (R Z6807 u4 4) u94 94),Z88⟩,⟨Z1051,Z4524,Z7685,Z1051⟩,⟨(R Z1999 u40 40),Z5432,(R Z1999 u40 40),(R Z1999 u40 40)⟩,⟨Z2750,Z6064,Z2750,Z2750⟩⟩,⟨⟨(R u15 Z315 15),Z3620,Z6893,(R u15 Z315 15)⟩,⟨(R u90 Z1265 90),Z4765,Z7816,(R u90 Z1265 90)⟩,⟨(R Z2211 u44 44),(R Z5635 u106 106),(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨Z2912,Z6280,Z2912,Z2912⟩⟩,⟨⟨(R u79 Z550 79),Z3817,Z7079,(R u79 Z550 79)⟩,⟨Z1508,Z4902,Z1508,Z1508⟩,⟨(R u102 Z2376 102),Z5751,(R u102 Z2376 102),(R u102 Z2376 102)⟩,⟨(R Z3095 u44 44),(R Z6520 u94 94),(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨(R u15 Z739 15),(R Z4163 u106 106),Z7422,(R u15 Z739 15)⟩,⟨Z1811,Z5183,Z1811,Z1811⟩,⟨(R u113 (R u82 Z2574 82) 113),Z5871,(R u113 (R u82 Z2574 82) 113),(R u113 (R u82 Z2574 82) 113)⟩,⟨(R Z3226 u94 94),(R Z6688 u44 44),(R Z3226 u94 94),(R Z3226 u94 94)⟩⟩⟩,⟨⟨⟨(R Z190 u84 84),Z3451,(R Z6828 u4 4),(R Z190 u84 84)⟩,⟨Z1096,Z4568,(R Z7727 u94 94),Z1096⟩,⟨(R u104 Z2065 104),Z5462,(R u104 Z2065 104),(R u104 Z2065 104)⟩,⟨Z2790,Z6100,Z2790,Z2790⟩⟩,⟨⟨(R (R (R Z378 u4 4) u24 24) u40 40),Z3665,Z6968,(R (R (R Z378 u4 4) u24 24) u40 40)⟩,⟨Z1341,Z4803,Z7851,Z1341⟩,⟨Z2276,Z5664,Z2276,Z2276⟩,⟨(R u113 Z2958 113),(R Z6330 u44 44),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u15 Z630 15),Z3861,Z7114,(R u15 Z630 15)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5090,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u127 (R u79 Z2437 79) 127),Z5780,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3118,Z6558,Z3118,Z3118⟩⟩,⟨⟨(R u79 Z757 79),(R Z4287 u106 106),Z7485,(R u79 Z757 79)⟩,⟨Z1852,Z5342,Z1852,Z1852⟩,⟨(R u113 Z2633 113),(R Z5982 u4 4),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨(R u127 Z3249 127),(R Z6718 u4 4),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u63 Z3270 63),(R Z6742 u4 4),(R u1 Z9 1)⟩,⟨(R u49 (R u1 Z831 1) 49),Z4364,(R Z7626 u44 44),(R u49 (R u1 Z831 1) 49)⟩,⟨(R Z1896 u38 38),Z5378,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨Z2678,(R Z6015 u4 4),Z2678,Z2678⟩⟩,⟨⟨(R u65 Z239 65),Z3525,(R Z6852 u4 4),(R u65 Z239 65)⟩,⟨(R u88 Z1165 88),(R Z4664 u106 106),Z7755,(R u88 Z1165 88)⟩,⟨Z2107,Z5501,Z2107,Z2107⟩,⟨(R u127 Z2837 127),Z6139,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u65 Z434 65),Z3733,Z7000,(R u65 Z434 65)⟩,⟨(R u12 Z1404 12),Z4848,(R u12 Z1404 12),(R u12 Z1404 12)⟩,⟨Z2328,Z5712,Z2328,Z2328⟩,⟨(R u90 Z3006 90),Z6438,(R u90 Z3006 90),(R u90 Z3006 90)⟩⟩,⟨⟨Z690,Z3950,Z7141,Z690⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5140,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2518 49),(R Z5838 u106 106),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u127 Z3165 127),(R Z6612 u44 44),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3318,(R Z6780 u4 4),(R u1 Z40 1)⟩,⟨(R (R Z966 u81 81) u84 84),(R Z4488 u106 106),Z7651,(R (R Z966 u81 81) u84 84)⟩,⟨(R u104 (R u102 Z1961 102) 104),Z5405,(R u104 (R u102 Z1961 102) 104),(R u104 (R u102 Z1961 102) 104)⟩,⟨(R u49 Z2713 49),Z6042,(R u49 Z2713 49),(R u49 Z2713 49)⟩⟩,⟨⟨(R u102 Z288 102),Z3593,(R Z6878 u4 4),(R u102 Z288 102)⟩,⟨(R u88 Z1232 88),Z4728,Z7784,(R u88 Z1232 88)⟩,⟨Z2154,Z5604,Z2154,Z2154⟩,⟨(R (R Z2885 u24 24) u40 40),Z6234,(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩⟩,⟨⟨(R u12 Z474 12),Z3763,Z7062,(R u12 Z474 12)⟩,⟨Z1471,(R Z4883 u106 106),Z1471,Z1471⟩,⟨Z2354,(R Z5737 u106 106),Z2354,Z2354⟩,⟨(R u127 Z3057 127),Z6492,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R Z721 u94 94),Z4036,Z7356,(R Z721 u94 94)⟩,⟨Z1783,Z5167,Z1783,Z1783⟩,⟨Z2541,Z5857,Z2541,Z2541⟩,⟨Z3200,Z6672,Z3200,Z3200⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3395,(R Z6815 u4 4),(R u65 Z115 65)⟩,⟨Z1058,Z4533,(R (R Z7692 u44 44) u94 94),Z1058⟩,⟨(R u104 Z2009 104),Z5442,(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨Z2764,Z6079,Z2764,Z2764⟩⟩,⟨⟨(R u79 Z331 79),Z3637,Z6900,(R u79 Z331 79)⟩,⟨(R Z1287 u81 81),Z4787,(R Z7836 u44 44),(R Z1287 u81 81)⟩,⟨Z2218,Z5647,Z2218,Z2218⟩,⟨(R u49 Z2927 49),Z6290,(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R u79 Z557 79),Z3828,Z7099,(R u79 Z557 79)⟩,⟨Z1515,Z5076,Z1515,Z1515⟩,⟨(R u102 Z2383 102),Z5764,(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨Z3100,(R Z6532 u94 94),Z3100,Z3100⟩⟩,⟨⟨(R u79 Z744 79),Z4176,Z7432,(R u79 Z744 79)⟩,⟨Z1815,Z5187,Z1815,Z1815⟩,⟨Z2594,Z5915,Z2594,Z2594⟩,⟨(R u63 Z3232 63),Z6696,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩⟩,⟨⟨⟨Z194,Z3458,(R (R Z6833 u4 4) u94 94),Z194⟩,⟨(R u82 Z1108 82),Z4584,(R Z7731 u94 94),(R u82 Z1108 82)⟩,⟨(R u104 (R u102 Z2069 102) 104),Z5469,(R u104 (R u102 Z2069 102) 104),(R u104 (R u102 Z2069 102) 104)⟩,⟨(R u102 Z2795 102),Z6110,(R u102 Z2795 102),(R u102 Z2795 102)⟩⟩,⟨⟨Z390,Z3680,(R Z6977 u44 44),Z390⟩,⟨Z1376,Z4808,Z1376,Z1376⟩,⟨(R (R Z2291 u76 76) u106 106),Z5671,(R (R Z2291 u76 76) u106 106),(R (R Z2291 u76 76) u106 106)⟩,⟨Z2971,Z6336,Z2971,Z2971⟩⟩,⟨⟨(R u79 Z646 79),Z3868,(R Z7118 u94 94),(R u79 Z646 79)⟩,⟨Z1618,Z5100,Z1618,Z1618⟩,⟨Z2454,Z5785,Z2454,Z2454⟩,⟨Z3122,Z6564,Z3122,Z3122⟩⟩,⟨⟨(R u15 Z761 15),Z4300,(R Z7578 u94 94),(R u15 Z761 15)⟩,⟨(R u104 Z1856 104),Z5350,(R u104 Z1856 104),(R u104 Z1856 104)⟩,⟨Z2645,(R (R Z5987 u4 4) u94 94),Z2645,Z2645⟩,⟨(R u127 Z3253 127),(R Z6722 u4 4),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u63 Z3274 63),(R Z6746 u4 4),(R u65 Z19 65)⟩,⟨Z917,Z4432,Z7631,Z917⟩,⟨(R u102 Z1901 102),(R Z5390 u106 106),(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨Z2690,(R Z6020 u4 4),Z2690,Z2690⟩⟩,⟨⟨Z255,Z3540,(R (R Z6858 u4 4) u44 44),Z255⟩,⟨(R u88 Z1211 88),Z4680,(R Z7760 u44 44),(R u88 Z1211 88)⟩,⟨(R Z2130 u106 106),Z5506,(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u127 Z2847 127),Z6148,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u65 Z446 65),Z3739,(R Z7028 u44 44),(R u65 Z446 65)⟩,⟨(R u20 (R u12 Z1414 12) 20),Z4853,(R u20 (R u12 Z1414 12) 20),(R u20 (R u12 Z1414 12) 20)⟩,⟨Z2339,Z5716,Z2339,Z2339⟩,⟨(R u63 Z3019 63),(R Z6450 u94 94),(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨Z694,Z3980,(R Z7158 u44 44),Z694⟩,⟨Z1712,Z5144,Z1712,Z1712⟩,⟨(R u49 Z2524 49),(R Z5843 u106 106),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3182,Z6623,Z3182,Z3182⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3323,(R Z6784 u4 4),(R u65 Z63 65)⟩,⟨(R (R u20 (R Z995 u4 4) 20) u24 24),Z4504,Z7674,(R (R u20 (R Z995 u4 4) 20) u24 24)⟩,⟨(R u104 (R u102 Z1965 102) 104),Z5411,(R u104 (R u102 Z1965 102) 104),(R u104 (R u102 Z1965 102) 104)⟩,⟨(R u113 Z2731 113),Z6052,(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨(R u102 Z292 102),Z3604,(R Z6882 u4 4),(R u102 Z292 102)⟩,⟨Z1248,Z4755,Z7791,Z1248⟩,⟨(R Z2158 u44 44),Z5611,(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨(R u88 Z2892 88),(R Z6250 u94 94),(R u88 Z2892 88),(R u88 Z2892 88)⟩⟩,⟨⟨(R (R Z507 u76 76) u106 106),Z3771,Z7069,(R (R Z507 u76 76) u106 106)⟩,⟨Z1493,(R Z4887 u106 106),Z1493,Z1493⟩,⟨Z2361,Z5743,Z2361,Z2361⟩,⟨Z3068,(R Z6498 u94 94),Z3068,Z3068⟩⟩,⟨⟨(R u15 Z727 15),Z4128,Z7387,(R u15 Z727 15)⟩,⟨Z1789,Z5171,Z1789,Z1789⟩,⟨(R u49 Z2546 49),Z5863,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3208,(R Z6678 u44 44),Z3208,Z3208⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3417,(R Z6819 u4 4),(R u65 Z126 65)⟩,⟨(R Z1071 u81 81),Z4541,(R Z7696 u94 94),(R Z1071 u81 81)⟩,⟨(R u104 (R u102 Z2057 102) 104),Z5453,(R u104 (R u102 Z2057 102) 104),(R u104 (R u102 Z2057 102) 104)⟩,⟨(R Z2776 u38 38),(R Z6084 u44 44),(R Z2776 u38 38),(R Z2776 u38 38)⟩⟩,⟨⟨(R u79 Z341 79),Z3644,(R Z6941 u44 44),(R u79 Z341 79)⟩,⟨(R u90 (R u82 Z1322 82) 90),(R Z4792 u106 106),(R Z7843 u44 44),(R u90 (R u82 Z1322 82) 90)⟩,⟨Z2229,Z5651,Z2229,Z2229⟩,⟨(R u113 Z2940 113),Z6304,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R (R u12 (R Z587 u4 4) 12) u44 44),Z3832,Z7104,(R (R u12 (R Z587 u4 4) 12) u44 44)⟩,⟨(R Z1523 u26 26),(R Z5081 u106 106),(R Z1523 u26 26),(R Z1523 u26 26)⟩,⟨Z2390,(R Z5770 u106 106),Z2390,Z2390⟩,⟨Z3108,Z6540,Z3108,Z3108⟩⟩,⟨⟨(R u79 Z748 79),Z4256,Z7445,(R u79 Z748 79)⟩,⟨(R (R (R Z1840 u4 4) u40 40) u44 44),Z5191,(R (R (R Z1840 u4 4) u40 40) u44 44),(R (R (R Z1840 u4 4) u40 40) u44 44)⟩,⟨(R u49 Z2607 49),(R Z5955 u4 4),(R u49 Z2607 49),(R u49 Z2607 49)⟩,⟨(R u63 Z3236 63),Z6703,(R u63 Z3236 63),(R u63 Z3236 63)⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3464,(R (R Z6837 u4 4) u94 94),(R u1 Z201 1)⟩,⟨(R u82 Z1121 82),Z4632,(R Z7736 u44 44),(R u82 Z1121 82)⟩,⟨(R u104 Z2073 104),Z5484,(R u104 Z2073 104),(R u104 Z2073 104)⟩,⟨Z2801,Z6119,Z2801,Z2801⟩⟩,⟨⟨(R u104 Z397 104),Z3688,(R Z6984 u94 94),(R u104 Z397 104)⟩,⟨Z1387,Z4812,Z1387,Z1387⟩,⟨Z2295,(R Z5692 u106 106),Z2295,Z2295⟩,⟨Z2982,Z6348,Z2982,Z2982⟩⟩,⟨⟨(R u79 Z657 79),Z3876,(R Z7125 u94 94),(R u79 Z657 79)⟩,⟨Z1629,(R Z5120 u106 106),Z1629,Z1629⟩,⟨(R Z2477 u44 44),(R Z5818 u106 106),(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨(R u63 Z3127 63),Z6579,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u15 (R u12 Z765 12) 15),Z4311,(R Z7587 u94 94),(R u15 (R u12 Z765 12) 15)⟩,⟨Z1860,(R Z5356 u106 106),Z1860,Z1860⟩,⟨(R u20 Z2654 20),(R Z5992 u4 4),(R u20 Z2654 20),(R u20 Z2654 20)⟩,⟨(R u127 Z3257 127),(R Z6727 u4 4),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u127 Z3294 127),(R (R Z6768 u4 4) u94 94),(R u65 Z24 65)⟩,⟨Z935,Z4452,(R Z7637 u94 94),Z935⟩,⟨Z1923,Z5395,Z1923,Z1923⟩,⟨(R Z2697 u84 84),(R Z6026 u4 4),(R Z2697 u84 84),(R Z2697 u84 84)⟩⟩,⟨⟨(R Z270 u38 38),Z3559,(R Z6870 u4 4),(R Z270 u38 38)⟩,⟨(R u88 Z1218 88),Z4696,Z7764,(R u88 Z1218 88)⟩,⟨Z2135,Z5588,Z2135,Z2135⟩,⟨Z2855,Z6155,Z2855,Z2855⟩⟩,⟨⟨(R u65 Z452 65),Z3746,Z7032,(R u65 Z452 65)⟩,⟨(R u90 Z1433 90),Z4857,(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨Z2343,Z5729,Z2343,Z2343⟩,⟨(R u63 Z3030 63),Z6464,(R u63 Z3030 63),(R u63 Z3030 63)⟩⟩,⟨⟨Z706,Z4005,(R Z7163 u44 44),Z706⟩,⟨Z1736,Z5149,Z1736,Z1736⟩,⟨(R u113 Z2528 113),(R Z5847 u106 106),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3191,(R Z6656 u44 44),Z3191,Z3191⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),Z3327,(R Z6790 u4 4),(R u82 (R u65 Z67 65) 82)⟩,⟨Z1038,Z4515,(R Z7680 u44 44),Z1038⟩,⟨(R u102 Z1975 102),Z5415,(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨(R u113 Z2739 113),(R Z6059 u94 94),(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u15 Z302 15),Z3616,Z6888,(R u15 Z302 15)⟩,⟨(R Z1259 u26 26),(R Z4761 u106 106),(R Z7808 u44 44),(R Z1259 u26 26)⟩,⟨Z2203,Z5616,Z2203,Z2203⟩,⟨(R u104 (R u88 Z2901 88) 104),Z6264,(R u104 (R u88 Z2901 88) 104),(R u104 (R u88 Z2901 88) 104)⟩⟩,⟨⟨(R u15 (R u12 Z518 12) 15),Z3810,Z7073,(R u15 (R u12 Z518 12) 15)⟩,⟨(R Z1497 u94 94),Z4897,(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R Z2370 u38 38),Z5747,(R Z2370 u38 38),(R Z2370 u38 38)⟩,⟨Z3082,(R Z6512 u94 94),Z3082,Z3082⟩⟩,⟨⟨(R u15 Z732 15),Z4148,Z7394,(R u15 Z732 15)⟩,⟨Z1799,(R Z5175 u106 106),Z1799,Z1799⟩,⟨(R u113 Z2569 113),Z5867,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3217,(R Z6684 u44 44),Z3217,Z3217⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3434,(R (R Z6824 u4 4) u44 44),(R u65 Z130 65)⟩,⟨Z1076,Z4548,(R (R Z7723 u44 44) u94 94),Z1076⟩,⟨(R u104 Z2061 104),Z5458,(R u104 Z2061 104),(R u104 Z2061 104)⟩,⟨Z2781,Z6091,Z2781,Z2781⟩⟩,⟨⟨Z353,Z3656,Z6961,Z353⟩,⟨(R u90 (R u82 Z1329 82) 90),Z4797,(R Z7847 u44 44),(R u90 (R u82 Z1329 82) 90)⟩,⟨Z2240,Z5659,Z2240,Z2240⟩,⟨(R u113 Z2952 113),Z6312,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R (R u12 (R Z591 u4 4) 12) u44 44),Z3848,Z7109,(R (R u12 (R Z591 u4 4) 12) u44 44)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5085,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u63 (R u15 Z2411 15) 63),Z5774,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3114,(R Z6551 u44 44),Z3114,Z3114⟩⟩,⟨⟨(R u79 Z752 79),Z4275,Z7452,(R u79 Z752 79)⟩,⟨Z1848,(R Z5320 u106 106),Z1848,Z1848⟩,⟨(R u113 Z2622 113),(R Z5960 u4 4),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨(R u63 Z3241 63),Z6712,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3510,(R (R Z6843 u4 4) u44 44),(R u1 Z213 1)⟩,⟨Z1148,Z4648,Z7740,Z1148⟩,⟨(R u104 Z2081 104),(R Z5488 u106 106),(R u104 Z2081 104),(R u104 Z2081 104)⟩,⟨(R u63 Z2814 63),(R Z6126 u94 94),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u1 Z408 1),Z3704,(R Z6990 u94 94),(R u1 Z408 1)⟩,⟨Z1392,Z4835,Z1392,Z1392⟩,⟨Z2313,Z5702,Z2313,Z2313⟩,⟨(R Z2989 u26 26),Z6410,(R Z2989 u26 26),(R Z2989 u26 26)⟩⟩,⟨⟨Z669,Z3880,Z7129,Z669⟩,⟨(R u88 Z1650 88),Z5127,(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R u104 Z2495 104),(R Z5822 u106 106),(R u104 Z2495 104),(R u104 Z2495 104)⟩,⟨(R u63 Z3140 63),Z6588,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u79 Z786 79),Z4328,Z7594,(R u79 Z786 79)⟩,⟨Z1864,Z5363,Z1864,Z1864⟩,⟨(R u20 Z2660 20),(R Z6000 u4 4),(R u20 Z2660 20),(R u20 Z2660 20)⟩,⟨(R u127 Z3261 127),(R Z6732 u4 4),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R u63 Z3267 63),(R Z6738 u4 4),(R u1 Z6 1)⟩,⟨(R Z810 u76 76),Z4352,(R Z7618 u44 44),(R Z810 u76 76)⟩,⟨(R Z1892 u38 38),Z5371,(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u20 Z2666 20),(R (R Z6011 u4 4) u44 44),(R u20 Z2666 20),(R u20 Z2666 20)⟩⟩,⟨⟨(R u65 Z232 65),Z3521,(R Z6848 u4 4),(R u65 Z232 65)⟩,⟨(R u88 Z1159 88),(R Z4660 u106 106),Z7746,(R u88 Z1159 88)⟩,⟨Z2096,(R Z5493 u106 106),Z2096,Z2096⟩,⟨(R u63 Z2826 63),Z6132,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u1 Z423 1),Z3719,Z6997,(R u1 Z423 1)⟩,⟨Z1401,(R Z4842 u106 106),Z1401,Z1401⟩,⟨Z2321,Z5709,Z2321,Z2321⟩,⟨(R u90 Z2998 90),(R Z6432 u44 44),(R u90 Z2998 90),(R u90 Z2998 90)⟩⟩,⟨⟨Z686,Z3886,Z7135,Z686⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5136,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2510 49),Z5833,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u127 Z3162 127),Z6608,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u127 Z3299 127),(R Z6776 u4 4),(R u65 Z32 65)⟩,⟨Z963,Z4472,Z7646,Z963⟩,⟨(R u102 Z1955 102),(R Z5401 u106 106),(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨(R u49 Z2706 49),Z6038,(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R u102 Z282 102),Z3579,(R (R Z6875 u4 4) u44 44),(R u102 Z282 102)⟩,⟨(R u88 (R Z1229 u84 84) 88),Z4716,Z7770,(R u88 (R Z1229 u84 84) 88)⟩,⟨Z2145,Z5598,Z2145,Z2145⟩,⟨(R (R Z2882 u24 24) u40 40),Z6163,(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩⟩,⟨⟨Z466,Z3760,Z7055,Z466⟩,⟨Z1456,Z4866,Z1456,Z1456⟩,⟨Z2349,(R Z5734 u106 106),Z2349,Z2349⟩,⟨(R u127 Z3050 127),Z6480,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R Z718 u94 94),(R Z4024 u106 106),Z7169,(R Z718 u94 94)⟩,⟨Z1770,Z5156,Z1770,Z1770⟩,⟨(R u113 Z2535 113),(R Z5852 u106 106),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3197,Z6666,Z3197,Z3197⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3392,(R Z6808 u4 4),(R u1 Z100 1)⟩,⟨Z1052,(R Z4525 u106 106),Z7687,Z1052⟩,⟨(R Z2001 u40 40),(R Z5436 u106 106),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨Z2753,Z6067,Z2753,Z2753⟩⟩,⟨⟨(R u15 Z318 15),Z3632,Z6895,(R u15 Z318 15)⟩,⟨(R u90 Z1267 90),Z4766,Z7817,(R u90 Z1267 90)⟩,⟨(R Z2212 u44 44),(R Z5636 u106 106),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u49 Z2917 49),Z6282,(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨(R u79 Z551 79),Z3820,Z7095,(R u79 Z551 79)⟩,⟨Z1509,Z4903,Z1509,Z1509⟩,⟨Z2377,Z5752,Z2377,Z2377⟩,⟨(R Z3096 u44 44),(R Z6522 u94 94),(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨(R u15 Z741 15),(R Z4164 u106 106),(R Z7423 u94 94),(R u15 Z741 15)⟩,⟨Z1812,Z5184,Z1812,Z1812⟩,⟨(R u113 Z2575 113),Z5872,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨(R Z3227 u94 94),Z6690,(R Z3227 u94 94),(R Z3227 u94 94)⟩⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),Z3452,(R (R Z6829 u4 4) u94 94),(R (R Z191 u76 76) u84 84)⟩,⟨(R u88 (R u82 Z1103 82) 88),Z4572,(R Z7728 u94 94),(R u88 (R u82 Z1103 82) 88)⟩,⟨(R u104 Z2066 104),Z5463,(R u104 Z2066 104),(R u104 Z2066 104)⟩,⟨(R u102 Z2791 102),Z6106,(R u102 Z2791 102),(R u102 Z2791 102)⟩⟩,⟨⟨(R (R (R Z379 u4 4) u24 24) u40 40),Z3666,Z6969,(R (R (R Z379 u4 4) u24 24) u40 40)⟩,⟨Z1343,Z4805,Z7852,Z1343⟩,⟨Z2285,Z5668,Z2285,Z2285⟩,⟨Z2961,(R Z6332 u44 44),Z2961,Z2961⟩⟩,⟨⟨(R u15 Z631 15),Z3863,Z7115,(R u15 Z631 15)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5091,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z5781,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3119,Z6559,Z3119,Z3119⟩⟩,⟨⟨Z758,(R Z4288 u106 106),Z7486,Z758⟩,⟨Z1853,(R Z5345 u106 106),Z1853,Z1853⟩,⟨(R u113 Z2634 113),(R Z5984 u4 4),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨(R u127 Z3250 127),(R Z6719 u4 4),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R u63 Z3271 63),(R (R Z6743 u4 4) u44 44),(R u1 Z12 1)⟩,⟨(R u90 (R u82 Z907 82) 90),Z4368,Z7627,(R u90 (R u82 Z907 82) 90)⟩,⟨Z1897,Z5379,Z1897,Z1897⟩,⟨Z2681,(R Z6016 u4 4),Z2681,Z2681⟩⟩,⟨⟨Z244,Z3536,(R Z6854 u4 4),Z244⟩,⟨Z1168,(R Z4668 u106 106),Z7756,Z1168⟩,⟨Z2108,Z5503,Z2108,Z2108⟩,⟨(R u127 Z2840 127),Z6140,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u65 Z437 65),Z3735,Z7013,(R u65 Z437 65)⟩,⟨(R u20 (R u12 Z1411 12) 20),Z4849,(R u20 (R u12 Z1411 12) 20),(R u20 (R u12 Z1411 12) 20)⟩,⟨Z2329,Z5713,Z2329,Z2329⟩,⟨(R u90 Z3009 90),Z6442,(R u90 Z3009 90),(R u90 Z3009 90)⟩⟩,⟨⟨Z691,Z3954,(R Z7147 u44 44),Z691⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5141 u106 106),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2519 49),(R Z5839 u106 106),(R u49 Z2519 49),(R u49 Z2519 49)⟩,⟨(R u127 Z3166 127),Z6615,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3320,(R Z6781 u4 4),(R u1 Z42 1)⟩,⟨(R (R Z967 u81 81) u84 84),Z4492,(R Z7655 u44 44),(R (R Z967 u81 81) u84 84)⟩,⟨(R u104 (R u102 Z1962 102) 104),Z5408,(R u104 (R u102 Z1962 102) 104),(R u104 (R u102 Z1962 102) 104)⟩,⟨(R u49 Z2717 49),Z6043,(R u49 Z2717 49),(R u49 Z2717 49)⟩⟩,⟨⟨(R u102 Z289 102),Z3595,(R Z6879 u4 4),(R u102 Z289 102)⟩,⟨(R u88 (R Z1233 u84 84) 88),Z4732,Z7786,(R u88 (R Z1233 u84 84) 88)⟩,⟨Z2155,Z5605,Z2155,Z2155⟩,⟨Z2886,Z6242,Z2886,Z2886⟩⟩,⟨⟨(R Z484 u26 26),Z3764,(R Z7063 u44 44),(R Z484 u26 26)⟩,⟨Z1473,(R Z4884 u106 106),Z1473,Z1473⟩,⟨Z2355,Z5739,Z2355,Z2355⟩,⟨(R u127 Z3061 127),(R Z6494 u94 94),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R Z722 u94 94),Z4040,(R Z7357 u44 44),(R Z722 u94 94)⟩,⟨Z1785,Z5168,Z1785,Z1785⟩,⟨(R u49 Z2542 49),Z5858,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3201,(R Z6674 u44 44),Z3201,Z3201⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3397,(R Z6816 u4 4),(R u65 Z116 65)⟩,⟨Z1063,Z4535,(R Z7693 u94 94),Z1063⟩,⟨(R u104 Z2010 104),Z5443,(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨Z2768,Z6080,Z2768,Z2768⟩⟩,⟨⟨(R u79 Z334 79),Z3639,Z6922,(R u79 Z334 79)⟩,⟨(R u90 (R u82 Z1316 82) 90),Z4788,Z7837,(R u90 (R u82 Z1316 82) 90)⟩,⟨Z2219,Z5648,Z2219,Z2219⟩,⟨(R u49 Z2929 49),Z6292,(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R Z562 u76 76),Z3829,Z7101,(R Z562 u76 76)⟩,⟨Z1516,Z5077,Z1516,Z1516⟩,⟨Z2384,Z5765,Z2384,Z2384⟩,⟨Z3105,Z6535,Z3105,Z3105⟩⟩,⟨⟨(R u79 Z745 79),Z4180,(R Z7436 u94 94),(R u79 Z745 79)⟩,⟨Z1817,Z5188,Z1817,Z1817⟩,⟨(R u49 Z2595 49),(R Z5934 u44 44),(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨(R u63 Z3233 63),Z6697,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3460,(R (R (R Z6834 u4 4) u44 44) u94 94),(R u1 Z195 1)⟩,⟨(R u82 Z1109 82),Z4588,(R Z7732 u94 94),(R u82 Z1109 82)⟩,⟨(R u104 (R u102 Z2070 102) 104),Z5470,(R u104 (R u102 Z2070 102) 104),(R u104 (R u102 Z2070 102) 104)⟩,⟨(R u102 Z2796 102),Z6111,(R u102 Z2796 102),(R u102 Z2796 102)⟩⟩,⟨⟨(R u88 Z391 88),Z3683,Z6978,(R u88 Z391 88)⟩,⟨Z1377,Z4809,Z1377,Z1377⟩,⟨(R (R Z2292 u76 76) u106 106),(R Z5688 u106 106),(R (R Z2292 u76 76) u106 106),(R (R Z2292 u76 76) u106 106)⟩,⟨Z2976,Z6338,Z2976,Z2976⟩⟩,⟨⟨(R u79 Z647 79),Z3873,(R Z7119 u94 94),(R u79 Z647 79)⟩,⟨Z1619,Z5101,Z1619,Z1619⟩,⟨Z2470,Z5786,Z2470,Z2470⟩,⟨Z3123,Z6566,Z3123,Z3123⟩⟩,⟨⟨(R u15 Z762 15),Z4303,(R (R Z7583 u44 44) u94 94),(R u15 Z762 15)⟩,⟨(R u104 Z1857 104),Z5351,(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨Z2647,(R (R Z5988 u4 4) u94 94),Z2647,Z2647⟩,⟨(R u127 Z3254 127),(R Z6723 u4 4),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u127 Z3291 127),(R Z6747 u4 4),(R u65 Z20 65)⟩,⟨(R u20 Z922 20),Z4440,Z7632,(R u20 Z922 20)⟩,⟨(R u102 Z1905 102),Z5391,(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨Z2694,(R Z6022 u4 4),Z2694,Z2694⟩⟩,⟨⟨Z258,Z3542,(R Z6860 u4 4),Z258⟩,⟨(R u88 Z1212 88),Z4684,(R Z7761 u44 44),(R u88 Z1212 88)⟩,⟨(R Z2131 u106 106),Z5507,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u127 Z2849 127),(R Z6150 u44 44),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u65 Z447 65),Z3741,(R Z7029 u44 44),(R u65 Z447 65)⟩,⟨(R u90 Z1421 90),Z4854,(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨Z2340,(R Z5725 u106 106),Z2340,Z2340⟩,⟨(R u63 Z3023 63),(R Z6452 u94 94),(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨Z695,Z3988,Z7159,Z695⟩,⟨(R Z1733 u38 38),Z5145,(R Z1733 u38 38),(R Z1733 u38 38)⟩,⟨(R u113 Z2525 113),(R Z5844 u106 106),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3185,Z6624,Z3185,Z3185⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),Z3324,(R Z6785 u4 4),(R u82 (R u65 Z64 65) 82)⟩,⟨(R (R u20 (R (R Z996 u4 4) u18 18) 20) u24 24),Z4508,Z7677,(R (R u20 (R (R Z996 u4 4) u18 18) 20) u24 24)⟩,⟨(R u104 (R u102 Z1966 102) 104),Z5412,(R u104 (R u102 Z1966 102) 104),(R u104 (R u102 Z1966 102) 104)⟩,⟨(R u113 Z2732 113),Z6054,(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨(R u102 Z293 102),Z3613,(R Z6883 u4 4),(R u102 Z293 102)⟩,⟨Z1254,Z4756,Z7793,Z1254⟩,⟨(R Z2159 u44 44),Z5613,(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R u104 (R u88 Z2895 88) 104),Z6254,(R u104 (R u88 Z2895 88) 104),(R u104 (R u88 Z2895 88) 104)⟩⟩,⟨⟨Z512,Z3773,Z7070,Z512⟩,⟨(R Z1494 u94 94),(R Z4888 u106 106),(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨Z2364,Z5744,Z2364,Z2364⟩,⟨Z3071,(R Z6503 u94 94),Z3071,Z3071⟩⟩,⟨⟨(R u15 Z728 15),Z4132,(R Z7388 u44 44),(R u15 Z728 15)⟩,⟨Z1791,(R Z5172 u106 106),Z1791,Z1791⟩,⟨(R u49 Z2547 49),Z5864,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3209,(R Z6680 u44 44),Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3418,(R Z6820 u4 4),(R u65 Z127 65)⟩,⟨(R Z1072 u81 81),Z4544,(R (R Z7707 u44 44) u94 94),(R Z1072 u81 81)⟩,⟨(R u104 (R u102 Z2058 102) 104),Z5454,(R u104 (R u102 Z2058 102) 104),(R u104 (R u102 Z2058 102) 104)⟩,⟨(R Z2777 u38 38),Z6087,(R Z2777 u38 38),(R Z2777 u38 38)⟩⟩,⟨⟨(R u79 Z343 79),Z3649,Z6943,(R u79 Z343 79)⟩,⟨(R u90 (R u82 Z1323 82) 90),Z4793,(R Z7844 u44 44),(R u90 (R u82 Z1323 82) 90)⟩,⟨Z2236,Z5652,Z2236,Z2236⟩,⟨(R u113 Z2943 113),(R Z6306 u94 94),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R (R u12 Z588 12) u44 44),Z3842,Z7106,(R (R u12 Z588 12) u44 44)⟩,⟨(R Z1526 u26 26),Z5082,(R Z1526 u26 26),(R Z1526 u26 26)⟩,⟨(R u102 Z2394 102),(R Z5771 u106 106),(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨Z3109,Z6546,Z3109,Z3109⟩⟩,⟨⟨(R u79 Z749 79),Z4264,(R Z7448 u44 44),(R u79 Z749 79)⟩,⟨(R (R (R Z1843 u4 4) u40 40) u44 44),Z5192,(R (R (R Z1843 u4 4) u40 40) u44 44),(R (R (R Z1843 u4 4) u40 40) u44 44)⟩,⟨(R u49 Z2608 49),(R Z5956 u4 4),(R u49 Z2608 49),(R u49 Z2608 49)⟩,⟨(R u63 Z3237 63),Z6705,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3465,(R (R Z6838 u4 4) u94 94),(R u1 Z206 1)⟩,⟨Z1129,Z4636,Z7737,Z1129⟩,⟨(R u104 Z2074 104),Z5485,(R u104 Z2074 104),(R u104 Z2074 104)⟩,⟨Z2806,Z6120,Z2806,Z2806⟩⟩,⟨⟨(R u104 (R u88 Z398 88) 104),Z3697,(R Z6986 u94 94),(R u104 (R u88 Z398 88) 104)⟩,⟨Z1388,Z4826,Z1388,Z1388⟩,⟨Z2300,Z5694,Z2300,Z2300⟩,⟨Z2986,Z6402,Z2986,Z2986⟩⟩,⟨⟨(R u79 Z658 79),Z3877,(R Z7126 u94 94),(R u79 Z658 79)⟩,⟨(R Z1630 u24 24),Z5123,(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R Z2478 u40 40),(R Z5819 u106 106),(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨(R u63 Z3128 63),(R Z6582 u44 44),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u15 Z766 15),Z4312,Z7589,(R u15 Z766 15)⟩,⟨(R u104 Z1861 104),Z5359,(R u104 Z1861 104),(R u104 Z1861 104)⟩,⟨Z2655,(R Z5994 u4 4),Z2655,Z2655⟩,⟨(R u127 Z3258 127),(R Z6728 u4 4),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u127 Z3295 127),(R Z6769 u4 4),(R u65 Z25 65)⟩,⟨Z936,Z4456,(R (R Z7638 u44 44) u94 94),Z936⟩,⟨(R u104 (R u102 Z1951 102) 104),(R Z5397 u106 106),(R u104 (R u102 Z1951 102) 104),(R u104 (R u102 Z1951 102) 104)⟩,⟨(R Z2698 u84 84),(R Z6027 u4 4),(R Z2698 u84 84),(R Z2698 u84 84)⟩⟩,⟨⟨(R Z271 u38 38),Z3561,(R Z6871 u4 4),(R Z271 u38 38)⟩,⟨(R u88 Z1222 88),Z4700,Z7765,(R u88 Z1222 88)⟩,⟨Z2141,Z5590,Z2141,Z2141⟩,⟨Z2859,Z6156,Z2859,Z2859⟩⟩,⟨⟨Z455,Z3749,Z7033,Z455⟩,⟨(R (R Z1445 u76 76) u84 84),Z4858,(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨Z2344,Z5730,Z2344,Z2344⟩,⟨(R u63 Z3036 63),Z6470,(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨Z708,Z4007,(R Z7164 u44 44),Z708⟩,⟨(R Z1737 u38 38),(R Z5150 u106 106),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u113 Z2530 113),(R Z5848 u106 106),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3192,Z6659,Z3192,Z3192⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),Z3372,(R Z6791 u4 4),(R u82 (R u65 Z69 65) 82)⟩,⟨Z1045,Z4516,(R Z7681 u44 44),Z1045⟩,⟨Z1977,Z5416,Z1977,Z1977⟩,⟨(R u113 Z2743 113),(R Z6060 u94 94),(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u15 Z305 15),Z3617,Z6889,(R u15 Z305 15)⟩,⟨(R Z1260 u26 26),Z4762,(R Z7809 u44 44),(R Z1260 u26 26)⟩,⟨Z2204,Z5628,Z2204,Z2204⟩,⟨(R u88 Z2903 88),Z6272,(R u88 Z2903 88),(R u88 Z2903 88)⟩⟩,⟨⟨(R u15 (R u12 Z519 12) 15),Z3813,Z7074,(R u15 (R u12 Z519 12) 15)⟩,⟨Z1502,Z4899,Z1502,Z1502⟩,⟨(R Z2372 u38 38),Z5748,(R Z2372 u38 38),(R Z2372 u38 38)⟩,⟨Z3086,(R (R Z6514 u44 44) u94 94),Z3086,Z3086⟩⟩,⟨⟨(R u15 Z734 15),Z4152,Z7413,(R u15 Z734 15)⟩,⟨Z1800,(R Z5176 u106 106),Z1800,Z1800⟩,⟨(R u113 Z2570 113),Z5868,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3220,(R Z6685 u44 44),Z3220,Z3220⟩⟩⟩,⟨⟨⟨Z139,Z3436,(R Z6825 u4 4),Z139⟩,⟨Z1084,Z4552,(R (R Z7724 u44 44) u94 94),Z1084⟩,⟨(R u104 Z2062 104),Z5459,(R u104 Z2062 104),(R u104 Z2062 104)⟩,⟨(R u102 Z2782 102),Z6094,(R u102 Z2782 102),(R u102 Z2782 102)⟩⟩,⟨⟨(R (R Z375 u4 4) u40 40),Z3660,Z6963,(R (R Z375 u4 4) u40 40)⟩,⟨(R u90 Z1330 90),Z4798,(R Z7848 u44 44),(R u90 Z1330 90)⟩,⟨Z2241,Z5660,Z2241,Z2241⟩,⟨(R u113 Z2953 113),Z6314,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z618,Z3854,Z7110,Z618⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5086,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z5775,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3115,(R Z6552 u44 44),Z3115,Z3115⟩⟩,⟨⟨(R u79 Z753 79),Z4276,(R Z7479 u44 44),(R u79 Z753 79)⟩,⟨(R u104 Z1849 104),Z5324,(R u104 Z1849 104),(R u104 Z1849 104)⟩,⟨(R u113 Z2623 113),(R Z5968 u4 4),(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨(R u63 Z3244 63),(R Z6713 u4 4),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3512,(R Z6844 u4 4),(R u65 Z221 65)⟩,⟨(R Z1153 u24 24),(R Z4652 u106 106),Z7742,(R Z1153 u24 24)⟩,⟨Z2083,(R Z5489 u106 106),Z2083,Z2083⟩,⟨(R u63 Z2815 63),(R Z6127 u94 94),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u1 Z411 1),Z3708,(R Z6991 u94 94),(R u1 Z411 1)⟩,⟨Z1393,Z4836,Z1393,Z1393⟩,⟨Z2315,Z5704,Z2315,Z2315⟩,⟨(R Z2990 u26 26),Z6412,(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨Z671,Z3881,Z7131,Z671⟩,⟨(R u88 Z1652 88),Z5128,(R u88 Z1652 88),(R u88 Z1652 88)⟩,⟨(R u104 Z2497 104),Z5824,(R u104 Z2497 104),(R u104 Z2497 104)⟩,⟨(R u127 Z3151 127),Z6591,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u79 Z787 79),Z4332,Z7595,(R u79 Z787 79)⟩,⟨Z1868,Z5365,Z1868,Z1868⟩,⟨(R u20 Z2662 20),(R Z6006 u4 4),(R u20 Z2662 20),(R u20 Z2662 20)⟩,⟨(R u127 Z3263 127),(R Z6733 u4 4),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R u63 Z3268 63),(R Z6739 u4 4),(R u1 Z7 1)⟩,⟨(R u49 (R u1 Z827 1) 49),Z4356,Z7622,(R u49 (R u1 Z827 1) 49)⟩,⟨(R Z1893 u38 38),Z5372,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u20 Z2667 20),(R (R Z6012 u4 4) u44 44),(R u20 Z2667 20),(R u20 Z2667 20)⟩⟩,⟨⟨(R u65 Z237 65),Z3522,(R Z6850 u4 4),(R u65 Z237 65)⟩,⟨(R u88 Z1161 88),(R Z4661 u106 106),Z7747,(R u88 Z1161 88)⟩,⟨Z2104,Z5495,Z2104,Z2104⟩,⟨Z2829,Z6135,Z2829,Z2829⟩⟩,⟨⟨(R u1 Z424 1),Z3722,Z6998,(R u1 Z424 1)⟩,⟨(R u20 (R u12 Z1402 12) 20),Z4846,(R u20 (R u12 Z1402 12) 20),(R u20 (R u12 Z1402 12) 20)⟩,⟨Z2326,(R Z5710 u106 106),Z2326,Z2326⟩,⟨Z3002,Z6434,Z3002,Z3002⟩⟩,⟨⟨Z688,Z3930,Z7136,Z688⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5137,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2511 49),Z5834,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u127 Z3163 127),(R Z6610 u44 44),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u81 81),(R u127 Z3300 127),(R Z6777 u4 4),(R (R u65 Z34 65) u81 81)⟩,⟨(R (R Z964 u81 81) u84 84),Z4476,(R Z7647 u44 44),(R (R Z964 u81 81) u84 84)⟩,⟨(R u102 Z1959 102),(R Z5402 u106 106),(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨(R u49 Z2707 49),Z6039,(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R u102 Z283 102),Z3589,(R (R Z6876 u4 4) u44 44),(R u102 Z283 102)⟩,⟨(R u88 (R Z1230 u84 84) 88),Z4720,(R Z7782 u44 44),(R u88 (R Z1230 u84 84) 88)⟩,⟨Z2146,Z5600,Z2146,Z2146⟩,⟨(R (R Z2883 u24 24) u40 40),Z6164,(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩⟩,⟨⟨(R u12 Z470 12),Z3761,(R Z7057 u94 94),(R u12 Z470 12)⟩,⟨Z1465,Z4867,Z1465,Z1465⟩,⟨Z2351,(R Z5735 u106 106),Z2351,Z2351⟩,⟨(R u127 Z3051 127),Z6486,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨Z719,Z4028,Z7171,Z719⟩,⟨Z1771,(R Z5165 u106 106),Z1771,Z1771⟩,⟨(R u113 Z2537 113),Z5853,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3198,Z6667,Z3198,Z3198⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3393,(R Z6809 u4 4),(R u1 Z103 1)⟩,⟨Z1053,(R Z4528 u106 106),(R Z7688 u94 94),Z1053⟩,⟨(R Z2002 u40 40),Z5439,(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨Z2755,Z6071,Z2755,Z2755⟩⟩,⟨⟨(R u15 Z320 15),Z3633,(R Z6896 u44 44),(R u15 Z320 15)⟩,⟨(R u90 Z1268 90),Z4767,(R Z7833 u44 44),(R u90 Z1268 90)⟩,⟨(R Z2214 u44 44),(R Z5637 u106 106),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u49 Z2920 49),Z6286,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u79 Z555 79),Z3823,(R Z7096 u94 94),(R u79 Z555 79)⟩,⟨Z1510,Z5073,Z1510,Z1510⟩,⟨Z2378,(R Z5761 u106 106),Z2378,Z2378⟩,⟨(R Z3097 u44 44),(R Z6526 u94 94),(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨(R u79 Z742 79),Z4168,Z7426,(R u79 Z742 79)⟩,⟨Z1813,Z5185,Z1813,Z1813⟩,⟨(R u113 (R u82 Z2576 82) 113),Z5882,(R u113 (R u82 Z2576 82) 113),(R u113 (R u82 Z2576 82) 113)⟩,⟨(R Z3228 u94 94),Z6691,(R Z3228 u94 94),(R Z3228 u94 94)⟩⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u84 84),Z3455,(R (R Z6830 u4 4) u94 94),(R (R Z192 u76 76) u84 84)⟩,⟨(R u88 Z1105 88),Z4576,(R Z7729 u94 94),(R u88 Z1105 88)⟩,⟨(R u104 (R u102 Z2067 102) 104),Z5465,(R u104 (R u102 Z2067 102) 104),(R u104 (R u102 Z2067 102) 104)⟩,⟨(R u102 Z2793 102),Z6107,(R u102 Z2793 102),(R u102 Z2793 102)⟩⟩,⟨⟨(R u104 Z386 104),Z3668,Z6970,(R u104 Z386 104)⟩,⟨Z1364,(R Z4806 u106 106),Z1364,Z1364⟩,⟨(R Z2289 u106 106),Z5669,(R Z2289 u106 106),(R Z2289 u106 106)⟩,⟨Z2965,Z6334,Z2965,Z2965⟩⟩,⟨⟨(R u15 Z634 15),Z3864,Z7116,(R u15 Z634 15)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5094,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z5783,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3120,Z6562,Z3120,Z3120⟩⟩,⟨⟨(R u15 (R u12 Z759 12) 15),Z4292,Z7488,(R u15 (R u12 Z759 12) 15)⟩,⟨Z1854,Z5348,Z1854,Z1854⟩,⟨(R u113 Z2635 113),(R (R Z5985 u4 4) u94 94),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨(R u127 Z3251 127),(R (R Z6720 u4 4) u94 94),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R u63 Z3272 63),(R Z6744 u4 4),(R u1 Z15 1)⟩,⟨(R u90 (R u82 Z908 82) 90),Z4424,Z7628,(R u90 (R u82 Z908 82) 90)⟩,⟨(R u102 Z1899 102),Z5380,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨Z2684,(R Z6018 u4 4),Z2684,Z2684⟩⟩,⟨⟨Z247,Z3538,(R Z6855 u4 4),Z247⟩,⟨Z1181,(R Z4672 u106 106),Z7758,Z1181⟩,⟨Z2121,Z5504,Z2121,Z2121⟩,⟨(R u127 Z2841 127),Z6146,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u65 Z440 65),Z3737,Z7026,(R u65 Z440 65)⟩,⟨(R u20 Z1412 20),Z4851,(R u20 Z1412 20),(R u20 Z1412 20)⟩,⟨Z2331,Z5714,Z2331,Z2331⟩,⟨(R Z3012 u106 106),Z6446,(R Z3012 u106 106),(R Z3012 u106 106)⟩⟩,⟨⟨Z692,Z3966,Z7148,Z692⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5142,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2520 49),(R Z5840 u106 106),(R u49 Z2520 49),(R u49 Z2520 49)⟩,⟨Z3175,Z6618,Z3175,Z3175⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3321,(R (R Z6782 u4 4) u94 94),(R u1 Z44 1)⟩,⟨(R Z969 u81 81),Z4496,(R Z7662 u44 44),(R Z969 u81 81)⟩,⟨(R u104 (R u102 Z1963 102) 104),Z5409,(R u104 (R u102 Z1963 102) 104),(R u104 (R u102 Z1963 102) 104)⟩,⟨(R u49 Z2719 49),Z6044,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨Z290,Z3596,(R Z6880 u4 4),Z290⟩,⟨(R u88 (R Z1234 u84 84) 88),Z4752,(R Z7788 u44 44),(R u88 (R Z1234 u84 84) 88)⟩,⟨Z2156,Z5606,Z2156,Z2156⟩,⟨(R u104 Z2888 104),Z6244,(R u104 Z2888 104),(R u104 Z2888 104)⟩⟩,⟨⟨(R u90 Z491 90),Z3765,Z7064,(R u90 Z491 90)⟩,⟨Z1490,(R Z4885 u106 106),Z1490,Z1490⟩,⟨Z2358,Z5740,Z2358,Z2358⟩,⟨(R u127 Z3062 127),(R Z6495 u94 94),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R Z723 u94 94),Z4044,Z7361,(R Z723 u94 94)⟩,⟨Z1786,Z5169,Z1786,Z1786⟩,⟨(R u49 Z2543 49),Z5859,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3202,(R Z6675 u44 44),Z3202,Z3202⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3399,(R Z6817 u4 4),(R u65 Z117 65)⟩,⟨Z1064,Z4536,(R Z7694 u94 94),Z1064⟩,⟨(R u104 Z2013 104),Z5444,(R u104 Z2013 104),(R u104 Z2013 104)⟩,⟨(R Z2774 u38 38),(R Z6082 u44 44),(R Z2774 u38 38),(R Z2774 u38 38)⟩⟩,⟨⟨(R u79 Z335 79),Z3641,Z6934,(R u79 Z335 79)⟩,⟨(R u90 Z1317 90),Z4789,Z7839,(R u90 Z1317 90)⟩,⟨Z2223,Z5649,Z2223,Z2223⟩,⟨(R u49 Z2930 49),Z6298,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u12 Z568 12),Z3830,(R Z7102 u44 44),(R u12 Z568 12)⟩,⟨Z1520,Z5078,Z1520,Z1520⟩,⟨(R u102 Z2388 102),Z5766,(R u102 Z2388 102),(R u102 Z2388 102)⟩,⟨Z3106,Z6536,Z3106,Z3106⟩⟩,⟨⟨(R u79 Z746 79),Z4184,(R (R Z7439 u44 44) u94 94),(R u79 Z746 79)⟩,⟨Z1818,Z5189,Z1818,Z1818⟩,⟨(R u49 Z2597 49),(R Z5935 u44 44),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨(R u63 Z3234 63),Z6700,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩⟩,⟨⟨⟨(R u1 Z199 1),Z3462,(R (R Z6835 u4 4) u94 94),(R u1 Z199 1)⟩,⟨(R u88 (R u82 Z1114 82) 88),(R Z4624 u106 106),Z7733,(R u88 (R u82 Z1114 82) 88)⟩,⟨(R u104 (R u102 Z2071 102) 104),Z5471,(R u104 (R u102 Z2071 102) 104),(R u104 (R u102 Z2071 102) 104)⟩,⟨Z2797,Z6112,Z2797,Z2797⟩⟩,⟨⟨(R u104 Z392 104),Z3684,Z6980,(R u104 Z392 104)⟩,⟨Z1381,Z4810,Z1381,Z1381⟩,⟨(R Z2293 u76 76),(R Z5689 u106 106),(R Z2293 u76 76),(R Z2293 u76 76)⟩,⟨Z2977,Z6342,Z2977,Z2977⟩⟩,⟨⟨(R u79 Z648 79),Z3874,(R (R Z7123 u44 44) u94 94),(R u79 Z648 79)⟩,⟨(R Z1627 u24 24),Z5115,(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R (R Z2475 u40 40) u44 44),Z5787,(R (R Z2475 u40 40) u44 44),(R (R Z2475 u40 40) u44 44)⟩,⟨Z3124,Z6568,Z3124,Z3124⟩⟩,⟨⟨(R u15 (R u12 Z763 12) 15),Z4304,(R Z7584 u94 94),(R u15 (R u12 Z763 12) 15)⟩,⟨Z1858,Z5352,Z1858,Z1858⟩,⟨Z2652,(R Z5990 u4 4),Z2652,Z2652⟩,⟨(R u127 Z3255 127),(R Z6725 u4 4),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u127 Z3292 127),(R Z6764 u4 4),(R u65 Z21 65)⟩,⟨(R u20 Z924 20),(R Z4444 u106 106),(R Z7633 u94 94),(R u20 Z924 20)⟩,⟨(R u102 Z1906 102),Z5393,(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R Z2695 u84 84),(R Z6023 u4 4),(R Z2695 u84 84),(R Z2695 u84 84)⟩⟩,⟨⟨Z259,Z3553,(R Z6862 u4 4),Z259⟩,⟨(R u88 Z1216 88),Z4688,(R Z7762 u44 44),(R u88 Z1216 88)⟩,⟨(R Z2133 u106 106),Z5508,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u127 Z2850 127),(R Z6151 u44 44),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u65 Z449 65),Z3742,(R Z7030 u44 44),(R u65 Z449 65)⟩,⟨(R u90 Z1424 90),Z4855,(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨Z2341,Z5727,Z2341,Z2341⟩,⟨(R u63 Z3024 63),Z6454,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z702,Z3992,Z7160,Z702⟩,⟨(R Z1734 u38 38),Z5146,(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R u113 Z2526 113),(R Z5845 u106 106),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3186,Z6628,Z3186,Z3186⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3325,(R (R Z6788 u4 4) u44 44),(R u65 Z65 65)⟩,⟨Z1023,Z4512,(R Z7678 u44 44),Z1023⟩,⟨(R u102 Z1967 102),Z5413,(R u102 Z1967 102),(R u102 Z1967 102)⟩,⟨(R u113 Z2733 113),Z6056,(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨Z294,Z3614,Z6885,Z294⟩,⟨(R Z1256 u26 26),Z4757,Z7796,(R Z1256 u26 26)⟩,⟨(R Z2162 u44 44),Z5614,(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨(R u104 Z2897 104),Z6256,(R u104 Z2897 104),(R u104 Z2897 104)⟩⟩,⟨⟨(R u15 (R u12 Z513 12) 15),Z3774,(R Z7071 u94 94),(R u15 (R u12 Z513 12) 15)⟩,⟨(R Z1495 u94 94),Z4890,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨Z2367,Z5745,Z2367,Z2367⟩,⟨Z3073,(R Z6504 u94 94),Z3073,Z3073⟩⟩,⟨⟨(R u15 Z730 15),Z4140,(R Z7389 u44 44),(R u15 Z730 15)⟩,⟨Z1796,(R Z5173 u106 106),Z1796,Z1796⟩,⟨(R u49 Z2549 49),Z5865,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3214,(R Z6682 u44 44),Z3214,Z3214⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3420,(R Z6821 u4 4),(R u65 Z128 65)⟩,⟨(R Z1074 u81 81),Z4545,(R Z7708 u94 94),(R Z1074 u81 81)⟩,⟨(R u104 (R u102 Z2059 102) 104),Z5456,(R u104 (R u102 Z2059 102) 104),(R u104 (R u102 Z2059 102) 104)⟩,⟨(R Z2778 u38 38),Z6088,(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨(R u79 Z346 79),Z3652,Z6945,(R u79 Z346 79)⟩,⟨(R u90 Z1324 90),Z4795,(R Z7845 u44 44),(R u90 Z1324 90)⟩,⟨Z2237,Z5653,Z2237,Z2237⟩,⟨(R u113 Z2946 113),Z6310,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R (R u12 (R Z589 u4 4) 12) u44 44),Z3845,(R Z7107 u94 94),(R (R u12 (R Z589 u4 4) 12) u44 44)⟩,⟨Z1553,Z5083,Z1553,Z1553⟩,⟨(R Z2397 u106 106),(R Z5772 u106 106),(R Z2397 u106 106),(R Z2397 u106 106)⟩,⟨Z3111,Z6547,Z3111,Z3111⟩⟩,⟨⟨(R u79 Z750 79),Z4272,Z7449,(R u79 Z750 79)⟩,⟨(R (R (R Z1844 u4 4) u40 40) u44 44),Z5317,(R (R (R Z1844 u4 4) u40 40) u44 44),(R (R (R Z1844 u4 4) u40 40) u44 44)⟩,⟨(R u49 Z2610 49),(R Z5958 u4 4),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨(R u63 Z3238 63),Z6706,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩⟩,⟨⟨⟨(R u1 Z211 1),Z3467,(R Z6840 u4 4),(R u1 Z211 1)⟩,⟨Z1141,Z4640,Z7738,Z1141⟩,⟨(R u104 Z2075 104),Z5486,(R u104 Z2075 104),(R u104 Z2075 104)⟩,⟨(R u63 Z2808 63),Z6122,(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨(R u104 (R u88 Z399 88) 104),Z3701,(R (R Z6987 u44 44) u94 94),(R u104 (R u88 Z399 88) 104)⟩,⟨Z1389,Z4827,Z1389,Z1389⟩,⟨Z2303,Z5698,Z2303,Z2303⟩,⟨(R Z2987 u26 26),(R Z6406 u94 94),(R Z2987 u26 26),(R Z2987 u26 26)⟩⟩,⟨⟨(R u79 Z659 79),Z3878,(R Z7127 u94 94),(R u79 Z659 79)⟩,⟨(R Z1631 u24 24),Z5124,(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R (R Z2479 u40 40) u44 44),(R Z5820 u106 106),(R (R Z2479 u40 40) u44 44),(R (R Z2479 u40 40) u44 44)⟩,⟨(R u63 Z3137 63),(R Z6584 u44 44),(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R u15 Z767 15),Z4320,(R Z7592 u44 44),(R u15 Z767 15)⟩,⟨(R u104 Z1862 104),Z5360,(R u104 Z1862 104),(R u104 Z1862 104)⟩,⟨(R u20 Z2656 20),(R Z5996 u4 4),(R u20 Z2656 20),(R u20 Z2656 20)⟩,⟨(R u127 Z3259 127),(R Z6729 u4 4),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R u127 Z3296 127),(R Z6770 u4 4),(R u65 Z27 65)⟩,⟨Z937,Z4460,(R Z7639 u94 94),Z937⟩,⟨(R u104 (R u102 Z1952 102) 104),(R Z5398 u106 106),(R u104 (R u102 Z1952 102) 104),(R u104 (R u102 Z1952 102) 104)⟩,⟨(R Z2699 u84 84),Z6030,(R Z2699 u84 84),(R Z2699 u84 84)⟩⟩,⟨⟨(R Z272 u38 38),Z3572,(R Z6872 u4 4),(R Z272 u38 38)⟩,⟨(R u88 Z1223 88),Z4704,Z7766,(R u88 Z1223 88)⟩,⟨Z2142,Z5594,Z2142,Z2142⟩,⟨Z2860,Z6158,Z2860,Z2860⟩⟩,⟨⟨Z459,Z3756,Z7034,Z459⟩,⟨Z1447,(R Z4861 u106 106),Z1447,Z1447⟩,⟨Z2345,Z5731,Z2345,Z2345⟩,⟨(R u63 Z3037 63),Z6472,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z710,Z4008,(R Z7165 u44 44),Z710⟩,⟨(R u102 Z1751 102),Z5153,(R u102 Z1751 102),(R u102 Z1751 102)⟩,⟨(R u113 Z2531 113),(R Z5849 u106 106),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3194,Z6660,Z3194,Z3194⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3375,(R Z6792 u4 4),(R u65 Z70 65)⟩,⟨Z1046,Z4521,Z7683,Z1046⟩,⟨Z1989,Z5417,Z1989,Z1989⟩,⟨(R u113 Z2744 113),Z6062,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u15 Z308 15),Z3618,(R Z6890 u94 94),(R u15 Z308 15)⟩,⟨(R u90 Z1262 90),Z4763,(R Z7811 u44 44),(R u90 Z1262 90)⟩,⟨Z2209,Z5631,Z2209,Z2209⟩,⟨(R u104 (R u88 Z2904 88) 104),(R Z6276 u44 44),(R u104 (R u88 Z2904 88) 104),(R u104 (R u88 Z2904 88) 104)⟩⟩,⟨⟨(R u15 Z525 15),Z3814,(R Z7077 u44 44),(R u15 Z525 15)⟩,⟨Z1503,Z4900,Z1503,Z1503⟩,⟨(R Z2373 u38 38),Z5749,(R Z2373 u38 38),(R Z2373 u38 38)⟩,⟨(R Z3092 u44 44),(R (R Z6515 u44 44) u94 94),(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨(R u15 Z735 15),Z4160,Z7417,(R u15 Z735 15)⟩,⟨Z1808,(R Z5177 u106 106),Z1808,Z1808⟩,⟨(R u113 (R u82 Z2571 82) 113),Z5869,(R u113 (R u82 Z2571 82) 113),(R u113 (R u82 Z2571 82) 113)⟩,⟨Z3224,(R Z6686 u44 44),Z3224,Z3224⟩⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),Z3437,(R Z6826 u4 4),(R (R Z188 u76 76) u84 84)⟩,⟨Z1085,Z4560,(R (R Z7725 u44 44) u94 94),Z1085⟩,⟨(R u104 Z2063 104),Z5460,(R u104 Z2063 104),(R u104 Z2063 104)⟩,⟨(R u102 Z2787 102),Z6095,(R u102 Z2787 102),(R u102 Z2787 102)⟩⟩,⟨⟨(R (R (R Z376 u4 4) u24 24) u40 40),Z3661,(R Z6966 u44 44),(R (R (R Z376 u4 4) u24 24) u40 40)⟩,⟨(R u90 (R u82 Z1334 82) 90),Z4800,Z7849,(R u90 (R u82 Z1334 82) 90)⟩,⟨Z2273,Z5661,Z2273,Z2273⟩,⟨(R u113 Z2955 113),Z6318,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u15 Z621 15),Z3858,Z7112,(R u15 Z621 15)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5087,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z5776,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3116,Z6555,Z3116,Z3116⟩⟩,⟨⟨(R u79 Z754 79),Z4284,(R Z7481 u44 44),(R u79 Z754 79)⟩,⟨(R u104 Z1850 104),Z5340,(R u104 Z1850 104),(R u104 Z1850 104)⟩,⟨(R u113 Z2624 113),(R Z5970 u4 4),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨(R u63 Z3247 63),(R Z6715 u4 4),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3514,(R Z6845 u4 4),(R u65 Z225 65)⟩,⟨(R Z1154 u24 24),(R Z4656 u106 106),(R Z7743 u44 44),(R Z1154 u24 24)⟩,⟨Z2084,(R Z5490 u106 106),Z2084,Z2084⟩,⟨(R u63 Z2820 63),(R Z6128 u94 94),(R u63 Z2820 63),(R u63 Z2820 63)⟩⟩,⟨⟨(R u1 Z414 1),Z3710,Z6992,(R u1 Z414 1)⟩,⟨Z1394,Z4837,Z1394,Z1394⟩,⟨Z2316,Z5705,Z2316,Z2316⟩,⟨(R Z2991 u26 26),Z6414,(R Z2991 u26 26),(R Z2991 u26 26)⟩⟩,⟨⟨Z676,Z3882,(R Z7132 u44 44),Z676⟩,⟨(R Z1655 u94 94),(R Z5131 u106 106),(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R u104 Z2498 104),Z5828,(R u104 Z2498 104),(R u104 Z2498 104)⟩,⟨(R u127 Z3152 127),Z6595,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u79 Z788 79),Z4340,Z7596,(R u79 Z788 79)⟩,⟨Z1871,(R Z5366 u106 106),Z1871,Z1871⟩,⟨(R u20 Z2663 20),(R Z6007 u4 4),(R u20 Z2663 20),(R u20 Z2663 20)⟩,⟨Z3264,(R Z6735 u4 4),Z3264,Z3264⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39576 ok39576)
