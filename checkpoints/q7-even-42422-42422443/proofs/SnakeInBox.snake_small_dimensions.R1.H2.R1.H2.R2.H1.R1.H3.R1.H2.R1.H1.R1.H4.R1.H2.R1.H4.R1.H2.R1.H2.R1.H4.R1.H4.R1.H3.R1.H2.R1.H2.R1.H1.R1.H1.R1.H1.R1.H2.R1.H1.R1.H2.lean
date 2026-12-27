import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s31636 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3326229) (lf 846758097832935444) (lf 57349)) (node (lf 127005875314855) (lf 864776894657298448) (lf 9002893911361545863218) (lf 127005875314855)) (node (lf 1459221260487139394) (lf 131953610063926) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 15638241477) (lf 127558314950704) (lf 15638241477) (lf 15638241477))) (node (node (lf 2885804043) (lf 3293511) (lf 909818389160312868) (lf 2885804043)) (node (lf 7315365937) (lf 1135020364117164048) (lf 7315365937) (lf 7315365937)) (node (lf 62128917192721) (lf 8855392031758801862734) (lf 62128917192721) (lf 62128917192721)) (node (lf 1135039063399416036) (lf 1062960569982378058) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 5704458261) (lf 3178869) (lf 108857020432420) (lf 5704458261)) (node (lf 7852204053) (lf 113257751363608) (lf 7852204053) (lf 7852204053)) (node (lf 1761367) (lf 122605478772748) (lf 1761367) (lf 1761367)) (node (lf 1135041812513980628) (lf 846751500763267080) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 85837127663781805736280076) (lf 878297596123529256) (lf 972875381952888880) (lf 85837127663781805736280076)) (node (lf 9224227824150620029082) (lf 864783495485456424) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 53332555767837) (lf 107758515421220) (lf 53332555767837) (lf 53332555767837)) (node (lf 1007735) (lf 846767993437601804) (lf 1007735) (lf 1007735)))) (node (node (node (lf 7158066364012550996100) (lf 3522847) (lf 828743699055116308) (lf 7158066364012550996100)) (node (lf 57727649128487) (lf 1008898681950502928) (lf 945857082321141816) (lf 57727649128487)) (node (lf 118211393151111) (lf 963872582892437562) (lf 118211393151111) (lf 118211393151111)) (node (lf 16040911015) (lf 1098976173398679602) (lf 16040911015) (lf 16040911015))) (node (node (lf 3154255887) (lf 3293521) (lf 97859890708516) (lf 3154255887)) (node (lf 96218744414351) (lf 1135039055815114768) (lf 96218744414351) (lf 96218744414351)) (node (lf 133605361361107) (lf 8265105231896812109908) (lf 133605361361107) (lf 133605361361107)) (node (lf 1974385) (lf 1098997064119607384) (lf 1974385) (lf 1974385))) (node (node (lf 3691175955) (lf 3441021) (lf 129749620490276) (lf 3691175955)) (node (lf 135802102669491) (lf 7822203199355556839452) (lf 135802102669491) (lf 135802102669491)) (node (lf 9076798002144061571270) (lf 111057050353676) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 70926621024345) (lf 9002857859474782650376) (lf 70926621024345) (lf 70926621024345))) (node (node (lf 778255) (lf 100066497855542) (lf 882808885621522480) (lf 778255)) (node (lf 8389140541) (lf 1008898683561574440) (lf 8389140541) (lf 8389140541)) (node (lf 1843297) (lf 129749620613156) (lf 1843297) (lf 1843297)) (node (lf 2023663) (lf 118753161773068) (lf 2023663) (lf 2023663)))) (node (node (node (lf 1006706695) (lf 3375413) (lf 801722102901522452) (lf 1006706695)) (node (lf 128105521160359) (lf 954863182198259728) (lf 945863680062013508) (lf 128105521160359)) (node (lf 15772377291) (lf 1008911877701107776) (lf 15772377291) (lf 15772377291)) (node (lf 132506789388457) (lf 1044938474623066172) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 18143082815497) (lf 3391835) (lf 891810587452260388) (lf 18143082815497)) (node (lf 4362477585) (lf 11677319192) (lf 4362477585) (lf 4362477585)) (node (lf 64327672045651) (lf 1080987063925211232) (lf 64327672045651) (lf 64327672045651)) (node (lf 140753663541484) (lf 972852292208394248) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 84626873552489231146975240) (lf 107214061027344) (lf 846767993437683750) (lf 84626873552489231146975240)) (node (lf 66524816023607) (lf 8043708243428550230044) (lf 66524816023607) (lf 66524816023607)) (node (lf 12691792317210438565912) (lf 81370236190740) (lf 12691792317210438565912) (lf 12691792317210438565912)) (node (lf 16980599003) (lf 747678904554258444) (lf 16980599003) (lf 16980599003))) (node (node (lf 8191210140627507527822) (lf 16912769148) (lf 1098986069003108400) (lf 8191210140627507527822)) (node (lf 532543) (lf 864786794020339758) (lf 532543) (lf 532543)) (node (lf 876647) (lf 122606687322150) (lf 876647) (lf 876647)) (node (lf 8657969217) (lf 1062950674377408524) (lf 8657969217) (lf 8657969217)))) (node (node (node (lf 13745036271623) (lf 3408193) (lf 882786896999645204) (lf 13745036271623)) (node (lf 1053944578863022218) (lf 981890277923356688) (lf 8707908156658962727000) (lf 1053944578863022218)) (node (lf 61028197556295) (lf 123159664394326) (lf 61028197556295) (lf 61028197556295)) (node (lf 15906726059) (lf 909835982755938374) (lf 15906726059) (lf 15906726059))) (node (node (lf 82814444134824463330082835) (lf 3195235) (lf 1098979471933243428) (lf 82814444134824463330082835)) (node (lf 1089973376418857106) (lf 102262634922008) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 119311307530437) (lf 1004400582565707784) (lf 119311307530437) (lf 119311307530437)) (node (lf 16309182643) (lf 882780298319003656) (lf 16309182643) (lf 16309182643))) (node (node (lf 12550627475) (lf 95668450738200) (lf 93463857463338) (lf 12550627475)) (node (lf 105565532897448) (lf 7600842277067709333544) (lf 105565532897448) (lf 105565532897448)) (node (lf 104576584825608357357961242) (lf 1044916484390510612) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 114852675792886373586534460) (lf 3221520396) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 319523) (lf 100059182202896) (lf 1098993765584617520) (lf 319523)) (node (lf 141300197728441) (lf 8265105211006091182126) (lf 141300197728441) (lf 141300197728441)) (node (lf 1990851) (lf 122608163455024) (lf 1990851) (lf 1990851)) (node (lf 3318163) (lf 118753162035212) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 155655) (lf 3490073) (lf 81369229459476) (lf 155655)) (node (lf 6715398561535624495238) (lf 981870486713761808) (lf 1098976173398655026) (lf 6715398561535624495238)) (node (lf 11953940565910645915652) (lf 1008906380142968886) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 1099008067021611204) (lf 134148203995184) (lf 1099008067021611204) (lf 1099008067021611204))) (node (node (lf 11476787339) (lf 3244363) (lf 1062940778772611108) (lf 11476787339)) (node (lf 7315169293) (lf 116556286296080) (lf 7315169293) (lf 7315169293)) (node (lf 12396716473473078771728) (lf 8855401038958056620110) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 7449960527) (lf 972892974609006674) (lf 7449960527) (lf 7449960527))) (node (node (lf 117108525670533) (lf 3252619) (lf 1062958370958917668) (lf 117108525670533)) (node (lf 7852040213) (lf 119854821228568) (lf 7852040213) (lf 7852040213)) (node (lf 65426915254343) (lf 93464864047116) (lf 65426915254343) (lf 65426915254343)) (node (lf 8121147447) (lf 74772965097480) (lf 8121147447) (lf 8121147447))) (node (node (lf 87971467575444) (lf 107213658980392) (lf 1098976173398310960) (lf 87971467575444)) (node (lf 4362575931) (lf 119858042454056) (lf 4362575931) (lf 4362575931)) (node (lf 12839366271999406669852) (lf 122608834625572) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 974943) (lf 828755793682972684) (lf 974943) (lf 974943)))) (node (node (node (lf 4630585349) (lf 3326247) (lf 909808493555744788) (lf 4630585349)) (node (lf 31339370061861) (lf 819750793317302288) (lf 7969939296925250109496) (lf 31339370061861)) (node (lf 1035945575395639430) (lf 113262583201856) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 9076870068535266164902) (lf 909828284765167672) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 5301985295) (lf 3227987) (lf 108856349163556) (lf 5301985295)) (node (lf 855780147877691534) (lf 10469212184) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 133605092909203) (lf 8855446078252865290324) (lf 133605092909203) (lf 133605092909203)) (node (lf 62129722695729) (lf 134148203995228) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 12282159239) (lf 3383707) (lf 1098993765584617508) (lf 12282159239)) (node (lf 135801968320663) (lf 783712105122873372) (lf 135801968320663) (lf 135801968320663)) (node (lf 9076798001593970114710) (lf 118753631862796) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 113643491687329514818043960) (lf 1044909887320621064) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 1319055) (lf 1080966176089964602) (lf 945859281344233520) (lf 1319055)) (node (lf 8389107741) (lf 7600878309163263246382) (lf 8389107741) (lf 8389107741)) (node (lf 106390194929471084095537232) (lf 1004396186532397094) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (node (lf 1958079) (lf 134148203610124) (lf 1958079) (lf 1958079)))) (node (node (node (lf 4765048839) (lf 3408183) (lf 7305739396888977145876) (lf 4765048839)) (node (lf 127555698237606) (lf 100063611633680) (lf 1098986069003305028) (lf 127555698237606)) (node (lf 15906463941) (lf 119860592590926) (lf 15906463941) (lf 15906463941)) (node (lf 128108541542568) (lf 1004411581708681284) (lf 128108541542568) (lf 128108541542568))) (node (node (lf 44533509398541) (lf 3244381) (lf 1044932977064558628) (lf 44533509398541)) (node (lf 62125695639569) (lf 981880382318559256) (lf 62125695639569) (lf 62125695639569)) (node (lf 64327135158293) (lf 122608700391487) (lf 64327135158293) (lf 64327135158293)) (node (lf 7852679251) (lf 666607514862911496) (lf 7852679251) (lf 7852679251))) (node (node (lf 84628054252200188107194376) (lf 107214866432016) (lf 1044926379994775590) (lf 84628054252200188107194376)) (node (lf 8120705081) (lf 8265096193911231774748) (lf 8120705081) (lf 8120705081)) (node (lf 123159866687700) (lf 882786897200971796) (lf 123159866687700) (lf 123159866687700)) (node (lf 16846250203) (lf 828743699054886924) (lf 16846250203) (lf 16846250203))) (node (node (lf 4362346525) (lf 116556286296131) (lf 1098987168514752560) (lf 4362346525)) (node (lf 1581247) (lf 131953073193006) (lf 1581247) (lf 1581247)) (node (lf 942187) (lf 105014769352746) (lf 942187) (lf 942187)) (node (lf 17249050817) (lf 909830483788398604) (lf 17249050817) (lf 17249050817)))) (node (node (node (lf 9740061028098481635332) (lf 3522881) (lf 81370035126292) (lf 9740061028098481635332)) (node (lf 3288686605) (lf 13825064976) (lf 3288686605) (lf 3288686605)) (node (lf 131405532717255) (lf 123159932829786) (lf 131405532717255) (lf 131405532717255)) (node (lf 16846250155) (lf 1004421477447696454) (lf 16846250155) (lf 16846250155))) (node (node (lf 14161191059) (lf 3309929) (lf 103359462211620) (lf 14161191059)) (node (lf 7852204083) (lf 13825064984) (lf 7852204083) (lf 7852204083)) (node (lf 117112149942421) (lf 909801897895477256) (lf 117112149942421) (lf 117112149942421)) (node (lf 8121131123) (lf 1044909887320260616) (lf 8121131123) (lf 8121131123))) (node (node (lf 14698373275) (lf 10939727896) (lf 1098971775351783466) (lf 14698373275)) (node (lf 94905178124558541550665770) (lf 8855220874082240544808) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1126021967331868874) (lf 1099000914557960212) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 141304224719085) (lf 107756703219724) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 1466531) (lf 113254932348944) (lf 1098997064119550000) (lf 1466531)) (node (lf 9445602264933595545760) (lf 981880384332185646) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 7315726437) (lf 122608834625584) (lf 7315726437) (lf 7315726437)) (node (lf 3211529) (lf 115454895603724) (lf 3211529) (lf 3211529))))) (node (node (node (node (lf 1138821) (lf 3440925) (lf 1044916484390027284) (lf 1138821)) (node (lf 8486322024707295297670) (lf 1134992876326060048) (lf 7453376419664914595896) (lf 8486322024707295297670)) (node (lf 1026937276495052932) (lf 116560715481146) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 7047274567) (lf 1004410480989077554) (lf 7047274567) (lf 7047274567))) (node (node (lf 13624500363) (lf 3359055) (lf 828755793682972708) (lf 13624500363)) (node (lf 11068532865974057336844) (lf 1008926169741606928) (lf 11068532865974057336844) (lf 11068532865974057336844)) (node (lf 63228026183699) (lf 8855419053356566134862) (lf 63228026183699) (lf 63228026183699)) (node (lf 16175194319) (lf 1044950569250971730) (lf 16175194319) (lf 16175194319))) (node (node (lf 116558232961156) (lf 3449251) (lf 972888576092618788) (lf 116558232961156)) (node (lf 1499191) (lf 1135030259721961496) (lf 1499191) (lf 1499191)) (node (lf 119311441748167) (lf 14965669900) (lf 119311441748167) (lf 119311441748167)) (node (lf 16577880247) (lf 9002812823478508863496) (lf 16577880247) (lf 16577880247))) (node (node (lf 103364831715476) (lf 954858784151683107) (lf 909828284765110320) (lf 103364831715476)) (node (lf 4094124061) (lf 138549740404776) (lf 4094124061) (lf 4094124061)) (node (lf 794719) (lf 115455096930340) (lf 794719) (lf 794719)) (node (lf 2105595) (lf 93464662720524) (lf 2105595) (lf 2105595)))) (node (node (node (lf 2483200005) (lf 3391789) (lf 81370034864148) (lf 2483200005)) (node (lf 57728185999397) (lf 954858784151683088) (lf 7969876248729490063420) (lf 57728185999397)) (node (lf 12175328519692063694914) (lf 123158187999296) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 66528037642341) (lf 1098979471933562936) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 11745222791) (lf 3359063) (lf 118753161773092) (lf 11745222791)) (node (lf 3288719401) (lf 1134992876326060056) (lf 3288719401) (lf 3288719401)) (node (lf 8929206032956583854226) (lf 1135023662652391508) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 111225898279995991999184944) (lf 1099008059235991647) (lf 111225898279995991999184944) (lf 111225898279995991999184944))) (node (node (lf 13745439023113) (lf 3539327) (lf 127550328897572) (lf 13745439023113)) (node (lf 9076653869361651826838) (lf 113260167282716) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 66526963769431) (lf 127558314950668) (lf 66526963769431) (lf 66526963769431)) (node (lf 8389615731) (lf 8560262102494514708488) (lf 8389615731) (lf 8389615731))) (node (node (lf 1269903) (lf 1135012670153392192) (lf 1062952873400696880) (lf 1269903)) (node (lf 139100906021021) (lf 8855256906177794457646) (lf 139100906021021) (lf 139100906021021)) (node (lf 106390194929471083827036192) (lf 1004403883113906214) (lf 106390194929471083827036192) (lf 106390194929471083827036192)) (node (lf 8658067577) (lf 882806686598234124) (lf 8658067577) (lf 8658067577)))) (node (node (node (lf 13355786375) (lf 3359035) (lf 7969822183543728963604) (lf 13355786375)) (node (lf 127555698237576) (lf 981886979388424208) (lf 118753430536272) (lf 127555698237576)) (node (lf 1933514) (lf 138552290541646) (lf 1933514) (lf 1933514)) (node (lf 8255283307) (lf 1004418178778546244) (lf 8255283307) (lf 8255283307))) (node (node (lf 82209907429036952849072136) (lf 3375457) (lf 891813885987192868) (lf 82209907429036952849072136)) (node (lf 3959873587) (lf 1135002771930857496) (lf 3959873587) (lf 3959873587)) (node (lf 64327403610181) (lf 122604673400840) (lf 64327403610181) (lf 64327403610181)) (node (lf 16577896691) (lf 666607517815701512) (lf 16577896691) (lf 16577896691))) (node (node (lf 3959644179) (lf 119859854393360) (lf 7453313359374526644262) (lf 3959644179)) (node (lf 35737953443865) (lf 8043744272225569259548) (lf 35737953443865) (lf 35737953443865)) (node (lf 15034163414) (lf 1004413777510744084) (lf 15034163414) (lf 15034163414)) (node (lf 2072701) (lf 81369229328396) (lf 2072701) (lf 2072701))) (node (node (lf 6509830169) (lf 123158389522528) (lf 118753162035248) (lf 6509830169)) (node (lf 1581121) (lf 8265069182209072152622) (lf 1581121) (lf 1581121)) (node (lf 1990885) (lf 1004411579963850794) (lf 1990885) (lf 1990885)) (node (lf 1157563658807279808) (lf 1044938474622779404) (lf 1157563658807279808) (lf 1157563658807279808)))) (node (node (node (lf 92368171745412) (lf 3227973) (lf 9002956945263654748180) (lf 92368171745412)) (node (lf 7315218469) (lf 15033171984) (lf 7315218469) (lf 7315218469)) (node (lf 1071978770998051014) (lf 131956428636256) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 13429788193594314408036) (lf 1062972120894373958) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 14161240211) (lf 3285391) (lf 1044938474622779428) (lf 14161240211)) (node (lf 3422855189) (lf 15033171992) (lf 3422855189) (lf 3422855189)) (node (lf 134704738771093) (lf 74773166784520) (lf 134704738771093) (lf 134704738771093)) (node (lf 8389566549) (lf 6789149491433807593480) (lf 8389566549) (lf 8389566549))) (node (node (lf 51129505521677) (lf 878297595318222876) (lf 7969840210036866383914) (lf 51129505521677)) (node (lf 103916399648923) (lf 8855256902879259574312) (lf 103916399648923) (lf 103916399648923)) (node (lf 9224371956382669815962) (lf 12818186276) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 1153060609606975724) (lf 115454224138252) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 88858040197222780681601030) (lf 123151744958480) (lf 1062977062656868400) (lf 88858040197222780681601030)) (node (lf 581699) (lf 1080959576134516782) (lf 581699) (lf 581699)) (node (lf 7852630117) (lf 6375997488) (lf 7852630117) (lf 7852630117)) (node (lf 3326221) (lf 134148203970572) (lf 3326221) (lf 3326221))))) (node (node (node (node (lf 1204359) (lf 3408159) (lf 6936723450620822208532) (lf 1204359)) (node (lf 22542605918217) (lf 11274616848) (lf 7748542339243313807416) (lf 22542605918217)) (node (lf 12027736546106338197510) (lf 138550948364346) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 16577798375) (lf 122607492628530) (lf 16577798375) (lf 16577798375))) (node (node (lf 1140957189) (lf 3178833) (lf 972870983906312228) (lf 1140957189)) (node (lf 25841409253391) (lf 1080987063388209168) (lf 25841409253391) (lf 25841409253391)) (node (lf 102158438020455122562727954) (lf 1080977168320561230) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 16040911055) (lf 118753631895640) (lf 16040911055) (lf 16040911055))) (node (node (lf 1677910035) (lf 3219847) (lf 115454224498724) (lf 1677910035)) (node (lf 93696104730989123407855638) (lf 8855193845887406506012) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 119311441649815) (lf 107758515421196) (lf 119311441649815) (lf 119311441649815)) (node (lf 1112522164304265398) (lf 8560117987306438590472) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 221207) (lf 95668451344430) (lf 101161244229680) (lf 221207)) (node (lf 532541) (lf 9298113868637915480104) (lf 532541) (lf 532541)) (node (lf 1843423) (lf 6376095780) (lf 1843423) (lf 1843423)) (node (lf 2105535) (lf 101158828245004) (lf 2105535) (lf 2105535)))) (node (node (node (lf 13221568645) (lf 3408175) (lf 6789203541226405904404) (lf 13221568645)) (node (lf 57727649128457) (lf 95665565057040) (lf 9002983988851651575868) (lf 57727649128457)) (node (lf 99740291233317385788735498) (lf 7896134310629814681664) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 13282196222757368004648) (lf 1004413780195098684) (lf 13282196222757368004648) (lf 13282196222757368004648))) (node (node (lf 9346855575561) (lf 3178841) (lf 134148203610148) (lf 9346855575561)) (node (lf 62125695688721) (lf 1080956277062172696) (lf 62125695688721) (lf 62125695688721)) (node (lf 48933972369477) (lf 9298140915524447191126) (lf 48933972369477) (lf 48933972369477)) (node (lf 141303419347177) (lf 74770012012552) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 31337759285257) (lf 107212852920336) (lf 1099005860212703268) (lf 31337759285257)) (node (lf 3825655849) (lf 123155772080156) (lf 3825655849) (lf 3825655849)) (node (lf 53332287332377) (lf 81370236092436) (lf 53332287332377) (lf 53332287332377)) (node (lf 8255332443) (lf 1098953083654471688) (lf 8255332443) (lf 8255332443))) (node (node (lf 1564823) (lf 16107044899) (lf 972885277557686320) (lf 1564823)) (node (lf 1135012671898730652) (lf 8855274920576303972398) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 1153045214564909216) (lf 1004413778718703654) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 8658034801) (lf 945857082320945164) (lf 8658034801) (lf 8658034801)))) (node (node (node (lf 13355901063) (lf 3506491) (lf 7969840197942238478356) (lf 13355901063)) (node (lf 129205167055019) (lf 1135009369000722448) (lf 972892974407680082) (lf 129205167055019)) (node (lf 44535523139655) (lf 131955623329876) (lf 44535523139655) (lf 44535523139655)) (node (lf 7181262891) (lf 1044942872669577284) (lf 7181262891) (lf 7181262891))) (node (node (lf 5570207763) (lf 3490145) (lf 972878680487821348) (lf 5570207763)) (node (lf 133603213598867) (lf 1008906378532012056) (lf 133603213598867) (lf 133603213598867)) (node (lf 51132995510293) (lf 122604673597448) (lf 51132995510293) (lf 51132995510293)) (node (lf 16577880275) (lf 74770012209160) (lf 16577880275) (lf 16577880275))) (node (node (lf 10537361555) (lf 10939727888) (lf 801734195516145706) (lf 10537361555)) (node (lf 105565532897448) (lf 9298167905236374257692) (lf 105565532897448) (lf 105565532897448)) (node (lf 51133398278171) (lf 972858889748545556) (lf 51133398278171) (lf 51133398278171)) (node (lf 68727329235005) (lf 1062930883167813644) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 12953329821) (lf 138549404860536) (lf 134148203872304) (lf 12953329821)) (node (lf 96718788228421268288241696) (lf 8265096203806836424750) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 1990887) (lf 1044928579018416170) (lf 1990887) (lf 1990887)) (node (lf 3219847) (lf 1062957271447273484) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1138699) (lf 3162439) (lf 91262686642212) (lf 1138699)) (node (lf 4094042149) (lf 954876376337989648) (lf 4094042149) (lf 4094042149)) (node (lf 8781650092016033906830) (lf 138554572243056) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 139104396091621) (lf 972888576562495562) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 1677893651) (lf 3457393) (lf 1044942872669356068) (lf 1677893651)) (node (lf 4094107669) (lf 963883575726948376) (lf 4094107669) (lf 4094107669)) (node (lf 1098997070630109332) (lf 1062972116733624328) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 1135041812513980628) (lf 765686706665242632) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 51131384569869) (lf 1080953531236483100) (lf 828760191729549360) (lf 51131384569869)) (node (lf 102816351084699) (lf 105564391079976) (lf 102816351084699) (lf 102816351084699)) (node (lf 68725718605909) (lf 105015708942372) (lf 68725718605909) (lf 68725718605909)) (node (lf 1139548161054703804) (lf 129749620129804) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 100617059377319) (lf 756690501989793808) (lf 9002839868166017318962) (lf 100617059377319)) (node (lf 1630403) (lf 8855301946572114755638) (lf 1630403) (lf 1630403)) (node (lf 7852564517) (lf 122610042732592) (lf 7852564517) (lf 7852564517)) (node (lf 3490065) (lf 765693303332306964) (lf 3490065) (lf 3490065)))))) (node (node (node (node (node (lf 90117) (lf 3375385) (lf 882786895388770324) (lf 90117)) (node (lf 127004935774343) (lf 10469212176) (lf 9002902918560800620594) (lf 127004935774343)) (node (lf 1459212463387459588) (lf 138550679928886) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 16443613413) (lf 129749620351024) (lf 16443613413) (lf 16443613413))) (node (node (lf 2885902347) (lf 3342663) (lf 91264834125860) (lf 2885902347)) (node (lf 7315267597) (lf 981901273039798288) (lf 7315267597) (lf 7315267597)) (node (lf 1513271053890756686) (lf 954876378753957966) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 1957999) (lf 1098989367538212938) (lf 1957999) (lf 1957999))) (node (node (lf 5704491029) (lf 3195253) (lf 945864778902454308) (lf 5704491029)) (node (lf 4093943829) (lf 116556286296088) (lf 4093943829) (lf 4093943829)) (node (lf 48934106587207) (lf 14965571596) (lf 48934106587207) (lf 48934106587207)) (node (lf 138554908639444) (lf 882780298319101960) (lf 138554908639444) (lf 138554908639444))) (node (node (lf 85837127663781805736230924) (lf 837761900606865448) (lf 97862709297200) (lf 85837127663781805736230924)) (node (lf 9224227824150619963546) (lf 113260972589096) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 68725987057693) (lf 122608700391460) (lf 68725987057693) (lf 68725987057693)) (node (lf 1007727) (lf 1062940778772611084) (lf 1007727) (lf 1007727)))) (node (node (node (lf 872488965) (lf 3162407) (lf 846758097833033748) (lf 872488965)) (node (lf 31338833174537) (lf 1080956277062172688) (lf 972878680488017976) (lf 31338833174537)) (node (lf 1035945575865442498) (lf 981886981401952314) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 16577781959) (lf 1099000916571226162) (lf 16577781959) (lf 16577781959))) (node (node (lf 5301739535) (lf 3342673) (lf 101158828245028) (lf 5301739535)) (node (lf 131403384971431) (lf 138546787581968) (lf 131403384971431) (lf 131403384971431)) (node (lf 120410819158163) (lf 8265123246295321624660) (lf 120410819158163) (lf 120410819158163)) (node (lf 62129856946281) (lf 1099000919121363032) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 5838921751) (lf 3506557) (lf 134148203872292) (lf 5838921751)) (node (lf 101717107859607) (lf 8043564128240474112028) (lf 101717107859607) (lf 101717107859607)) (node (lf 8191327264458147414166) (lf 14965932044) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 66527500640313) (lf 8560172030501967134728) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 86441664369572614215221262) (lf 107214598504502) (lf 891816085010481200) (lf 86441664369572614215221262)) (node (lf 68723839311901) (lf 1080956277599633448) (lf 68723839311901) (lf 68723839311901)) (node (lf 53332555800657) (lf 129757338239012) (lf 53332555800657) (lf 53332555800657)) (node (lf 2023647) (lf 6174408716) (lf 2023647) (lf 2023647)))) (node (node (node (lf 1543577607) (lf 3391797) (lf 8560090972305744085012) (lf 1543577607)) (node (lf 128104447402121) (lf 981884780365135888) (lf 9002956971651933814852) (lf 128104447402121)) (node (lf 14698504331) (lf 1080969471739166784) (lf 14698504331) (lf 14698504331)) (node (lf 131957033582820) (lf 1062952873400983612) (lf 131957033582820) (lf 131957033582820))) (node (node (lf 26939175837705) (lf 3490139) (lf 97861903990820) (lf 26939175837705)) (node (lf 7583834161) (lf 927837185984806936) (lf 7583834161) (lf 7583834161)) (node (lf 51132995624981) (lf 9298240000213807661152) (lf 51132995624981) (lf 51132995624981)) (node (lf 140753663541480) (lf 74772964802568) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 84628054252200188107210772) (lf 100066497314832) (lf 891803990382477350) (lf 84628054252200188107210772)) (node (lf 66524279136281) (lf 8855364982673246896156) (lf 66524279136281) (lf 66524279136281)) (node (lf 103972048137830297584173080) (lf 122605479002132) (lf 103972048137830297584173080) (lf 103972048137830297584173080)) (node (lf 16980598971) (lf 765693303332175884) (lf 16980598971) (lf 16980598971))) (node (node (lf 1318945) (lf 16912449603) (lf 108857020432432) (lf 1318945)) (node (lf 516155) (lf 116559910174766) (lf 516155) (lf 516155)) (node (lf 942183) (lf 1062972118746890278) (lf 942183) (lf 942183)) (node (lf 8657838145) (lf 1098979471933243404) (lf 8657838145) (lf 8657838145)))) (node (node (node (lf 13745036271621) (lf 3440961) (lf 9002893894868871446548) (lf 13745036271621)) (node (lf 8633913991695749628042) (lf 1008911876090232848) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 43435743043599) (lf 131955757547606) (lf 43435743043599) (lf 43435743043599)) (node (lf 16040943819) (lf 1004413780866187334) (lf 16040943819) (lf 16040943819))) (node (node (lf 10134659219) (lf 3309923) (lf 882808885621522468) (lf 10134659219)) (node (lf 4094107699) (lf 12885426200) (lf 4094107699) (lf 4094107699)) (node (lf 134704738771155) (lf 1004410478170505224) (lf 134704738771155) (lf 134704738771155)) (node (lf 9224480056519836713138) (lf 74772159692808) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 14698111123) (lf 107214061027352) (lf 972870983906361386) (lf 14698111123)) (node (lf 12886417576) (lf 7822203205952626606120) (lf 12886417576) (lf 12886417576)) (node (lf 104576584825608357357895706) (lf 1062930883168428052) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 139105067245805) (lf 97859890610188) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 417827) (lf 102258473893904) (lf 118753430536240) (lf 417827)) (node (lf 141300197728417) (lf 963865985822670894) (lf 141300197728417) (lf 141300197728417)) (node (lf 1990819) (lf 107758515421232) (lf 1990819) (lf 1990819)) (node (lf 3326211) (lf 6174670860) (lf 3326211) (lf 3326211))))) (node (node (node (node (lf 286739) (lf 3244315) (lf 945837291111481364) (lf 286739)) (node (lf 8486322024707362447522) (lf 1008892084880637968) (lf 9003056040948131495986) (lf 8486322024707362447522)) (node (lf 15369674949) (lf 1080963974181027894) (lf 15369674949) (lf 15369674949)) (node (lf 1892455) (lf 1004403883919212594) (lf 1892455) (lf 1892455))) (node (node (lf 13624270987) (lf 3260747) (lf 1098969576328445988) (lf 13624270987)) (node (lf 7315365901) (lf 1135023662652096528) (lf 7315365901) (lf 7315365901)) (node (lf 12396716473473078771728) (lf 963883578008715342) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 7449731119) (lf 1004421478253002834) (lf 7449731119) (lf 7449731119))) (node (node (lf 85771907383428) (lf 3375481) (lf 1098987168514752548) (lf 85771907383428)) (node (lf 11363716799950966112292) (lf 1135026961187029016) (lf 11363716799950966112292) (lf 11363716799950966112292)) (node (lf 48934106488855) (lf 122606955347980) (lf 48934106488855) (lf 48934106488855)) (node (lf 7986798647) (lf 1044909887320358920) (lf 7986798647) (lf 7986798647))) (node (node (lf 846764701413228692) (lf 819750800632234030) (lf 846777889042399280) (lf 846764701413228692)) (node (lf 4362575931) (lf 123156577386536) (lf 4362575931) (lf 4362575931)) (node (lf 12839492372788973043740) (lf 111057050353700) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 909407) (lf 846770192460890124) (lf 909407) (lf 909407)))) (node (node (node (lf 1409392645) (lf 3375401) (lf 81369229557780) (lf 1409392645)) (node (lf 26940786647049) (lf 837765192095219728) (lf 1044936275599786040) (lf 26940786647049)) (node (lf 8486466157489704943750) (lf 116561118134336) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1908841) (lf 1004418177973239864) (lf 1908841) (lf 1908841))) (node (node (lf 81605370723237347941498886) (lf 3277139) (lf 111055640854564) (lf 81605370723237347941498886)) (node (lf 1071961176664260774) (lf 981870486713761816) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 8929206034056162730178) (lf 1008922872817385556) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 62129722499121) (lf 134155384815708) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 14429642887) (lf 3408255) (lf 1044953867785797668) (lf 14429642887)) (node (lf 7010591510958326464662) (lf 9297942725255005323292) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1777753) (lf 122610042732556) (lf 1777753) (lf 1777753)) (node (lf 113643749955258445145505848) (lf 1098953083654373384) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 1564833) (lf 102265521111098) (lf 972880879511109680) (lf 1564833)) (node (lf 8389107741) (lf 7822239238048180518958) (lf 8389107741) (lf 8389107741)) (node (lf 106389051217826615441096736) (lf 122606686961702) (lf 106389051217826615441096736) (lf 106389051217826615441096736)) (node (lf 1827007) (lf 846774590507466764) (lf 1827007) (lf 1827007)))) (node (node (node (lf 9597689991) (lf 3424567) (lf 7453313349478921994260) (lf 9597689991)) (node (lf 127554691580040) (lf 1135007169977434128) (lf 8707908145663846449220) (lf 127554691580040)) (node (lf 15839346884) (lf 123159127523406) (lf 15839346884) (lf 15839346884)) (node (lf 131957033582760) (lf 909834883244310596) (lf 131957033582760) (lf 131957033582760))) (node (node (lf 44533509398537) (lf 3277149) (lf 1062947375842476068) (lf 44533509398537)) (node (lf 62126769446929) (lf 1008901980485435416) (lf 62126769446929) (lf 62126769446929)) (node (lf 51133264076869) (lf 122608834625599) (lf 51133264076869) (lf 51133264076869)) (node (lf 7852679219) (lf 6567707497755597504520) (lf 7852679219) (lf 7852679219))) (node (node (lf 1269787) (lf 105564055535632) (lf 1062940778772693030) (lf 1269787)) (node (lf 3825541145) (lf 8855392004271011168284) (lf 3825541145) (lf 3825541145)) (node (lf 123159866687700) (lf 1004410478975811604) (lf 123159866687700) (lf 123159866687700)) (node (lf 16846250171) (lf 846758097832804364) (lf 16846250171) (lf 16846250171))) (node (node (lf 6509830173) (lf 1080983768276009050) (lf 972888576092618800) (lf 6509830173)) (node (lf 1564859) (lf 11677925422) (lf 1564859) (lf 1564859)) (node (lf 106994141370981130044981282) (lf 122606955397162) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 17248952545) (lf 103359462211596) (lf 17248952545) (lf 17248952545)))) (node (node (node (lf 9740061028098951421956) (lf 3547567) (lf 1098959680724140052) (lf 9740061028098951421956)) (node (lf 7315267627) (lf 14227767312) (lf 7315267627) (lf 7315267627)) (node (lf 113813078204559) (lf 131956025983066) (lf 113813078204559) (lf 113813078204559)) (node (lf 15772246187) (lf 108858027245638) (lf 15772246187) (lf 15772246187))) (node (node (lf 12013723795) (lf 3342697) (lf 945859281344233508) (lf 12013723795)) (node (lf 4094058533) (lf 14227767320) (lf 4094058533) (lf 4094058533)) (node (lf 134704470319253) (lf 1004418174752014344) (lf 134704470319253) (lf 134704470319253)) (node (lf 68727597867093) (lf 1062924286098178056) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 8043618171440365453450) (lf 13087211544) (lf 6936777505910978658346) (lf 8043618171440365453450)) (node (lf 94905178124558541550665754) (lf 783718702192640040) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 999919527894007962) (lf 122606686879780) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 141304224719037) (lf 108856349065228) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 335909) (lf 116553869885456) (lf 127550328897584) (lf 335909)) (node (lf 1153027620231151776) (lf 8855446057362144362542) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 7852597349) (lf 111057050353712) (lf 7852597349) (lf 7852597349)) (node (lf 3293449) (lf 1098993765584617484) (lf 3293449) (lf 3293449))))) (node (node (node (node (lf 1204357) (lf 3490077) (lf 1062930883167944724) (lf 1204357)) (node (lf 1384489) (lf 783718697226534928) (lf 891813886658396216) (lf 1384489)) (node (lf 1630279) (lf 123157785346106) (lf 1630279) (lf 1630279)) (node (lf 7047274535) (lf 1004411580500721714) (lf 7047274535) (lf 7047274535))) (node (node (lf 909820593553129611) (lf 3457359) (lf 846770192460890148) (lf 909820593553129611)) (node (lf 1433647) (lf 1080983764853276688) (lf 1433647) (lf 1433647)) (node (lf 102158438020456222141603906) (lf 981897976518230094) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 16175194287) (lf 1062964968028889170) (lf 16175194287) (lf 16175194287))) (node (node (lf 954848892909928580) (lf 3506553) (lf 111056849027108) (lf 954848892909928580)) (node (lf 31339772796967) (lf 131949449314328) (lf 31339772796967) (lf 31339772796967)) (node (lf 135804250415315) (lf 122607492284428) (lf 135804250415315) (lf 135804250415315)) (node (lf 16577781975) (lf 6936804508817045258248) (lf 16577781975) (lf 16577781975))) (node (node (lf 270363) (lf 954858784151855150) (lf 101160438923312) (lf 270363)) (node (lf 8389107771) (lf 8265069178910537269288) (lf 8389107771) (lf 8389107771)) (node (lf 778331) (lf 122609640030244) (lf 778331) (lf 778331)) (node (lf 2105591) (lf 1062942977795899404) (lf 2105591) (lf 2105591)))) (node (node (node (lf 4630683653) (lf 3440941) (lf 1044916484390125588) (lf 4630683653)) (node (lf 57727112224777) (lf 981880382318559248) (lf 9002893916859104002108) (lf 57727112224777)) (node (lf 12175256455500754599946) (lf 131954281152576) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 66528037642281) (lf 1099000916973879352) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 13892706439) (lf 3424599) (lf 6174408740) (lf 13892706439)) (node (lf 4362477615) (lf 783718697226534936) (lf 4362477615) (lf 4362477615)) (node (lf 8929206034056095482002) (lf 8265123247394833252438) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 111225898279995991998988336) (lf 666607512983797768) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 48929945346069) (lf 10938941456) (lf 129749620588580) (lf 48929945346069)) (node (lf 9076653868811560468630) (lf 116558702215196) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 53332287348761) (lf 129749620613132) (lf 53332287348761) (lf 53332287348761)) (node (lf 8389615723) (lf 8707836055084459556872) (lf 8389615723) (lf 8389615723))) (node (node (lf 1564827) (lf 14227767331) (lf 1098981670956531760) (lf 1564827)) (node (lf 139101174472861) (lf 819750797746552878) (lf 139101174472861) (lf 139101174472861)) (node (lf 140752589668568) (lf 1004406082137194534) (lf 140752589668568) (lf 140752589668568)) (node (lf 8658067569) (lf 891813885987192844) (lf 8658067569) (lf 8658067569)))) (node (node (node (lf 11208351879) (lf 3391803) (lf 9002839851673342902292) (lf 11208351879)) (node (lf 1400875) (lf 1008908577555300368) (lf 1044953867785797712) (lf 1400875)) (node (lf 15839346884) (lf 117661971955796) (lf 15839346884) (lf 15839346884)) (node (lf 7315742795) (lf 972885278027612228) (lf 7315742795) (lf 7315742795))) (node (node (lf 1204243) (lf 3408225) (lf 909828284765110308) (lf 1204243)) (node (lf 102816619585683) (lf 864791188308672536) (lf 102816619585683) (lf 102816619585683)) (node (lf 48933972254741) (lf 666607518017028104) (lf 48933972254741) (lf 48933972254741)) (node (lf 16846332147) (lf 9002677715489687502856) (lf 16846332147) (lf 16846332147))) (node (node (lf 6107127827) (lf 123156241842192) (lf 828753596270444582) (lf 6107127827)) (node (lf 66524816023577) (lf 8265123215508996046876) (lf 66524816023577) (lf 66524816023577)) (node (lf 15034163412) (lf 122605479264276) (lf 15034163412) (lf 15034163412)) (node (lf 68727732084829) (lf 945837291111350284) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 4362346513) (lf 1135030262339436640) (lf 6174670896) (lf 4362346513)) (node (lf 35738222010417) (lf 8855364992568851546158) (lf 35738222010417) (lf 35738222010417)) (node (lf 1876163) (lf 1004413778987139114) (lf 1876163) (lf 1876163)) (node (lf 3162371) (lf 1062952873400696844) (lf 3162371) (lf 3162371)))) (node (node (node (lf 92368171745412) (lf 3260741) (lf 9002983966861419020308) (lf 92368171745412)) (node (lf 4093992973) (lf 16107044880) (lf 4093992973) (lf 4093992973)) (node (lf 999912930287337614) (lf 15033368672) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 139104396091627) (lf 1098987168514957382) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 14161436819) (lf 3375473) (lf 1062952873400696868) (lf 14161436819)) (node (lf 7852154917) (lf 16107044888) (lf 7852154917) (lf 7852154917)) (node (lf 134704470204565) (lf 122604674056200) (lf 134704470204565) (lf 134704470204565)) (node (lf 112434676557187077582389332) (lf 747672310303211528) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 33537050976269) (lf 819744752848519196) (lf 846770194608521258) (lf 33537050976269)) (node (lf 138001394393267) (lf 819747499211669544) (lf 138001394393267) (lf 138001394393267)) (node (lf 53332555817045) (lf 6375735332) (lf 53332555817045) (lf 53332555817045)) (node (lf 9445872513900345131196) (lf 118753161674764) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 88859811120685952419553314) (lf 131948911722512) (lf 1099005860212703280) (lf 88859811120685952419553314)) (node (lf 614467) (lf 9298239972726016966702) (lf 614467) (lf 614467)) (node (lf 7315693637) (lf 115455096930352) (lf 7315693637) (lf 7315693637)) (node (lf 3211535) (lf 1062977062656868364) (lf 3211535) (lf 3211535))))) (node (node (node (node (lf 1335431) (lf 3440927) (lf 765693303735009300) (lf 1335431)) (node (lf 57727112241189) (lf 927833887449874448) (lf 7969903268128231079992) (lf 57727112241189)) (node (lf 12027736550504384708614) (lf 927843785873408058) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 15638257863) (lf 1044932977064927282) (lf 15638257863) (lf 15638257863))) (node (node (lf 1946296333) (lf 3211601) (lf 93464662720548) (lf 1946296333)) (node (lf 91276186993368266130636814) (lf 123153356161040) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 120410953392339) (lf 9298239990318203011150) (lf 120410953392339) (lf 120410953392339)) (node (lf 16040911023) (lf 122610042765400) (lf 16040911023) (lf 16040911023))) (node (node (lf 1677910023) (lf 3375485) (lf 118753162035236) (lf 1677910023)) (node (lf 93696104730989123407757334) (lf 6715398554930970476572) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 135804250415255) (lf 122608700391436) (lf 135804250415255) (lf 135804250415255)) (node (lf 66528306077785) (lf 9002839845076273135624) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 221199) (lf 107214061633582) (lf 1044936275599491120) (lf 221199)) (node (lf 4362575901) (lf 8043744278822639026216) (lf 4362575901) (lf 4362575901)) (node (lf 1827035) (lf 14966030372) (lf 1827035) (lf 1827035)) (node (lf 2056439) (lf 103358119936012) (lf 2056439) (lf 2056439)))) (node (node (node (lf 13221666949) (lf 3440943) (lf 6936777493816350752788) (lf 13221666949)) (node (lf 57728185999369) (lf 1135002771930857488) (lf 1098981670956793916) (lf 57728185999369)) (node (lf 14698537163) (lf 8043708263219759530048) (lf 14698537163) (lf 14698537163)) (node (lf 13282196226605860044840) (lf 1004418178241675324) (lf 13282196226605860044840) (lf 13282196226605860044840))) (node (node (lf 26939175854093) (lf 3211609) (lf 828760191729549348) (lf 26939175854093)) (node (lf 4362477609) (lf 819750793317302296) (lf 4362477609) (lf 4362477609)) (node (lf 64327403610195) (lf 8855446081551400173658) (lf 64327403610195) (lf 64327403610195)) (node (lf 1153054011731837160) (lf 828737101985054728) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 48929945329673) (lf 92369915805712) (lf 1099008059235991588) (lf 48929945329673)) (node (lf 3825655833) (lf 131951865233436) (lf 3825655833) (lf 3825655833)) (node (lf 66526426865689) (lf 122605478903828) (lf 66526426865689) (lf 66526426865689)) (node (lf 8255135803) (lf 8707908112678497615880) (lf 8255135803) (lf 8255135803))) (node (node (lf 1826967) (lf 16107044931) (lf 107758314094640) (lf 1826967)) (node (lf 1135012671898730652) (lf 837765196256067630) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 843877) (lf 122606687223846) (lf 843877) (lf 843877)) (node (lf 8658034785) (lf 972878680487821324) (lf 8658034785) (lf 8658034785)))) (node (node (node (lf 13356032135) (lf 3522875) (lf 9002857866071852417044) (lf 13356032135)) (node (lf 837765199679471754) (lf 12885426192) (lf 9002984000946279481426) (lf 837765199679471754)) (node (lf 61028331806795) (lf 14228062292) (lf 61028331806795) (lf 61028331806795)) (node (lf 16040960235) (lf 1062957271447494724) (lf 16040960235) (lf 16040960235))) (node (node (lf 3422773267) (lf 3514795) (lf 101161244229668) (lf 3422773267)) (node (lf 837769598262853778) (lf 1080963973643681816) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 64327672045589) (lf 1004393985495842824) (lf 64327672045589) (lf 64327672045589)) (node (lf 16577880243) (lf 801715503818375176) (lf 16577880243) (lf 16577880243))) (node (node (lf 10537361547) (lf 13087211536) (lf 828755793683021866) (lf 10537361547)) (node (lf 105565532897448) (lf 1080949680529866780) (lf 105565532897448) (lf 105565532897448)) (node (lf 67626206978123) (lf 1004421474092253204) (lf 67626206978123) (lf 67626206978123)) (node (lf 114852675792889672658419772) (lf 1098959680723648524) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 15100813469) (lf 85763786211344) (lf 972892974139195440) (lf 15100813469)) (node (lf 96718788228421268288176160) (lf 8855392014166615818286) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 1892515) (lf 1062942977796333610) (lf 1892515) (lf 1892515)) (node (lf 3227907) (lf 1062958370958917644) (lf 3227907) (lf 3227907)))) (node (node (node (lf 1812045835) (lf 3211591) (lf 828753594659684388) (lf 1812045835)) (node (lf 3288637453) (lf 963883575726948368) (lf 3288637453) (lf 3288637453)) (node (lf 62128917192783) (lf 16912449656) (lf 62128917192783) (lf 62128917192783)) (node (lf 16175177957) (lf 1004421477716131914) (lf 16175177957) (lf 16175177957))) (node (node (lf 1946361877) (lf 3482023) (lf 1062957271447273508) (lf 1946361877)) (node (lf 7852236857) (lf 981897974504865816) (lf 7852236857) (lf 7852236857)) (node (lf 9002984002601856041108) (lf 1098953083654496264) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 138554908754148) (lf 6936741458422261956616) (lf 138554908754148) (lf 138554908754148))) (node (node (lf 85835946946058649289785356) (lf 89620667629596) (lf 846774590507466800) (lf 85835946946058649289785356)) (node (lf 138001260044443) (lf 7600923341861002149928) (lf 138001260044443) (lf 138001260044443)) (node (lf 51133398294557) (lf 103358321360932) (lf 51133398294557) (lf 51133398294557)) (node (lf 1153060609204256956) (lf 134148203511820) (lf 1153060609204256956) (lf 1153060609204256956))) (node (node (lf 96218610196615) (lf 783712100156669968) (lf 7969840214434912895026) (lf 96218610196615)) (node (lf 1663171) (lf 864791192066850870) (lf 1663171) (lf 1663171)) (node (lf 6778560549) (lf 6376095792) (lf 6778560549) (lf 6778560549)) (node (lf 3522833) (lf 81367081975828) (lf 3522833) (lf 3522833)))))) (node (node (node (node (node (lf 286725) (lf 3408153) (lf 891794094777729044) (lf 286725)) (node (lf 100617059360903) (lf 927827290380009488) (lf 1098976173398556722) (lf 100617059360903)) (node (lf 1459221259480481796) (lf 954863184614424630) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 15906676933) (lf 129755190755376) (lf 15906676933) (lf 15906676933))) (node (node (lf 5033385995) (lf 3162443) (lf 972868784883023908) (lf 5033385995)) (node (lf 4093943821) (lf 1008922871206674448) (lf 4093943821) (lf 4093943821)) (node (lf 1513262256791076880) (lf 8043744299713359953998) (lf 1513262256791076880) (lf 1513262256791076880)) (node (lf 7584211023) (lf 1099000918181838922) (lf 7584211023) (lf 7584211023))) (node (node (lf 83418980732527781374738436) (lf 3277173) (lf 972886377069330468) (lf 83418980732527781374738436)) (node (lf 7852236837) (lf 981902372551442456) (lf 7852236837) (lf 7852236837)) (node (lf 65426915254355) (lf 122606686879756) (lf 65426915254355) (lf 65426915254355)) (node (lf 2023543) (lf 74772159791112) (lf 2023543) (lf 2023543))) (node (node (lf 103914386186389) (lf 11275624488) (lf 1044932977064558640) (lf 103914386186389)) (node (lf 9224227823600260169882) (lf 116559507521576) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 68725718556701) (lf 108856349286436) (lf 68725718556701) (lf 68725718556701)) (node (lf 1007711) (lf 1098969576328445964) (lf 1007711) (lf 1007711)))) (node (node (node (lf 1409359877) (lf 3211559) (lf 882786895388868628) (lf 1409359877)) (node (lf 57728185999399) (lf 92367030124560) (lf 101161244426296) (lf 57728185999399)) (node (lf 963883583311200390) (lf 1008908579166224442) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 16577781927) (lf 1004410481391730744) (lf 16577781927) (lf 16577781927))) (node (node (lf 5301723147) (lf 3162451) (lf 103358119936036) (lf 5301723147)) (node (lf 131403384971407) (lf 783712100156669976) (lf 131403384971407) (lf 131403384971407)) (node (lf 133604958691475) (lf 981901275053113428) (lf 133604958691475) (lf 133604958691475)) (node (lf 62129856716849) (lf 127550328922204) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 12282159251) (lf 3539325) (lf 115454895603748) (lf 12282159251)) (node (lf 135802102669479) (lf 8264925057125391384604) (lf 135802102669479) (lf 135802102669479)) (node (lf 9076798002144061571222) (lf 115455096930316) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 113643749955258445950943288) (lf 972852292208951304) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 1319067) (lf 1135007172595253302) (lf 909830483788398640) (lf 1319067)) (node (lf 499741) (lf 1134999473396580392) (lf 499741) (lf 499741)) (node (lf 70925010313305) (lf 134148203995172) (lf 70925010313305) (lf 70925010313305)) (node (lf 2023615) (lf 127550328537100) (lf 2023615) (lf 2023615)))) (node (node (node (lf 2617319431) (lf 3424565) (lf 9002812830075578630164) (lf 2617319431)) (node (lf 128105521160329) (lf 1008906378532012048) (lf 972885277826285636) (lf 128105521160329)) (node (lf 129207314800843) (lf 116562057658446) (lf 129207314800843) (lf 129207314800843)) (node (lf 1080992019110461608) (lf 1099000917242314812) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 44531361882121) (lf 3178845) (lf 972875381952888868) (lf 44531361882121)) (node (lf 7583703057) (lf 954858784151683096) (lf 7583703057) (lf 7583703057)) (node (lf 64327135158341) (lf 1135039055815180400) (lf 64327135158341) (lf 64327135158341)) (node (lf 140753663525096) (lf 1062924286097981448) (lf 140753663525096) (lf 140753663525096))) (node (node (lf 84628054252196339615170568) (lf 107214597963792) (lf 91264834207782) (lf 84628054252196339615170568)) (node (lf 4362543145) (lf 927827293198991388) (lf 4362543145) (lf 4362543145)) (node (lf 12691900403601495457816) (lf 1004400583371014164) (lf 12691900403601495457816) (lf 12691900403601495457816)) (node (lf 16846315739) (lf 81367081844748) (lf 16846315739) (lf 16846315739))) (node (node (lf 2214830105) (lf 1008919577168183374) (lf 108857825738800) (lf 2214830105)) (node (lf 516151) (lf 117659421818926) (lf 516151) (lf 516151)) (node (lf 843843) (lf 1098969576328912934) (lf 843843) (lf 843843)) (node (lf 17249050865) (lf 882808885621522444) (lf 17249050865) (lf 17249050865)))) (node (node (node (lf 22541666230281) (lf 3473729) (lf 9002902902068126203924) (lf 22541666230281)) (node (lf 3288686629) (lf 1080969471201902608) (lf 3288686629) (lf 3288686629)) (node (lf 100949364644900102929465358) (lf 14362280022) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16040943787) (lf 945864779774967878) (lf 16040943787) (lf 16040943787))) (node (node (lf 10403094675) (lf 3178857) (lf 891816085010481188) (lf 10403094675)) (node (lf 3825623077) (lf 1008911876090232856) (lf 3825623077) (lf 3825623077)) (node (lf 119311307530389) (lf 891787499385962504) (lf 119311307530389) (lf 119311307530389)) (node (lf 2007157) (lf 972852292208590856) (lf 2007157) (lf 2007157))) (node (node (lf 12550627467) (lf 1335320) (lf 1044928579018031146) (lf 12550627467)) (node (lf 67623924883483) (lf 8043564134837543878696) (lf 67623924883483) (lf 67623924883483)) (node (lf 138003407855819) (lf 1062972117538930708) (lf 138003407855819) (lf 138003407855819)) (node (lf 139105067245757) (lf 101158828146700) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 1368227) (lf 105557411430416) (lf 1044953867785797680) (lf 1368227)) (node (lf 869299194305118368) (lf 8265123225404600696878) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 8929278100447367282850) (lf 122608700391472) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3350935) (lf 129749620490252) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3375389) (lf 972858889278357524) (lf 77978150488493595035746308)) (node (lf 8486285992611741450374) (lf 1080949679992307728) (lf 8560136028093227171896) (lf 8486285992611741450374)) (node (lf 14295801989) (lf 105565599039546) (lf 14295801989) (lf 14295801989)) (node (lf 7449944167) (lf 1004406082942500914) (lf 7449944167) (lf 7449944167))) (node (node (lf 11476885643) (lf 3293515) (lf 93461709930532) (lf 11476885643)) (node (lf 11068532865974057386020) (lf 1008923970718318608) (lf 11068532865974057386020) (lf 11068532865974057386020)) (node (lf 1513271053890756624) (lf 9298122896727891165262) (lf 1513271053890756624) (lf 1513271053890756624)) (node (lf 16175194347) (lf 115455097012306) (lf 16175194347) (lf 16175194347))) (node (node (lf 954848892909928580) (lf 3408249) (lf 111056043720740) (lf 954848892909928580)) (node (lf 11363716799950966112276) (lf 1080987063388209176) (lf 11363716799950966112276) (lf 11363716799950966112276)) (node (lf 103367511432038939215151126) (lf 12818186252) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 7986667575) (lf 1062924286098276360) (lf 7986667575) (lf 7986667575))) (node (node (lf 103364831715482) (lf 878301994572759086) (lf 882806686598234160) (lf 103364831715482)) (node (lf 68723839311931) (lf 131952670539816) (lf 68723839311931) (lf 68723839311931)) (node (lf 12839492374438441811996) (lf 122609103093796) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 909375) (lf 93463857414156) (lf 909375) (lf 909375)))) (node (node (node (lf 2483134469) (lf 3424553) (lf 945837291111579668) (lf 2483134469)) (node (lf 57727649128485) (lf 864786790262095888) (lf 1098979471933538360) (lf 57727649128485)) (node (lf 1663051) (lf 117660629778496) (lf 1663051) (lf 1663051)) (node (lf 66528037642343) (lf 1004421476508172344) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 11745222795) (lf 3342675) (lf 5369102372) (lf 11745222795)) (node (lf 1071961176664260750) (lf 1008892084880637976) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 8043744303020015894674) (lf 9298167936022699835476) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 70926084153393) (lf 1062977062656868447) (lf 70926084153393) (lf 70926084153393))) (node (node (lf 14429905047) (lf 3441023) (lf 1062968266563715108) (lf 14429905047)) (node (lf 9076653869361651925158) (lf 102265050841116) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 66526426882133) (lf 6376095756) (lf 66526426882133) (lf 66526426882133)) (node (lf 113643749955257345633878072) (lf 945830694713180168) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 1826977) (lf 107214866939962) (lf 103360267518000) (lf 1826977)) (node (lf 106115557187741) (lf 8043600166933097791534) (lf 106115557187741) (lf 106115557187741)) (node (lf 106390194929471084095537184) (lf 1004400584578973734) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 9445859000902036996286) (lf 1062947375842476044) (lf 9445859000902036996286) (lf 9445859000902036996286)))) (node (node (node (lf 10134560903) (lf 3506487) (lf 828743700665794580) (lf 10134560903)) (node (lf 1044936279962468488) (lf 12482723856) (lf 115454895603792) (lf 1044936279962468488)) (node (lf 1654980) (lf 131955220676686) (lf 1654980) (lf 1654980)) (node (lf 131957033566376) (lf 1004413780731969604) (lf 131957033566376) (lf 131957033566376))) (node (node (lf 82208726765350394861289480) (lf 3342685) (lf 1098976173398310948) (lf 82208726765350394861289480)) (node (lf 91882494649641645491159056) (lf 1080959575597105176) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 64327672078421) (lf 122610042732607) (lf 64327672078421) (lf 64327672078421)) (node (lf 7986896979) (lf 6789068426640514777096) (lf 7986896979) (lf 7986896979))) (node (node (lf 3959660571) (lf 107215269134352) (lf 1098969576328527910) (lf 3959660571)) (node (lf 8120639529) (lf 954848890963263516) (lf 8120639529) (lf 8120639529)) (node (lf 123159866687700) (lf 1004411578487455764) (lf 123159866687700) (lf 123159866687700)) (node (lf 16846119099) (lf 891794094777597964) (lf 16846119099) (lf 16846119099))) (node (node (lf 2214797329) (lf 1135026963804553306) (lf 1062960569982206000) (lf 2214797329)) (node (lf 1564855) (lf 138550143057966) (lf 1564855) (lf 1564855)) (node (lf 1892581) (lf 1004400584847409194) (lf 1892581) (lf 1892581)) (node (lf 17248952513) (lf 972880879511109644) (lf 17248952513) (lf 17248952513)))) (node (node (node (lf 92368171745412) (lf 3178821) (lf 7969939277134040809492) (lf 92368171745412)) (node (lf 4093992997) (lf 14362001424) (lf 4093992997) (lf 4093992997)) (node (lf 131405532717199) (lf 14630715482) (lf 131405532717199) (lf 131405532717199)) (node (lf 1941613) (lf 122608834805830) (lf 1941613) (lf 1941613))) (node (node (lf 14161207443) (lf 3178861) (lf 972880879511109668) (lf 14161207443)) (node (lf 4094058517) (lf 14362001432) (lf 4094058517) (lf 4094058517)) (node (lf 134704738771141) (lf 972852292678778888) (lf 134704738771141) (lf 134704738771141)) (node (lf 8389599349) (lf 1098953083654012936) (lf 8389599349) (lf 8389599349))) (node (node (lf 1286173) (lf 138549404860440) (lf 6936804527508742930474) (lf 1286173)) (node (lf 94905178124558541550600218) (lf 9297942731852075089960) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1126021967331868826) (lf 105014769303588) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 141304224653501) (lf 111055640756236) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 1368103) (lf 117653515730960) (lf 129749620588592) (lf 1368103)) (node (lf 1153027620231119008) (lf 1008901982096457774) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 7047258181) (lf 122609103093808) (lf 7047258181) (lf 7047258181)) (node (lf 3326217) (lf 1062968266563715084) (lf 3326217) (lf 3326217))))) (node (node (node (node (lf 1335429) (lf 3522845) (lf 1098959680723779604) (lf 1335429)) (node (lf 26940786663461) (lf 837761893560287248) (lf 7748524324844804292664) (lf 26940786663461)) (node (lf 12027736550504854511682) (lf 131953878499386) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 6912794663) (lf 1004418177570586674) (lf 6912794663) (lf 6912794663))) (node (node (lf 15944059559947) (lf 3490127) (lf 891806189405683748) (lf 15944059559947)) (node (lf 26941189349415) (lf 119854821228560) (lf 26941189349415) (lf 26941189349415)) (node (lf 102157552558725185994768402) (lf 1008919574282502222) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 16040943823) (lf 1098993765584724050) (lf 16040943823) (lf 16040943823))) (node (node (lf 116558702747780) (lf 3539321) (lf 1062960569982205988) (lf 116558702747780)) (node (lf 30239992635415) (lf 6420223628153316507676) (lf 30239992635415) (lf 30239992635415)) (node (lf 119311441748119) (lf 122607894986764) (lf 119311441748119) (lf 119311441748119)) (node (lf 16577781943) (lf 828737103596027912) (lf 16577781943) (lf 16577781943))) (node (node (lf 270359) (lf 1008901984982138926) (lf 945857082320945200) (lf 270359)) (node (lf 4094124061) (lf 8855364989270316662824) (lf 4094124061) (lf 4094124061)) (node (lf 778327) (lf 118753631862820) (lf 778327) (lf 778327)) (node (lf 2105583) (lf 1098971775351734284) (lf 2105583) (lf 2105583)))) (node (node (node (lf 4630814725) (lf 3457325) (lf 1062930883168043028) (lf 4630814725)) (node (lf 31339370061833) (lf 1008901980485435408) (lf 972880879511273532) (lf 31339370061833)) (node (lf 12175328513094792527882) (lf 12885884992) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 13282196226605860044900) (lf 1004410481660166204) (lf 13282196226605860044900) (lf 13282196226605860044900))) (node (node (lf 13892968591) (lf 3490135) (lf 127550328537124) (lf 13892968591)) (node (lf 3288719377) (lf 864783491727163416) (lf 3288719377) (lf 3288719377)) (node (lf 1744981) (lf 8855419057754612645974) (lf 1744981) (lf 1744981)) (node (lf 111225898279995991730552880) (lf 74769206706184) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 18143619751945) (lf 13086425104) (lf 134148203970596) (lf 18143619751945)) (node (lf 1515577) (lf 117658213859356) (lf 1515577) (lf 1515577)) (node (lf 66526426882073) (lf 134148203995148) (lf 66526426882073) (lf 66526426882073)) (node (lf 8389615707) (lf 9002983960264349253640) (lf 8389615707) (lf 8389615707))) (node (node (lf 1826971) (lf 14631067738) (lf 107757508788272) (lf 1826971)) (node (lf 105565801365660) (lf 9297978763947629002798) (lf 105565801365660) (lf 105565801365660)) (node (lf 123709958062240) (lf 1004410480183771174) (lf 123709958062240) (lf 123709958062240)) (node (lf 8658067553) (lf 909828284765110284) (lf 8658067553) (lf 8658067553)))) (node (node (node (lf 13355835527) (lf 3440955) (lf 7231970434992514236436) (lf 13355835527)) (node (lf 3959808043) (lf 1080966172666970128) (lf 1062968266563715152) (lf 3959808043)) (node (lf 1933508) (lf 119860995244116) (lf 1933508) (lf 1933508)) (node (lf 7315742763) (lf 1004421477313478724) (lf 7315742763) (lf 7315742763))) (node (node (lf 1812111379) (lf 3440993) (lf 101160438923300) (lf 1812111379)) (node (lf 133603213631667) (lf 12214255640) (lf 133603213631667) (lf 133603213631667)) (node (lf 64327403610133) (lf 1004384089891045384) (lf 64327403610133) (lf 64327403610133)) (node (lf 16443662547) (lf 747672307484622856) (lf 16443662547) (lf 16443662547))) (node (node (lf 6107389979) (lf 123158389325840) (lf 8560118003799113007142) (lf 6107389979)) (node (lf 66524279021593) (lf 981870488727535644) (lf 66524279021593) (lf 66524279021593)) (node (lf 1794139) (lf 945837291984273428) (lf 1794139) (lf 1794139)) (node (lf 70926889558109) (lf 972858889278226444) (lf 70926889558109) (lf 70926889558109))) (node (node (lf 6509830161) (lf 131952335061104) (lf 127550328799280) (lf 6509830161)) (node (lf 96716463925156082222497824) (lf 927837188803641390) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 1876131) (lf 1004418177033715754) (lf 1876131) (lf 1876131)) (node (lf 3187075) (lf 1098981670956531724) (lf 3187075) (lf 3187075)))) (node (node (node (lf 11275411590) (lf 3293509) (lf 1098959680724238356) (lf 11275411590)) (node (lf 7315365931) (lf 983056) (lf 7315365931) (lf 7315365931)) (node (lf 1071978770998050958) (lf 138553498501216) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 16175177963) (lf 1099000917913403462) (lf 16175177963) (lf 16175177963))) (node (node (lf 7748434236364146507923) (lf 3408241) (lf 1098981670956531748) (lf 7748434236364146507923)) (node (lf 7852154901) (lf 983064) (lf 7852154901) (lf 7852154901)) (node (lf 1098997070630109380) (lf 1044909887320743944) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 139104664576213) (lf 7969741112153366380552) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 51129237020685) (lf 837759151358033948) (lf 8707709972986590625834) (lf 51129237020685)) (node (lf 103916399583387) (lf 8855274917277769089064) (lf 103916399583387) (lf 103916399583387)) (node (lf 68725987057755) (lf 14965669924) (lf 68725987057755) (lf 68725987057755)) (node (lf 1153060609606975676) (lf 6174310412) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 88859811084653856798556166) (lf 8053260304) (lf 1099008059235991600) (lf 88859811084653856798556166)) (node (lf 680003) (lf 1135002771931463726) (lf 680003) (lf 680003)) (node (lf 7315693605) (lf 122609640030256) (lf 7315693605) (lf 7315693605)) (node (lf 3375377) (lf 1099008059235991564) (lf 3375377) (lf 3375377))))) (node (node (node (node (lf 1204363) (lf 3473695) (lf 6936741465019331723284) (lf 1204363)) (node (lf 31339370061863) (lf 954855485616750608) (lf 909828285973217336) (lf 31339370061863)) (node (lf 98531217821735768159698950) (lf 954865383637680186) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 15638257831) (lf 1062947375842844722) (lf 15638257831) (lf 15638257831))) (node (node (lf 9887580933094851559428) (lf 3244369) (lf 1062942977795899428) (lf 9887580933094851559428)) (node (lf 91277957943850287122169870) (lf 1135030259721961488) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 133605092925651) (lf 1135020364117508174) (lf 133605092925651) (lf 133605092925651)) (node (lf 16040714415) (lf 1044953867785855064) (lf 16040714415) (lf 16040714415))) (node (node (lf 3691192343) (lf 3391869) (lf 6174670884) (lf 3691192343)) (node (lf 101717107957927) (lf 6862972507520915324956) (lf 101717107957927) (lf 101717107957927)) (node (lf 135804116164807) (lf 108858027065356) (lf 135804116164807) (lf 135804116164807)) (node (lf 66528306077753) (lf 846751502105542664) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 188431) (lf 837769597188259894) (lf 1062950674377408560) (lf 188431)) (node (lf 8389140541) (lf 981877085797302312) (lf 8389140541) (lf 8389140541)) (node (lf 1827031) (lf 127550328922148) (lf 1827031) (lf 1827031)) (node (lf 2056431) (lf 107756703318028) (lf 2056431) (lf 2056431)))) (node (node (node (lf 107762072748165) (lf 3522863) (lf 7231925398996240449556) (lf 107762072748165)) (node (lf 89462576903014139050622984) (lf 864791188308672528) (lf 107758314192964) (lf 89462576903014139050622984)) (node (lf 15772278987) (lf 8855365002464456196160) (lf 15772278987) (lf 15772278987)) (node (lf 13282196226605860028456) (lf 1004421476776607804) (lf 13282196226605860028456) (lf 13282196226605860028456))) (node (node (lf 26939175854089) (lf 3227993) (lf 846774590507466788) (lf 26939175854089)) (node (lf 3288670225) (lf 837765192095219736) (lf 3288670225) (lf 3288670225)) (node (lf 48933972369429) (lf 1008926171352268890) (lf 48933972369429) (lf 48933972369429)) (node (lf 1153054011731837160) (lf 846751500762972168) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 48932092846101) (lf 107213658325008) (lf 765703199339659302) (lf 48932092846101)) (node (lf 8120639543) (lf 10469965852) (lf 8120639543) (lf 8120639543)) (node (lf 66526963769369) (lf 1004393986301149204) (lf 66526963769369) (lf 66526963769369)) (node (lf 16980599027) (lf 9003056017858387312648) (lf 16980599027) (lf 16980599027))) (node (node (lf 1564815) (lf 1335416) (lf 1044942872669356080) (lf 1564815)) (node (lf 138551150198940) (lf 105564793733166) (lf 138551150198940) (lf 138551150198940)) (node (lf 876645) (lf 1004418176765280294) (lf 876645) (lf 876645)) (node (lf 8658034753) (lf 101161244229644) (lf 8658034753) (lf 8658034753)))) (node (node (node (lf 7305658333200028598407) (lf 3350935) (lf 7748515297854340235284) (lf 7305658333200028598407)) (node (lf 1053944579064422562) (lf 954868679756480528) (lf 1098993765584699474) (lf 1053944579064422562)) (node (lf 44535523139599) (lf 138552693194836) (lf 44535523139599) (lf 44535523139599)) (node (lf 16846266603) (lf 1098986069003329604) (lf 16846266603) (lf 16846266603))) (node (node (lf 5570256915) (lf 3539297) (lf 1044936275599491108) (lf 5570256915)) (node (lf 1089973376620322978) (lf 100063611633688) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 64327135043605) (lf 74773166424072) (lf 64327135043605) (lf 64327135043605)) (node (lf 16846315731) (lf 828737101985251336) (lf 16846315731) (lf 16846315731))) (node (node (lf 12550643867) (lf 138549404860432) (lf 846770192460939306) (lf 12550643867)) (node (lf 12886417590) (lf 7084333443002902364200) (lf 12886417590) (lf 12886417590)) (node (lf 51133398212635) (lf 81370236551188) (lf 51133398212635) (lf 51133398212635)) (node (lf 114852675792889672658288700) (lf 91262015537164) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 15101075617) (lf 92361661284368) (lf 115454895603760) (lf 15101075617)) (node (lf 96718788228421268019740704) (lf 954858786567913518) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 1990891) (lf 1062972119015325738) (lf 1990891) (lf 1990891)) (node (lf 3285391) (lf 1098987168514752524) (lf 3285391) (lf 3285391)))) (node (node (node (lf 2885787659) (lf 3227975) (lf 846767993437601828) (lf 2885787659)) (node (lf 7315267621) (lf 1008919572671741968) (lf 7315267621) (lf 7315267621)) (node (lf 53331750412305) (lf 8043735292514105196622) (lf 53331750412305) (lf 53331750412305)) (node (lf 16980517101) (lf 111057050501194) (lf 16980517101) (lf 16980517101))) (node (node (lf 46731190542357) (lf 3506545) (lf 1098986069003108388) (lf 46731190542357)) (node (lf 3825508373) (lf 1008919572671741976) (lf 3825508373) (lf 3825508373)) (node (lf 1098995421161226388) (lf 1099000913752653832) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 138554908754132) (lf 801715503818473480) (lf 138554908754132) (lf 138554908754132))) (node (node (lf 85837127537679366701088780) (lf 1134996726765027356) (lf 882803388063301680) (lf 85837127537679366701088780)) (node (lf 7010609527555859234970) (lf 8265006128515753967656) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 68725718605853) (lf 103360468844580) (lf 68725718605853) (lf 68725718605853)) (node (lf 1056887) (lf 91262686642188) (lf 1056887) (lf 1056887))) (node (node (lf 127005338443943) (lf 819740897712504848) (lf 846774592655032370) (lf 127005338443943)) (node (lf 1728707) (lf 113261912113206) (lf 1728707) (lf 1728707)) (node (lf 15906709733) (lf 14966030384) (lf 15906709733) (lf 15906709733)) (node (lf 3391763) (lf 801722100888141844) (lf 3391763) (lf 3391763)))))) (node (node (node (node (node (lf 90119) (lf 3424537) (lf 909808493555646484) (lf 90119)) (node (lf 127005875364007) (lf 954848888546885648) (lf 9002983983354093436978) (lf 127005875364007)) (node (lf 11953940565910645915652) (lf 981884782378696758) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 16443547845) (lf 129749620613168) (lf 16443547845) (lf 16443547845))) (node (node (lf 5033517067) (lf 3195211) (lf 1044926379994693668) (lf 5033517067)) (node (lf 7315365925) (lf 1080980466318344208) (lf 7315365925) (lf 7315365925)) (node (lf 1513271052884099088) (lf 8265105228598277226574) (lf 1513271052884099088) (lf 1513271052884099088)) (node (lf 7584210991) (lf 122610042732624) (lf 7584210991) (lf 7584210991))) (node (node (lf 117108525670547) (lf 3309941) (lf 108857825738788) (lf 117108525670547)) (node (lf 7852236821) (lf 1008926169741606936) (lf 7852236821) (lf 7852236821)) (node (lf 48934106587159) (lf 105014769303564) (lf 48934106587159) (lf 48934106587159)) (node (lf 8121147479) (lf 972852292208689160) (lf 8121147479) (lf 8121147479))) (node (node (lf 103914654638229) (lf 92369916461096) (lf 1062947375842476080) (lf 103914654638229)) (node (lf 1548349) (lf 117659019165736) (lf 1548349) (lf 1548349)) (node (lf 12839492374438441861204) (lf 108858027065380) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 974959) (lf 93461709930508) (lf 974959) (lf 974959)))) (node (node (node (lf 2483101701) (lf 3309863) (lf 891794094777827348) (lf 2483101701)) (node (lf 57727112241161) (lf 1134999473395925008) (lf 1098979471933440056) (lf 57727112241161)) (node (lf 1035941177349128326) (lf 1080966173204283450) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 15503777959) (lf 1004411580903374904) (lf 15503777959) (lf 15503777959))) (node (node (lf 5301723143) (lf 3195219) (lf 107756703318052) (lf 5301723143)) (node (lf 131403384938639) (lf 864776894657298456) (lf 131403384938639) (lf 131403384938639)) (node (lf 133605361377491) (lf 9298140914424935563348) (lf 133605361377491) (lf 133605361377491)) (node (lf 62129722695761) (lf 129749620613212) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 14429642899) (lf 3359103) (lf 1062964968028782628) (lf 14429642899)) (node (lf 135801968418983) (lf 8855220867485170778140) (lf 135801968418983) (lf 135801968418983)) (node (lf 9076798002144061472918) (lf 122609640030220) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 113643749955258445950812216) (lf 74772965359624) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 1319063) (lf 864793393975787578) (lf 103359462211632) (lf 1319063)) (node (lf 1024061) (lf 100067235512366) (lf 1024061) (lf 1024061)) (node (lf 53332555800609) (lf 134155384815652) (lf 53332555800609) (lf 53332555800609)) (node (lf 1958111) (lf 129749620228108) (lf 1958111) (lf 1958111)))) (node (node (node (lf 4764803079) (lf 3359031) (lf 6936804515414115024916) (lf 4764803079)) (node (lf 101166412513416) (lf 1080963973643681808) (lf 9002983993249698086980) (lf 101166412513416)) (node (lf 8634058124478159274122) (lf 117661569302606) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1080992019110461608) (lf 891820484734795844) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 44532435656717) (lf 3195229) (lf 97862709297188) (lf 44532435656717)) (node (lf 35737416572945) (lf 963865983540641816) (lf 35737416572945) (lf 35737416572945)) (node (lf 46734814781461) (lf 122606687084582) (lf 46734814781461) (lf 46734814781461)) (node (lf 1990771) (lf 666607514057605128) (lf 1990771) (lf 1990771))) (node (node (lf 84628054252200188107210760) (lf 102265520603152) (lf 972868784883105830) (lf 84628054252200188107210760)) (node (lf 4362543129) (lf 8043735265026314502172) (lf 4362543129) (lf 4362543129)) (node (lf 123709622509781) (lf 1004406080929234964) (lf 123709622509781) (lf 123709622509781)) (node (lf 16846315707) (lf 801722100888010764) (lf 16846315707) (lf 16846315707))) (node (node (lf 2214830097) (lf 116556286296099) (lf 1062958370958917680) (lf 2214830097)) (node (lf 516143) (lf 123156980039726) (lf 516143) (lf 516143)) (node (lf 843811) (lf 1099000915765919782) (lf 843811) (lf 843811)) (node (lf 17249050849) (lf 891816085010481164) (lf 17249050849) (lf 17249050849)))) (node (node (node (lf 9740061023700435124228) (lf 3506497) (lf 945837291111841812) (lf 9740061023700435124228)) (node (lf 4094042155) (lf 105561169854480) (lf 4094042155) (lf 4094042155)) (node (lf 100949364644900102929432590) (lf 138552827412566) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16846250187) (lf 1004418178912763974) (lf 16846250187) (lf 16846250187))) (node (node (lf 12013707411) (lf 3211625) (lf 909830483788398628) (lf 12013707411)) (node (lf 3825623061) (lf 105561169854488) (lf 3825623061) (lf 3825623061)) (node (lf 134704470319301) (lf 1004411577682149384) (lf 134704470319301) (lf 134704470319301)) (node (lf 68727597867123) (lf 74772964999176) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 14698111115) (lf 131952334995480) (lf 1062942977795948586) (lf 14698111115)) (node (lf 94902964506261946789871642) (lf 8264925063722461151272) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 138003407855771) (lf 1098959680724262932) (lf 138003407855771) (lf 138003407855771)) (node (lf 139105067180221) (lf 103358119837708) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 1400995) (lf 196624) (lf 1062968266563715120) (lf 1400995)) (node (lf 1153027620231151800) (lf 8855419035764380090414) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1876069) (lf 108858027065392) (lf 1876069) (lf 1876069)) (node (lf 3178761) (lf 134148203872268) (lf 3178761) (lf 3178761))))) (node (node (node (node (lf 1106053) (lf 3391773) (lf 81370034765844) (lf 1106053)) (node (lf 8486322021408760414342) (lf 85769960259600) (lf 9002857885863061717048) (lf 8486322021408760414342)) (node (lf 15369543813) (lf 113262180548666) (lf 15369543813) (lf 15369543813)) (node (lf 7986815079) (lf 882803389875388466) (lf 7986815079) (lf 7986815079))) (node (node (lf 13624369291) (lf 3342667) (lf 801734195516096548) (lf 13624369291)) (node (lf 11068532865973654683660) (lf 117655797940240) (lf 11068532865973654683660) (lf 11068532865973654683660)) (node (lf 1728595) (lf 8265123242996786741326) (lf 1728595) (lf 1728595)) (node (lf 16175194343) (lf 122609640112210) (lf 16175194343) (lf 16175194343))) (node (node (lf 116558702747794) (lf 3424633) (lf 945866977925742628) (lf 116558702747794)) (node (lf 11363716799950965997588) (lf 123153356161048) (lf 11363716799950965997588) (lf 11363716799950965997588)) (node (lf 103367511432038939215052822) (lf 6375735308) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 16577880279) (lf 1098953083654111240) (lf 16577880279) (lf 16577880279))) (node (node (lf 103364630364308) (lf 11678277678) (lf 891813885987192880) (lf 103364630364308)) (node (lf 499771) (lf 11275272232) (lf 499771) (lf 499771)) (node (lf 1826911) (lf 6375997476) (lf 1826911) (lf 1826911)) (node (lf 115457138689183988937637950) (lf 972870983906312204) (lf 115457138689183988937637950) (lf 115457138689183988937637950)))) (node (node (node (lf 4630618117) (lf 3506473) (lf 972858889278455828) (lf 4630618117)) (node (lf 31338833158153) (lf 11677319184) (lf 9003074058645175894072) (lf 31338833158153)) (node (lf 58829979639883) (lf 119859653066816) (lf 58829979639883) (lf 58829979639883)) (node (lf 66527500754985) (lf 1098979471933300792) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 13892706443) (lf 3424597) (lf 115454224236580) (lf 13892706443)) (node (lf 1071961176664227982) (lf 1080949679992307736) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 8929188018558074372242) (lf 1080980466855444564) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 62129454063665) (lf 1099005860212703327) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 963870385950048390) (lf 3506559) (lf 1098997064119549988) (lf 963870385950048390)) (node (lf 9076653869361651925142) (lf 105563585773596) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 48934106603545) (lf 127550328922124) (lf 48934106603545) (lf 48934106603545)) (node (lf 2056315) (lf 9002956938666584981512) (lf 2056315) (lf 2056315))) (node (node (lf 1269911) (lf 1135009371618508858) (lf 1044938474622779440) (lf 1269911)) (node (lf 139101174472891) (lf 8264961095818015064110) (lf 139101174472891) (lf 139101174472891)) (node (lf 106390194929471084095471648) (lf 860288695038050342) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 2105473) (lf 846777889042399244) (lf 2105473) (lf 2105473)))) (node (node (node (lf 11208302727) (lf 3522871) (lf 7748461254658811691028) (lf 11208302727)) (node (lf 1044936279962468488) (lf 954865381221548048) (lf 1098993765584617552) (lf 1044936279962468488)) (node (lf 15839346884) (lf 13825409102) (lf 15839346884) (lf 15839346884)) (node (lf 1925227) (lf 945863680263340100) (lf 1925227) (lf 1925227))) (node (node (lf 82209907429036952849072140) (lf 3318163) (lf 846777889042399268) (lf 82209907429036952849072140)) (node (lf 1466419) (lf 95665565057048) (lf 1466419) (lf 1466419)) (node (lf 51133264076821) (lf 74773166129160) (lf 51133264076821) (lf 51133264076821)) (node (lf 7718199347) (lf 7748299118475156291592) (lf 7718199347) (lf 7718199347))) (node (node (lf 6107144219) (lf 1335312) (lf 6936804525309719674918) (lf 6107144219)) (node (lf 8120639513) (lf 9298113862040845713436) (lf 8120639513) (lf 8120639513)) (node (lf 14564376788) (lf 909808494965243924) (lf 14564376788) (lf 14564376788)) (node (lf 9298289549712696230074) (lf 909808493555515404) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 4362346521) (lf 123156242038880) (lf 115454224498736) (lf 4362346521)) (node (lf 1564847) (lf 7822347324439237607470) (lf 1564847) (lf 1564847)) (node (lf 1925349) (lf 1004410480452206634) (lf 1925349) (lf 1925349)) (node (lf 17248821441) (lf 103360267517964) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 9195012228) (lf 3195205) (lf 945837291782946836) (lf 9195012228)) (node (lf 2885984269) (lf 14630469648) (lf 2885984269) (lf 2885984269)) (node (lf 131405532684431) (lf 138553095848026) (lf 131405532684431) (lf 131405532684431)) (node (lf 8389533805) (lf 1062958370959122502) (lf 8389533805) (lf 8389533805))) (node (node (lf 12013756563) (lf 3195245) (lf 103360267517988) (lf 12013756563)) (node (lf 7852236851) (lf 14630469656) (lf 7852236851) (lf 7852236851)) (node (lf 119311307415701) (lf 1004421473286946824) (lf 119311307415701) (lf 119311307415701)) (node (lf 8121131093) (lf 747672308155727880) (lf 8121131093) (lf 8121131093))) (node (node (lf 51129237069837) (lf 783715955829489692) (lf 846770193803214890) (lf 51129237069837)) (node (lf 103916399648939) (lf 7084369471799921393704) (lf 103916399648939) (lf 103916399648939)) (node (lf 1126021967331803290) (lf 122606955348004) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 139104664527037) (lf 5369004044) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 30239724216359) (lf 119852807421968) (lf 134148203970608) (lf 30239724216359)) (node (lf 565315) (lf 9298167915131978907694) (lf 565315) (lf 565315)) (node (lf 7047258149) (lf 5369225264) (lf 7047258149) (lf 7047258149)) (node (lf 3178765) (lf 1098997064119549964) (lf 3178765) (lf 3178765))))) (node (node (node (node (lf 1138823) (lf 3359007) (lf 747678905225494548) (lf 1138823)) (node (lf 31338833174565) (lf 864783491727163408) (lf 909828285167910968) (lf 31338833174565)) (node (lf 12027664488512300269574) (lf 12483231802) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 16040927463) (lf 1004421476105519154) (lf 16040927463) (lf 16040927463))) (node (node (lf 1140957195) (lf 3539279) (lf 93463857414180) (lf 1140957195)) (node (lf 26941189316623) (lf 1135026961187029008) (lf 26941189316623) (lf 26941189316623)) (node (lf 102158438002440724053245970) (lf 9298167932724164952142) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16040943791) (lf 1099000918718709842) (lf 16040943791) (lf 16040943791))) (node (node (lf 1237015) (lf 3187075) (lf 1098989367538040868) (lf 1237015)) (node (lf 93696104730989123407855654) (lf 92369446043676) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 135804250415303) (lf 122608163454988) (lf 135804250415303) (lf 135804250415303)) (node (lf 16577650871) (lf 828737104401334280) (lf 16577650871) (lf 16577650871))) (node (node (lf 778273) (lf 1008913530592428078) (lf 972878680487821360) (lf 778273)) (node (lf 8389107771) (lf 954855488033030184) (lf 8389107771) (lf 8389107771)) (node (lf 778319) (lf 122610042732580) (lf 778319) (lf 778319)) (node (lf 2105567) (lf 97859890708492) (lf 2105567) (lf 2105567)))) (node (node (node (lf 10000343173) (lf 3359023) (lf 1098959680723877908) (lf 10000343173)) (node (lf 57728186064937) (lf 1080959575597105168) (lf 1098981670956695612) (lf 57728186064937)) (node (lf 12175328519691862294538) (lf 138551351017536) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 13282160193960349040680) (lf 1004411581171810364) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 927837190347636870) (lf 3539287) (lf 129749620228132) (lf 927837190347636870)) (node (lf 7583703087) (lf 11274616856) (lf 7583703087) (lf 7583703087)) (node (lf 51133264076883) (lf 981902374564741206) (lf 51133264076883) (lf 51133264076883)) (node (lf 132507192107241) (lf 765686706262343688) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 48930482233365) (lf 89620666875920) (lf 1062977062656868388) (lf 48930482233365)) (node (lf 4362543159) (lf 119857237147676) (lf 4362543159) (lf 4362543159)) (node (lf 66526963769429) (lf 134155384815628) (lf 66526963769429) (lf 66526963769429)) (node (lf 8389615675) (lf 1044909887320719368) (lf 8389615675) (lf 8389615675))) (node (node (lf 1237135) (lf 15033720928) (lf 945863679390810160) (lf 1237135)) (node (lf 138551351550138) (lf 8264979110216524578862) (lf 138551351550138) (lf 138551351550138)) (node (lf 140752589668512) (lf 1004411579695415334) (lf 140752589668512) (lf 140752589668512)) (node (lf 8658067521) (lf 101160438923276) (lf 8658067521) (lf 8658067521)))) (node (node (node (lf 11208417415) (lf 3473723) (lf 846758099175309332) (lf 11208417415)) (node (lf 102816082649227) (lf 102262634922000) (lf 134148203970640) (lf 102816082649227)) (node (lf 1695823) (lf 123159530176596) (lf 1695823) (lf 1695823)) (node (lf 8255266891) (lf 107758515617860) (lf 8255266891) (lf 8255266891))) (node (node (lf 3422724115) (lf 3473761) (lf 945857082320945188) (lf 3422724115)) (node (lf 133602945163411) (lf 927841584031383576) (lf 133602945163411) (lf 133602945163411)) (node (lf 64327672045637) (lf 74773166325768) (lf 64327672045637) (lf 64327672045637)) (node (lf 16443662515) (lf 765686706262540296) (lf 16443662515) (lf 16443662515))) (node (node (lf 85232590957988797898440714) (lf 131952334995472) (lf 8560262118987189125158) (lf 85232590957988797898440714)) (node (lf 106115288719529) (lf 9298140883638609985564) (lf 106115288719529) (lf 106115288719529)) (node (lf 51133398278219) (lf 1004418175557320724) (lf 51133398278219) (lf 51133398278219)) (node (lf 68727329366109) (lf 81370034634764) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 6510092321) (lf 1135039058432458864) (lf 129749620490288) (lf 6510092321)) (node (lf 96718788228421268288241712) (lf 9298086850338686091310) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 1925351) (lf 122606955757610) (lf 1925351) (lf 1925351)) (node (lf 3195139) (lf 107758314094604) (lf 3195139) (lf 3195139)))) (node (node (node (lf 11275411588) (lf 3342661) (lf 9003056024455457079316) (lf 11275411588)) (node (lf 7315218445) (lf 16912449552) (lf 7315218445) (lf 7315218445)) (node (lf 1071978770998018190) (lf 16107110512) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 16980484331) (lf 945866978798223434) (lf 16980484331) (lf 16980484331))) (node (node (lf 1220629) (lf 3441009) (lf 107757508788260) (lf 1220629)) (node (lf 4094107685) (lf 16912449560) (lf 4094107685) (lf 4094107685)) (node (lf 972894631594852500) (lf 1062924286098661384) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 139104664461525) (lf 8560036922513145774088) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 51131384569877) (lf 864780749122306076) (lf 9002857878166480322602) (lf 51131384569877)) (node (lf 138001394393259) (lf 837761897721184296) (lf 138001394393259) (lf 138001394393259)) (node (lf 53332555816989) (lf 122607492284452) (lf 53332555816989) (lf 53332555816989)) (node (lf 1153060609606910140) (lf 127550328438796) (lf 1153060609606910140) (lf 1153060609606910140))) (node (node (lf 88859811120682653817520134) (lf 138546786795536) (lf 6936804531906789441586) (lf 88859811120682653817520134)) (node (lf 1614019) (lf 105565330604086) (lf 1614019) (lf 1614019)) (node (lf 7852564549) (lf 118753631862832) (lf 7852564549) (lf 7852564549)) (node (lf 3457297) (lf 747678904554389524) (lf 3457297) (lf 3457297))))) (node (node (node (node (lf 1335443) (lf 3490079) (lf 801722100888240148) (lf 1335443)) (node (lf 26940786663433) (lf 981877083783626768) (lf 9002920936257845018680) (lf 26940786663433)) (node (lf 127008023109831) (lf 8043744288718243676218) (lf 127008023109831) (lf 127008023109831)) (node (lf 16040911047) (lf 1062972119552196658) (lf 16040911047) (lf 16040911047))) (node (node (lf 1171471) (lf 3260753) (lf 1098971775351734308) (lf 1171471)) (node (lf 91277957943850287122137102) (lf 131949449314320) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 118211795902611) (lf 8043744303011894837332) (lf 118211795902611) (lf 118211795902611)) (node (lf 8855513644349823500462) (lf 1062968266563772504) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 5838675991) (lf 3416479) (lf 127550328799268) (lf 5838675991)) (node (lf 101717107957911) (lf 7600842270470639566876) (lf 101717107957911) (lf 101717107957911)) (node (lf 135804116066455) (lf 122608834625548) (lf 135804116066455) (lf 135804116066455)) (node (lf 66528305946681) (lf 8560136001704948105224) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 778263) (lf 1080963977066709046) (lf 1098979471933243440) (lf 778263)) (node (lf 4362575901) (lf 8855446054063609479208) (lf 4362575901) (lf 4362575901)) (node (lf 1827023) (lf 127558314950692) (lf 1827023) (lf 1827023)) (node (lf 2056415) (lf 5369102348) (lf 2056415) (lf 2056415)))) (node (node (node (lf 1105927) (lf 3326257) (lf 7305712375291212873748) (lf 1105927)) (node (lf 101716168335497) (lf 12214255632) (lf 7969939303522319876164) (lf 101716168335497)) (node (lf 13893197963) (lf 8043744292016778559552) (lf 13893197963) (lf 13893197963)) (node (lf 132506789404841) (lf 122608163717180) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 44531361898505) (lf 3277145) (lf 882803388063301668) (lf 44531361898505)) (node (lf 7583703081) (lf 864786790262095896) (lf 7583703081) (lf 7583703081)) (node (lf 51132995625029) (lf 9298167939321234718810) (lf 51132995625029) (lf 51132995625029)) (node (lf 132507124990184) (lf 882780298318807048) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 48932092846089) (lf 95668450738192) (lf 828753594659766310) (lf 48932092846089)) (node (lf 35737953558553) (lf 138548935098396) (lf 35737953558553) (lf 35737953558553)) (node (lf 12691900407449987498068) (lf 765693306889125908) (lf 12691900407449987498068) (lf 12691900407449987498068)) (node (lf 16980599019) (lf 81366276538380) (lf 16980599019) (lf 16980599019))) (node (node (lf 1826959) (lf 16912449571) (lf 1062957271447273520) (lf 1826959)) (node (lf 138551351550108) (lf 8855301942174068244526) (lf 138551351550108) (lf 138551351550108)) (node (lf 942181) (lf 1004421475300212774) (lf 942181) (lf 942181)) (node (lf 8657969249) (lf 1044936275599491084) (lf 8657969249) (lf 8657969249)))) (node (node (node (lf 1122313) (lf 3375425) (lf 7969876226739257507860) (lf 1122313)) (node (lf 1053937981793255562) (lf 963875879145439248) (lf 1098997064119582808) (lf 1053937981793255562)) (node (lf 44535523106831) (lf 119861129461846) (lf 44535523106831) (lf 44535523106831)) (node (lf 15906726091) (lf 1099000917779185732) (lf 15906726091) (lf 15906726091))) (node (node (lf 5570453523) (lf 3162467) (lf 1062950674377408548) (lf 5570453523)) (node (lf 1089971177395601554) (lf 12482723864) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 102762974726248130400518164) (lf 122604673695752) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 16846315699) (lf 846751500763168776) (lf 16846315699) (lf 16846315699))) (node (node (lf 14698127515) (lf 138551552344080) (lf 882798990016774186) (lf 14698127515)) (node (lf 12416630952) (lf 95668786282536) (lf 12416630952) (lf 12416630952)) (node (lf 67626072694811) (lf 122605479362580) (lf 67626072694811) (lf 67626072694811)) (node (lf 114852675792889672121417788) (lf 93461307228172) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 123158188531868) (lf 95660598820880) (lf 1062964968028782640) (lf 123158188531868)) (node (lf 106115557171361) (lf 9298113871936450363438) (lf 106115557171361) (lf 106115557171361)) (node (lf 1925283) (lf 122607492284464) (lf 1925283) (lf 1925283)) (node (lf 3293443) (lf 1098989367538040844) (lf 3293443) (lf 3293443)))) (node (node (node (lf 5033271307) (lf 3260743) (lf 891803990382395428) (lf 5033271307)) (node (lf 4094042125) (lf 113257751363600) (lf 4094042125) (lf 4094042125)) (node (lf 62127843434513) (lf 8265096221399022469198) (lf 62127843434513) (lf 62127843434513)) (node (lf 16980484325) (lf 1044946171204460618) (lf 16980484325) (lf 16980484325))) (node (node (lf 1677893637) (lf 3539313) (lf 909835981346619428) (lf 1677893637)) (node (lf 7852204069) (lf 1080977167783411736) (lf 7852204069) (lf 7852204069)) (node (lf 1098997070629994644) (lf 81370235961356) (lf 1098997070629994644) (lf 1098997070629994644)) (node (lf 134706416615636) (lf 828737101985349640) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 85837127663781805736280084) (lf 783718705078321192) (lf 97861903990832) (lf 85837127663781805736280084)) (node (lf 9224227824150620029098) (lf 8855301938875533361192) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 68725987057749) (lf 122608163455012) (lf 68725987057749) (lf 68725987057749)) (node (lf 1056863) (lf 828753594659684364) (lf 1056863) (lf 1056863))) (node (node (lf 100616656707719) (lf 837755296490422288) (lf 9002857882564526833714) (lf 100616656707719)) (node (lf 1613893) (lf 123157516910646) (lf 1613893) (lf 1613893)) (node (lf 16443580645) (lf 127550328922160) (lf 16443580645) (lf 16443580645)) (node (lf 3178773) (lf 828743699055018004) (lf 3178773) (lf 3178773)))))))
set_option maxRecDepth 524288 in
private def p31636 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x12c61fe84b08a43167429045238b3a148a1f3c3c907cd0fa61e483e887cb0f241f2536d8d222dca2b8c59b0ae115b62cd856c8ad7166c2b5456f8b3615ba2dac5990b6916ce2cc85b28b6f16642db442b87f210aa255c3fd09554c360f3930c876707641d952a78b3a4a9a95fc1e9257d4ac61e692b0a52b079494a536b8bfe1bea9b4c6930d854d9e0a1936591aa201e4888806855b0824107862105594d8e0748112a6c30194786535f855202c403648199032068a9aec033080d4d6e2ec86fa905b244441653598076042a45ac8db1169212e488884aa6af1a4c35e490790ea241a9aac1d907d54d4e33986790bc94d460b38114a69f1eb415381c08857016c313842aa69b02c40568020880f0fbc203534b8b221f0c2d64173a06246b40b98fa2a0db0af415f8a64a0bf417c25d84d509a2417282fd06d0992131482f506da0da137491f53498e821dd2257c3fd095d4d1e2649240a68b17f432453438f7614dc2c09339039623740bf881590d62052995c1d726554d063a1837e8b6316442d844118072104299fc61d0c914cf6347868d0bc94cee46a890f9222243a99cc591039616042d653378c3a191299ad063248e12f49215333a0ea4924263925ca6631e4c3cd8770895f1b8407984aea65f2e5c581806515114cb63e292c326421792995c5910f8616b496583daa6530fec33585e4a64f2c3c5d0806515350e061e58380a64b03a4258454d8b3a16642a65323809e083a255c59b0b3a12aa990c6250c421eb298fc28105163d8298ec3fd01d212ba98dc74307014b0e3e292c2a6330ff425747eb91d2233c3f5531787f2186c21353159fba3f7c22c8fe6a627028414f438387960e0a988c3cb0e860e0a987c15d03194c36335809104c14c2e3d886ed0eb90abe1e782aea6130f240ec83e4a60f17b431c530585564c0e34d86970bc91516281854488070fbc20153018a6a14cc6394f559eaa04fc09d8f489eab3eec09c8f5487db1f3c1f652ff8bda101a97ed2fd1dfe03147cc52fd8192032c75d52fb87961b4c36b837e9e731bf436a84f6881317cc2044875919e21d2797c6030ede1bea400c85d10013cb679684db09863cba796cf2d09923ce297cc5cf0ba21d3a5c0c62717014bde081817ea5eb14dc2d652f387921f3c0ee83e8a5e31f3c2db52ef8f921dda976c7cf03ba0faa975c687078e0ae4050829c87670ecc3e483eaa5d31a1c33786b2a5cf1edc1ec52e58b221efc24085aea5c70fbc2f98404a5c317f487d52df87f2167c2ce842a8b731f3c2cc81dd0b714b7607984b286330f1418c47e98fd221ba964c3c125914b6e0148404a5b30c745c042d78042049416b832e906f24a441b52d791a64b5648f880e9d8b14f47624885910a2242969c73f0e7a1792968d0ad228a0864782420d83ca08325c0c1e517014b3e1e483ec88eb167c05a8474a59b1d14250856ca597219c46cc8db11b14b260eb83dca58f1cec0aa836aa58b0f2c3a592c38d1a1eb2960c59b07961d343d652bf8dc203cc16f41918da21bfa0c7c18f034a064295ec6150092106a3f4c9190fd14aee34986c0a5731f143b852b78e821dc2458c8b11252200a95ac00510d94ace1ba81c0a5631c5c096832ea55f005c008806ea55b17dc01984dd08114aae35c86b70f594aa636f874d05c14a9e38b812d0a494a9608f87072547051c39592a19012236c489529f89e2043a94ec6910d814a6e0d481a7055e1e8419852998d260aba762c3c5023a1c2418d872b108e24a448541158e8215b2087c1150026043a03bc07704fa09ec76240779d6a0a0c775407580ee003c03a52978b3216e294ac61d04820c8c02b820e8d8b22ac08546bf8d7e1e5436248ab81ca038c0e048239156208a23ac69d08e94a4e1e782ac8ef7167c34e84788ef31de43c8877aa4ef07a493b48298b3e11d23f2c7e5105122064678880910b24a4479487992021f5648b8884800b1f5443c4001800a000430981f4a52321e4455c91711c91f763ee88aa91cf184420c47d98fb2239a947c6390b861bca43dc7d910f523b6444890911512236442891711d9209648c882485530f3c15447e18fc22232946c4ef25114a2e48b8822a5130fdc20852878c2618e2942c0e909ca044a3fbc8fb0fed4a0e093812b00410496094812500410fae1e483eaa5031d040af856c97f71b042fe86c29703016c1074b738b3610ec23a4b6f875a07641f54ae790a224a448d43db87820f6a381c0e705bd1bf638185d10df90ce619c8349066e0d145b9433995ce2fec19c8b8095cf0cf41a68b6e95bb2b74569cae7069e0cf45694ae795ba2fec19d8ae695bb0d2419b834715b949fe7c98f870512459a7c9c27d04f609947c9527d9ec242dc13b908ca4f744b485882831ee549e689d90b905063dea93bc0e70dae0b7a93ac1a903620632938c31d06b949ae0f285d905aa08428fcd1f924e249aa939cfab1ece0bcc7ea5271a4e243d417291fea3f347e417d82e305ee4332936d26d05f60bdc85c47998f321e440ae8380a4e30ba417f90bca4df4294179917aa4d749ac8fcd1f905de0c1485d51f9a1c20bac8fc526da1460c148cf526ba19e47dc179920ea4d3014c02b81c0a4cf1e5c3c881690ad9499693292670046009c79f5267a4ca3b1c0168eb2a4cb009401580311d6909d613a8281050e4232931c1d707b1) (ReplayFast.packedGroup 6 0x23c49f4d2eb27d2033a9fcc7930f361dda9fbc7c70e861dda9fac70f0f594fce3458464a7e31d1c1c086db8db61eb29f7c1d927db1f341f5429d8d160a729f5c1d9261d4fa613b86b2a7cf23642d853e580a201ba9f1c74b07054f8624d856d0f3614929efc3a30f6e0f6a2d7c5830f6a16ba9eec14d0e6e0db29edd2bf07014f663e585b6a7af198412e53d58c0e4a227c6c27b1f194f4e3e593b0a7a31f3436153cf87b61d7c9cec8e310c14e0e9b6843b016602bc2b584a30041066e04f819b27391c2e0af93a682a34e0c3594099823a0f0c16281d50f7e164434280a325ce1acc04c809711fa23cc3fc889503462074068846702a21c343858061001a220c20d53cd8b624d940a353cb8f221e542b7856d261a128c9a69292a79304240c4532d8f7e4cb497253c785520abc34b8260a78b1d049d553c387b24f069c08146a77f049419853938b064e4a9dec74d0ae14e4e0e58481058a026c972939311ae066c3fb80cea71f1a149c753bb9ede3e341328f9e82c31d1c0b082d907094ee695f8384924b05a42b74819a5aa206240ac81512494ede027820ca76b4cb42d753b3823e051a9d8c1db0b6d4ebe30d8470a75b057c2b753ab893615a22b1c14f0afa1cd42b153a990ba248a9d3c43b0add4e4e0e59392a74b10fc049537f887611d248fc737123e1a1c12a88f3106e21449bf829ca74710ec9d0c1690e9a15ba9cfc7a10a4d4e761b6825325254e6e3e083daa7331fe4433483587b60a4441a8864a72f1f0c1ed53958cfe1bdc3b85393a5ca4e4696b8180a71f028c232538d8bfe19229c5c8f10d694e260a68180a70f1d042b748ff90d223fa9c2d2d510094e0e9bd85b0a7032024433537f83360db29bed2ff00e14dee46c88fca6f31a4c94953778d3a4a4a9bac68b053d4b6e06892db0d694dce3ee8872a69f1cd42b053358b5a4cb63af931f91c6234a989c22721694c161e483eca5ff012c02681c0a5eb1f7c40b52f18bfa1912974c1a310414b9e06786b325b71fec47f406d802e01b2961c6910d754a9605180d0a537429c2fb90b8a51f23c435952638d260aaa836c0f30dc20b82762c1e5265924c61e7934e85af0f3416b492f8bd64a3a156c1e5055924b61e79304925714d49524929a0be4cd2493c7bb25e9247e3d992e8923b0d0c7624919857641b248bc02925fd244639f92c292130a1c98f4905878e4c4a47dc59925e123e61e092e688130fbc20448e787de4b6a46dc7cd0d81233e0d5929a91870fc447343dd87820f7214ec3c7053910e61f984388b5f16442d7441587e2105220dc3f108350c6e1e2831a83ef07840fb41f383c207ca0fac1e103e907c60f081f0853f0f1c14f429b878e0a6a21ac3f308690c5e1e2831686d30f0c1b4486b8782498a1ecc3c107b10f5e1e083d687ab0f041ea440587de1012200c3ef0801125e1fa8496882f0fc420b441987e2106220ec3f10839124e1fa8492892b0fd424a45638b26158a232c59708c91ff643587fc90d321ac434485b90d6216a427c86b109d20f6435883c8ff721ac3fd41a391b6068a409c8db1025225646d889490bb236c46147f991b61fe2404c8db1011003642e800c907f217441f47f190ba1fc23f6c85d0fd91f7e46787de9143233c45048f191f623e2449c8fb112520d647d8834915f2444457484592222112459c9111165038648f80e091c7247c48e48c1923e2302429c91f10a5210e48f88429063247c418481d925220723f1c9290fc52246494889090a324a442848479252211a470c8f11209232e47888ca917f23c445f41579212055a464c90911912276484889c9113242444440ab923202aa45dc9191175226e48c889a9037245c40d47d3922e1f4a452c91711491e3e498878e91bf24ac3c74821925e1e3a40fc92d0f1d2076493878e8b9723842e5481b91be172a40bc8e30b95068e40f81a2901720740d147fd9042068a3f9c81b03451f8e40b81a282af202c0ab40e18ffa0382055c7f3015500363f1800c8fbf1f7c00647db8fb600323ebc7d700191f4e3e9800c901f072c2c885af11a6247c407814d02fe247439b875d11a224a442882f506d50d9e1e1836686d70f0c1b5436d87860db22b0c5930ac114362ca850c8a1f165428744678b2e119a219c3f3086510de1f9843688630fcc218449987ea12622d6c5910b5916a62c885a88b5716442d553518b364d429a5c1d726954d061e5934088230fdc20841158b3604521f6c1dd07d94c8e0f29322a653079c994531b87964c6a992c3fd26494b8630092e0a5b3189c96c52e583aa4b92964c7c325914b7637092dca55b0fbc956537183b64a5a954c1e925514b1e1e192c6a57b0fc495e52cd8b364b3294cc3cf25314dbe300928c85570f3c15544798b3e11e212dc1e704b5097e0f3825e84bb079c12e45698b3615a2223c3fb088d1c0e0f4870288e7167c23944718b3e11c223bc59f08ed0cb61e6832c86630f341984333879a0cca1c2c3cb07090dfe1e5837e86fb0f2c1be420f83ca083a105c1e5041508460f2821084c3079c13042db83d20b6a16fc1e905bd12ce1fe84b2895b0ff4256420983ca0822214c3f9085114a62ce85288a4f167429345258b3a1492195c3cd06550cbe1e6832e96df0f2c5b742dd83d20b72170c1e905c1098e0f38262884f0fe4213442387f2108a212c3f90849)) (q (ReplayFast.packedGroup 6 0x502386c70d02c60b6a4c3c6030df5248602281f6923f1a745ce470da57e1c3416e48fb8cd20982449c0fb038a05fa417c7350ebd20b615c86b2901f2024426478385e63c3a04cc80f013230d2386c6df0ad90fb601b806e8337119444988d682b3056460d40998ea2066c37e8099153e2a2437883ed075a4bb454d857f24750fb652b83ed13e91c2e16892c687db1cdc37887b3079204040918a9b07da0cd4337875b12422114186830f05a207ac52483571449048e2bf81d1130d02664168098813f048c386409991f6066c04c87510dfa1c2c16289cf013e1e0c6558c2518121bc408082d12312262481b47838f0615fc62d409f939e073416287510dfa0f241ab809f19562e8437881eb2171027e33782c50f6612043c1857f0aea307448f932f194a1cdc2cd815f105e027c05a80d119061fe434288fd0d65262607382da907304b4293470b99821ed44d04099a59e1ebc1e483ed0ea21bf44d089a31072262416289cf013232ac60486f10676467a04cc66f0f221e0c2bf85751392271c60e8c05194a1cdc38580991905273e5878b030afe1e0a4d1c2c51346247c37891d8923f307448f8bdc934712046128737134526261e483ed0ea21bf494782c5139e1bc48f7857f13122c3a41cc4811071273e5818be9172d26866608c27162632bc0ea87370afe1bc44c3c53912d716b498f875c8e1b16541e1870d05a20c6447ac84f0f1d066e47d819a91e7028c0508bd490af103401e482f8cde1ecc0e0832305520abc12986830d6623cc47a88511062238c146875b03d60bcc1b48b768337066c53a482b8f6a4ed21f2c2af03f608141af419b98ee50f41f2882b105a066a1b6d34d055d066e1f283350f660f2461287370cde20bc5d081eb058a30945879327039a4df40a581b102b60db45f68839033520be1628c25066a0f241ab8b0f18120b4408e882f197a50b48c3896b02be215a4b5cc2517da09549eb915890af4f244e889cf184625aa417c2c5184a0554963836d10aa215c5f6884b11e220e49f48318905715d4415882d875a4c3a415cc6d02be4b3424082c50cde308c17093c907921d44415835f105a261c48f8ae1105e2dda4c3cacf16d620be0f5806526f920b611e8c0703ce07942ef85d512d2261c9af868126c120ae11e866f058a12040ea87b307921d441ab882b12d620b45708bbb27f616c42958533184250ec24d879b0ad920b61628481123e2f2a415c5df0baa26844d5868105a2461a11ec3fd07f615aa0cdd3c703da08f4417882b105a1fe442888f701a21acc341819aa6fb4f246ba937d1db1301e9a68c069847057c60dc1070311301e2cd81c1024a0c8ca1c879d055d25ae2cd934d038225ac3ce8697287200841308057055125ae94982af261a07ec2b5849b025d1fee168917a87cb50f41f292cf075a1fec61282c50e6e268c48f8bed12d62c3a5cec0b5055d25ae4c4928f12d5268e612847f107232545f693a306da055465e498997d22e824b5d3f3181120e623f8b4519290db612a92eb10720db23fdd2cf07ca0eb43d981d5090215d416287fb12d60b1448f83e5075a4b3c4d18be9173a2dac4c38989287d2fa61a589ad83d6428a3fdc2c50f2226ac4d68c2302be1c2c2b793c9183610b49e580a30d0a11943fd8bba93470f941d692cf123e2fa49f98c071766268c4d0943f82be50fa9f9c33b23252fa696787910f260f941d6928f1332266c5f4815f259a50e42b693c9024a128c9f9496b92d225ac5708b09123e057c567943fa7924f2aa1ec783287a50fc16291aca87f1ecc1d68c25058a19bc39b875f12362144a1f8357174207ac859543f984a302416892c7230650b465e543d8f660f941d68c25058a19bc39b91990ebe246c41b8b0f06760d2c6048ba1251e2fb412a92eaa877126c2b5852508864a0a5a2c475261a4dda407c80f168a30d2a1cc443286f059c2b75435806e01bca19c01902154e8e21d93a2a70b4e140bd48978ffa225aa18c1230e1a4ba29f9c2e1065d4e8e3c88795265b15bc972c1b110514a3e1ab92cf0f261e54a174815902a06025aac81310b12d1647d8c729073214c41c4885900e1fca407c7b5101e50c45ad8a0f090207544428b2901420ae43fd87830aea2d543a68169274615bc5a2842d27e5221624087b5058a19bc3c1857516aa1d340b4937f11091e0e33782c509021ed4972932d11ae1e0c947543194ea4e4c63b480f967a29d463b85830f6a120440753db836215ba60bc1f905560aa43d093da901f203c60b542f83f20abc9edc1b7066122165a2856f01461a142168884a4cf05a49ed9266a85b0b7416d80ef259950ae24d92a6a853189c02d8428a6ef02d49bb54278fe221daa12c63928471f6443753c1a7820f729f8c3cb27e1508601b92ff004148c691c905909ba48c2a0fd31f0b595076403886307b9506e3358828a833188c21453a78e824e9a41ec1cb0a7203f441e9338a82f13cc944541581ce0442a09c5cf0bba1bfa492c25f04b619ac49254118f9e07742db540f87b60604a06c81310cd502e05192e6a8131f1c9d854078d224f42a02c6f52679500e0ac815b004150060af818c90171fdc40548858d66221423253ff91e61aca9fec15d26214fa63c386b2a6cb16c441ed36502911fee34380a1112e22443fd883d11e64fa29fdc6870142234446b88370fee) (ReplayFast.packedGroup 6 0x1c862cc859d0a7a4c020ddc59d0b3e19b469885ed2a2634aca8e95212a2a5494a8587230e423454a87840710da4a2c68581bb19a2344468f842b1a0a538c188835e9a2321dc3f6940a837706ec3d1803706be34441998d17809e01ca688c1ad036a039c36b810b1e5e0632685cd0310de1f6469887231a2a180c3369527047e3444682826504f2184c6858d170c6e19843b7951eaa4f21dc3f68d310e4216742cf8cd1049610ac68f940ba81652c2a85d5131a565474a9295151a6217b4a855525896a12e4a8c8d26aa2b54546985521aa2634ac6988d3709a21c6ca90552381d212caa90c5ed2a2a542ea8588e910ea543c203551d9a02547469b83091a05547e3508680aa3b3404a8e8d171e5e1b5c68982f11a05547668083031a0554662ce859b2a31546e36a84aaaa3303a4256551787fa4b72a8acd03045a3442a89c5990b3a1542a05c86f0fb221dc3f6886d000a1844a6294e9008e18dc0338685058a0734a0555119a3e10ac682550f806a340aa86c0510849542e2f6859d0b3e51e468f842b250e3412a84c7b50ec12d3e5a78575168d541e3a6816907054f3e3db8735279d51060f28248956316442bf86eb124e4cec3934aada8822cc2555caab15622ab2a82d4230c6d540e39182250c71540618e926b05bd528654694a0a9ff01240fa4edb843607da429c85306d53b2e76582f305ea3b1a765cecb06123b6aa7ec5c9093153d633094f4a9f70dbc98654f98f3a15a2a7bc36f063a0b6aa7ac36f04c153ce38d853ea9e31d042b454ef847242e203dc07b0fa553b61b782e0a9d7155424954e98c22011c20c54e7863a083aa72c7430ee5538e3098920a9c3184431c47d7904a1f5aa6fc31d05bd4ffe38b93fe9d7f00b40138ebea9bb4dcc2035445806a5112a6dc3d929a61c9aa6cc6d50dfd503e0e4940ea9af037c36784989043527c41054d58f7a1c9c1ee94d390d22452a68c7bd07b9533e2ee86f8a99b155c24c54cb8fca21daa64d373092d531e03f8557086d531630880470c6e019c23f8418a9871abc31b4daf9b5e35e221ac07f08692efe15a82c1177d53063088636a97f11644614daf9b5e5254a5f8dc904de3432a5fcdaf292a09ec1328d06a97b17fc2769288a97713cc08854b98052101c3f48066a92b0f2c1e683cf04ba525412d54b790961fcaa5ac11f279a52ce95081429af30f341e48add1af152c60238068a95f177437d4d7986ba35e2a56c00f00320442a55c2dd05b61764a54c0190421529e43a88e6a5cf0b1497354a58cb210d29f3d3e71099528e24b87dd10fd2a3629a853d1519528654789f50a662a6aa4fc5970152068aa4ec87b0fad526e4f0834113c9526638d8af4a92f189c02d8210a92b175ca49c017042152463088414a91f14440288428a91b021c32c8436a91721344048142a9131b5437c536f80764dbaa43c3cb079e4f5aa42c01d0221505e01d9416a9071dbc37e54818daa51fe2ff86fea8fb1844a3dc047083551e63089306a8ef144498e54758d9e037c24b547381d20442a38c60709da1042a0bc607282d36be1e683c906ba2b746d7546f89e651b601d9288a8d7181c20854698c021042a33c6d5264920b6343882c8a1b14d4286546587861cdc40e546387260e746065461908e217aa2ed45d28be312c23f8a70a8bf120423d8a68a8bb29cc626847d18e112a62ec84270951516e0f381e5055512a625485288db71b7c36d54598e120b4419e83168ebf1cdc3af504da09a489c18490d4a8af1bd437b9302a8ab1e4c2935453835220a2a28c7930f421af20cdc1d50146066c2d8544f82d21d342b6496b8f6a25aaa26c7c70b6d4e669cc83dca8971c5419953dd875609549ee54498b060602286c11f0e0e143246fc85311bd3cee8f88f3b045644daa23c22f216951162fd8406a887510ca2290dd0456466aa22c2390466428aa21ceff1e3208b476e4cad8afa15ec656544188f62ceaa1fc52b0a7a14c42908aeca723072c0a78577272216b29e5c343279550f61a1811d0e120c6aa1dd43b05120a0c85a543b9f4a09f47bb542da85a3e6413e8f64a85b0a2414190a2a84b3f0413d90dea83744dc8f8827b1fe54df65789301a602318293dd37d15e93fb693d8fed051209f47d04feda3ce09ec7f653ff825a14a2558c575156120ae39a882aa7fb07440a353f3a7d2319429e8aeca7d314c42998af4a79b1c1c39353cb823a4d82076c0f101da07029dac03900e544ce1419132a72f14e462d537d8a6e2baa036c01100d94d863dd81d10a7a4f329afc3cb02ba0702997c15d07054cae53a8c7708fe313a993c7cd25394c7e0af84410add4bde2068454a4cf1e443a3874b17f61792657c57f0a724caa612d3c902b20082611c25f0d2a506a610c69d016a11da602ca75180a31da483c5f7080a241c3794c1d84de35c260dc15b015e4e92603d0a51f3609bc8ae4c05890231ca5f4c18711552e86a128404973b198412f4b7787624ff2581c1d7272d2b8663989d194ea11f462749cf82ba4c6a4e4c4f30dfd271e36b86fe9347076c98749a183a64bac3e0883710be0f72405c14f0af64bda326c81d27fd192e32585cd0c991fde3c892668feb202c067414183aa164406887f50fee1f8c46b81330b6102f624d8524817705341e181c7017a05ec05d80c30fe6201c0a040bd9022203440387e3017a))) (q (q (ReplayFast.packedGroup 6 0x34da6a9c23f264506ee68080e71a0200b458581bb1a3600ec08884ef1a561c6c28544ab8b3a167c2554d4b805a354c6a54cdf845a08cc66f4d539a02180ca374d5189e215326a6c4eb2a31352e0dd8d1a9a8b013c9da4d01805a34026a1c31d05b934f62f7822d298534ee01a840499fb0d1c652c14327020f62016c02d271632946b782691ae93356a119306999337442158da899631d5c3794113803a044a655c59d0b3e184c30886ca994b09ec016938b04de372a44bc67d077d205e073810a8fc31164a94479f8c26011411381f48d9739c42158dc28b4f198413044ab8c261844231cd6b08563622053c1d70f860f74965934a805b06b40da802d014e357c6a8818908c635a46af85a7095635a46af8d4b09ae166c24784fd18a912ae2ce859b0955169e2ce859b0aae12ae6ab83fd25ba12ac6a2455d8b3a167c30986111a7a10ac6a644ab85e634ea231cd69161616642558d5b0e36118c2adcb3d0aee31ca255c4ab1aae155c2cd8d530ab63534a8a85a519a9156e2cd859f08b23122255c59d0b36138425540a7805a350c053855b0aba1424a85850b0b363a2c2ab8c6c8abb350c01680a70ab6542c58585090aba1c6c74585570b36167c6248cab1cd254546778e870b4b0314537455d8b32166c7518e970aae31a42ce859b0a62317a2adcb0b1d0a157438d855a8abb142c2adc5091cf5142e2cc859d18e64fa4632450989de1532230c59d0b3e184c3088db90856398a1f9c89708c9029ea8980a68017155c1f994c711161f843ee881700161262217c59d0b3e184c3088db508563922053cd43005a2c2c2178e4d1cbe395438d84611b6a029c72a84638b3216742cd8cb7197a14cc58440a78c26078438d85eb07e6155c728879f014e1b1c2e587d90c72086c6c144619cbe395438d8cc90b3a167c2158e490b3216742c7859b0b3e313c6398c6d18ca118c23085a70b4a15742ad850b0a124ba2217c02d1a862c2c2f6802f194a101c4368005085e1b2c38e871b1c5a32c467e8cef044e0114a5c80c51d0d33f601b8d9705e6385c6cf80e709ea0442658cb0b0b9236fc73d8d1719de53a4655c4591d0d2c0611c8df88d9700bc2f68ca5080e21bc3ec8b010d9517262ce859f1b7e10ac734442f961610bc3098611169910be5858ea3005e17b4652840710da1f5474285c910de1f6443b87ed000a0fbc2ce859b0d961c8c7198cab0f3e176465883fd25ba388c0f1881b085e371c6d387211a2e33f46e9c2332961345e01b823f1a2d10be2cc859b257a54a4298842f18d132c62ce859f084639d2655cea30b3216742cd84f51d2e155c6518531193d329626b84cb1d452c0601785ed0b32166c2e186130c222d3465884d709ea101c6528cab10e615d45804cb18b3a166c2cf83fd25ba32c42158e1305e63622658cdad05e635aa5a6c59d0b3e371c2158e748d9700bc2f683ef0b3a166c3658e851d46132c203886d0faa17245a683fd25ba388c0f1881b18da029e2cc859d0b3e10bc64a8c8b0a66029a5a6c59b09ea3a5c2ab8ca48f3f16742cd95228b9316742cd85c90d8e531ca918e968d9700bc2f6879f0f2e16642cd84d7080e21cc4708dd309ea329465585750aee1bcc6588b4d0d8e1b2c36487750762373470a4dd389ae17b42ce859b07fa4b7407484b30d8e17742e886f30ea21d5c6ea82f31ba6387a6eac5ed1b46374ea8f86349aff00ec6b2c6052511350e6cd827b1bf92d1e2ce859f0c2618446e0842b1cd900b60168b471a8611326a3c6610d01350e303946c968f546c0d681b50b36357c6a881891aae155c6a38d43168d351e6a88d5f2a36355c2ab85990b3605e46a38dd31946160c653876f1afe35926e9d51b1aae350e25b854d1ab500b60168d3b04f6350a6c6c55729ad35fe1448d3a805b2c2c25a84f309d600b46bf8d8d04de366a6c6cb0b096a13cc275802d1afe374c1378d8c9ba7374c1378d829ba719642f6802f080e21b43ea94c71b2609946fa4dcf8dae373607382e09aff1e7c0da8dcf1ba637546eb85ed005e155c203886d0faa2294a6b8d7f1b9a377436b80e705c23cbc1c1402d89e600b42294d7f8ca6531c1448d92805b13ac27984b5161600b46c18d9b1b2636342f6802f080e155c4368873114a232ca6b8d770dae039c170836f1afe05e41d3858a805b13c427584f3096a00b45854d31863a49da016c02d0bde16742cf828504f634c471a8e3f1c7a38ec71c8557080e21b494587d5114a531ca6b85c10b92383424c849324ee002428183111c6e10ac76d8db29a6317bc33086030b3216742cd876f0d021a846f28df51bda37e46fe84070aae21bc6348c5f0fb207ac298863c96172c2c698552d8b463182a95c175166954a602486150831549e2cd859f08b2155c5a0552591661fca495c35512554b7e02892de895712b425580132a431744944551d89ce546aa8ac59d0b3e5432a87c5d905bd542e2749518a8171384208538b8b36167c9bdc0910cd6111a980c6d705c12bf635d8aac814f16642cf8afc814b029405387d2960323843794afd95fa14c45804e01a73a1d6a6cfc59d0b36545a585cb0b1b3d2c4601d84ef02212c2e13d8e0095572aac5888b070b062c2a588c5770afa2c4214ec0a905394bd645d886e9a3f036436492f499a333441ee4d11a6f61ad2685c73b11be1c2a668d38b10c9) (ReplayFast.packedGroup 6 0xcea89862b006600b469581bb0c5600cc6808d4d2a26352c230862b005a34040408135055a0fc40528d17037e35dc6c984970a061b3c06f84b9299106fe2f68035080a21b443b88a50fda06fc6e98ceb19c214262819474810317b409a82ad07e216642ce8721014a345c04088e910ea125c01a84070a7214bc630449799b2364c25c8916810317b404094790c6a171c3548cdf1ae906fe25c84cb1d1d06ee31580331a02544c01682ad24ee0c74052cd2b0a161c8c68a40338066544c45b82ad0d16544c6cb82fd037e38b2019c0a508c206ec09a85ed0066101c43787d910e622fc43b8801082616643d18533092e367c284943f15e11426a3c85450a1114ce06b82f10b8a041224bcddf1aee09ec68940a5855a1a2c02784610376544c09a85ed0066101c43787d90b3a166c05286d50966004c1f9872100e6084ca3c4415809e01ba1f9c6cb1bf1029623081bb2a2604d42f68033080e21bc3ec886d114a001437280810b1e14cc6668e8b01b20fcc0528415092a125c34287390d9a365c6fc86ad045a207c31c82fd0b3f243c39343f3810218dc6cb822d1bf1029608f95130a663a2c06c8ccd08c206ec09a85ed0066101c43680f707e216642c7859b0b3e3a6c27b8c571366315462281d10aae156434280a508f60fca365cd9704f634aa299c1bb2a2603dc27b85990b3a14ca345c4610376544c2f68033080e21bc3ec88770fda21b407b85990b3a1a2c3d586cb09ee14ce629853318ad1eae2ce859b07fa4b743d588b79c2e0bc46cb47ab8b3616741fe92dd027633841788cd88d97001401985ed2a2604d467786cb298a3a1a365d51316011a2ea898461037617b4019840710ee20042cc859b15d62bbc578868b0b322bc42ce8aed27d23a6a345c0f70b3a166c2bb84f7020a1b5406984b288c3544c2cc859d1caa1a2c365846119c51e5e11f80728d971a2c0998d828d1718ac0168d1a8c5f1b5c37d45c9969e2d222e3cda3046633e22e2cd0302ea366a2a6c36f065d14266c9822d1be9138e3dd9390897b3204654847d150d118e2ab94fd298d0d6e3d387970b32167c2248afd16710ab615695131b7d0ab631582ad06b5118609d8af127d22bb21adc02d1a090ab607b85990b3a06b40da859b1b8234140c48175166a2ce459b85310ab506fe3cb81ad009e08fc18e94e706b6176416e83eb063a1eac0df82ac82671eac0df830906060bf417881331b8e39147198e23009e08fc18e94e70bb2138a099c2f105fa04cca388db51c4a384411f831d06bd04ce17882fd0606118c0998db51c6a3894708823f0dae1182099c13505e20bf42ce81331c16367c715850315da1c8463241338c0e00e4944813505e20c0c2ce859b0b3e139c25e86d7026636cc71f8e3b009e08fc18e94e70a060b7c2eb801d088e378471c822d0aae2e6a099c6d709ce04d40998dbd047e1182099c503026611846e085990b3a54b46dd44618f4e06fc027846082671e9c0df823f055e331c6e085990b3a163c2cd859f15da2f146238c5f18c204cc09b80a90d16155c2ac85a307e512f607b859d035a06d470c8e150a060624a958d1288c70bc417e83030f4e06fc7168dbf1c7a385c11f804f0dae118618e820905ba0dbc94941bb896a153425a81bb2a36118475584d51d35118626d84cf1d4506ee0dd84cf09863a2a0ddce8f097a3a6a09ac135037510be062809c837716742cf8462826b10bc5a684610c5609f428482f3061206ec09a45098b3a167c36544618b3a167c6f4842b1b5510be21782fd1ab616742cf82f1026a0c0c36b8509085611846d545098a1236dc6f4831d05ba0dbc1328dd08b870ec43ba455d801e4a22284c59d0b3e35ba271c2dd055b0dbc15644ab8c0e13cc4e3446184f634da217c62b085d0206315860b0c2618440408cdb25be36dc2718d01095604d42308d171ab512ae315860b0c2618440408cdb25be138c2558d011b4e356c6d682f7169a38dc36b8dcf1e5e0dbc65582711ba1138e30986110102336c3058db709560bc417e81351b12356a040c6130c22020409a862b09560bc46ab446185ca12aa040c0810c22184c2308d5b027e35a2230c0810c22184c230813b09c652645a644e388c21b5c27183030955138e30986110c16357c3d381bf1b6e38dc18e82df05ba00641b79293042111863158d5681031844309862b010210be0168d368103184430980811b522d3209ac59d0b3e35aa040c6110c261724284842f0052332c30785bb0b8617142e3859d0b1e167c6a8855d1b7212d42718407168e339c43680d9114a125c24c85570ab211849c5862f026a04c428788b70ffa01043e98081199118be30986110b9236e42718ce7168e170c25a8d510aba0364284842f005216ec203886d114a12642ac849710ee1fb44008ccb0c1e16642c781050aee36c43178b0e9b731844309854d0b9136c60358069038e010c02095250a1d36b617f84aa8a1318ac284860b1abe18443098da9169a13b430386ff0dae384c17884aa9b530c2425545098a123402665c59d0b3e332c2158cc69b4f54546db8d89847e013ca734d6f9c6e10ac6d94d6b9c2610ac6d64d698e462bd2673c59d0b3e36f42158e6699b716742cf8ce70856336a6afc59d0b3e108a6adc59d0b3e389c2158db09aaf00b458586130c2234de2ce859f2a2106ee6a5802d0376)) (q (ReplayFast.packedGroup 6 0x399e6de8e0c9cc7056c0b283bc9cbf01342944e5585063da2728cab701f62c5a724c28322112da65b482c5056e0afc5094da980ea2efa6cbcda905063da46cb8f5c9b5343ec6cb9088974f2f1c5e58ac11c162e9a532ca6505860adc5de49199b522462722c169070938b602d820c8fd33b541108ee880d71fa40354dc380ae370a6d4c2bf05862de25dfc281177e3922670cee5043e42125dfce2d1b520cd41608e4518660d5c2dc8e5119c22efa728c69d28ba446c5798e4d98ee14f46384e499c5a29ca722c2bd171a38b671e82bf056e0b141618da90bce36f4300824114b628bc2dc869d28ba38b206ac0d51c1938fe84e82691ef138f615f8e35858a2862411c6130f3e208c31b4da99c6a36a471b8e3d1c2909ae141826b1ebd38f634e8e3ba822517271ccecb1dd938de89082831edd36ee3de81cf1b7538d66d48e0c9c670f64a69872a9b53389c6de85ff0c560adc162852b066a192c12083571b521a7451c8a2913be1ee408e87090e56242c4238cc705a228ac1d78a3b0cde1bb489d4da99b7a18042ff82bf058a179c71686ab26564b84775913b21121bbc6d44e2d9dc643dc8418e2b808a367a713c2c50586296a712c6ed2799371e0e88db98e122ac206ac35701a903fe0d88db90551026604c8cc481ab29cc63b8c0115e626e44dd8c4d18f20f1408e87091b8e021637687b10146165c0e687271226242c40488950346519440e8143028e119406a80850e6a03ec07f806102af055c3ed4e2382d2057c1de4b6996d2288c1588a3696d30ad415e8b689c3f1a7470a4e1993e60ad45664e1780b214642144e1594e60ad45e44e139a2a49ea708cc011c1707447054bbf856a2fc45d88acd1c222faa532cbbf14ca0acc51b4e1183aa382e29e8709023a1eec7054e0d94e60b046194b7f94e60af45c6491996fe24645114e0b8b6223546fcc8071096243c6fc4dfd8e6e027a6fcccc702860bd43934df585a2331a6f6d2530d5249526f4c7b10dda1c9a6f2c83906bd378694a81c09bbf013c02683329bbb33847b780c31dc5375e3dd81d10a7a16c26ead4cb1a4d374e122864a9ba351944854dcb904e220495e4dc78a5616e26e1c323041d36f66e186ab1b79370e89b86af2241370629a93b29b7f07e41ae4dbd8d52447a6ddd43d28c20f62328c8250ca2172a6dcc375011a4f1a6dbc37504c136d63d487a705be0b741b880eb038136ce9b385b09b630ebc1704dad828606640bd4daba6964b2c4354da9808a52e26d3c0ed096523d638488f49b3f00a46cf4da380a24c5a5bfc2c1057a2dfa6cfc0671b371fa44734d97844200026c9c3a7186d3626151869e90eb014421340018c2618dc47288e9251621d400084049b071a7457e4d77805e35d6a8284049adf3334a65879e9ad7184c31b42819ad60a0413f8f789ad73d9c14190f29ad3173c2e682a3041a357e00b825e9ab70a8c12e4d578f3a1e543bb4ba18bda2e826a8c535296935360e893649a971e7493343e581620f922f0c2c527f50b5e2f082d6996317c46584d3b805e1012558c7b1156120ae2ba882a833711f40cd4d37a876506a695c1cb2891048e3da812299bf0ad466f46ad81de1ab22e2c1cb0b8904d62bb81348103130c0404d278bda4d72691c02f080d346e1e3949e995b15dc6564d158a7a4e5a4d0c2cb1341344e1d59392924f1644493491d8f762472682c5fb1a75340e3e692ce936704a44d94d01844e538a67cc0351d7d33ce272947699df07249ef4ceb83b650022d7c1cb0b5d245e1f7891690d71f0c4354ce789d6519a2cdc59b2501338e13c826522dd338606480cb1d69337e158893a99b70edc66cc3bf02ba0e12666c5ed11cd08dea218229046e3ba2665c037022120e638b88389993185c30c87ac956314dc5584cc78e120c62655cc6914de11f46244ca182be15b264fc1db0b692f1697f8b9b807201ba5a7c2fd06023bb25a3c745168d2d3602c8424969306bc0d38188968f057c59ac4a70ad912a600c81270951198e33184469603091403a4afd8c3e109a543c055038126ce0ff8330916f08d411d94468f471e8c3d5c7ab018a032c7d047ab9d82032478347a3a3a21e5e79280c31fc11ce608881888e43184c0fa46cf8d9e0bc418492048d9f41ac17990408d9b1b3417982f120c91b3681f830924051b2e365920b0612410a365c2f305e241da356c1b503661a2e36d82e08c6b073c0a145c783ca0fe431392d28b8b15dc2d645458392074c0e789da806714c40194533919222a2285c1cd03a22a6a24bc2d10619118634a85e486b710ec156d3a30b6e06940d4856f037f1e7441441bb814611fc3428466835b1e543ce8770830307641f44135829e072c0c0413386820cfc58740338f764f32016c135035a06d43159513006654740998d2b1d1600b407b81890c5600b474d81750c563a1ca93835b1cf504ce019951d03763a3c019860728de04d4281862b1a0200cc0dd83ff037e04cc6cd41bf8b3a33cc09d8aec837704d4019862b037612dc28185990b3a06b40da81bf166a062407b84f3005a32842d18d22837f140c2cc859d0b36317c2bb8c60837700cca8e82ad035a06d43158d27005a05d407b81890376013c01c81bf027a1e5c71541bf835a06d431580332a3a349c01680f7031205d455441bb99d604ec55440a5896e327a040c0d92999) (q (ReplayFast.packedGroup 6 0xe946d94df580be092a354c7950d062dbc1d98a53153a1cdca3286ed1d5505fe38487b9070e053c6858a53075e2a742be86a902fd36ce0e885b111a64b5407d8db31a9a0664061817a9a170f146854db1a13e09a47bd4ba3857e3a1a43ac239045621d2365c6cb10eb383486491388d9f1b3c891900905ea430a3b0c7611c71035692a80d51c290a9e40482b517620a9c5dc4809948e2954153c11d1be903566d49255054e4bb4982887517460d5c1c381dd07a21e5434e92970cfe026429583350cda29cc60080d518f20734065811d028e201637687b1100a20244718913177f1d6c3c08726974749545bf454d97460af454f42a79b5221d42fe879525be36c415383e704a2092496781a70a9a3a8c7c442a7a4aa0a9c70f8bbe9b6b238ca844bbfa8ba2efc13c827f1edd2efe874827b1f950a9e6d48db124aa0a9c70a83d1070e0f7c1d98099066a1a74a2e8e1118e10a9e92a8e1510ea19fc6d483df070e4b7c19a8db10ba221d42fe92551c9a0f443ce8099077a39d41258bbf054e36d41c2814b14e6300459d809b207d39d634e945d066a17443d4879d0f4e017c11f80ff25fe01bc00982df070a0a940e0811726c231c26d8c5d110ea17f46d4925525be180c3ca87a106ae26cc1f3825104924b3c03781f9034e07640098037065e36c473a4be795260ad45f34f89a1223d941328f88a12309ec134909095332a6415a8beaa5c3283415a8b26a5bf495443a85fd16d201d434e945d1e522e3292ad2551c794b760288472a1930bd418490c8a4ab495493352d7856e0b1451c5255a4aa017c6d488750bfa1e543dc92d7260a077419a835725021a7494b852b0cfe0b143ca8683147e29a453b87090b2e1bb4393891312162024a328145149a03ec5b78a02a5af017c96b92810d3a51741628a3f279629c296bc357049207e4940c2b7058a28ba92ad2671b5249540ee88750bfa092c0f6825106ae0cd43ca87b9058a28fc384943d252e211c295890b0e4e1bb433f8a76a4f70b14538525590ea17f46d4825106ae0cd492a9267858a29d292ac2b7058a28bc5388a3f0d3a517c7055253834a15b2905cc770a763162902c27904fe3dca46fc8df06d1480e2c183a31b551ce600e815b0e713c8e87c822b1e453ca67948239045a3b8a8b7c1af0665447e08e8cc6a1ef072c1ca9388a1bf15bc2b4816326313ca688f822b1e513f063dd8fc0a07f047407d903e8a1f1c1c2874fc183a23f0283bc7bf0b61419608e81429c1b1b2c80846cd8d9a383281fc1c5270a050a18dc31b10053fce1258fdb83f20d741284fc1a87a14f49f34fad825608427c1c0ff03813c46455812e910b22140a14a23909a04745114edba542051a733c553093615425dfc5cf0b9a092c12882a314ca097c1ab9492924714f43dd814725421c9a43acbbf0b9e1e5443a869d04fa3e4c13d8a651db6097412f8b6f06de004400e8fad0216248a511c809028d21d65df8a231e22173c2e6869f04fa3e4c13d82a310ea399c7f240d5866a1a0c06a4e67a8ba399c03b8245260a36a2733c0cb14e521d67c185cf0b9a1a7c14982130bce34dc12588751fb6399c94588e529813c9609683309e233c442ff8f249e2309ec13e8ff30d5e3f9220ac03908293b4e00c806e9d970c441ae4d6987ce4b3c0ec83bc96eb1e743ca83b10eed2dc630a94fe92470bc47ac431b908e0c6a460c3a311f1205646088609023053c40a882e8ec33b2c76982f11e211aa637687b31022204c487892326161d843c086a894472efc511821504fa3e4c13d8d691f052c662a393709573126ca2741498e5a244c4048145829206540a24a2396d224643ca8f25207e38d413c827d1f2609ec76d8d6901fe288c9678fc1119e2dc2511c607054a1ea43d383df0382045c19a869d172a165c58c8a230f3a2ae407d80bb1eb22dd408784eb04ae15b43318452a087040c9a15041833205fa81fcf250c0e24643ca8b6f1f263de698684529e4b3b6c13e8f9304f63c941b78ff505e63eb2792c5d10b9e09f47c9827b04c23fd400e82f305c23eb276dc2791d7f09f413d8fd29d57246c3ad41838b0616bc96b81828d531aa43924ddd884e02c41544d839c5a016c6c14bbf8f2a1e841408bbf1bba36a496781a704d639ec2a683311d4515362e785cd0f42013c1518d5b0a9a0842751ce8b058a2c4a74dc6150092372c0fa4e978122113a747cc01067e2bca161c2c3058a299a742c7bd1cd137765df82810b9e17343ca87a11d0a4b3c0d38ddd048e09ac1518d5b04be0dbc00b832f04212fc65f882b5153d3a2e745834f067a2782745ca49067627d26eece85260a2da434e80771cf608d47458ddd14453a2e11a82c51442286c23d8e369d0f28941628ba29d0b2464123826b0546299273dd42d21bd39d673d82b515422a7c73a8a0c9cf72fc45f98b271ceb0d3c37680fb20a539c64fd80fb13bd2c4e589834f067a2b6a589cc0b06762c4a736ca23143638fe23d8a2096e32dc419d8ab89ba7015c1074bc5978a3c641108ef0978b08e410f9154843b08d410e8ed484d709ac71f4bbf977e374c5e24e69839e4f0a733c0490e41395617a8ff89c4f16dc2a84e0da216401417a90c09b7b2fcc15a8aa09b53389c7064bc5977e36a41408dbd047e179c73383df1a6e2f1470a4d979caa43ea5e2c7a90f4e0a4c07f8bc51b2d) (ReplayFast.packedGroup 6 0x3540e2873b0d1a1a443478993146a2fbc15e87b10dda03ec5b38d5106ae54945f04993838a14f40b687950f42264c1ab92cf07ce069c1de832f06de3e224c9c7bb289226465b682bd14751cee5f58bf3024714f4a4f4085976a02643ca868302461cec5468691010a14ec4c89355070e264c51a8bef175e07343d886eb2a29264e29d87bb16b526464fd8b2b16362c940ea8db8810b28c45ec899113262f7c5d58bcf0a7a0f14384811d08fa0212546cbeb17e62f6c6e38bb08e77309c0be8bef151a2eba091c0990f2a33045b1873b06ae4b3c1f381d9070e2cac0918b248e772c549aa83870e760af451a950914751cee39d8b66962b27ec15e8b1496c728c459082bd03b237445b14df9964e2da40ec8dd186ae4b3a660c09902da309c07e86fd021e1bbc7064c27838a2f645ef87bb0a7a51220bec7bb02f9302e332825c976b02649404b5b83a2048ca338bb48e772d8c0918b6c82fb14f40e885811bf203f499c873b04fe234c0cc92d502f9153645a886687a3047c383853b069e4fea0bfd4b30e55026604c86931b510266349817f01322bca0bfd26701330f44708869302fe374466092ed03ba0e1c2a683b3013115363498e1102fe3744660930525da077434e8c990b2e2d6c19a838707a22a7c2a6928f1816026408e80fb075e539c6134dd1858a29d40bfd41102fd2dae1d78c1482ff3844349817f18e12a363d88a8c963309f413d8f58951b071429d80fd0dd6542a354c4a1289d05fe1628e110d3a1e54341817f03b20ecc5b792cf066a38f494786a90f720b145468b19147e29dc5368dfd14992a361628a8d058a28fc38487b914d229dc5358b6b149905fe7088e3502fe07743ca85b6951b14ec5354955823a2a346e889ff140e331c37781011092210c24b4953858a28fa0bfc2c50d3a03544aa8953148a4c0c1a1817e9c6b0afc9478e349ba32a3416889fe96d7165c6e8941e8d531e549aa838707661ee453e8a45153a165c384866f0d512a360e2811d0e1203ec9fd8143149e200c1688b6a82ff1ee416287950d061e8453e8a451416165c0e280fb2a5614ac29d8a8d150a127429281af034e0fac0bf92cd152154ae08e87090286542c40186e50dda211c54e831928c20ebc1688a529c231a4c7088af31c22499e16289e69c233844349926718ed4f0e9e18528a4cf384493350c38dae1dd2708c6931b521a7434990c32a564a3c2d0945d1d463842a95c69316fe430e34e86930b4251741628e3d251e3a2c8615425a85a50926fcc73b033203f49a1486b868614f40e887bb17460e64431886a9013291c1a180fb2a16291c08e86e50dda2a841d99461075e283440480fb29152e8e08e87091bf115365d1854caa1307443da85390afe16b446988e311aa21141d381010de2542413e830eaa4f0e6c40555258f4226cc958812d15fa4f7c2944d5f9abe109aa91c76f0e01547e44a88669de73bcc1159082aa3b07241cd83d8aa37075423e85b0aa3308ac77a55158202542a34fc5d90bba1a7aa88d4792679410607e81cf0746161447c886310ce201c4099040aa17047438492548b37129c2cd5505865e0cb4094820ca9ff123c459850c82cb059412f54fd8f3a1e54a6154e98f6a03ec2c1945ea9271e743d082d529260cca9e1d3c30a4d51e633e9478a9cf0e4405d54e3893a1492a66c15f259953260d283eaa98719f43b852ef8f3a19f497754b588fa382aa4fc7b103965122a4cc42727fd524e0d78384a8f31e743ca86f50ee151de250843b0ad151be32d8680a8cf047438493faa8cb07940f4832ca8c31e743ca8774a8930ea4a24545f838a16b446a88d3100e4b54820d041028551262c186ed26174c2c2d654478c2e1912a1fc6170c85118634c8460a8770b54197541f8f621bac393541b868e3292a00c4a1194132960e78ca4a7f704043779254994b03ec1cd8ca4a7d307e412553e78a4a1484095842687f30ff41fc8520a7bf07a41fe86e10bc94a3e1ab928f119f07e4467487590ea1d829e5c6f50ee94f1e16a8380a6cf0c1c897473b8a72074407e93672671158639d81550ac14f0e24e85528efb08ac8954149820218cc3dc853b0dde0522396d2830a4d1ca6396877d0e5108de11b823528852ef65de82b327252ef65de82b514b54ed60af84b0a72f1bac3ae45a98dda1eec2d45393945e0b045de48df85a2237a5b5c847198d289651282bd056228e2512cb6b056a28925ccc6ef0dda2e622d4c5a926172354469890f11c61c9c3c0930aa723022412f538b98f61bbc62e480f901e0c62458c8b127f94e265f78bf51c162ed2734c11f1cd14e1656082b1156d4dc60f6824881ab035433d86bf0c0211525dfc90f11c61bb45df534b8aa24d2c2a95365845a085477b535d89c214a29a5c49b27fd3e4e11c821f0456421a135cf9304d5048e0e88ab10dd61e0409152df93be0acc4f25255a9661c9a864c36f04b9430e7058a3e9d0f164c6854db381f63a1a5aec34f0f7614f46d94a2d8f7616c22d5d3670b55284e5ae8a1305760ac45164a1396ba284c1598a1696bb0af416082b516b9427e51782b1143142460968332a07f0774a264f5b856a2d7a755c52b10713a1e1d481829ceb2db415a8a269c73507ca844e1f86de0b7206ac0d515e60b1406a89e6969703ec0808b4a9c1b405413d8f5a900b047440293fc9b67))))) (q (q (q (ReplayFast.packedGroup 6 0xacc15a894b14ca253499e8a13042605f45008467069e14f40e887bb0dde04041e88a5f0b3629842b9892711aa201c457890f0286051426f8729023617b46cf417d869e05f4233d47914b90c3e1878a3905822f02187c2b50566299a042cbb501321e5434187a1076602145f88691207e142c2718b2914722f545f6809b074a03ec479859708fa0c3c68183e7034e0ebc5dd83c3029a05ec40688910fc6119c08f811d08262f8c5d992b120da14a2187ca390d222f5423e8a2507662ca407d80d51332266c99e833506ae2ecc08e830f28f22f72271c08506cf0ad453a430f8a7216042d54085a07e021214bd41101090a3e51782bd16bd02ee37a86e2810b0a5c348868d0176021415a8099051e29f42cb80a907660ad450581c5056228841e3834f074a0c3c1d78c0b14a609540a68f8906ae291408e82d1034621641b3430f8766282c1d280fb078e1e743ca83e707d60d5c0d28a45061e302c529825505a240744c4916a861f291408e834f038a0e0c98d825f01220b3c95f8571223e2a44426814f03450a3e29e87bb052e02ec1d98085056a03541a7830f09c60e1c1d7828f13fa24dc49c951112a90a3e1a782b502fa0a3c4a189452a222902271c099010a02ec14b830f0d1a0ecc15a80d50f3a1e541f581a509c6302c2d689fd126e24e44ff82d1267a09541c790c322d516b61a782b50f3a1e540be83a5051e250c4a28a41280a1dd2271c3832636097c00e90c305bd0c3e347868d07660ad415880d50f521e743d387950f420c3c1c384e306ae4b3c0d281a7065e0cc49ef85ad12723b1436b94fc8b5b0d3c29e87bb0f521e743d387a102fa03eca2f85770ada254454194791d89138e1a7868f0d1a27e449d893d02fa1794a3c8a1c861f0d3c1d983e706ae27e449d893d02fa17949e58a1c852f02ec04282b5176a0264271428f83a21eec29e8ba311aa16b4419811d0e1216441e380fb061e050c3728803035a211c336943d223e0a5414b82f30fe605bc14744e3953214f43dd83b3141a07145b487950f420d3c07d83a528be15dc4048a9306ae4b3c1f381a5034e0ebc08a906d065d02ee04280bb09c50c3e07d81c50e4e4954489890d0332204c421817b04f60c3a271c2b514e10a9e3ca835705b235a205dc0bb010a2ed404c82a70d1a1a4434784e28b531bb43dd930a89c714f43dd81d10b220ad406a879d0f2a1a0c2718d69066a16a41ab870b142225744af8a59149617941c78709023a342c9fd8a9728022a2a385c53d0f7607442c882b5078e0e9ca8486ed0e164c2c29e87bb03a216442ba88f50e122e8c40f8737149e251c4a4873b14a123d64a189451482290c39dd4010bc91c2e4ff89fd0e6e1c2439d45a98a7a074415a82b11cea0e9ca8486ed13f224ec50e893d142a179439b940112d615d450f44e38a7a1eec0e88591056a0ac41e387950d062dbc49b8a1113f224e450285e5069e542405482d9140e27f4384811d1746207c3f9873502964b3450442a78f76164415a83c70f2a1a0c5068aa116d20d3c0ec8b6f259e29541ab8737054e23d452340bb817602120cdd44f124a4ee205dc2b5176a02ec1a782b501aa05f40cd42d98f2a1e841ab82d5259e069c197419b8a7a1eec0e88795074a03eca24945f151625744af8577267a2a5c96681a51c460faa05dc53d0f760744550834f289102160428bb5013203540cd8beb132a265c34686910d1e17941a78bd10b2e02ec5d7811d146a0ecc59280fb074a1e743ca809b29ce2edc1d783eb034a4c6c1c182d904be00440858f4a817702640cd8bb517d61a4404280d50d1e1a343ca87a1146a2f442cb83b3164a03ec1d2834f057a2d9c1ab89b3259e0f9c0d383af065e2edc9ef80bb023e52645f0419b810a0ecc5da809901aa07443dd853d09c62c9c4b8896f0d1a1a3c2f2834f03362c6c384811d27f651e4590419b810a0ecc04c84e3176a2c9c3488b1f01aa1a3c346853d0f761e743ca86830f420ecc4fd8b152a36066c1ab88d1085a4b3c1f38851034a069c1c383af065e2c7416793df258e15c459144e389c602642d4808489c702645da808509c614f43dd81d116262ec407d811d2a16050c372880328c2211c1d78cc705a22ee2271c4e30b534bbc1d78c0b0cfa09aa271c53d0f2a2da451b835701360e945ae92cf09c611f40d28be7274e2f4a1fbc3fb07ee1132091c53d29d102161a78bb5013203543ce87950d0602144bf812313221a442d48995132e2fbc5928bd1175e4cf43d88b6f26aa165c3849401176e0e1c6858be48b531a442d48981147516a629e87bb03a21e743ca85a9128224fc4fd8a29267a0e9c5d18b6f28022154515870b146516a629e86910f2a264c9aa83870b52047438481d10dda382c06589228b531a443ce898b131a2ea499e847d280216a42ba8bac93272c6ca5a8b1e93232fac5938bf3176216440e887bb0a7a2dbc1e2870917721cdc39dcba3103d048e4bf873b178e14f4091949f1475048e348812313032f5c23e938892ff1e544c98df914620764967835712fe28d415e8b6692ff074429e80d50f2a28c40ec8b6f26aa4b3c1c3835713221e74376897f128224fc515933d0e6e50044b58575146525fe348879d057a26044bf8b61267a11f4a0085a90aea2d92518c0d50f2a1e844b8896f162a4cf41ab92cf07ce069ca1d83bc9327) (ReplayFast.packedGroup 6 0x3cea145c2770516424a50ecf0d046642da50acb79073e2c5a4afd39b11ff23fc4af4a11810e5292506cfcd21da09bc8b84a0b84da3ada504cf611ff605d48594a05a24a403c26491348fd33e4c9b287e893f708bc7774225940a27ec7748ed5044a3b724fdc9fb0462085c77b49fb93f63c62502ca050476088c1179086940b281483d822721b92816119821922a917ce2f985ed226d27fe2f785f50bf6492a4fec621041927ee10d8ef08bf34a6c2fc85fb238127de198833893e747a426e902e93df47048dc84d52049278e4f78f0b13c63b624f7c9ef262641e24f7c233043245224f4cf0b04623b624f1c23304363bba4f0cf07228e086485849dfa7fe15424eecf07216208cc8f2499b971e2e2c2988b8693332e3c5c5853d156d265e151830e932b403409c90d880d7239c014806a8faf03643eb4993808e01148a149238dc2248a4c8ce3704fa3f9413d8e36931b42b41448f9e930326444c6439593022cbc1ca8c0c8a9714442a5499184ea459c13690b6931b45748d882712149262e3df8d1093030e7c1c58b2c92ff154c4a2d35d0aa1216e7e9917504de43ca404c7bd128a0f723f1c34106a62b6a297c7e31012316c2978c64826704cc42d835315b125c683784c520c125be7d090b104de458a0a1ce1302862bc24b5c7c107b9258e29386a892c33e9438e8fa892bf1f04359495ba32e479438e91e882a31efc0a847c383ae1f0c2d892cb1605255621d847282cb4d040b2931a92a32ce429e8aa8927f154c24f855090b704cc604484f8a5624fa405c6030c5d0e461c892c716aa202a424c849198d0f0e1e18709067a0b443c7884f10b62536663836b83320daa4a5c6eb0a6e15fc4b5494988fa30a24a2d4d30e51250e957824a92833edc0618f1491d701240fb4853823e3b6c9e645ab8a6a16aa091c34f02452126429884890032004475493f8b5a1aa249ed4d3279924ee181906a9273073c0e28a00926b411c8fb82f1219d24ce2138528924f1204579492381e612c2488c34f15c520ce3848341106523d647a949b121b0d4c1a18a3c91eb299c4fa833f149123ce0d285b691bf071407d8dac91a7527c63c48af8d6e142a0a1ce13028614ec62b489181d213d23d5d06d1b9e13da3cbc7ab0f2d21661ae8248909b0cbc11f8332908714f44db43d98f7a0f62419c7bd1c6502ee3ce87a1094a02ea415cded0d5e1aac930482183ae072c0e88aa6901b185400548098a7614d462947e395d62bb42968af484c7199413147a9a4e2092a3d3c8390d511dce2ff943e8ebf1804a1f473b8c3e108a02ec01b002e003c0ff812500b91cb6095812d054d1c2e3d0852927860ff423046a9a7e64df22d7c9b305ad16b61fc872c8b57047c652459b8f7a1f0463b450b8bfa50fa0bdc1c907365474a06817a854f1ea43ce87a70f2a0a9a271c7a90f4e0a8c1528f8289bf38f45bf44678f521e9c605939125651196077837105b50f4602a8426851f0a3c15a909e861f199412f42d9811a0702153d32104210a5e15b8ac08307384c9be417d89ee13fc36a86fa828734546394135825a4f7c199411799c643a41339096813f0fdc612409986a6050a042c09901aa02140be809f056a0adc4fa8933126a27cc99e8117026a40fc4f841358766276c1d2867d026a278c0a6904328f227aa08bc09f010a0ad415b89f301aa24cc49a933d056227744fa809902fa27dc0c189db022e50444f8418393ee1ec434889e90b2e0f1c3ca868316de4fbc4f18387054e1cdc12a89e10e12237a08bc085013e0ad44fa87b1056e27cc34889e90b2e03544998935267a0ac44ee83c7013205f434187a10396060c4f182d913c23a2ca4f87091b7214ac29889eb13da1aa424e852513de045c0a787351041060e2c193dd07a22164141881321ed027e04c808502fa2b3c04f94111595027e06a896112c6277c1628acd267a0af4559817d013e0ecc55283a50cfa04d455e814d208651e456241358f3a1e541d7877327da1b5c0d2931a813f1a4456187bb0b2e25844b1933d0f2a1a0c5688135154a07645b793ef1a062af41c382a7066a1cdc55d809f0e122b1c6858b47159104d60ea8691158611f4051896112c64cf43ce86830756026c2d7818311a2234c44892d508ca04d4695842d1592052c2b884a102062b120bed2df056a0b0455f408581322ef4a0880d5010a02645de829702fa0ad44ac8bb517e2256c99e8aa30d2229fc51287950d06142c54d87b5061e283c0ec8b6f27de340c52b8387054e0cd439b82551492027c08e82d1151e0da45a38859152a055468d430f810a02645de829702fa0ad45518a9b0f6a03544ac8bb517e2256c99e8a250756160c1878a890a7203f499c945f11a221449ee8a5705b23a2a187c2b515361a444e8830e87a30eac9ee8ae70ebd0c3e1d580d5056a2a6c285895912b64cf42d788d110a24f7452b86a9152a36cc141882a82fb02645da8085177a0a5c5f88a251472504404c869101aa26644cd933d17ea2f545f6847d02fa2ca40ec8d03054e0cd45d3417d8d222f5423e81cd013636ca0a1c53b208102160a18099010a4e4a0a1c099010a0c3c53280d5056a0acc0a18a631296253499e817d27a628020bed47902da1a3c3d087a90f4e2444348879d0f2a19f42d981ad0eee51342a786d70daa0ed40d281a7070a357c294414381aa)) (q (ReplayFast.packedGroup 6 0x2f625e7cbcf1b392f66203937317a7164c2ca86c909252f3e2fe8da09783165c2c8848510e21002299c0c91bc510262c985950d9213042048533092510262c985910eae13042c340e5806a164c2c880e5081221cc4658e6b16871d5c2c340e589ae39aa052c8a5117101ce0398e31014a359c17e8da480e72f3c72e85970b2601cc44c87d51a6a039457f8e8281cb112475882891b49034e2cb85930ca610c2039c07301ca3aba039c0a51ace01cc67d80250b2e16440698213048238246e280cb008a1214451c0670fda228a069c07319f6165c2c880d310fa22745e0848481a72f3c72e86010b2a2cac3248dc50c364af47394073979e397401c8b43113200145e980d31d5e091403940d3968622640028bd3114223a45e78e5d007202946b38bd51ce6034c75886a70bd22f6431b821300e52f663098dc5047e4b6471082f11b492f562cb859529212d0e0728b011d5d2bfe03f8432958b14cc2c446bb82ea1622069c5970b26164430292891a6a112425a8ea91d0605d403f858908661f5446240a5814a3a0c06988990b2e16442428bdb1a691696353848281cb165c2c884830d5e3822069c5970b261f54219807f1a6902960698bd50b2e1644052843b01ca312a089c00528f904362cb8591189503967588ea9179e397401d811326de3abc35381130a56504407b87890b2e065c0cf877f01ca4f4c61e8aff19320d4c92a40e5a6c60434072856d022a1e443ce86bb168632042c28c9a822716cc64f85b50f224d8c92940a581a63aa45e78e5d0076164c2ca8bdd02263a842d98c9f0b6a1e4c9b181a71d2a1494052411397ba2f3c72e80d317aa3ac401d85970b264dbc75786a70b4a32449e98113158916965ea8eb1179e39749b78eaf0d4e2f742c985950b4a2f6465a45a597aa3ac45e78e5d26de3abc3538d350076169467d8bdf084201ba5efc59317bd2f760698bd51d623aa45e78e5d0b2616446518bdd26de3abc35386bf19752f7601d8ea1096e3a54a90932481a72f547588bdd179e397427480d3289e13bc2c9859118d231ac5f0c7cb0b6516962c985a497bf2ed463540d3979e39742748e95096a2f5475885970b2234d40698bdd17b612225eec6ab1c112f6e0648e0881a7226445280d297b31f2c9614bd7808e105a5eacbcf08923972069c5930b2a125424994d701a61b1c1708e2097a3165c2c88bd097a7165c2ca803f00a2105c7394bd19a0a21c42424bcf9c1236942cb85911a0a2d8c437889b058a12125b1c5970b222d8a5e0c0cb1c112eee3e483e6886f194c21b4bb98046019a495c1cd00ca24aa592c2c116492eb602d8bac976f514c2da4bb58f961a442db81a908ed2ec66d8827b04ca3e525d7d26904212e965d2830905e640f25d6c627084d2eae389852697530ff424f934c91f70ddc47d4ba7971e1bb45c84ba5a0060bd485f4b998d264a645b2cb6505552e5e36d82dc970f4e2c37886ed18b52dfe6f092988dbb1b7436c87ac96db1c3c3d686dd0a512d9e26b84c522492d96056826096c73414438848296c34c5c30d83d100b64a625afc61d041d2d762468871913a21c25adc6d30da21eb25aac23f00e92cae120933e927b074c3de893d07b92ca63a29476964f1d0c1c24b2583a60e841ed4b23820e04249a640a981524dd2590c86310ce22cc46c850f2a36530494888c286a317f432142c786a20b1a359c68508fe1aca068c1d301a12c7e0e980a30f821a1423f92da963b1c1c29a872a81a34e640684b1b859625aa58ac69116271f2c36142c780ca0b1c9fe93812591143e08f85350a1d2c2e9c0896a8b631efc2d84b038f0e1ad22d8c1d5090216c2573c35325912b6e79f82f51ec52b6672a908e95a3197c2234acd8c461eb2565ccc90c852b2654b864a958f18741234ac59586111c2e7865f25121152559cb9915650e26a318388958711446b2844c957f50a4157869d0e752af6a2d8021269a013c1574ab3972e1bc45d24aa583a60f6a1c4cc3707123062551d399019d2a7e2ec86fe9537180ca678680953301542384a97848e2a4e30e86429523502437e49f385822a7a4f7c2c318850a2e14589f313dd2a3e1cc8d92951b17641e849e393c646ec8f784dd206121262e685d70d012046038804b00a211da02ac42900aa20a21b5c1c70756026c40841958cba1a020c9c1950326212218cc86310be212c428836b06312a2e3ce87910d792a263ce879114fe1af2541c79d0f221b0253fc63f0c824b4a016c02d1615191e30d864694fb340c0d4929894cf05d40bc902294c33e94137916494bf17b469d4a2984d628a2518c665146117ce2fd85f29273073449c4a5d8e1e538a52cc343223d29563328d5a89531c3c2544a538e2e3c92528c6271c59293e3a4931e939f0ec44e7423d847a4e0a525c0511cbd262e4c59076949318846c14a4798e231ac2bb8b3a90b7256c38f872323e509d613a885a945349f4514927f04de3e9a145c9ef09a2134c81b427584ea0a2c7b382711f150a2e144828a826b04d49534a45811a0de4077816a9487014457e4a419252417c26984b920e128e6986844c946f09bc7d04a35835e15b24f1c9e3206e135c81249e389b613648e047e98fd2278a519cb79171e0d4c55b48ff91fe25aa518c6211b1128be77f919b044e44fa515cf311dea086c7724a29a4fa09c493f4a1f943a) (q (ReplayFast.packedGroup 6 0x176421d84b3002601ba20bc4171cae130472784db1a9203a468c84b50b2e16542c88533090a22640028bd51c8e1444256843b14f5105e2f584d709ba34b46ae802f080a21b4437800511362f545f3888d1cd50396043807301ca105c2e9c5d31ca5105e2f58417117b133472b488d806e4f92072c08700e617ac0728e531a522f0421cc0c91bed039604380730bd6105c5ec8d19087222f2043c00300e6164c2c88bd7158a11240438d291d3239e4072888b110e1f74465889b0d7633b420884b50b122f4c0ba8e8909d23562043c00300e6021c25a888d11321f545f680e51a5a136c5f54bed896a39f426d946d1a9d22360018087096a10440398be709b62fac35d888c97d751b467f4be79a5a1aec6784087800601cc043841117ce2f4c45388a9113622245f586bb01ca33a25f5c5970b222fb46674be78822165c2ca859117ce34946678beb1a3a2f5443e889d17db12140658d0e97cf10442ca8be701ca39dc67486bb11320014a3e8beb1cc12f9e208888b110e232c44d86bb19e210442c985910b1205d4446d46d19a51aee2cb85911119021e2c9859109de138404388a917a634947468e771aaa03940ba888b11961622043c5970b2616542c888890d763484219808700f234245ce85a708ea4e84647854719091aee46488890b2616440728e7d0d76353a562cbd700e6164c2c88e9f17ce34cc7538bed09de13846b18e9302ea2b145e94bed9a662f9c5eb8e9f000601cc2cb85950b22104467b80c5090a226400288a528fa2f4c7378e9317d7144462944319c0e10c46d04be7800612d403992891d4e00ec26d8d6297af01cc5f38bd7099a3a9a5ebcbe700e6165c2c88bd9117a22745eb848297cf01cc2cb85930b2211245f384b517b222e445e87d5114a22744648bd309061abc68780e51cfa39dc2c484e902ea353a5f3c00300e6165c2c88be7099a34b473e80e5110e226c24280c5082233c25f3c00300e6165c2c88bd9117222f43ea889d090a120c3578d0f01ca03142088ce897cb165c2ca8c8a97c700144528bd517a639925efc89d1179029674c8e8d17b202945e94bdd899a136c6ac4bdb8cbe1792477c89d10f9223606284848f17226c241448b9a4a1e2c68e8ccf0bb2223221cc89d1bc6165c2c886af0192122a043c5970b26021c32c843891d31f1c2d9488da91e34a2338c65301a6223433848a184661a9c2cb85910906226c45088ef11d218f431b86ed0b8219c25e7c5970b22034c241889b110d000e0018bcf0c0218145ee86bf0d4e2f6a5eec6050c02381c35f86af17b7165c2c98591189a31c41ad8c6a97b316542c894f297af1abc7034bcf800618046ce8d2f0c0a0a247564b4384f6378a358c0e729d9000e00186b11cb217f472d8d8104fa378a358c00300e6395c2cb85950b221ac4729871b099a14fc45e889d16851ac672b85970b2616542c886b11c9e1b242608493114e226c5a1c4830d5e378a358ce570d622f5c5e78bd51686391a5e7cd190b26164443f88cb0b1205d45e78d4897af36047258de30863165c2c985910d5e120c44c88a10faa23a421885c11a791ac62e88e571b02136c6a48cf31c8e18443584bcf8ba233cc72386111b021ac65ea800511ca34f46f140978b2e164435384090906393c44c889f000a232c5ea81a11c8e136c2668d4919e6394a001c0730006025a2d2c5970b221692001c5e70b2e164c2c88b6710da21bc00287d511362f5424186b10d5e10b4219800300f2021c5e78de70bce2f6420b8df31bee17442e78cf30a222f449d08261061234fa5e8c5930b2a317a5e7c5970b22179c5b3886f1136120c3578d7296cf341420084d71b311ac63588d8716c61abc6f346b18bce105c5e78bd116862f5c5b386b11b212f5e01a8b6317b21abc6f94bd19b2a2d8c3578df6979f362c5b186af1bd52d0e2c985950a222bfc21d8c5e95ff165c2ca8c468d632f4c3ee88730801105e2ca859109a21c6c20092f50a7d03962cb859315fd025e039809701ca17f420b86b08f17349467f8d1d19e634a2358c5e711ce33dc66b803525c5105e43988cb082e33dc67884d70341105e43680050ba2179c2cb859500522f6420b84d109ae137474c8e8d1aba33cc5eb8e6a882f21cc46585e7082e06845e080cb1bf5105e5e78bd10196381a072c5e719ea3a9426b8bc1019637fa04bc09700e503362c98c54812f025c2f385970b2a033401f805101ca10044368873000a232c20b81a11cd503960668051007e025c2cb859509ae1ac44368005082e03946c346b19a0a3662066c3ed0199174e26b8e98819b025c2cb8591019a34e4956886f1136120c3558d728343164c2c88b42819b025c5b186ab0612350204bc05f0bce1e2c2cb8593032e06843bf8bcf006a2f645e88d0516c621b43ea800517b617f47498bdd0ba6358c16286b111fa1fe4066809704de0a1417a84331bb6390c70e94fb1d01174e2ea85d30b2e164c01b80e9004201e42198e81012234cc1378dda97bb165c2ca803f00a2105c7374bdb979e341443687d500be2f6c6b085e7006a2f6474880371a0a21cc46585930b223a945ee84d70b123a740b6928497bb341443988cb117e164c2ca859109a214fc376858697b71e2c2cb8593032e06843bf82c50d6223f43fc80cd04de025c14282f51bb210cc7208e1b06de4c3473f4bd9898a) (ReplayFast.packedGroup 6 0x3342c9859118d201cc0d492970a56033404b43fb87ba534c39240d38dfa000a066c0cd087601cc0d893a706b606f42c7800316b612d40a186f90aa6181c30185ff1ca6034c74f40cd8f4201cc0db846f0a52149c1ad8e6680e703345b980cd00e6255428884690915025e2c98096819b01cc2958593019a31b404bcaef069e025a0dfc5ff0df1025e2c98c6d00061b943c48197033e1dfc04b417f8d32107c23b40cd896a154c0394097a4aa03f49d88b3680e701cc2d98532810f0fec3018bda80e72dcc039843b012d01ce00180870daa1e841fc86950d3201cc2f240978006181c2ff80cd01a6392c04b8e5881a705fc0698e7f1b161a9c5b1417f8faa21b4443889b0b4a34146ce40cd800617fc3018e8108623ab2043c7a10812149423481be80e716441ad89b6800703341fe85b3000603340bf83fd117a1e4c24188a100e6165c2b88c44800703340bf83fd117a1e4c24188a1010e000c03985972512003c01d85b5034e149c98b889f1889120e24180bc917b165c2ca8c4711430ff41ad817e913f3a7426a8d608ba7058c01045718ba6134445e43fd8b2e16441fe8c4a888b1d142b884450bc915c6253870f27cd1116220856887fb05fc06680030b2215c41fe887d094e26dc230889f083e1d142f284452659227e230847108ee11140db8bab0bc921f62ca859118c115c60bf843b091605fa0dfc1af036e06fc2b844ad836211ac2b844098a4614840db87a108ed05fe2c884ad0b2a164c62f8409019a05fc2a5c5250907069c2da4409819a1e4c2d9417f8a6603340018409090616cc2da87930f2a069c1fe85970b26165462f8c49136a12742938829083e05fa241c533019a01cc2c985b30f8e120a204c0cd035216d20bfc43d0bc903360bf85930b22033463441a188e211cc3d081b70a5103360d084090f1605fc43e80cd096a152a43ec1a10812122a3c5c47108e61e749ed448b8ad215ac3ce92e48343165c2c8817f00e6033424581a08ce305a49de448b82fe10243a08e670ad103360bf84090b2e16542c8848b019a19c46438c7f278a325a338c40902fe03347338671105206c42b54671819a05fc733840929f1122e0bf80730b26164424586ed1979122e0bf80730b2e164424586ed1929122e204848b0ce220a423881b10a2215aa338c40909161e749d5817f0b22315a245c5950b2205fc63042ad8f8e227a0bfc17f17a210241568aff02ff01cc2458003010e10242a3817f0ce21e2c450859710f9228641484710352107c2db87cb0c8519c60398003010e10242a3848b0f1650fc45786a1010a37ac70385f10ce21d5c6fd417f8b1e51343c581a902fe228421c88289143165c2c98c48913f23cc9c3487d90fa313a3a2c7450e921792245c0870a56151ca08848a91331a44414448b98b61e240cb877f15d630ac1a9872b0916245443483dd019629aa204c5950b2e033421d8c47019a10ec00180730b2e163c44c8409113e151c0bf8c830de2327244fc5970b22033421d8c4a88132264066843b010e000c0398ea50812165c3c58c829133033421d8087000601cc2cb88991d4a10243c58c448813021c25a849b08123a4244cc00307f6033422085910b2e10ec44c89c5014a01cc2c786ed192e227c3778c7e913f1d0424d8115035e06cc294861b0c8653f43e287ac9133033421d85970a8e31142c7800302fe01cc2cb887d8dd631420bfd44d0f8e1d040d594c31595033629580730b262f442998547019a05fc3778b0882ff504404380730b26120c6368c2f28120d4c59b80fd0f12065c0cf877f02fd03362a380cc8813021c039840917a63ab43ee844910e6396469785f71a451e2e75284d709b63964a368d608d7750fc321861b08ed14ce2c9859118d112b62c98c6889171e240cb819f0efe4a8a241cc5518de1bac63644398d2250fa20bc5970b261644647854718f906863788c96814b186438785e4812f1a9c5e74087814a025c04386a700e6165c2c881a1082e12d42708e8d17a61e2c4534417812e068404380730bd6000c25641a1810e1a9c03985eb0006165c2c884171142120c44f88cb034212d426d9289007634e220bc073010e102420b8413014a14ac0728cd706120a2424540e580724f9204bc073010e039472b8073010e03942048e4f012e1b8470782f31b01105e039808701ca1a9c2cb85910872105c7234439810e1a9c03985eb0006165c2c884390822120c44c800517aa33944508d868873029404386a700e6165c2c884b509c22f8c44c8482882f2f5421c887c814b01cc04386a70b2e16542c88417014a1024744871b099a120c5ef853e8873227424140a59d323a3425d80a4882f01cc04380e50d4e17ac00185970b22105c241889f117e2f6425a84cd087212b62088cf11142366221cc8bd17b1105e694841700e6021c0728e530d4e000c2cb8591095a33b420884b51d320684463889b08721222256c073010e1aec44f88cb1d322f740d0441780e6021c0728e530006100601d84e9251103962f585a5113621bc5b34087810e1134072808700e617ac2cb8591082e14cc200886d10de001444d8bd509061abc6f385970b2201cc2f5840110de226c24186af1a1e165c2c885eb080221bc44d84830d5e2f040628cdd0bd6100443688a517a612b46f94533810e34645a18d80895b0144288948f2a1a)))) (q (q (ReplayFast.packedGroup 6 0xc14181907297af4aa42b44113822621b25eacce1042a54625e9cd9b00d12f4637691e891d718544754bcfa0e6131c92d4a418a5629025e0c87d10b12efe3dc80a308fe1a14164863325b5224e192820e903304741e288191125282e75e8a0b1d6924ae3dc863312552ede8c191ef05e642ca5d9c7c9075e532498d4ba5a4b24914262925e973f1a442384b95816a1dea5bec30521892dce980906d01de045229dc6eb0a76542a5b3d20521d92d8e5c0891e96a31f349f68a7b259d2d0ea14891f2a192d0659a830510b12cd659a901505de3ff259ac2ed060e43322b2c7ad0aca2c32562c60315892c864388486844343c4110907c961b1b742584b098d821b0c583c61b26892c16047844696071a44521443d974a10f2460c58311820e8c6da886095ff196c32e87ac95f714f408e834327f927e690189f882470ea40914a2d945a0faa09ac71702692be63019488958b4c0c2f28661252513de27f89b509ed2abe5a58103155d2ad62e794ae94f723ec1f087ac93ff2e5423e8b9e93e703cc95345f393fe17cc87d85e921f127be19d8bb2858727bc16189f289a748c4269905509a2416a269c4d309aa48ca1c1c7910705299e3e494e492ab19844aa4a2d83520aba000c5ed000127ee01789c58bda184c6ba49b78f8a1b0a4dac6d5010d257e3c987a10d8525562d3825d01120aba4a6c7cd26d122c62988355023e22c4287491ba3b2474426891b49213075451648f98cfa1f149ab48f3870e23cc13c828091e7242485b82851f4d231e38b9090917b46241789036887b10f487e48a18c26540a44fc5d90ba2190a43ec2f3060a0c2481d485990b20bc418191fe90b3416c175904490ab07e41574841823a52dc52c48018d22108423b47f59e721bea3dfc4d71a4500b60168b5a8f3316749fa47898bb217443244785896a043c4f1477f859611fc4af44a3825a1c5c958833303f20d8a0b1c163094615aa392c243115e0aba37cc7b910c6219448788f116061caa267c4cf099a40da34dc7b7029e15f4a07469586c60cc231bc1eb1db117863e683e68ba70bd485c45b190924bc2299c25b04ba007429945a58bda52e22cfc5cd0bb21c022cbc39302190b6612d808905b1085e10b82191dfd16464fd913e8b1f1efc2d884811a21152e3df85b109021782299c5d70bba0b84a8244ad828a12660e7941c892f3c440e04405805e1014a13809c891711345688454887b2e9490082f120c5105e2eb85cf0c850ff600e801102150f0e4558cca858f073c0e989f0806714f4431890f1166201c1a981d701a61eec287811f163a00cc16393fd0bd6011c590417794ce3d140bb8f9a86d3140c95e431988b2140c623431784863512185c7b7069223e44318bbf10c1067e3da8e38832f036426481938d921262086c33d05a21cdc3d886ed021a210448d830b0eb6064c42a827106d1064e37687370f620b4419e810d12361d6c336875d0e12242c39285e90c56210424b8de90a560c2c0188319032623e4188884b062e2964663821b0c26067c09083c30d061a8c20b83fd087a2b940cb8b0c887b07b431585b910b10ff61fe85b91569105e2678583020a200431b43fd973e2df40cbc7cd0d79064e19e82d10325043642388511299034e2d892cb1635026605087f4812f0f3c34d87ac80e74cf436140038b2a1dfc0cf81970b26165c3c480030dca01cc04b809901a6321420b8afb19260ff45a0810d06a6504461d43fd8b2e034c03985930132025c2ca8c850a8e2a4400140d38b2e01cc04b941118520ff421e80d287fb025c245843d00e6000c3c48597032e1dfc3e38741289a069459a86ff0c061ddc627834907f9122e21e854f013110f604c809700e6165c2ca8547188d102630d8422871b1b5427386f8813301cc2cb85931892025c2dc80730b2e23a421e848b034a10241c6849b188a31446148c4f01322ba2245c5b5012d10f60398597012e327c598438d812e23a42dc807300061b943c28597032e1dfc2ca8c39191a2be41d185b317ca1f2c1a9838d191110262b687910b650fee0b385d2821b03f429d9254812f0434039c097274601ca1c6c3fb1c020f6204bc0730b260e3404b84090f9e2bbc1a98c2e881316442c9838d012e0d3c58340978b26164404b8c6887f317fc32140978b26165462f80730f96164c63580730f9e1f1c1c6809700061b943c485930efe0fe429585470e4e1be448a86030bfe21a461781970efe0fec1ee86af1d590fe6001840907f10fee00186e50f12065c3bf86a70d560fea204c6030c0e11521fcc0730b2626d43c983f9012e1e545db85b5087a06a40bf85e4871b164c636409780e6122c3e38003095a1b9436b84090f9e14ac04b85470df9025e3c48593032e1dfc2ca8cb9187e32dc1c6809729b512b620484ad17a10e362c98595070e0e8c1c68b510f32307a256c0730916000c36a87930a95122e299840980061b5403987950f2210ec2044431a73a0f6a204c471095a20a2039c4090a6610c420480730b2210ec245849b18ad15c621d932c886321f4204c4090b66151c039859306b63152204c35b17a1025e2c98595187e0d4c582407380e6025c25a854f0b650ff6372838707b216cc431852b0b3d033636986d51941025e25a80030dfa01cc00185930b2216546598741096a10ec86f86d5091501ce2c980cd18da) (ReplayFast.packedGroup 6 0xad44c74adba2fe476417990ac959b3d847cb82f31f512b160f481e7158a3d8406290ac958b2b148b4826f1f512b16179915904de3e5a55ec1e90f0511ae235844c9513467c85182f322f12a1e3b78a2894ff31a400f876f19091e0e76c87831df9282e08a844693b340dc80f82f31ff506ce0d981ab0311275e301952293ab17f434049d380b22a1a1b5c57d06d512be0b4874d289e12bc1c049cd92ce06224e5c0910cd6097a4d8d0f505ea42f24d7c0b3004126ae0ce8146929707544a549a9858228624d3ca5108ea2eb24d2c47f1c7d267e2759480933b148441c870f05bd0dee3a2837b02d504462a39297034e02f2074c03b01d213a408849859b9623aa31ec6d509ce4c6231dc63d0b7618ea30fc61f1599260e21d844c87ef0fdc562436d87ee0db2222c3f708891d161fb8744814b0fdc05243fb87ee0fea039c3f700e526061fb8abc92fb0fdc544497b87ee2c8a4bcc3f7280525de1fb8a7e92eb0fdc9df405d87ee0172230c3f708c125ce1fb945692db0fdc981496987ee352a4b3c3f7284125761fb935292b30fdc99e492d87ee24b24abc3f725a504961fb8124928f0fdc941402187ee00822f2c3f70bc924de96b8bf090fb21f41328f8c90fb425c1348f6e9033206493c485b9e860c247ca485995b63dea42ac27b04fa3f6240cc27b04fa3fd22e9c5d321412006226856909c22b0a3fdc56d09151efe3ce86c2836b06cc0da469b8742309225dc4cd097518de25f8bdc8bc70e1c5a045df87461a6a016cdaf0059085e10a82168907151c24140d383ae034a271c2cb163d0e2e3de838a86fb138c1be433f8bc60cfa19bc49d066d0b5e2f182d68bab02cc40045af8d2621522d5c5f70f7d164e3e692ba88cf074c58d43d5800637c21d4c0031b1d0e5e1fb8293131e4d321c9c33d17450e3e19a885a87170d4c2d5437d8cca119a19fc7110b5d0cde2ec949882930d540a4431586a63a1216bc71105ad0ae60e4952685670cfc6dd4299869e382a111c59120f2428c1118ed8803f007c621410da35212fc8d040719f0e09b47b0401f80e2007c1d9839903d2079c00f9341071e269a038c1e903ce007c9a08c891885007e621801f00e207a40f383a1075631f45ed8976803f01c40f481e71362007c1c5839f135e2f6c4be401f931e178c0f485d503ce007c4d7825522d6424c17986fb22ed007e4c7807113620acc0f3915d05720cd403889b1131e0acc0f481e706fa05744be81c907aa219c5fa89cd0b2604344d2814b00e226c44be81c9131e0f1c00f81e5002a25b4085811d01f6068c14c90188573263c03889b1056607a40f3831504aa26bc5fa837d021a05744e6814b134a25f42c981c9066e0ae443383d4862b01c44d881e722da27641a9896c8573263c1e381e903ca079c19b91f7229e45b418a8299034509d62a385b4821b07a40f281e706fe0df43cd916e80e3263c0f485d50bbe079c03889370c6e043415c899f04ea2f944ce86810cde0e5c12a917484eb18dc0868071126e0ae44b985d50bbe079c34083ab04e90ae649b93ef103225ca086c5d50bc61bec0f4801f03ce00540868b4102162f94643410d8c6e17542f186fb0752263c08682b903d2079c1c98be50ff61bb48d947fb83d21fec4d5439383d2007c00a810b10b21bb443e897b12d203ec800410d83d2007c0f380150726256408686ed128e21645f2810a875325741d4895690330eac62143a9931e02840f481e712ba259c4ea81cd0b2e26a45fa8be506fa272c4bc814b0b2615f41d4881892bb07a400f801527de042c5a08c428c6f01c449b895d134a18dc4eb93ef12fa0e94621493783d207941ab832d06561e4c0d383e88c6f25b44ec834325da274c2408e0a80e3263c2ea85df03ce337c0388681130101c6038894f126e2612038c9c1002a006c038898f19be07a40f38c8b0c6e282c4ba837d034a4fb24bac9750136251a31bc1e903ce2f9400a801b00e2322c31b89829917263c0f3839704aa3bea49bc06512c90e4e0f481e707260ea44a38be5126d32261c783a512e9321e1d3838f135d32160f38a28990707940f3926299032c9c1da4c7d93620e5c4d34c698bc6175437d477f83a61dfa4c7c98f18bf516c0f281e724c6006c2ea81e5002a50fc03787e904962612621c1e718863124629cf6704d2424a624c26504f63e2a621c1e7180d30fe07d8065028930f696a886107a930ee91d90ef05e647f242cc1e910b243d25fac16917e930e60ed8188984f05741db818e984b1edc15d83d68b5314f42d44c1f8c3a090c99145118a2250a2606c68517e530261138233210918e663a8b390afa31a210dc6130bde086c31c4bcf8bf617b485a4a41a05e133c8184929a0be24a45208bce8af749bc8d944bb89a212ec92044b7899a132c25b924282ef15ec2c28581197d05ce0bb817294c7072c0e481c714c52fd60f481e70e9a0e125f9c7c119a12c2e0e78b0b0c69164610b859083030eb40c04bd38dde0d2449e473380522f4a398c7330e62172a5f7c70906821c9a5f6c79b0ee92fae19a930497cf0d4c0e78b1a97cb0eb45ed4be39f122f8a2a5c1d50a952f8e8ad90a304de3e62592c7b5164a4b2ca8d4bdf8ab214323bfc6850efd1d7639a87b70eb928de51b8f8f04f6458a51bc265146d06d60da87ac97bb00d42fd94dd1b192f6e0ae837c97b3)) (q (ReplayFast.packedGroup 6 0x1f9445d88891192531c2c385890b82195c3aa817102de07cca18833b0a8507c636485571b0a363424981932182141c28280dd03e2223c46694c70b0e162432b875502e24ba20f8c0090fca07c4188827f04d2439484a81f786de2622055c6c90aae168c064807f0866222c44387dd1196226c24981930b0e162424485070a0a002406e87550ea605c435282b701564ba2005c6590016420c18c90848017012430a800b0b7a16fca638503111e1f940fb8b7117e20a4c14a909913a22d9a32cd1190c9f11640648a6880171854024807f0aae1b24005864f0cb230a488d909908b210cc44787e503ee2dc45f8829321922d9a614c6c90a062e8e24988a710f60da2574d46909d213cc2778da3221644d4894912f22460c6622c83188fc32c643f045bf8aae16f42df94c711da124a18cc31915af168c64e8c4a91034c142da85b303521e543e582af14c90c4e0998313201209ec7a8431382660c4c58c81330fc3404c1418f3e862701d409982430426368c2248881200a3cfc7fb90070fc2209c4758b7106260a4c7fe827f04d240047fc89d18cc24322440c27b04f209947a68f411e9e3d0c7a589d1104e1f8644087e093a319844758b7106260a4c8648f468b5b3fec17f9036826751a403a8245026616b239dcfa9051247d22d6d0ad232640ac27982ff23b10f8e5d18ffa867f0054121943f00de00641b64133826601d42d0945d002a0914a348da30c0200e403792af07c6148c19f86750d1a1e4c3e2884f197240bc8f384f323c61d5c8f4433f8b4251744e8863f002a17942d6833f0d52465c47a847d12920d4c5744523a8d21804270855114961e4c34680a487c74abc01c806f00ea1684a2e8015048a368ca3486011a0617841f181d90d1a148c2708551014a292a291c6010b4200542d686a9164640ba099c01500ea09146d194690c0200e4667873b28ba18fc0998d030bc20f8c95781a50d1a16b42f286a9205e13a496691e323b632ac2238557239504cea348da300ea091439d852328ba18fc12186010072517400a806f255e01340998331067e1e4c34685e4826704cc61845238072465c810918f09d246542818c610a4604ac037473b80ea09146d194690c0218ac01c805f0b7216d42d98c9d00de4abc0d287930f221f2c4d986430bae1cec274856d088e138c8cb918f232a0c648c844e3a65623d43f18e8f06a60d042718ad68fc730a423f8c328e774cac817902111ea1cec23f87e31865333e00a8075048a368c300803926de40847fd8ccf282201bc9578cd30c8618644d98adc99a75044810863f0f961a342f28cd1867e2b72667d36f204e312c22c902908922e8e7a2828920691a363468ba299974eec43e90ad04de4582664d44f26f533067ef8fef06323f7265fc30920ad32f618492388ccf1b6c16f45678cce111a0dac5670369303e5268c0f08fa304a65dca1908fa2e0a5feca3f08fa2ff24a4c94914b532e653b8c5108fa31d265bc7450add32d61e487cd18f932ce1818305206d32a67b290db02ea3ffa221c4430ad532962c18575166d20463008ca500722042652c691288d328628f9418993b16d42d981a728a90dfe66c837e9933375c9658ae697833c84062923693632f044d890008b5b02942d6482f829e1ecc1d5857d105e4ea49a746478bfa191a58dcb1b045608b479e4c9586de41b2649c05700a60702648c0f30dc2537a647c5eb250d32362d18fcf04f643ba645c1eb216925c64b88c8b20e2135c82e4c8b897e1304831497192e241d2644c743075e1dd2643c691105211d49c84c1f8c3a307c35c89690bca1c443d64c8587920c941918a7b18ff02340e04b1ba17247cc1198f0e95f313ac57c4995932a2c6c09f813b1ffd2c6e76e813d1d8d26564ca8ee487e70fcc58d49d387e6274a30fc3f30c3d27361f989cc972f0fcc5cb4aff87e62bfa2b2c3f30ac92c361f98b0c94f70fcc53d4b5187e62d4224bc3f3092d0b661f982d8812f0fcc04b43c387e60f0a5b6c3f316d91a2e1f9868a95970fcc5654b7f87e62dfa36ec3f30db92d6e1f98b5a975f0fcc5d74c7d87e6332236dc3f30db52fa61f98be898d30fcc9af40ed87e603b24b3c3f312cd313e1f993f098870fcc97f493187e624c261ec3f3264127a61f992aa916f0fcc96246c587e61b12455c3f311551eb61f987ac83830fcc0e04237866a22dc11b89e8984b1ec49cb42b983920e6c61e82b897eb0fcc36e8da697e3431418990849147116402388a3090d2f961f989d3084d2f761f981e50ec61da433b93210bc91b662ec86d9066621349db4b9389022e4a322c5d90c892f6e3ec94c08c8b17443224ba38cea1b024facdd511d527c6301859893db27c44f6853113e92c8e007943288c71f544528462868b0d14571459d8b4629c22adc55b18d91666330876f0d010fce2cc859d2a261aa41f942b1857a0ac451d4983964631fa419c0a30d0a19bc973401b839e006a18ac1cf056620cc08e81ed0c5637d418a423d82be08f42068982968319d433d85e4964711f423f8ca896370f243e686dc8e77311c627853515d1157630b86010e76109c52e855c958b092403a499d933a049c2914abd8bfe18ba338c1690e9a541c1c089cb257e19c253fc3092071253e9458ecb1a01006e08f8cfc802b253c58d8a7f00360054562806f15792c7e29a8e689637) (q (ReplayFast.packedGroup 6 0x1abc5398587810a4f421c0c5230702148c7b382690b0e424a32bd0f104fe3dda1c0c26704fe161c7af40d59ebe2e743308017003a023412e80d50d861e44a8083808c9f17b46bb452384f609f413c8fd30a4612545de85fd04f609e462485bd1f0208542b385f10ba5159e330825d173a00745b485671a8d17c635b8b9d0cc2255404685068ba73d6c50c452384f609f413c8c491fa63f2c4e58b9d01122ef4976808527a2148a2dfcebd019628622b3c357010a0f243e486671765150618e949689c713c437e44958a821254271856704a2091c2de82811d7e16f630e801f173a19842fe8017011a09742f2926b0e8e0e022b3c5670a824abc5ce82808acf150424a827d04f6159a2c3d2af1739159e9578b9d1fa515667e48fc708b23f2a2a1c30121e9150624a8c53092a312229fc9111869125613f826704f212547af45239052517206ac01f0f3a03544ac93c7054d1256271849511e6198412e8b9d011a021428392af04a1141e00f863f0bfa1ae462785e4892b23cc330827f04f212545328bbb0d0224dc282c5fd0c063ddc38e8f7a89c7284c2f08b68892b125413c827f1ec91256867827b1f5d012602485d28927012c96e44898c0e0e3222fc45f0202040c4ed445f93d603ec503445b92ae1dc214ac2fd060242e20f8c7450acd002e9578294800707c40058601002a116c3e6800312b21b02001c1f100060cd422d8d03034a002c95794690bba4b34223845088bb1cec85c445b862e000c00583350c0200e4957829515b910de3548fec83e307c43008003066a0c5c01c80ab15b910764c8833f931a475a0f8c003066a4c1430086430c32176c00594691b4600e4957884f03e23fb2005c003066a002c33e8351067e0f243e48bbb0ece31f219fc0390c020c5c0018335001619f4055867700ea18ac02f833f255e138c12f8cca863342b47cf8285234d002e3008319001603dc0018075083a005401c8313066a4abc668441d802a51a430080390792504418c86b90d6e0c4c1f9806f16b6148c27c43a98126008218cc8490c850c4e31f8b40852b0054092833101560a0e3c987a10d8102ae055804d00dd07de17e8301224507c601c84e10aa2292c03740d7a60a2b72055c3310c32190a001cb010005012618488bc8007000c006c21300e9000e006800b00061124a128309214500360068031a1aa07c48c9400d80060c5c0058da3001a00c418490d2806311641f880f7061241ec7b28ca9214607840248615005601fc064809d0fde00143ea87d3083a10cc06c80d70a02155486b9517217500368688295231d000e18b94690006112405584e702e1000e0059469096a368c01c8003244e52f427391532426435490b9225244648840f0804907e200c42ab850301b21254456800d00fe3eda09bce7b026e50947cc413784f650b48ce40039b4651a401c8003231e467c8c89199297a139c8cb83192329000e001800b28d212d46d180390506487c90891511c524874a5e84e7243648642d1850303ee03641b4898508be21fc3ee88bf092a142429f85410ab204dc4204283a8d2368c01c8133297a139c14190d1052b09ec7d9428388b20a0c13d90db03ee4362141cfbb1f720c647de4133a1c209ec7e140aba1c248bc1448fc28017002c0998075048a02ac0f9d0d503e309ec7db40ab801604cc03a824528d202ac0f8904b1ffe112458c41f189d207c4a12844904f63ed20f8c1f121a502ae0058075048a368ca3480ab21a23ffc27784e921b2436c18c90d68157002c0998075048a09ec7de800b026601d412182451b4651a405581f3052a13a490a8283245107de2d181f6852b414482482838b4611640fbc881189507ce9b784e1209d02ae03a813304f6002c12280ab26de3d22055c075026609ec00582451b463ecc18c8fba801702ac0059469062613a427984ef0266368c0f982ff04f63f9a0f9c42d05fe09ec7f78ff11fd64c5456b8cc08157002c17f80aa83e311240b8ca2919924c32055c00b28d20c4c27981331032112413d8fde801751a418984e909e613bc09980750486368c00580ab221644d48948f7b211644bc88b8449224644ec2d180c90d560da4477848c8157002c09980ab22263dd422491328157368c005813301563dac87f84491c9102aea34831309d2002c09980ab1ee2443c2248170815751a418984ef001602ac88884491fd902ae3649469096a01d4005813304861c7c28180ab03e207cc7b7912104ee32c484b890126f62294a7541f39eda0a0c88a41f188924432055c5030d92168c29f88b9117600144818369196242042249088801751a418984e909de01d412184b51b462ba40058f731eea3d747b88f6b0a06155c3648ba280170c4c574946909d213bc09980750486084c25a8da3001644cc05591052212440c38f86530d9232c443c94c6815702ac0b8c283224d02ae36480ab225a421432985f1101902ae364855700fe1c7c28185bf09260ba445688a9114a1f944448901291a10dc379909d2112432c3ac88eb21e60c440fb400b86262ba4a3484e909de04cc03a8243042612d46d1800b223a193c883400b8752002c882907f1b0a440488185a30aae02ac22e845b02e20a4c14a90950cc207c46c690c1219209fc87241f18cc222a446482e90b0e43043ac90c921c905c62ab871f1b0a07c445688a71152) (ReplayFast.packedGroup 6 0x24453d44af9fce09ec89144859b5202d41508484886b00041c382c50f7228fc5348a6f086a2932016c02d1e5d121e53a82c518ed121671d8cca81db0f7c1f08293131e0f3c949866107ee00340e080ed0a36145453d87ad04ae02443b381950ad64be2076c1c10a9e125c09780ed09f910d63428e8688370a4c4c783cf04c2251c1d5441987be398c12b818907790fde1ba83d3811a169a1d5c37503810e7e22f82c507032d2c5578aea862f1d9c3b687ac859b08e42e9405980b2328215fc8f505822b4a140c09b165d09fe7e580c901863c7213ec625112508860f68daf0db60c9c57f85e48317529c41341178032260206ac1b10352062a021c65707420e7c59f404183ee4022003d30d289e111a000c04300020a0408b86b901aa1a4c003827f1ede01047b482791d6a032c2fe83810cc20f3c00f827d057e179431f861d04410afe5ad86db166909f67b7936f1ee62f842ce8f74822f0004003827f01aa010c7b78117050109e60018317123d0106000800704fe3dbc14080430bfa0e0433080d5079e09f475a80cb04f21a4c35c82bf00824a6215fc01f0c3a17945ad86db1ef60bbc7b1427d8002001c13f8f6f00860a041c0866101aa0f3c00f81170d261ae439d82af0a0e255208bc5bd123e045a13cc0290002001c13f80d5052609e47ae8045043e1aaa13cc0010502010c2fe83810cc21a04003827f01aa007c15082a30c3a00349788f7b042607e412085f700d63d945dd890d0585088651682ba83c729dc1628c78801b0f3c00640438002001c13f8f771ede1abc06a80431d6a032c539869311f24f4453b83a114b5037e5908ccc80870004003827f1ede03540218c21022e1a4c06f40438002001c13f8f6f01aa0144021891f15fa045c06fc8f927a22a3a021c0d500020e04003827f168601d47bb8f6f0d5e0a8c0fc823f1eca0f4c02193d115a5010e003827f00023d94313838101aa0a8c1408661079e007c6d48bbb0ace4c2463c850507562cf2006c60307ee148c3404007801a0354003891f00020a041c0866121d2045c34992990d7201062838b98801b000400380d505020e047b3891f20fa08848788613003e43a435780c9022e193c50c869311f21b0c9e892990f96438c125824914ee296c0d881a9011202c4538860508220cd404f8a03191a480a003c00100823b7c14083810cc2001c2fe801f0c3a179406a82a3079e00345d69429168a02943a389e90ace36a2006c00121d23d9c01180c305020e0433085fd003e18742f280d521ca3084023804300ce1f9c3f680050faa21dc00685c10b7634ec871844921ce196421a400da1ca106c20c8501001a1962021c00121ca011c1f88f670046030c14083810cc217f400f861d0bca035415183cf04260afc11a90cf252a010c36d86dd16da42f4875800d03c6037c873865900fe121c44e87da82df168c265848510e2100a021c5fd0d724cda020c007048601d2006c09115a24c340b492cd095d001e00080d51ece0a040068edf000e438c01180c321e208e487486af089211d487388a304f1001e76f90f11af635f414990e90bda008c06182390d5e34ec0358d9f10ee21bc003804300821fc441f87d911360274166863b091a07241a9853d07b236ac433816f034500360008f670502035400690e321d20324224847514d22eb432c400d800243c47b390e90bda1abc0648d3b10de1f6444d848708ae0034a608279975a4392000c27904fa09ec0008fd28b7f20440014559825e0702283ca2d0362141c15dc5f105760af452d449598560b04535433ba41e0c24823400181aa0cec34984950cc209ec13c801f0b7e2e6494c891f1f02095c0d881a9042a4fb400085fd0d72141c62785e50c32186c9608ad10ab2286c1608b7a800309e413d8fd10bde09e413d85bf1f02085406a833b0d420a4c0008fc51f024a6405886a10526208c5cd8ebc8b7f035419d8693092a198413d8279079e007c2df85fd0d7218742f28b5b0db649ca39dc5fd0cc2090c60f806d04c117c64d48b788b7f09e413d8fd1045a125406a82a103da0cec3498fcb27a216fc2d785f11d7a032c352ca5b14ea28fc15989e68be3035413c827b067608b42df81fd047e3ebc00f8b4105fe0b947ea86d71f5516fe7e580750b7d171e65f9236867709e413d80d50676247c08b8fca867709ec13c833b1fa216f62fe8a928677035413d827909be07e40fe833b1f95159e34085c70bca1f243cc433b8d5e29cc6008af301963af46a9833b1f5d148e3b48b5a892b09e462442678c22174a08bd45d25da36a206ac523050212542b393ed03521a9435080d50a461adc08b89cb173a16f441480170be24c5c133827f1ede3ad47ae80cb043e2862133cf671dbe43a4873907d21ca0324011821f1145045e24a85670d4a4fbc9768523022e19f439d82671dae032c50183ab14ed1cee76f90ef0196280c53886f38b0629da2b3c5230502125406a8523070216f42f88a12892b035429184950de617f4532856707011bce29182808d57019c3f387ed251621dc0fa85bb11cd1a9606a8495048a148c140838100da2e7206ac52301aa0a0232cd0e708b2439232bc3a5165d174e2f68d748703314c133827f1ebd03561c085230cae125432c826704fe3dbc75a86af0472032c53985d301aa092a32cc5230cae2ef48748f670192)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x141c38b942e901b2274006863f101a09047f69299123e1aa41e8883906b920367f682c1101a01da24bcb5b092d229e38b835c85832b8c16089e691470764681489d810a236c5de4893876a0d741b788c686cf220443e853d06cd223e38b86a8901b04fca1242b59d160ad4406834f13dd20364068ace9103279c15a8ac090ff003c98b487d94e20ad45e34879a57e09a2395c7b90e5521c62ff87651595121e1c28747090d21ae2ff8b5b0df513ee5ad86dd09f50996000826510b717f41a888490eda1d9c565482f8cde20ba42cc5531cce2ae408a83ba90ab27cc958483f8c362eaa2cec3cb0f5a22dc2ce41b98f4a06e42934823968220162dd87988b0f1d1c1c240f5927e03d21b3c36717950036402800d0b0e2ef2132d487104609946bc48239ada09ec6834805801a4a044024811869e5092406c33d15751e9e33487a6900b003470a47e7875e0d72134c74d1c8901665d8805910b209a456c47e58f8a1af23edc603156a1a023eac67f0cee078a3e9cb5b130d04be00b812e8f7f4ac4a1447a786ee09723bdc6dd26311d8621f88288eb307442d4474b986e1bb461a4505982614145ff42c58f221efa15bcdbd058a0adc51d4297852e386239dc73b1c3203ec970473b858a0adc738470593a610a2367d50f084d1b3661e8bae8d9752a416f44dfa92a06a49c885d7175d0af64cd82bd06f5003600684df0d264f4415d44df801a137a357c6930526263c1e786730f8a19e43b386ad83c61eb2355c3b705aa0dfa32cc053041d193e3768818822f005c08b4625a1c242ec17a8ffe8c13247c05a83df190917ce01d928c8be314ac3d34485a57e2672006c00d0d264f440068001090a17c49ab87c5076d17c6242800d000219f41db45c189b225c226ec97109ba4cca28ac0c901963ad41328eb6890b0034242926303fa4de40d886930526263c1e785150f8a2c9c9ab86db12b91456006848524c617049bc8053015a06a40d88293131e0f3c0008515077d125649484948b8312140068fdb24c516ee32e859d8e8e1792242c00d11f2121208bc00f022d0a6663a829918f51216006869327a21212257c7990e26179214ccaf70532300a242c001076e0dd412b83bf095e0034149898f079e121494c81a90162145603780131399121600083b706ea0efc257805f001a07f40fc81fb1aa601bc01b8039090a30e400685070cf605f456e866d00020e1c295851505822b8c6188c37186a20145fb448580020efc9e9855315ba050c24245998bba09822b5c55302863fb22b3c1d512961e04558451594e2279c52d8a7510d628fa282c59718e512be006869327a23fca091ca0314ee279c0918a74862b279c52d8a75062a28fa24bc6dd09f9121e3a585e4883729e423d8a84827b3d54759813d1d8103b619e834901d910667aa8eba87cb187c21341e38e2a1c442f2400d801a36a40f1942507574a3c751437ba94227b20f1c00d000202141f281e3047e247c07f806f006e1f841fd8c3906f603ec59d82c51405078e6d4800d03c63fb4243837b0a7a16e493d8e4c86f7279c1628af283c736a4000928f092e092c006826b054207f46d4808507ca00041ef928f079e0e7c1bd84ed10320eac0f1801d011a15620f1c00107c223ec3b884870dda078a1d5c39f04d6021400083df079e151c1d58091011a070470b877b07f751744c843ab87be0f8447d8a7b0ee2146c1d583bc86f700346d4839f096a092c13582a100ee34dc0fe81ed010a0f9400083df251e084c2f98515090e14142b3870908320dec01e83fa88330f7c1f0928f079e1064008801d04ae02343628667077a070470b851b0d9a1d943d644198a8e14ac1ef83e1066a4a3c1e788fb14f6106428d8517002622ac0e0841b06ea1ab433586cd0ef61b94a2e84ae892f0eb41d984870a0a078c2cb8c15058a293220cc5130a3607041ba856b02d50fee1ef83e1251e0f3c1fd8b5b0e3229ec3d6876508310fee149898f079e13f430486dd17ea4ca43a283fb0add0dee149898f079e4a7c362849711561394304801106ea05ac1bd856ba61a15a21cfc39f021e1f822b3c047122e52e443782c517b505660d481588a2b21546cb450795ba5092257c5070e4e242c257884715aa516456f45078f721eec63844af9226242c46c88471bae50f45ff42ab92aa0aaa016c6610bc900360168293131e00040428da9090e4a3c282833d0a0e092498281fd095e1984150800d02661bb40f183af255e169a283cda9251e121c0428213079e0a4c000823f07be247c07f82ab18864abc53d85a700de0dbc1d780371092078c6a384270dda174430187190d9a140474d908b04f63e12282c953180112be9bb945d10f9121686c827b1f7510f6308864e886b0454245412f803a04ba166ca371ee609a484c40ed947a0b145fc402d805a092c128808501da121494940ed8c0a07ec0fc81fd0526263c1e780010cc20a841fb8d470b3217943b3876d089211d436d87991b520f7ca08849728ba1b3a02cc26504f6216a016c24b03f607e40fe81ed04a20f3c0008da907c20f7c0428487005a121494980ed07ee070425783af0ece0ecc2d3930d172e1eb42b78011003a1c1402c810b0ef64994366843d0d961d8421a8611059912be0008da907be0f3c94983f70382078c376800107be0f841e79297095e5174610847500b2) (ReplayFast.packedGroup 6 0x30248ab8219225515ce08f93c087b738041ed456b8ad615cc878822f1e3d15ce118823b1dbd15ae90690cf04663c4a1ebc7bd07ad156664083be8a2b36bc61e4507a35a13ee31c8ca5167e15dc63742739eea09cc84d426d850a09b47c84495a2e63f3c13790ee88d728342358f8f04da3dca235c273050a426220ccf17245608cc86d43fb8f6a4cd211bc23728850fce5b68bab0bc90d161a5834487571c4c31443a98aa6154424e8528873f3ea485c826f22d10d9e85391c105e645f218cc0011f3a429c137915e862b15cc5ab431396ba34ea166c4ed0df90b0e2fd82191c550b0643c944e857f19a412e42bd96f21f0c5c542bba316428c143919c856f00046868e05051235c215ac6a90be22eb446342b3a14a46bc1198f008563479c14390b084cb000418c407180020994038828504e64232038c00100e10a3e85291b30612408a08bd487022d09960008c06846b00048c58f99050a428a0fbc6730cf2255c35641f3800223cc8528f9b051246c2099c4fd0aa5045e0008dc9183a343207ac00112dd01de2f685e9237d010619781f30f261e845fd400d808207dc17f906a80030004006826500ed0006000807501ea00340008117048a090c9828f8914fa04cc2a88a530569016632f88288003000402c800d01ea01dc2fe8235051d09e60d781b7024e04ac20683a8846b2cac9314059800203d400680770d72045c96781a926f24e147c4834f1449000607a8117001a000413c833507be0904665851524c604cca088077001a18fc08b83c90d6e1ae42fe80150002154412d87990ece1d1c3a283bd00b206c40db818916da4dbc2358be480b3003403b86b70d72045c1e48b5b0db603d411a936f00b108d62a9800d00ee000435b86b9022e0f242a887990ece1d1c1de80f5199600541c38235030a04240e08947274a32ac43e888114ea29dc0e885750b5104ce07a800d04f2090493180770002045c1ef86b9252e04ca14bd3e7036e20a213cc00d00ee17f40008015022e0f2498288a30d7209e433a86b70aa218fc2f287990ece02942ce83bc84f303d400680770d72045c96781a926f24c14099c367059903d603b800d0d6e045c00a85fd0cc200041e4813301ea0fdc1ef8b7f011229ec05285a7075e0eb409c82a104b250441af82450aa21aa43cb812283e7078c1974133822e03d4681800d002a01dc0d492990c3a069c2fe86610bca4d1400692990c3a07b408b9411079201dc35b86b9002a18ac9478725052e2db42a886a90f2e279c53a8a3f123a29c207ac0770cc200041fb8117079200342fe8015173a4f5c9c887a7002e00741d789e9196a078c052821101ea0f7c2ac40f5822e0f2403b800d0d6e1ae43e982b5026607cc07a8a2483e74abc123413d823a522ca1e411785762ef400682bd001a01dc0008bbd0d6e17f400a82c3001a01dc5de813d0d6e07cc08b83ec83e72ef412381ed03f200041c382c1057e07cc97e8a5b14ea0acc51f413d85762ef400682b104f204f4931824103f20adc665413d801a18fc5de83cf00ee1adc35c85fd002a19842f28297027a0c4c120813925322db40d48e26862704f42958001001a2ef41588279070e091c0fc8add03e64bf418a413d8002003400a8077177a17f435b813d0587090409c82c3055504f60068bbd056209e4160899504f604f420c42b185620aea16cc6b918fa4d12158cbbd001a0ac415ed2631996090412181f9056f145447a8f888563003431f8bbd079e01dc35b86b90bfa005433085e5052e0ac424b85530a9e16dc0d38b6c8563003400a8077177a18fc2fe86610bca1ae41e786b70dba2d6c27d8494852f0f3c35b86b90bfa2d8405a8b45100a2afa135d3d3112d096e00a8312846b0f241f98b5b09f904e60db9295055d03d637682b11ce903b60468db680ef03b4006864b052e09ac042825b01ea0f3c076800d000250442b5855100ee0d7c304812d0e2e2d8453d89451d2d01de07a825b2822003414b855101da1e2403a807704d60004a128235056e1f8409c8ab6856f340c0d4929903b22c8c5af86b125610a5e076800d0c963fb4135808504b603d4076800d0002504415e829706be18245b08838852f03b412d807500ee3fb4a089425046a2662091c12314e1096e07682ba81eb0a3c076c0ed052e1f3c006825b079e00041358085260a090415780ad11f631f453d928f056e03d420b8acb04c217441d687190a8e0e7a161c25906b90ade07680f50b7236a2076c25b01ea00340768241056d096612c836f03c60cca076c0ed01ea50941d5825a81db096c07a800d01da090c15b40eda84a03d4161825b048e07e407642b7923e0fea14bc0f51b51096e07a8a650792000414b83df07c209ac15b83b3075e0b6412d81b700221b1439d87e0856f24dc0428a650792003415b886b0c9d0a5e07a893710220a5a07ac89d0a0e227400680f504864a6405681a9000203fc0428117002a203400680f5113a090c48f863f048a29f4a12929907a23fb42f882be901b203404f8552901b227400680f504f2090c1228a7d123e498c00080ff0aa221649bd845281eb227407a85078f964aea07ac89d0b262274006863f00022034283824104d64a6448f83d101fe247c00a85510aa603d44bd889281eb154c2a881b7002a215c1cb8ba901ea12a49ff8e1e8a0f203444e80850aa2)) (q (ReplayFast.packedGroup 6 0x24b636f932e824b049419946f98df225aa2a6ca7718f211fc62844bb8a9a143a25bc4bb096e24b426b893a925b12dc496924695431e4c55044bb974a12ec92484b924b92ab65ac857916a52a863cd87a1095d2a760c7930f1b99216642c8c3a81330f1c04c485990b244d4175920894fb29f454e82ef16f92a7690382eb225d29f691c91fb05e643b23d2c79b0f421e94257493b898248fa2e3c61f0bc908ee2e3893b22460c1c804422f845e08ec8984a27967211f459849e193c24e3213fc27f0192032c75e483f9f36469c0628f008ba7022463f45c181ce1a2a201c5c1049e100c2e985c1848e1704201c83f0805170622a84030f964d142d086a127a619f42e080010c46289a2e0c8f50c464c142cf84f10b6e06a42e08f99204246640ba8a02944f46348c9919f1f3217dc1894a21810a1b0250bc9772571159628985648b4b00fc2d242818502296a406c8290afe02cc21443db8f6e0f6a29fced91df209bc75c43498a7e0d2440649d99e8a03148154403848e27642e984550c461ae435b8a7d0002465c8c68eff227e3e642a985510052011425a8501080621b443b80050fda4af45dc918f04262c224fdca8f2315174e3a386a10ba600044fd49f9942e28844fc8a2693f7463489f89fb2335174e2e98fbe9293252461845d39d763ec40148f7f0c263efc2e98fb095032a745408ae4953b0d3c1a38c40950b1d0c1da4a8186922c3a53ec52b048e23d253dc6f50dee179241fd3050689201641f85e5014a201253ccf1b06123b3251fc69306d928f65358c5708fa3112204c60128d9015602a840882d700640b54a33a652313c98649ff94322de45c1877f171923d64ff8001147a23d498285a1147e28cc526c34517c528fe1a2919b1dfe3e648c69193018a17b450c8a750c660c4a4ffca3d11ea27fc3254a3d91ea4c1451dc345026d28de64f83be946723a43028be11a8d285650c809b162d193e28a864e86632eb419849ff8d7216ca4e4c4f308a5250665d8b8a857b285415e45918c361c12111d26d13de27fc8d9421d96b6272210bc2230b22085c10e4623a5fa25048c9442398fa1792198ca5308462d343118330945f026c59c4a2b8bfa4cfa38cc7ad0c3e1c620b5c01702d6324a512c1e30659286e300933694273c3476c82891d71281e33b85e4935b01940e68bbe92d7073c4b548f593b226b447a49d9940e27645c749ad800226b23abc75715ed283617490a0940f0d2c1a68af486770cec86749ff85fe42924f9c0eb05c10aee00082ba93df49b48c54235868a08d24f6c0e709f115fe2308470862b05dc2bf83149223177448849eb986e30c42ba8c2e92f71a4c00a86751172078c103862892770c1449d45c78b8e43a223dc97b08f62a7423f8c9688f711ec2408a8093630c7c1b881c08bc7178c4d849e98ed21d8c35649e18eca31f24c6d1d1131a47924edc5cd26b525ee5508cc308fa326a3cbc97b1ff503ae075879692e322e434786288b83246494c8a1289bb13744b884db0b8127661a78ab6939b180c57f87630d0126f63ea8763010a1eb24d4d3a120d926068138981239125d618490b0852b0a544ba42f5a042467c17a917893370c0c4cd49a586de2f8a4ceca2906de07ca4cdc2f122f526663b78bba932b1b5c380499195d603ec59948cda1462334810469f8d3e2d6a4c6c6a723cd16b601c844c852b0a542d64981861242a24bed0ab061240a24bdc3072171220644093fe92eb428c8cf83092041258e4b190b492df40ac4b2c30923b1258e819830923e5257602489d887e74e7c1f946ad879a1ab24adcb631841254e9bb930d172923e601a88f8929712742f249458f421e743718460927f4ad4a944937939628a2496c4bf24b524a6302841089ab2ab459c44cf899e290426a91ee923b045c18b807092231744340438f871e256c8cd871b233d243673689ff1cda26945c9490388c211da480c96d055d0a167d290b5050a46ba47cc02f1ec10d161a28a3291831ef446048f5933209ea408c1e3102123be00090b11f420a148d548d9a06642d41789184919b0bc48bc481990321172464c67f17b923061a98b1e8a5b14b45e9453b8f6214ea26fc2a109bd1b6637086d8917f1ef45f7436da8b60db245ecc8312f9110e62f892c851b0004146429180020a420b3c167088522ee3e48c88917300545a048b788fe4e3a28ac1ed0a29213e1e48b508fc31f84427453b868614ea456c3c914f521061e28840913b072c46048979ff6406c1378f449127097c07a4881a562081c9ef487d86060c1482942b180020ac48d543e380020f8a43cd1bb1fae032491e486ba382429c1849024801b00348264859860a0bbc8634857865e5194092477d8efa3cc2421cae301f62cba2e0c4c30b82490a13dcfbb232e09ec86c43378aa20cdc2a9432b86560cc40f481e2902351944ba480d868e2bd2402c6dd0a491f864de884312c91ed629589628f2f03bc0e04747978a28ba39dc49d149514162828c748e4b525c12546c5928e149226ed33309ba4d1c4b8422b845644c233cc6790f8a25744ab8798895f12bc3d6404981ee0122358c1cf06170e741854591842e428c76e821f20f508a61e686b90cea2d040f186db0665085e2c88217045608a4778464f9926083231ccbd513c1182611c822d1dc917ee1df918a8b532d6ca3f45779456) (q (ReplayFast.packedGroup 6 0x139498e4c7f8c964cfc2014c53807613bca0a4c4f8ede1f6a625c0c5058510e6001843927ca005401b8b511699312600091888f2f41b4463428f851e32cc3cb4c43866e1822584c1910f5912fe99f8075080503b6076818888f72c2425f847a98830cc49ff48fb91f60a943d64c3d842601d411b403380662b9a5f3c7cd26ad2d8600082948ce7094447a44238f8a17fc3b186730d6e148c211470da57e513c38647e3923e2d822cacbbd0305085610a92d08abf1f8c52d436586ca4baa0abc1cf0a6a1c1c1a994d4828f019403a8f0681070d4c3dc87070a6a1a1c05081cd078e047c2ca8be71342218c433885f100e22cc0d1881d028e1434041855f01ba0d94030806302ad1be61a986f8814f31c40538c3298771394a394c3992220b7a2ccc2db05ba00742cc4c29915e247220bc41713a9307e03a88f48223126c08892970f36494a190c7ad06422e5a60eca7501362cf255ad497156a084260ac41f0a4d1dfe59d8a0316621dfc5974c13864a082a604cc59185631143bf8a6a980f3d8475c82331f492fee3e3867f12752e165c88b850af22e224a8c95116792fe628c855097ef42cc8f682891f4527761fe89dc97eb2e7407a4bb380862ecc1ca499380020c642fc89930f0519a6334825e8faf00048f143f587ea1f5a365c5cd0ba21b2a4cdc76d0ece266a5b3cb3d186a31b42ef8c7a948329045b3408d863e02340e04bf18a8e248a58cc00112b9085610a8ef287a707cc1e9807095fb2c6457e4a9fa6761caa542cb87236527ce3198c8a88331dc45428778845f08bc20c43798b9a2a7a046c08d06f216644f94bef8f4a14a2077c6d701dd2fb6000918a964f0e9458b46578732195a4eecb9d0ab127360b28d4691a731dc59d88d318e11df63cd8791139908ae593822a8c132774304877c8e93513c98682610e9215a22c6c1750b1902660e6809896332c647914bdd8cfa1bf25e7cbcf214e17bc8de4a6194c242d25edc01d093e1b12242c83909092f66175901e946f23a42dc8a3697ab1d9c33b867f0d5a179412c949297a707e448f4b7d9d922df4787499b8cee12ba1e7c08514ca0f3c3d64993932652e2333d023133642921e5c3cb0ccd2f2e8f4918105e642c22e3caff0b8d12fe26b84bf23c129ee33b8a7a978f25bc8564aa78e2a025a2a2c545154d2efe100835c845708ac79b4b959e563f9c06191d8955b2ab48d54b798a2a08425b1d0ad234e0c0c8154b21a2f2462c1769020955b40bc176918094cf49d45df44c581863d42064cb2101922d8a23dd1dd098a47ba117c22f1e6e08c4773441b88f6106a44bc001112d07de1e681f690671ecc4194759869e1d624c1cb9516f124063e3877490e3317c480423d802a08f2332c3ad27d50eae34c83aa856f0ebc5334117822e0ada26fc1b109bd0a9633282a4805b079c016400b80161afa114c015045107de3e281f690a71dac438425983ce0962110c1e9044120ce23f8832906b000441a45c98a6a214a18ac5c9062a2ab225ec9111539106e25e898308352f169eb88bb1a8d125617d881723f109ce17d870323f109b6136827309292d765ae81a08b0b5184a37447b89aa161423d44c99eae3fc42648fe8930712044c14bc192f206325dfc0931779056e0ad818c977b042408380208193032c0648ec282cb19840b293d68a3f147c0e04bb3a68219840b24bab96e24532077c2df05ba03bc988487d8f8e4d22152c2a52721150e330939085df0bbc850426d84da125219dc397060f25b494942fb860e2eac17d854320010bee17d82f920290c1e19d887d21c20c1c7ff47a58f261e925d8c237266e085a5d5c2fd05ee0bfc82d40eb81d60b6a5c9cb9317b24d9c8064ba988e211cc3ca827e974b20040b192a88127056c0494ba397823f525c9d059197a43b25bfc82908e61a642144b7d86123b625aec6e101e62dea520cb5d09b6130483344cf899e29048f484db23c5110e23a8a5108852dee4d7846110512de6238847300a60a9a5b8d017061241e25b4cef91f0e03148b04b6796ba4934264906896c73c240628fa296bf477481884c923dd2d76835924f0986495a5acc35d254e1aa25abcbad08ea2a324efc4e513bd2d4e0c3818518852d460098ed2969b26bc23b43cb87960b6a3b0c021135e1d824bac975205d2afe125836291230aa4a4b44b389ea224425942a9a6ee0aa2058cabf016202d42124ab7956e154a154c2a9175a17346ee483f89460d7213fc1a90b6d087e13f883e842b087c10a8ee2969746948d6855723512d0e2fe89db0c852d063b187691595224644884fe966b469c8ec830521592c6e58d913929de3bb243ac87512b922c603288b0964f08e41168ee68e4b0d5c3924b21a3a63f8c0618f26963f1eec3934b19847208b477044d3896a043c2694b0f821e178a584d1b7238213048dd4afda14e46f41198f0295d30c74a554ae585da266c8504a8da8524a9ca4b444388e611c405989fc85534ddc5d68443151a0aa256fd4cb1a012b660d881a903112b5e3f4824b13fd2b5679490ad23aa08cc7824ad3970e47a2567c39725252b0685991eb04663c224d6cb9114ee2bdc62889ad18f12aee6198c7907462cea55cca19171a12045c54ab78aa213942108528935f02bc4d74ab580a611da558c46107552abe3c98bec8757107c1d5496b8022521249dc9570ee9) (ReplayFast.packedGroup 6 0x1a442d441c78d86023c360418b8ba6097a0b9c1c710661ecc5c18d1306d62e2c1ad8b8882731ee43d98c7a812f05cc04b94870cc219fc0f387a50f8e1d8c3d689f10272151c0c5940925da1bfc04289f10dae043c227816509462b7459041738cfe04e40f3824f02e625b404b86f50a9d05ce12782a5010a1e740c587c70cfe04e4330866d04be272c00b8b7f146205cc5e28775070e2b5a0b9d40913e24a7c4a181730fd22c5a127c139049e272c2a7809709da1132127c097016230840c5867f2812521c33081e70cda27c44f4852325da2b741ae88c90e8e093c59389fe89072fc4a8b4425838a071c0e489e484e71e1460440978f8e04e40c58273282219fca04866103ce025c0f18775076a1dd41b7835d15ba094448c8a88812f50443e38139031609cc1e78775289a069c0d29409076a0dbc04b89dd12b9025e3ba94870f5a0e1c0f3809705462f541ae8add0a3d09cea08867f0cc2079c3cd879d0e7a1d0c3b3895704ba4c342d3848308ea005c2a384250c5207f4103836104e5132626484cf0356130c7f544cf8982136c7a944b789823b3a247ca05091e40542619128891f130426d900a89074c342d380111585062e28594870f8e062c2de835118fa1d0c155418ba90e4f5c3a18c7d06a104e647485b503b616e4330866d13aa351c30286030b6628e4021879102720d6ca1c89250efe0efc0c584d309fe30220c5c2930b661e4c02183bf021e1fdc28b848303f2062c1408c1d0136279c1c58a6c83173f447c08fc51d7a3d9c0c5879e8273351c2d987af0cc227542dc85b503b618140218da90c062444336813909ea123c1df84b714062cf459f86ed174512de25b8a7314ee20bc53744b781362e8c7e88fcd0e362d9a09ccda902724c9426785bb14d504e625b81390b77315462e836b1665167656e827a8a2f0d8c47a45058a2e02c2254ca9704a1125e2a9814311dd113e4f8860306ba0d8c9f487a9139910a607d801a87f7186c0479344879324dc22743bb975a092212dd18b235e08c4852422995e2249c4f341f19862120461941b3958a093a0d5c001206d062e2f7818a82cf0b9462440a5808e5274a3e409f81ea298438d839e811f001c35b86b9013e004412d808f26de52f4052408f800e027c00b8015003a004435b8761262e096c0d586b9022e154c24b844d011e15445b681a702ce06341fe4167802a1ae435b809f002e004400e876104b6045c36e816703664dec22641b38d6e096c35c82130356027c08b86dd16b6000423d838702ce1b6c0038017002a00740088761262e19f4295863f0bfa19b456781f1045216ec6658cab255e0cdc4c9850508fa07540d98c50845306ac08b86750bfa1adc35c8007002a12bc2a841f18bfa2cac10882210aa1029600081170db6257204fc675013e06ac31f85fd0d6e1ae400380150aa202942ce8261077601c20d9c7350aea0fea04fc63f04b607c435c86b7000e06aca6683c90366112404f8b49081a13b433a85fd002a1544052849d0b3a1c445d684a904520b6c58c43c9802a4dbc5de848b0baa154204fc6b7002a2e7c4148055084206c40d4809e836706cc24b43bb876a0ef41e4831684d71e942a841f18356154c00341ab8c7e17f435b86b90b6e06941dd81ab146601c20d5c6b70d7216dc0d48829002a17f40d2863f196e069c0d5800703e2153c33c826b0bfa19742dd874f16da21fc56143bb8d7216dc0d581f10c7e50449e986b70d720054003854f0cf217f441183ba84d719d425741f1802a1ae42db81ab03e21e6c135842928224f4c2fe80430cea078c1ae8add17d910a6211890084d7504413541f18d7216dc0d5941127a618fc2fe86b7002a2bfc2ce87ad0bca25dc0f883bb0d7216dc0d586b716b61b7c2f141f18bfa005431f86b90b6e06ac35b87ad000e151c9e9936f16460ff42148bb503e21132110d2b10442294a3ccc4f10aa62a440874711928e2fba2adc71d0ab51c3e4a7886c8c7313bc2a9459180022fda298c4ef021d108e3018423168114863b985ff0daa256228fc08523160ed44d28a8888d71f2c9b442b5811223ea14bc0b11841095623882a508e507de28f87ac8397093447a419f8396160c298819e827312dc27a8a6a825f04bc2e940418f361e4c28a8c12800f2f8431c86b70d72045c31f85fd008200b45ad86db000e07da020c00701ea2f8435440078c72001c122863f022e1ae435b85fd002a096c33a86dd16b61e643878805160e16ec09c829708924c3412a400797c2001c31c81170d721adc2fe801504b619d436e804115420a5c29041f780021aa45e54041800e18e431f86b700aa2e7c020844d00061aa413d87a31d15001e31c863f022e1ae435b85fd002a197c2f286dd03ee4c344e5809112d212bc0588c21000d07de2fe8639022e1adc35c80150c7e197c2f286dd16b6112427a8135828603d2020c6390c7e045c35c86b70bfa005409a825b0cea1b7436d8711254e0104512859d285e069c0db942927ae4a5c23b82b501e904d600a86b70c7218fc0fb81170d720d5c12085fd04b619d41148711026a06bc0d381390b3a164494b93d7076e17c42354b079542148231cc0750f1222e430e8b0711ea18e45f08de50d5118e63d1863884ab13d425b8c1114d62f0c12a800116d118e631c8a18852f186c02a82971009286e1208a1a9903)))) (q (q (ReplayFast.packedGroup 6 0x6f415747738cfa5172092c1ff02491c46229930d14510e7e000839e8da71bf4a0485528b131e443e28cda899302149e880071441130e1d0894889831efc44842318e4608c498344b7822e2d0a088c6030ed219dc30f85e4817b04443c980bc891f13ac36a89d688474a9c37d835d13b61b4c3e693e70d22160a05ec79101790f562f684068797023c16c42bb80020f52156c8c50b1106ee233951f037509360e98aa283fb1a440e34191810a071a08bc76f003e108a02ac7c7032216dc0d280550b6613b433e89b11192114400881170e22504c505419191d201544648011001e13b40fe854f1362271c00a903f0f8e0de40c8871106ba255c2c193ff118e0f94234899700e21dbc22841fd83fa09345438054849b0154126947111d1093602a81fd0eca26c43e382ad09da25ec0fe82ad0576015481f876f0ee6093451d42bb80aa0aec4cb801111910aee3e380550eca13b44d8897a855b01543b289b10f8e23d448c825083fb01544d88015207e1f1c03882ad27f21ddc6ab873f0e86255c15f82610022005c464806f11ea07f44088add05750ab602a87c7012e51c42d9428196be130c81684c103550456042929314c9015602a84b513621f1c08a928900265024087903f083219f448c879d0e861d9c34585e2822b0a04a048055096a043c4d8903f0f8e104408a87430eea1dc422480970b6616dc15681a50ab2120c26484b71482031422f889687231ab41e5411580aa12d44d884112812043c81f84250f8e16dc0d2811520da0ed42f14115896a043c24784c9096e045452080c508be06ac37782f3141e295c1c88a948a8b07f44174531a1a6435c2ab90da89b73dec0ba9134882b1054124427f84fe240a140d4fd136d01562a28015134a1f54a0487c70b6614c42db81a9034e06942958449055a19f4336903f0cae0d244e980550a8e138426d82810efd136e2398b7f08ea039400b8b9d09b50a066d4842505022bd457189e715de2bb42cd809b029e24f441a830902f50a0607d89bd050230bc7a98f570aae3d3a4dec0fb0b36506c00d8199137a29b24e9c34918562ccc5758c5514d6166c07d814f137b026c0bd49a58a8a19f4a04903f06ba36a456e89bc8c4b18944d281ab05e231224d2c2f314fd15163e38771207e26943bc44db80e20c5c2a28a490d2901563e385b7035216cc33e84491362216c02a84db012e01c2408c811065a007434549bd95121e7c14a44db80062ed435d44b79e5a06ac25b8ed089872d7c26184db23c126c681f867f0c0e1de43e38771134b1d0ca0483b493371a442b841e7999653d420e4117822e079a1e6c117079907de08b81f6825f045c0974423822e108a4c9c11716a5174e08b85d292f7045c58442d9822e0b624bbc117160d25a608b899a8643045c190408d822e02324b3c117136103ae08b80ea8b8f045c2e34565822e15922e0c1170b81148e08b8522843b045c10e464f822e193a38cc1170e311dee08b877a82d7045c0b5477d822e1df234fc1170d3d0c5e08b8316895f045c2574853822e214a382c1170e091f4e08b87d290b7045c42d43e5822e0f92366c1170d99253e08b8c92928f045c5f24939822e274a30fc1170c3d249e08b8b96924b045c57f491d822e2c321e1c11707851a2e08b868a9233045c56548fb822e2d6a477c117175d22ae08b8c7c900b045c5f447c3822e259a3d6c1171155160e08b87ac8383045c0e042cb859612043e14315900a29aa05ec0bd093628d216bc2d70bc906fe3c481be82ef0c546568177194e160c65148c989da4f52440c2ff035521fe04d8b2c90af302c514483381362cea417cb6510e1208e08b88c88e571c240e292a10e5507160e29064902f0ff413043d986a60f62406c7cd038d02b608b87cd0d264a6451680ad11f516a600982d310ad098e08b8601251216a4008869304c5201604d8b328fef315c5358a3d0902316433e87c52539086e819821b03551fa610980750fd110aea4b92a70855095661089cb04a901562a388af00a91fae00090228f5f1164534809b16611ea6a3e94b10a6a53823cfc03b102d062e08b818a85c70bdc17182f91ff91e16622847f18b11d3e1a78e248c6b475430891c28beb17d42f791f08a8b094412585b50a8215621acc1d906b1126624c8634884b109449c85448e8f528ca3d4725935e11ca389cfa7018a475a388c4e729b11bfe022871b17721fac2f340c38186032c7f245e7844e323a268cb95018a032c7d4429f8d0e0a7a089ceff231a463c8cd811319990fce221945c843740bc38d86ff204a134437285d10bce3fec01a944510da21dc43780050fda1f6417f821b2042405c815871107e60c747648233298a409c147889106de350a388c6e512b91bfe30283e287e73fec17f8b5520410f362f2895715fe1dda15ac3cd07e506f60de82b48dbf00eca5d46dd80262f6a334c66912491b6e3e392b68d6f1f2c94e43078e263052088c5470221082610785d903ca173418382088cf314ac5ac462988c220322dec1e916b916ee1098bb08b6b1c9412845658aca1dea291c76b13c10876303821c8a3f19ec4bd43f38ed226f20dcc1b907e5145e48e8a288677317c19d450b803e2f021a5c34b187d04f61a1813c899f0e1c57240558c360152227c88114a50dae30189e8850b0004142424f83524f244d741e7a586) (ReplayFast.packedGroup 6 0xb2406b413f8c822cac04781371fda090c16c813f15ea1c7c40c84eb06924c9c0b889c885b3000450942c9a54e3254958419d8f96071a0ccc199011e51c422a4199a8e22c042ff84be82830b2424081d50f76019429e835513164d846a6878d033a06640a04247a4e22afa07fc76f08aa1b5c16c82e10026232436b82d905ba0c34076876b0eca0c84123832701fd0c3636b82d905c200745b9830c848f091c303876b0eca2462123c6d705b2181c3b5876503d2256407682dd0e2a0c9c0f4895906420b8435e864916a2091a186c60703d21184331845085b30dbc51442bb944e280a106c515041909861cc830c846b00544ac41658526263c4b6402d80221ce2010c021005a0b62010c02d07660d8c010876f005a08d2055c24904a2013c5bc402d804202ac301876f0ec61da400a818f00e219840b286d724ee00b41b586170c422a9c4a1830e82cb02ac33080210ede1d8c3b48015139e059413082bb0b0625cc4b542bb8cc2180c3d086d10a8a00b2097c6d7006102ae01080ab025e03b40f9412f825e0ecca0482bb07621c5c56e813687635024354812e86b3461c85b82f120690aee447835c81330aec04c432d8576193218fc2bb11090b5e15d8840855f0aec40f42ab85761fca0d1c2bb034509f615d87fc84c70aec3c741bd85762072097c0ab07660d2401083b328123fb40f981370aa2229c076c76b0eca160a055c45516ea03b43ca8021025e02ac1318a28815717fc00a80ab065104be00a897310ad03fe56281ca81db008400a80ed12e60ca2076cb75004228a49868a5508a651ac12540ab913e25b2018c667099e2f647fd402181da19f4055802100620ecc5328294815702ac076c031065102ae0188021037a005405580ed27ae03fc3b68185030e1d9c097824904a21b344a78515006e0d64492867f18360b5a097c0ff025e216a07fc03101da4f5c03840ed815600c401081bd16ee0ec45ce89cb28c249d423c92af04fa0942055c12f281202ac1d88092815700c49eb812f19965024a2e4031804206f401887a10f2a06b4349869728c20aac07f8c17119e07e42d380ed065a00446e68249048e174405540ff80620084042869d0d260ecca048add28ba464a018c1bd01fe00c415788bd25710abe07f867d00610aae3a185c281ff00840de942f03f24cc455783b1055500c601081bd0766502407f83b115ba0abc018831f28ba36a48c9431fa6ee247c7bc8601152500c6018937712a64c3422980e504a100c6a2e8030855f0ecc56e80ff00420054a0483170cfe19dc4b4826b0d5209ea07fc02107662b7400089ee80bb1a4c0e340218786017418f8021037a0ecc0d680ff035236fc15740ff831236fc07f43c380ba0ca649b845080bb0c7c1d8802100ba1d9c3b687a106422c6202ec31f062e22bc097831f0ece0ecc3b683cf062e00845a483b1037a502433f805d065213f4836895c86530054194945d08c22d144ae86e115d213e4125855101ca14a2194cccb18160a8c4a185a680bb0c7c097867f0ece0ecc3b683cf00420ec40de940906520174208877704950ca64f187f7178d0c7e010818e825f19f40de8015142e1afa094c983049501766b2801308c90086010877907621c44a04802107660d7402e80e9254e10da02ed4090c721154010c1bd0042090411f8129155e51841d992711fe6059428b402182522abca30812f0cee19f40108329037a00541d99409055e0d7418f824b04fa227c02e89df10722ef4259874128710c7e957825f0a2d04a633e8329037a0ecc0c3818503820c7c094835c863f0fb418f412f8cfa0ca40de83b3025e061c0c283c303820c7e18f833990b6092a18fc32306b904bea048496804335fc19484490cfa502401094611052024ea2e8264804313a419484ef0cfa112401086770c0a06f400a83b1030e06143b687670b4e4f5c0e08017168a0f944bb812f03f20c7c3ea86e310e1008601d80152812024c6658071030e0614402802128ba24e439243298652502433e92750762022401d81b1002a3594083824f28ba332a194c3b30cfa36a433f86770cfa0054a04927507621db4044844d1996022ca2e80b308da0c5c4b485c104d616545e5427d8cfa186c1a841bd85b206f41d9827d06720fd41d88187030a0c5c2998075038223d428d8a4d0b4e2554194812e8a670fd41d882d904fa0ecc52680898112169a1e9c15d07a50fd613e8235876608d219cd46105b209f40de83b30762061c1fa87ad067201d447a8b11149a01d432d87a1000214cc52a82931732192c1a2919b227e3bfc6b7918c867300044c4833915110fd60de8185030e1e743ca87a104fa0ecc0db82a507ea27dc5f143f59262193a1acc0150fa90bd63a185c0837b06f416cc27d076628ea0dec1bd031e1db43b388ab25e206f40c7876705b109f61d98362837b063c0de876d076620641f1830106c604da0dec3590002063c1d883b328121dfc1fa81bd27ae1abc13e869d121a2f1a13ec5a7003a005c18b89550d1609f41a282f4837b0fd41ac8001031e06b43b8877703790fd63bf83590002298403a818f112e0e7c1888001076249944ae877706122dc48368f61211a3b640f08613215e01f402283f512411dfe1ac80010fd21dde4ae831d0529119616d895c86b300040c78359031211944ae435986b20a520dec79b0f4e)) (q (ReplayFast.packedGroup 6 0x21cc4708035013247548e88def0cda021c8ec83d50e361834307892f0c761d543a9832c810f01a48da90ad0112511443688a523a2021c8bf82eb234e123c3b791cf0fb651d45f085010d51021e043860300d242b48da806701324754a22886f0fb221b494585ef03d21b5c6989277228a0c446b588eb0d42470c37d877d0221021e3018069215a46d403380890132511443787d9006a47542f791d1232619cc24b872304620b9417b8409006e451431d860b0c6a45fc8d381e50d42039c36b89f1010e0cea04cc21300ea2b52034c08923a201a48da84cb23a501a604491d1282e476426691d280cf02248e88271239e019c25a84b9030d019e03490ad00ce46d413891cf288a099443688a50bfe02248e884bf22fe142421c406995b642b48ec82710112019c18291a709ea079a033c271239e42b404491d1083a001ca0b91d9050e1b24782802705fe464c50d9145042a011456d8b3508f6470c28183690c2a261474d88830e8e048414987ed01ba2744034806722c209bc04c447b8c0211ea267d41723b110e623d91c2850f180401d843884e342b4267899f23b2475c14382f304e2469c8bf8c9522c1133e0448007133e216c59a440985fe476424782f7234d061e20491b4811b17fc56440898a3602248ec84f1099d022685686e512de42b417f91930dca2b6c59a841d199619841b78817011226240c3808c8a37148481590ad0a362592290d0ad0a36476429082f322fd14962fe8b2a8a43146c59a81e783ce0044a0a451b8a361e64815451b81ee133a289c31b0b3e01542a944eba15a25bc267d0ad20562d8c178917f0dae3cbc20e43d58dca46d48e8891b07aa1c6c66a44c595be245a25fc0ff157911ee30d8320830712d44f1932508f504363b780210ed21d8c33f867708ae005412a8c21097e299408685e51046240c2bf88ab0362112498883952342468c7cd91af228224fc52f410d984212fc53282550ede008437a86d525f604345d481a10aa6060c1ca91aa821b1b5c36a86f514ca1dbc0108449176646b47cd810d062912fe3b780210ed219fc00a903f07d606a423b8903010a1bd436b810f0aa6050c55644b391f6208a24bc8a128460f52215ca77140629c452d8a750dda22721f9c7e907e62b5219dcb7b067610aa249c5fd064111e60878327054b0a944c8446d808617ea232c2e5230d114685b844585e6461a1f2c49317350d461f2835088831804190443780421bf20c2c185030e0702200c5d70b9e0c821fcc10f0fd50fd6455832087cb2b1c32543cd8f7a1edc66240f181e24ed216dc2db125a0b7a1e4d069244a0c0492b43c38efa1da447d811082cf0bfc0b343bd8bfa09421d6c01500722d441d643b38c021d7c9d786428763000477f43ad8c0216fc001800b135e1aea194c00b00ea002c47a419b877a388c3a6943903350c9e00090208643190c005864886370fe4005938c861b1bc40d542ef860a0bba105c20b0fd100a60178029006a3ad216ec2dd027e29e216ecedd169e3b1a056c0ad24c50a96080810315510886529820104410a0e8fa871d23e1090e19a88a3069107be1d6932e838f002c35f41b986aa1c2457d811d03de0c6a0b9cb8d1722286458b8a1502e506d607394f682e30efc038413b8016092a082c00b04a1035e35485f11f5a1ed2047c04b08f1002e005817117c2035a01ec477036e149a005c001020a002c0a1852f02e21f2c94b81a70c8218fc04780150d6e1a340e385e50372157422a400b820a05c4047800b048209145f086a9002a0a0c36e813b007a28fc1e4413b97c21aa400a82830dba103451f8328826f005409d400b811e04dc047800b05fa0f8a005c17117c20414047800b08a904ee9f386c5087e4f9c29281b7113104160b8808f1fd9009600a8760801719040478025048a090c00180392146002c9938adc804b035c7fd808f216e05c4320863f1db2009409d81430d5206d408290b90eae42ca082c501096a139c85990af01b20a94555816d020a1ffc45294750c5e4282152c0150e8a266c22241b581ae3fec0108951216605d47b040d781ae05c40478436835f03fc31740d782e2023c7f680d70c82023c15281b50c7e023c0b880d7035e0a0c29241af835e069c0db8899128d06d60b881b501ae1904047863f054a0a0c9f342a58802114a0dacb9f01af05c406b808f036a1f8c49b41b582e2190431f8015036a4ca43358977093a050a0dac08f145105c6047845502e2023c2c840c381861c4a065c9d9019613120b8c1b5011e1144152808f02e106d6320808f0c7e0054270928900260c3450b82dd064206d4349832886431904047863f002a1f2c228854902ee110425385e4836b15943bd891d196e144c0da430d8c82138494480130c7e005431e852129121b5428987c501da0f3216ed3d30aa50a9604786b7054a13842a942a5811e0b741528a2885bb023c94e87c505990a96047929d0f9a1adc541828326de0a94320863f05ba247c5e980b518424dfc23a81ed1656385c99486e3001a2b7497e830d031e0e1c352430d948a077c0e042dd811e272c22842a5811e0a0c12282a513662e6c22a42c9806e0fb44c9810a854b4abc04782830486091409b8a29059206a4152884f15b90b2651492991846000c1e4413f85fa220206bc6411656023c09f8a291fda04dc0f9852f0286) (q (ReplayFast.packedGroup 6 0x41409441d180ea0742043c7db010d03261058146810f0324043420b92b6082a064c0010191086e149860528de0a62064c10f286a00d42dc832d024613ec06440878b720004149808728de0a2a043c5b9049e000401a821b04520004091808701f600cc4a88bd08517093c2dc800105320a2c14d843b09fe13ec18a8fa285370004127882908ea02bc5ce8123013e021a14cc44908ea11c407281058b6a0742044c08913322eec60f810505922d82044c2d30536307c04486911019022660f810505a60a6c14c946f0d02197c04485ad00dd0b4e60f8105109217843e6868f00021f4c16482948537307c2dc81050926000414d803528ba1f344af9369255e06645fa429b889a00042499441020a0a642dc84490cbe1a0401a8d03058a2b8495781a5071e26d43fd42998c0617f433d85b900020a1a082c3bd020a1f34254410587ce041442d8672850f00d41c78c04849f001c20b423d80020a4a0e8c3f3028d06e600584b6828f0a1c01a4141839e12eca6840d3880e33ba019ca7718ea14f40a08c3706a6034c63c8147000200cc59f81d10a05051e61b80011931050663a853d028e31e40a084f0828f31d429e814703720a641ab84f0837311f4406869118a1051e0008c750a7a051c5c8414198ea12040a08b9106ae0a62019ca7718ea14f43dd847d18a21a440198c6f0b8a235446e880710d22b9c61b880d06962e42019cc7514ee11f462886910f764dfc21d936d179a11c40d881b7082600cc61b880d17220d5403288b1037220f46338c0328563172019cc750066140c9f08c6683a330dc63a8ae710be2144431853d06a632640e887bb13820c1c2a8839318061c5c14d82cf06660e1c24f8a7708fa31442ea823d05a631bc9638c1902ba10e416a824f092e05fc182449f870e0b2a199c55118ea0ccc63c848114ed0cce63a8a7708fa31444fd82d3847a31bc2ea82cf06c649c400583ab151e4b1c60c82d305aa0c1424b429b986e2b9c431853d03a21eec1c98c030e2e04b442f8837121e0d4c197833309460d8c0f68241179a29dc0698905014231e43c3829b058a2c7c1298cdb05dd0c1e63a853d186e0d4c13d835d151e31d461b853d1932270453b82cb006611f46338c51025a4a9c34885d5060e297424f88b925ee1d82281cc750aa631ec62e8537170e1bf400091e889e30d3c13d44eb8b9e177432f857e899f13ac0f984cf00e2272c000862b099211349b7828e89d7001c0f944cf899e1a4c00587cd0b2628ac51644cf80160d8a266c76507e913262648285099a1e6433e84ce899b13ac8d784cd230a0bb481944eb899a1dbc267879911b1133e4c386d10daa0a1430191e517c2108c35444cd8c060a1433e862e850b12dc6278284855b03642ab84630559132618d811713b50b265a882c8897f272c18780888973007c49d44b3830a2c8a246c61b0925117e30c849286d7180c1b5868085d3154413d420d8c4a0cfc17f82e882d705ac1064407902a158a11cc31b13b6186430b80ec845b287411c822d1dd50e960f5894084df4bb42a94105820a23d210cc319073e0864005841c84332e1c25a85f70002107447c840716021494437889b04de3ae47b08f7d04322e9a137c26f211a44f46258ef884df1a8403e826f1db20314859848d0de610120c5c18b000202d414940eb98d203aa165cc3714ee31d41658c7883af075c1854399821e117c3f58399074a28020f3c85303cd0bbe177926e89571da425941418c66050224bc6910049123e3e684c886db176c1b643cd8f820f32225c4ed0a2510e600e85a887b3073c1ec40bd8a8e02f2218c69f0bc90af600082bc87e3007c53340a587e202920adc15b07f910760008a60882b19fc4b443d5803e2fea1b6c5cd1561013e03a8037286a00841f6804f0492002c20b4037802a00dc5aa83ed002e0064026805118762c8c4c9836d07aa19d433d840997de15421eac0010526247c5ce807086db00540ed83d30f850da6277892885d30ba41808ffc867f06ac62482e70c490cee4b08f98865b0054a2e843b02c6102c22641638876058c594846116f615c420687451092112a182c8b925ed0bce22187e885d70edc01083b48527517401a41679512059c50690b8850f2ae4a038940805300a467c8ee100463da2049c043077e024a138cc6718c2311c5928a6c84cb31746158b330bbe315212dc55304f508ce4ed831a84631edc218875c842b0fb417d41e985a20b5a0e2c0fb023a1c24168880f0389079e44f936a83cb2c9c72887ea824342948d7825b0466345c78040dd882a01d2049c1f30c0a0484049818728ba01540f340938242000c06e809309de1384224803903ca0b140c38b13100232ac0008b4a83cb063c0428a4303ca061a090c09328e2181409086910b09048622480e508e1024e22483e50126048430288e903cf351c038409381260486003895f02422f840cc41e5a3463e6c3d791a4833300e407292af0fc1061e0008034824300048d540dd807235940f940998332192a047c7eb126a0bf417390bc81130144047408798f631cc59e8d1318ed01a60b18bd680cf1b5c07f8700806b13ac033917f215a00d419f84ab23b2039c302803b05fe464c59a8ccb0cc227440da836f06da28fc40b802128dd019e01a90ad05e6133a01ac41d23a646d403490ad00ce0224a22886f0fb2) (ReplayFast.packedGroup 6 0x1bd41ae882302220c4415a82850cae45043f591a313ea4682045c7db005901e664f93b1275a2d2456c854f0f2612c44148932805b00b402a86051a8e01e40458071282201541df408ba82201540ed8c9f09de051a03cc02d00aa35fca0889110c0a51bc224866d1b52022c021809718120d6c03c4097805a504402a866d08921814a3789111afe022c94480131b520a0425893a1077e0b84587408ba82236a40ed818f03122b641c380f110520a04604402da8220d74045802d012e04846d48a84812f00b404b8107020a04b4020808b0cda1f1ca04867f097221f43ba810f0402512c0b9848309ba3022016c097020a1c5c045866d070e00b43e394090ece0f3c139402d8082216c04b8105025a022c1db83bf03b631a40168ad9295a0fb49f480b68243010c4d18388812f01040828015020e0494084852b0116025c1ea8a8f0241025e6d4835b002a19b404b89110306316c6158aeb0d62317204bc12d0e2e502433f8677289a1d9c20a83b50bca069434e82d50dc60e1436c8096824b17f420b848d113e1f1c13f41219b520414020808b02120f5454241098bb208041b64107820a022c953810706b6248c64f8a37161d041e4748c9f146e010c087839909a61e1411d41058116153c51b808b0a5e153c53e852f0a9e2e4c08781db281212f2045c0152822041442489110242049451b835d076e0efc2268547190205740ed93b1020e0424a2787050f221e545a687fb26f6022c4b3837e824b50440828121077e076c0a34121820a24440908015024a50446d488490926010ca1a82470af50496a08804103b64ec4084850b02b60d743c98a9d02490486a088da9051d041606481050242025c95785a706de0b246d4895c824304143b380c90f8e00541ae87d5079e19fca0483b500aa216c25a88e9289a06942ac82d50b8e0d7418e83110082084c12380371756258c435898113ea225a082c901155e518433f83d50e7a1d0c32e80410a8a097428b40c9819219fc81f867d0f92021c1f580010aa206a4149817f0971032633f903f0cfa032400a804106ae0ebc04380010aa2154c149841508c2127427e89891289032681f80c90aa6035a064c449207e19f402083570192216c04380010aa213840828293034210845cd40c9819213bc06b40c98f9222ec020835728c2249c2f1404186c6504402040ad965e2cfc9e78b3680f30c5413240418082061a036c22b1581010605680c900da1f349b48121128202b43f481291396032403687cd0242112433d86750cfa02b40008bad00820d7c03c8447002e27f4361407995c24d2c04f406d824225040948449015a00040b589cb00e20d7c03c806c82d704a4064816b011602449bc416b8242250410280750252032433a80ad088e08640b584a1117215441b086a9040e15da0b5c0ad019204a409089410cea05ac22342198cea111c24d816b8e920aa40b542058aa6035c1b141eb97fa2ffa0b5c7e900ea0d7c2f8851f040a310a094c0ad024225043f489a70192257c33d801506c61f3406b835f00e60c8c1d44121815a032434893d106c50326056945d15720bcc55c945d015a0004224843b087e048403a81290b9a19fc301816b00ea2ae4a2e80150fd22b040648dc309f60c74192855310ea2adc5de416b815a517455c8075025219fc000816b151e0aca0b5c0ad15721124090807515fa00046038ac128ba04a43018b1b0b5621dc3f8843b0cfe13ec0b689eb005214ac19a866d070e0b2c34d8861106205ac76c828d00fa10ba0b5c1eb157104a622480290876197c00080150d021d44105816b0fd2008458d8afd1582291c26b81290eda1d9c28a85e50d8e27cc483412980420004094416b917628e403887c90ece00841ef87e9168a05aa056c64b000200541fd800714560f2c267845f0aa2154c1b180ad0f4e0864224827912fd082634886c282e70e543a180428243000406b820902e6005455c945d0fd2115c221843f00ea00a46038afd0c122b0414c816f0b46132c01080c51862315c4248c750a7e370c27b83a113960a8409084b317790a660148c0715fa1824560816f0b4628ba0b9c8e9193e0824000866d02e601d464f80d711d2010c51b82b2841300042d882190c8e23a412a945c80f31fa418e826905d501b610c83190fd2197c5e78b0515a201e400b808b00da082429f8c07063a0314202816d0ab1086632586b90bfa0fd401a862b0992133c3b38218819700d45be80cb018a13441848f6085170e2c041424f9706286423f8b8c8253195c09441d1877e087a0a3cc27031104a67cd82b3142903d60a18ad281af021c3e680070d861a44044867b26d2257c24780350cfa16e457080d70252272c04fc00701ea027c35487f515f2108a094c44d01af021c247803501121f3400386c30d2216e457080150cf601cc2ec936912be19d433e812901ae2dbc9eb80f5013e1aa41c6842282534abc0cc889281af035c0a387e90c1229246e187b481af092c2da80d703a1021e04485b900020a4c0438449025108a644f821b891a15fa043c5b9010e0004149844d041622ec51c821b08be30a210dc5b9010e0004149844d041622ec10d420b802a043423483c2810f082c12787db010e199410dc5b914720004665809f1809082e2dc824f0002086a0e8c7a3024504a61d981d106ae0f94082c29308ea))))) (q (q (q (ReplayFast.packedGroup 6 0xf0458e850f02ae1c1c2f594c10c221b9c47287d9000a206c39888c30d12098a00bc0b315b202bc5de4011802201ac014805d004200dc020800b058a005c33d803f00e22e6c04f85f328da025c1f8409f805201740358021007e2e6c020800b12be0b1400b93d3031e2d244bf809781ae025a038cbad01ca04ea035c44d006f00a402e93d30cf619d400a8041001600fc008806b06ae1f3406b803700e615444a18b47088d01ae0008449002200a4020800b058a005c02e802100d6122c03892af012f091c66d406b805201749e98449002200d40208ae10016257c16280170cf600840af856d1cce027a00bc02900d62e74020800b002e1a3c9e88bbf1285005e0358b9d008200a400582c5002e19d44e58c8700ba4f4c01088b9084e025c9d68b9b128608442f883370f461f5c5388a770aea29ba04bc06b0103272c226406b80521a4c020800b27a201ac040926280d700a4020800b0d264f440358955010308fc7f9406b8052017401f804100161a4c9e8867b06ba3fcc2d781f907da06dc12c80d480af11249bb8661190d004601486910082002c9e8801117a60d72008c029007e00441f6804b0d22010400593d1058a2c5402e802106ba015c2a8818f02121aac45c40578052004401f804b07da2e6c020800b0cf62c5402e802102fa04d2029c00101e9012e33089cb27222262008c0290082002c34886c327a2014c0088b9d06ba012c09d40538052010409d800b0d221b0c9e8803f092e00745ce835d00970c742c48070807f00a4020804b0276080c0fd81ff007e1a4455a403f802e00a4020804b001e04ec0fd8b9d040622e40ff805700a6017400c803f0016084c0358001179e0c6429f80711b3e061406580cd091501ae01480410276017433d806b05b603ac1ef927080d70004944806b09da17cc4ae404b8052010411f8051002a017400586750cf64f4c025806b04d625c42a9873b0aa1012e00b804b0052010411f92990cea097c33d8051002a002c1ab81e31bbe25c416a82eb00e101ae06b835c80bb00a433e80410052002c3508213066a19b402e8081012e0efc0218001234246bc7cd802f08562714035409780520104040800b066a0d5c3e6880d129a06443418691006a048c5708cb903d61bb41d387b101ae0f1438485970a561c9c48581bd0e6a32ac0cd867110fe3e6a040c02900820674042805d00161a8401a85a10426504402183bf234246bc7cd802f0bda2714189806ba28208fc10f405d80520104005895f058a0054302805d0f9606742358073124a50442d98171061e09740088017255e4a24464813b09c249ac371405d80520104005895f00d61124162800100ba1224166856901ae010c1df850680d7181401c809301ae1544037940b1495017600080290cea1124020800b058a04ec02e8627175a22e43488475190e4f4455a86ab00e1017601486050082002c4af805d0be600ec3cf83fd0fc22f2a02ec0cb024500de406805d054d00b69d093ad076900a60148037002a00b43be8da900d60a4c3ed876f021a0444446812e80d701ac01680371b5200a414987db041600b401b8da9052600a4411810d0dea1b542a98b5680d7010401481b9049500a601b8da9006a0204016803728ba025c6d48041042602dc014891f13960c641cf88f900d60914164841d1756225c4f18d27138a184c184887710e62e847b0908d141242cc3f888cb0dda163403e8481013901ae0208097067200a601680b7010200dc6d485f928ba115c0208213066a08fc01480c906ce01243c18acd176e031452d816f1b3e01ac539811b1615032601680370cbe025c175945d06de0dc41b9831d26ee1b2c34080210eda077c36640b7889a020600a802d28ba181401b8449016e02040d880b3012e0bac064804107ca0ce2064c475019215fc3138541090d03269358586810300b4a2e80150c0a00dc224882908c21b1ca3780210d32196c05b809708ae36a4175816126b20e7c4ae889712fa4f7c184908d215e42cc50888ed010102de01b802d28ba112423a8605012e36a43308d47173a43240108011003a042c4ae4097805a025c3028449030e517423a858500e2150c4144097805a00dc6d48293006e36a40208097047e247c14783ed255e12fc0384097806e36a40208213016e09042fc809723423c048a0821f1c5502de01b8da9012e46cc8d091af1e023334387914124e20bba04bc65700422a3a01bc02d00820d5c0438553030e025c3cc80c912220cb4381803710b213ec0ec83d3031900de0208357012e021c3cc80c9005a154c27789110e06212420b81870002517425a8037042602dc566824b0f060d9c9bb841d042203142d24097812e03c43b780c881e3025c42d87db012e0104016818728ba00dc1ab8015000202dc9bb85b509d61a0412586cb12b902de1ef802d030e5174043866104aa0fdc5fc818b0381025e016818728ba021c2a98551002a000404b8255083e02dc3ed828e812f01041ab8001051e025c01840b794f6032204bc0ef0fb500de06b8041005a154c01b8551047e091400a800105260eac04b86030fb61bd4503409780820d5c0008b51019230e44ae408ba722145a016c08b00aa19dc81f802d0ede50243e3877d0c060054474944d0f32069404b89c70a9e4c6c2578085072a199a04bc76f0efa010400a8213096a) (ReplayFast.packedGroup 6 0xba015c013000600ac0088213001a00043508243005f3e648c6802f007100ae009867b002a00ac3e593d9034a00c416280730ada4b34253854e806300ac001844d085a00345da867d00224c1402180010916034c95781d0805700ac33d800d0022014411a80311a06069c1d44051901a00c60018187089a10b410980130cfa14ac336803108760aec65c894915c2298c1854031801a000435084fb0062034a025c0430002031c04d80ac806321e47d191eb087a4712015c01312bd000e0c3800d0cfa11245cf867b0be6000c009801104a2023c11b894080270044005807100ea0004009936f0529004e005867b002231fa007c4c319710036006800b00a100360298075001a00ac0088bad0662100c6b2800f00261b3c018400d891a012c03a802b0cfa004402b84ef175a089404789410019014e015804b0022014c03a8bdd09da015e5d6840280a7012c0388051805600441dd402b80221a44029805100ea0fb401586272852203445c80570dae4ac456e80011199015e025805300ea002c0158b150aa6000c288805107da13f2001c05f000500ae0298075001600aa029c053001602ba029c48d0d2219f4025852b00222c540298a5108061fa430285f30892257c9e88899036e2b6434a8add0c4627e2029c04b00221414058891f0a32107c5c0832f168a0b5445c404b8022307c025942900cd012e00880570662001c5e9804b00a6005408492a72562215437080790bca197c44c81b127c60b8203cc011000e257c4d98603042a0ef202bc0530022178400386a100ce189c02d8bad292e115c58a80b500ae226403c800115ba00d477f8623231a037c8cd4079802a0044049405380da01e40288007002a0044581880d00ce189ca148bad00a62c549538b570892024e1f684f70286167203cc007015d01b603a801111e9019e00880070491014e3138bad0d22147418b80670f9622e424e86d500a5019e0fe8bac8077151c6334039a31e466c133918c802f0054302801700aa1dcc2248229002e01542248605002200e4208825107e62ae201cc01700aa1dcc2248677007200ec072801700aa1dcc22480af00222ae42218224807713843028015012e11ca01cc01700aa10342248773002a181401c857f021a11c439280bb094a27b201cc0e50c0a005400b80550cee1dcc2248475007200440e540398c4e2a344a59428802f00ec01c840d002e0044a0883bf0fb6125201dd45d08920f9401c945d002a18140b18017002203d4254806c807300eca2e8031002e1124302946f032a351c996803909f6019c136403b8c0a00c44ca8d7f00220beca0886050822005c224801107724e8425480110b760d145598b852459005e22480150c0a51bc01d801728ba38ec64f81db0be6051a00bc017105100ee42489110c0a0654a3784491afe4a2456c800f002620a403c945c8073112400a860528de244401c803b081a51745bd8159105100ee2248605007251bca2e88291afe2b6201cc0150072517448886050892086a01cc60508922444018803b109251bc0088039081a517404c8a990b7a10845cd8251020d00e6302819528de112401c8177265a106a01ccd65002200e41178251157100ee00a803b01ce2deca2e408f80224c143e593b100860efc049856b03c9022602183bf068a2fb2018c01101120834018811b189e023a018c605002200c400385f300e20832090c11b011d00c601880898022505c00081668063004408d808f041a00c4044411b85c60c9c18182ed217502260089483041900c64af801109da139c5f080310ede276c2068089026e0efc085c24301d500c6000803081a7280c52d8a7701a629ba036cab909f601b2083c3c9045e2ae2001d4710005041608c811b0fbd02ae0058a8b015503d6008835081e309441a240eb8d520ba206cc0111879029e6388539014d0356200847b17dd033611386fe819747d4184903481930ebc1b140b7845a3cea059c39712f2070204ec3d710c6243c45f402b80220922004c0111451000e00880b306d2000c06480b300060c2400183690022000409f919e800702dc1b486052816104425a8449019600e40088003226a448c0d5912909b6155c156833f0b422e941f28caa800701fc22486050822000c25a940b06d200ac8079009201640442ab809d1116221c3ee887b0326002407294bf200902761b4900f0c0a502c8058557201210cc22c80e5200900ae008802b0602436a015c02b00fe181420884b52816112400881750602435486b8531055a03640cb846311521fbc444809d08fa10ca065c01101963d9479f83011ef5032e00880cb027e3f0a065c0110612032609f832680070f9400140b786d2112400880b701920c2417f8326819304fc90f40b7a1a6401c18091168167004416e86050be502be0088250813f04041864099865a13ea035c0710bfe0c844ed88e90c2e01ac30d8619007a1aa404c8011056101ae035823d013217fc19089db06f22cac00880710f8e16e49fb929706ba069ca2580550f5502660f385ff00160d8c1f084cd046501c603881b9047207ca04bc1b7081101c62258071013217fc3258c7f037e148c2674071813217fc276864b18fe01ae11c84ce80bb03ec19340478d0e1ee435a404188f6327201fc8071166243c014c1411b82011c0144037821e0e0419340298f6e)) (q (ReplayFast.packedGroup 6 0x1f6a047c01104a202160018011000201d411b80848117000c0088286810f0004001807914a21fa4042cab9006901e60018001052601cc008803504aa027c3408603073e10745f1871d180901ce001867700e6124c22f848d115e18740008293005e022c23b40738002000c149808f1842004405782490cee19fc04287670eda1454039847700f206c40d488ee80e7021400880af04921db40478003052619fc0598087259e069c03985508177005c01a40b380060a4c610867f00220d24059872d01d502ce1a4807301d502160018293011e308400880af0492021433b867f004216145dd847703624e449d39311072a46bc8c591b30ab646b2047c6770cfe004405782492852023c0428003052602cc18b805b042a004412880ae816711a401a80170899021633f800300221dbc41184ab0dae0214149869d021a273426040b183e2296a057c0030c9602bc0008011003a00d46028633069a466a057c0030c960004010801115722e3c50a8f9906763e943918999057902b6027829481570044124949700220924110942880a3272c0284069935201a2054caf71722019453b40a7a6de115201ec03d2295005600a80d4813f0054275409d802a0daa04cc0150721025e00a81108127005422d408f802a1e9203cc0150d5901ce00a870a80e30054230406d802a25ca015c01103e5002e03c806d0f8a0f9c96780ff034e002c60f807100e5002e001800b04a200aca28884c80f301b4035807380062f9c3f28a2903e60ebc605406d80062a0c95c4067801e01d2019cc7b00662bda01fc1cd15c500de08782a50fd500a616f820c803b00fc0338029003a0d2401b403f807e31dc1a78af2807f31dc014801d18b200fc638853704b500fe01f8029260a31dc00e8c5900ce2cec6388537293d019e63b8af3069e31dc00e802915e6482c0108c7904f6153c2a9806d25e630cc1ce806680db0074579920b005209ec2a9854f004231e463b838700ce4c14619406783b6140400e8c590dd62bcc014801500020f5c0e7880929aa027442f88610c561e04600883711c63094958812d14a615e40f68c6b149e057c1ad894f189a0cc462080a901e62f2422780b303f2103c03a81128053019c0148b3a80cf000419a806d18e2019c00e8c590b02029c57940678052019c59d402994e600a40368c71070e0cd400e8c59004231e42b38c7680cf01b46388029070e0cd400e8c5902da040c63b85372686019c469406d803a01b437e8c7718b21bbc008881880db502459d802900220cd400e8c59000240fc61983b5057231ac36d93a102d203fc2ac89cb14e631dc0008c33003a3164296883f18c500a603680291676007457986d300e630cc0148079167501ce00e826f00db00a459d8af300da01cc6198079811201e463c408980221de203cc1cf003a316400086f1073a32bc03c8c7080e701b400e8c5915e604040148b3b00e652b41f6802118f21bc453981cd003a316463b920b0a763cd4600806506ae2e32039c01d18b2027c0394079803a31640008ceb281231ac63c8579046101b600e8029086e2cea014c01d18b200040b6810300520e6c61992ed18e22bcc2a9810f0a7240ba014c01d18b2040c0b683f8803b29cc00e806d0052291c00088331f4501b60368073804231e2036c02918e22bcc00e8c6b0aea0e9c3ac8c76805301b463c87c70b6631dc0148b3b282230cc57985470716318a036d411186600a459d81c918ee007463580010afa0e8c3768230805329cc63b941118662bcc0008349281231e44dc89bb0052318c2a38c9e8053073ca688863121e22cc40388691b820194014403fa07e31e200ec06d003a31e40398abb007d0076036801d017a318c81f80550cae2bcc08f8c33000231dc1a4859b0a6a055c1ec84990dca218c07b94ff09f900fe5398073003a02f401f8c6280e7504400e406d94e6007405e8c63281231e46758387282200fe63b87b115e607344dc89bb000230cc1a48aa51182218c4348065007d007600a8187003a5172033c14d16d50076594843b27460cb43c594f10e82187c24d801c806303dc098803080af00048c64053869211b2028d3a10cd20afca1b40178006005a015c003005602aa025c607035d00f618884c48073000c3604031817206240a581a2805f247c149402b80164d5a00fc0030d7d00769ca8628801f000c0e34007800e19dc08b876f003e1d8c3b48003021a003c21885150002000c008803503661fa4127400f8a9e154c25785b702ca069c36a8bee801b0074245400791d21dbc010876900060044336800d00022cec0038b39167a2ccc59884d50a6e1a140a881c307d22082006c76f000e23a4001945d0286494491a81791fc1001e08680038022000c003818712be003c0068691162a00f40858b9f0d861f1421693d10cda10ec00084fb01a6012c7d1400f80062f840018011000e061c006866d0ee62b8465c80d700020e3c4a4800f0dca00ac41c86a901d6090c5408271033e0aea015c02b0426061c0008003000e0044570838f0dca1dcc06b800f129232e43d8800d0d4219b40f5834107ae2184471875b0e6a1cdc6558c0f27421124017402b800601b2009c30b03ae0b1a001c013030e0044015800300724c143e68209006100e6008867d011100c606c89408007000c009800d00021a84008824301b2) (q (ReplayFast.packedGroup 6 0x3e001801500be00440f98a2900d6003c1ef810f077e0d8c37a80ed0dee092c0388a30802b004407186df08a9003e0088a2903e6174c1be80ed115a0efa005c0030a9900261448fa4800f000c011802100121f1c81f84190022014c00387670cfe151c1fa829701b2299404280350952002c97e8a18801300b40048027081a013c9988023003e000400c895d001e00e400a84f92a2e41b4648848508f6092c06440158816103402781ad09c2154400a81270256009200ac551009e4cc44bf8015083e091c3e480928073066403780e512ea01344bf402d96c20026013840b004213bc00480298006307ca1a84a88013013c0108029056e1f243b8873f102e0022014c003004e13bc27480211b5201cc33c8bca804f013c22a40238ef20044027808f0f8e021a00fc741003e2404045401f804e008c02984e50002007a011c003256e1f241758da9004609a44ce82ea804f1d04a27856d05d606943e492cf00224ada011c01f004e008c07493510e91009e044822280471d04011856f005a0fdc3e492b68047007c2fc85550ea212d4a7d809106ce2b340b38bb70e92348c008849b09ca21cc36d8bcb1196162c04d837a803f257414a806900221b6c21d800e80330a54008845c8027000c325400f80060a4a005d30501e100160028f0d00260b240f94005801600148ce8019050642dc009802908c9002e02f8019000a094405b8b8e800b008c8f3800523ea004c0f98a29003247c47d380c3019a452c0da8450800b007c01191e7003242dc2fa802700be02dc8f891bf1a0a07cc514886d10ee21bc00287ed0fb21ea48e3800f23ea002c8a5871106ea0ddc01c803f007a47b201fc32504ae0a8c0fc88ad06c500f60098029230e28a485b8051126e339c8e6863723bd00e602d8627041e137c10882a31fe60f841ef88fb03ee1c62005d1bf1f4e006402f80b7216e47c400582c2805326746e7400fa16e46fc682886f0fb2006451481f30046479c8f8801308a202040074023803247c4009879923ea07cc51491ed004646fc26b8451133a06d401e85988047004c3cc91f5216e314c222401fa82e004a00cc0030032467402f90b705fe02348fa4019802601ac8fa8451000607cc514899d05d616646e683570c89004e009801923e242dc03580ca803340d400c91f5061242da00cc0190c56287c1ac86d70046007c00980191e1a3e9c4ce800b1a86452a011c013206a42dc18491f506b21b5c011899d1a85008e00f8077003218ac8df8f0d22961fa4715401fa06a42dc184830306b247d402591b0803340d485b830906b247d436b8b51133a0b82009d0b7206a0bf48ce400f836a452a005c613017203040628023008a07847018077237e0fbc5d088e7138a1ccc3dc886d251634040fa811d105a23dc47e884b0346296406d807a8007007c007801300061e2430e831b00160d7c1078dd30cb2006425980288017003c009861d063600043bb803906c6002c0c3403980da0ca2009c01f0026019c0078403007211043478059068900e6201821707fe015c0078a19013a0262009c039001e0d7c00f806b030e01e4005c00f000200e43e6800b007e004a03cc36314a60d140754003800607ca01cc01f0f9601e4220868f0071027e3cb92a6813b03140c3409980023e6202bc05707620eb406e40978b1e41dc3c38a9e8117013c3bc40818e36179a03cc00308a901b600180a680b3000c46d403f80064a7200dc3430e55005e19e81c480270e945708cb90dda42e2006c18700220164000800d00a6004440584e306922332006c00d002e004c212804300060074029801b186e30ac57188430f66151c6168349186a1d2c6a8401b80060074029852b002219b43e0801b0616317459f8af70a8e0e2c633401b95ea14ac1a384790a8e31942148b3c8027010c00180530a5619b405882cb0026301200bc04f001a000c00e800700a614ac008866d03b604e41a48017186e30ac61a8a5b0e962b8c2a3803f1c5e48b461685b70e9e047c2e493a31226245405f8c2f116a2f7c13e40178a56005c53b8a750d62279a00bc349027205b4000846710c6219c430835b100e20c400b8c5d138626fc63d8af70a8e319c0418141179a104c610401783a60f040ed80010a560e741858c5b15ea31b42a3873518ca0f6c00d93b300620c24148400d896a00040088b870692467a003c003030e4caca2e800700a614ac33680790a9a157c358830b03a6279a003c04f030e502400b8053289a0694003810f07fa139421a4007809e51340d4800700225044001820d05f6022c08a8294800f013c3e38011030e502400b80530c061dbc3b185b7034e4a7c09086d7012e19dc411800d000e0cac036808101dd023e00891f881170dbc51c8055009d021e17d946105ea1dd2006c80b0cee1da4001877d0c06027404c870d00190166982804e800f180c003805880f300449824053809e23a402785b90022327c000805280e713d43cf84f880b3000c54d404f80e6000c20b8079009e000c039884907a202d402c8011010e027c0008251010b00440564059809e000c039884900f20f4405a808708de004406b87d114ca02ac3018286809f01e40398011010a09245d6804f00b2180c000808a809f0004027405980061a04a378058809f01cc05d8079002202141248511011e013c099809f8006) (ReplayFast.packedGroup 5 0x184031801f18ea270c4df8c7b004a0e4c1458c031a02319c4138825017a231c3ef81050b9631bc16780f902a61244070402d94ee000c23388671026218c403801b003e31d44e189bf018a00b41c388df167e327c63d80250a8e0a2c633402d8036007c63a89c314ee26fc0018c7b004a00b414581a504ea319a016c0010006006c3438a7708ce217c41b890503da268412988630f82073400f8c75138626fc63d83930516300c63380250a8e027c1c185b2804b29dc0e680030f82119c4318c7b0726300c000801b0d0e217c41b890503da270c4df828b18ce231c167884518ba2e1c0808260803702a453b81cd00062f3400d8c370f82119c4318025001631ec1c98bd3180500960128c7a804f317407e8026804b000c00d8c37003e31d400086f9004a009e0048b3e804b05b453b8003003630dc23388671026218c40387c1179a018c05481cd137e010ca0d88df07260e2c08c8095180602940dd8bd318a1006e5e68a7700c202a403281cd003e31d44e189bf000600043e781dd251e300c967800918f604e41e28709023a004459f800501f6006c1c99255027a18b431886a3055e1ba432887208047040462e401f8b42008c013801e8047300c63d800314ee12042d08001004a2f3401181ed1f822bda012c5a1004a009e2958032804b000c2a58a76803f29dc001848118f6242446e886911a220dc0ea8001003e4b2404b8c370c5618cc5c88357251e2f340509371053d007e63d834d066a29dc001848118f6242446b88f111a220dc0008b91004a028414f801f008d00965e6928f06910026010800918f5007e3159370801300940108c370002002401a4015839e0f74431880713560342004c02114ee008401683530002005403a80a90026002477f4015804200b40018c9f0a56007c00081cf06a60f74431890f10960054601811d198e22fc58582cf0dca012200ac021005a000c64f852b137e270c00a801f0002073c1a983dd10be20dc431890f02da2f4c5e6808301420a7c63381ed0a8e294c62e80110dde00143538728802b008400f802d0002076c0018a770016073c1a983dd10ca23c442f883710ce22543fc8863109622cc1e089c3137e0054628821301464a940dd8c0d116e1acc126806300c2104c318862d0ca609dc018807f053a009c74d8c67014a50f408c8c031d562c2a016c02115ed009e1a98535023e055c2868d1f161500963e793b080130044002803500061a9c00490b4803b20ac4c6400380060072011c003005d007e00183cc8033000c1c04015800626b2007c00f00421bf400884f308a9003e008800f286a0b62007c011001e1e4c3d0821d08a9)))) (q (q (ReplayFast.packedGroup 4 0x31740098c0314460072009c01f18ea29dc00183571722004c63d8633125600ec79840258016005400d8003020205144018847003a0d5c5c8814918f5007660182d114b231ea00ac011003629dc0e6801f18ea000c0008c370f8212b42b9801518ce0074013854708aa3ccc02086a71e61007600880031602002400e85470549002e00d8a77039a007c63a8003000209ec02b802d186e1f0423384ad0ae600544338c67001621742a38c5d06b61364263856118dd006e00f8c7514ee02a400d80a1004a30dc0178c6f006230640aa930514ee07341ab8c0303d231ea018c02f18de02a400d8025186e29dc05080030d0e0f1c0e6803106ae300c63d81390e1204741c9883b055e0aac975872f029e094c0f78b3e806300bc637801b004a30dc00f8c750f9e29dc05083c7039a09ec0c08b3f08f203ec0a78547063e047c633402f8152006c0128c37003e31d43e7802f183200c413d8181167e11e407d832709ca513a018ca77039a000c1ab8c0318f604e41c9883b25d6094c160402f8152006c0128c3714ee02840018687078e07340168357180631ec09c870905a20e4c16b883b06ca0aba016c01f260a31d2012c00314ee006c4d081cd00021a1c01688ff0caa119c42f8837120a2fcc30985e90142219c3fc80cf00fa07b443088630f82) (ReplayFast.packedGroup 3 0x2d84005c01107c60084007800a8027008494f800b800e043a004caf70012002c1a38c368017007c63a8beb0013002453b8b3f0136004c0218003186e1f04005801f18ea31ec1df853501f605ec01b8c67029e02f46374013801614ac00f85b918e9002600f800918e9002e53b81cd003e31d400180010036004c13d800b186e1f04256857318ce151c011400b8036004c1d8800b1832007c63a87cf25e60604164805d167d004e00d8013003e31d453b800100122cfc04d8eb88027004400f8c7500122cfca1a80fb07c5002e00f8c7500160054009807500120d5c63d8b3f002e300a009c00b002a006c53b81cd004a)) (q (ReplayFast.packedGroup 2 0x2c07f800101ee003c466806b11b21dbc1ac80211412004c00c86a70069004e3b787650ed6008437b86f50026114c02a84ed12a23fb2009ca29126e4ca49868aa70fcd003e17382f905fa429407f90a080170084005800f021e004c00386f70051003e0058001064e003c7fd82e505ee407c07f87ea801f) (q (ReplayFast.packedGroup 1 0xa94005400f8002002c009800f002a428c852801111e50056000800b0026003c181802b2315004e000800b01ee03fc3b7835900260a241788f968027) (ReplayFast.packedGroup 0 0x1000e0032000c001000a001c004866f0005001e010800f000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31636 : (runProg 6 (evenMask 217) (s31636,get4 s31636 0) p31636).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.H2 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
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
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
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
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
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
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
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
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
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
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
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
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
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
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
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
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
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
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2148 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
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
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2516 := (m.upC 48 0 [50, 32] (by decide))
  have Z2517 := (m.upC 48 0 [50, 16] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2528 := (m.upC 48 1 [49, 32] (by decide))
  have Z2529 := (m.upC 48 1 [49, 16] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2533 := (m.upC 48 1 [50, 16] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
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
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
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
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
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
  have Z2753 := (m.sepC 53 (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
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
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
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
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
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
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3189 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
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
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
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
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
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
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4341 := (m.poolC true [22, 41] [16] 0 0 (by decide))
  have Z4343 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4561 := (m.poolC true [35, 41] [16] 0 0 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4577 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4579 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4582 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4585 := (m.poolC true [35, 61] [16] 0 0 (by decide))
  have Z4586 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4587 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4665 := (m.poolC true [41, 59] [16] 0 0 (by decide))
  have Z4667 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 26, 44] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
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
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [19, 22, 44] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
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
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5914 := (m.poolC false [33] [30, 46] 0 1 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5934 := (m.poolC false [43] [30, 46] 0 1 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5975 := (m.poolC false [3, 23] [46] 0 0 (by decide))
  have Z5976 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 23] [46] 0 0 (by decide))
  have Z6048 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6111 := (m.poolC false [9, 20] [46] 0 0 (by decide))
  have Z6115 := (m.poolC false [9, 23] [46] 0 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6179 := (m.poolC false [17, 23] [46] 0 0 (by decide))
  have Z6180 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6189 := (m.poolC false [17, 29] [30] 0 0 (by decide))
  have Z6191 := (m.poolC false [17, 29] [46] 0 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6197 := (m.poolC false [17, 34] [30] 0 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6240 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6296 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6339 := (m.poolC false [20, 51] [46] 0 0 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6352 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6360 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6367 := (m.poolC false [23, 34] [46] 0 0 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6371 := (m.poolC false [23, 36] [46] 0 0 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6373 := (m.poolC false [23, 39] [30] 0 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6379 := (m.poolC false [23, 40] [46] 0 0 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6383 := (m.poolC false [23, 43] [46] 0 0 (by decide))
  have Z6384 := (m.poolC false [23, 43] [46] 0 1 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6392 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6393 := (m.poolC false [23, 53] [30] 0 0 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6439 := (m.poolC false [24, 51] [46] 0 0 (by decide))
  have Z6443 := (m.poolC false [24, 53] [46] 0 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6447 := (m.poolC false [24, 57] [46] 0 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6461 := (m.poolC false [27, 36] [30] 0 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6489 := (m.poolC false [27, 57] [30] 0 0 (by decide))
  have Z6491 := (m.poolC false [27, 57] [46] 0 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6523 := (m.poolC false [29, 51] [46] 0 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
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
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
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
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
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
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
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
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [27, 34, 40] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [27, 36, 40] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  intro h22 h26 h36 h70 h72 h76 h82 h88 h90 h100 h102 h104 h110 h124
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u86 := (R u22 Z1076 22)
  have u38 := (R u102 Z1924 102)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s31636 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3420,(R Z7042 u82 82),(R u1 Z3 1)⟩,⟨Z952,(R Z4757 u72 72),Z7596,Z952⟩,⟨(R (R Z1733 u36 36) u38 38),(R (R Z5614 u36 36) u100 100),(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,⟨(R u113 Z2570 113),(R Z6392 u88 88),(R u113 Z2570 113),(R u113 Z2570 113)⟩⟩,⟨⟨(R u1 Z206 1),Z3649,(R Z7180 u82 82),(R u1 Z206 1)⟩,⟨(R u22 Z1091 22),(R Z4882 u72 72),(R u22 Z1091 22),(R u22 Z1091 22)⟩,⟨Z2050,Z5820,Z2050,Z2050⟩,⟨(R Z2801 u86 86),Z6623,(R Z2801 u86 86),(R Z2801 u86 86)⟩⟩,⟨⟨(R u26 Z475 26),Z3842,(R (R Z7258 u82 82) u104 104),(R u26 Z475 26)⟩,⟨(R u26 Z1304 26),(R (R Z5034 u76 76) u124 124),(R u26 Z1304 26),(R u26 Z1304 26)⟩,⟨Z2189,(R Z6032 u70 70),Z2189,Z2189⟩,⟨(R Z3016 u90 90),(R Z6795 u88 88),(R Z3016 u90 90),(R Z3016 u90 90)⟩⟩,⟨⟨Z695,Z4196,(R Z7496 u88 88),Z695⟩,⟨Z1496,(R Z5266 u124 124),Z1496,Z1496⟩,⟨Z2361,(R Z6195 u82 82),Z2361,Z2361⟩,⟨(R u63 Z3237 63),(R Z6921 u70 70),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3467,(R Z7083 u88 88),(R u65 Z34 65)⟩,⟨Z977,(R Z4780 u72 72),(R Z7667 u104 104),Z977⟩,⟨Z1809,(R Z5696 u124 124),Z1809,Z1809⟩,⟨(R u113 Z2633 113),Z6447,(R u113 Z2633 113),(R u113 Z2633 113)⟩⟩,⟨⟨(R u15 Z308 15),Z3694,(R (R Z7202 u82 82) u88 88),(R u15 Z308 15)⟩,⟨Z1167,(R Z4902 u72 72),Z1167,Z1167⟩,⟨Z2115,Z5839,Z2115,Z2115⟩,⟨Z2859,Z6687,Z2859,Z2859⟩⟩,⟨⟨(R u15 Z524 15),Z3876,(R (R Z7276 u82 82) u104 104),(R u15 Z524 15)⟩,⟨Z1371,Z5095,Z1371,Z1371⟩,⟨Z2236,(R Z6071 u70 70),Z2236,Z2236⟩,⟨Z3088,Z6838,Z3088,Z3088⟩⟩,⟨⟨(R u15 Z739 15),(R Z4462 u124 124),(R Z7512 u88 88),(R u15 Z739 15)⟩,⟨(R u22 Z1515 22),(R Z5308 u124 124),(R u22 Z1515 22),(R u22 Z1515 22)⟩,⟨Z2454,(R Z6227 u82 82),Z2454,Z2454⟩,⟨(R u127 Z3257 127),(R (R Z6954 u70 70) u88 88),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3563,(R Z7100 u104 104),(R u1 Z89 1)⟩,⟨Z1005,(R Z4831 u72 72),(R Z7755 u110 110),Z1005⟩,⟨(R u102 Z1905 102),(R Z5748 u124 124),(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨Z2686,Z6523,Z2686,Z2686⟩⟩,⟨⟨Z364,Z3735,(R Z7218 u82 82),Z364⟩,⟨(R u22 Z1196 22),(R (R (R Z4956 u36 36) u76 76) u100 100),(R u22 Z1196 22),(R u22 Z1196 22)⟩,⟨Z2142,(R Z5869 u124 124),Z2142,Z2142⟩,⟨(R (R Z2909 u88 88) u104 104),(R Z6726 u70 70),(R (R Z2909 u88 88) u104 104),(R (R Z2909 u88 88) u104 104)⟩⟩,⟨⟨Z586,(R Z3992 u72 72),(R Z7309 u88 88),Z586⟩,⟨Z1401,Z5167,Z1401,Z1401⟩,⟨(R Z2264 u36 36),(R Z6115 u88 88),(R Z2264 u36 36),(R Z2264 u36 36)⟩,⟨(R u127 Z3153 127),(R Z6885 u70 70),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u79 Z757 79),(R (R Z4586 u36 36) u100 100),(R Z7530 u88 88),(R u79 Z757 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5462 u124 124),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2514 49),(R Z6280 u110 110),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u63 Z3273 63),(R Z6980 u70 70),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩⟩,⟨⟨⟨Z146,Z3615,(R Z7133 u110 110),Z146⟩,⟨(R Z1074 u86 86),(R Z4854 u72 72),Z7846,(R Z1074 u86 86)⟩,⟨Z1989,(R (R Z5775 u36 36) u100 100),Z1989,Z1989⟩,⟨(R u113 Z2733 113),Z6571,(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨Z429,Z3767,(R Z7237 u82 82),Z429⟩,⟨(R Z1286 u90 90),(R (R Z5000 u76 76) u124 124),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2164,Z5980,Z2164,Z2164⟩,⟨(R u113 Z2958 113),(R Z6754 u82 82),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u79 Z656 79),(R Z4062 u76 76),(R (R Z7404 u88 88) u104 104),(R u79 Z656 79)⟩,⟨(R (R Z1445 u76 76) u124 124),Z5214,(R (R Z1445 u76 76) u124 124),(R (R Z1445 u76 76) u124 124)⟩,⟨Z2318,Z6159,Z2318,Z2318⟩,⟨Z3203,(R (R (R Z6903 u70 70) u82 82) u88 88),Z3203,Z3203⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R (R Z4738 u72 72) u76 76),(R Z7556 u88 88),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1645,Z5495,Z1645,Z1645⟩,⟨(R u113 Z2537 113),(R Z6360 u88 88),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3326,(R (R Z7017 u70 70) u104 104),Z3326,Z3326⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3437,(R (R Z7046 u82 82) u104 104),(R u1 Z9 1)⟩,⟨Z964,(R Z4763 u72 72),(R Z7629 u110 110),Z964⟩,⟨(R Z1737 u38 38),(R Z5648 u124 124),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R Z2593 u82 82),(R Z6399 u88 88),(R Z2593 u82 82),(R Z2593 u82 82)⟩⟩,⟨⟨(R u65 Z232 65),Z3665,(R Z7186 u82 82),(R u65 Z232 65)⟩,⟨(R u22 Z1095 22),(R (R Z4887 u72 72) u124 124),(R u22 Z1095 22),(R u22 Z1095 22)⟩,⟨(R Z2054 u38 38),Z5825,(R Z2054 u38 38),(R Z2054 u38 38)⟩,⟨(R u63 Z2820 63),Z6655,(R u63 Z2820 63),(R u63 Z2820 63)⟩⟩,⟨⟨Z503,Z3854,(R Z7263 u82 82),Z503⟩,⟨(R u26 Z1308 26),(R (R Z5049 u76 76) u124 124),(R u26 Z1308 26),(R u26 Z1308 26)⟩,⟨Z2197,(R Z6043 u70 70),Z2197,Z2197⟩,⟨(R u63 Z3025 63),(R (R Z6802 u88 88) u110 110),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R (R Z719 u70 70) u110 110),(R Z4248 u124 124),(R Z7500 u88 88),(R (R Z719 u70 70) u110 110)⟩,⟨(R u26 Z1501 26),(R (R Z5272 u36 36) u100 100),(R u26 Z1501 26),(R u26 Z1501 26)⟩,⟨(R Z2370 u38 38),(R Z6200 u82 82),(R Z2370 u38 38),(R Z2370 u38 38)⟩,⟨(R u63 Z3242 63),(R Z6934 u70 70),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3506,(R Z7087 u88 88),(R u1 Z39 1)⟩,⟨Z981,(R Z4800 u72 72),Z7673,Z981⟩,⟨(R Z1815 u100 100),(R (R Z5709 u36 36) u100 100),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨Z2645,Z6461,Z2645,Z2645⟩⟩,⟨⟨(R u15 Z320 15),Z3701,(R (R Z7206 u82 82) u88 88),(R u15 Z320 15)⟩,⟨(R Z1176 u88 88),(R (R (R Z4911 u36 36) u76 76) u100 100),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2125,Z5847,Z2125,Z2125⟩,⟨Z2872,(R Z6699 u110 110),Z2872,Z2872⟩⟩,⟨⟨(R u79 Z555 79),Z3881,(R Z7282 u82 82),(R u79 Z555 79)⟩,⟨Z1387,(R Z5100 u124 124),Z1387,Z1387⟩,⟨Z2241,(R Z6083 u70 70),Z2241,Z2241⟩,⟨Z3095,(R Z6866 u104 104),Z3095,Z3095⟩⟩,⟨⟨(R u79 Z744 79),Z4502,(R Z7516 u88 88),(R u79 Z744 79)⟩,⟨(R u26 Z1519 26),Z5435,(R u26 Z1519 26),(R u26 Z1519 26)⟩,⟨Z2475,Z6236,Z2475,Z2475⟩,⟨(R u127 Z3261 127),(R (R Z6958 u70 70) u88 88),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3574,Z7109,(R u1 Z104 1)⟩,⟨(R (R Z1018 u82 82) u88 88),(R (R Z4836 u72 72) u124 124),(R Z7765 u110 110),(R (R Z1018 u82 82) u88 88)⟩,⟨(R u102 Z1956 102),(R (R Z5763 u36 36) u100 100),(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨(R (R Z2697 u100 100) u124 124),Z6536,(R (R Z2697 u100 100) u124 124),(R (R Z2697 u100 100) u124 124)⟩⟩,⟨⟨Z369,Z3745,(R Z7224 u82 82),Z369⟩,⟨Z1201,(R Z4961 u76 76),Z1201,Z1201⟩,⟨Z2146,Z5914,Z2146,Z2146⟩,⟨(R u49 Z2920 49),(R Z6734 u88 88),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨Z591,(R Z4004 u72 72),(R Z7317 u88 88),Z591⟩,⟨(R u26 Z1407 26),Z5174,(R u26 Z1407 26),(R u26 Z1407 26)⟩,⟨(R (R Z2289 u100 100) u124 124),Z6131,(R (R Z2289 u100 100) u124 124),(R (R Z2289 u100 100) u124 124)⟩,⟨(R u127 Z3164 127),(R Z6889 u70 70),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u15 Z761 15),(R Z4667 u124 124),(R Z7538 u88 88),(R u15 Z761 15)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R (R Z5470 u36 36) u100 100),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u49 Z2518 49),(R Z6294 u88 88),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u127 Z3294 127),(R Z6984 u70 70),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩⟩,⟨⟨⟨(R Z165 u36 36),Z3619,(R (R Z7154 u104 104) u110 110),(R Z165 u36 36)⟩,⟨(R u22 Z1079 22),(R (R (R Z4860 u36 36) u72 72) u100 100),(R u22 Z1079 22),(R u22 Z1079 22)⟩,⟨Z2015,(R (R Z5779 u36 36) u100 100),Z2015,Z2015⟩,⟨(R u113 Z2744 113),Z6584,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u65 Z441 65),Z3799,(R (R Z7241 u82 82) u104 104),(R u65 Z441 65)⟩,⟨(R u26 Z1292 26),(R (R (R Z5013 u36 36) u76 76) u100 100),(R u26 Z1292 26),(R u26 Z1292 26)⟩,⟨Z2171,Z5999,Z2171,Z2171⟩,⟨(R u26 Z2969 26),(R Z6761 u82 82),(R u26 Z2969 26),(R u26 Z2969 26)⟩⟩,⟨⟨(R u79 Z660 79),(R (R Z4114 u76 76) u124 124),(R Z7410 u88 88),(R u79 Z660 79)⟩,⟨Z1469,Z5219,Z1469,Z1469⟩,⟨(R Z2342 u110 110),Z6168,(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨Z3214,(R (R Z6907 u70 70) u82 82),Z3214,Z3214⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R (R Z4743 u72 72) u76 76),(R Z7560 u88 88),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1655,(R Z5501 u124 124),Z1655,Z1655⟩,⟨(R u49 Z2542 49),(R Z6368 u88 88),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3352,(R (R Z7023 u70 70) u110 110),Z3352,Z3352⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3454,(R Z7050 u82 82),(R u65 Z20 65)⟩,⟨Z969,(R Z4767 u72 72),Z7652,Z969⟩,⟨(R Z1762 u100 100),(R (R Z5665 u36 36) u100 100),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u49 Z2597 49),Z6412,(R u49 Z2597 49),(R u49 Z2597 49)⟩⟩,⟨⟨(R u65 Z239 65),Z3680,(R Z7190 u82 82),(R u65 Z239 65)⟩,⟨(R u22 Z1102 22),(R Z4894 u72 72),(R u22 Z1102 22),(R u22 Z1102 22)⟩,⟨Z2102,Z5829,Z2102,Z2102⟩,⟨(R u127 Z2840 127),Z6663,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R (R Z509 u76 76) u90 90),Z3861,(R Z7267 u82 82),(R (R Z509 u76 76) u90 90)⟩,⟨Z1341,(R Z5053 u76 76),Z1341,Z1341⟩,⟨Z2217,(R (R Z6048 u70 70) u88 88),Z2217,Z2217⟩,⟨(R u127 Z3057 127),Z6817,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R (R Z723 u70 70) u110 110),Z4341,(R Z7504 u88 88),(R (R Z723 u70 70) u110 110)⟩,⟨(R u26 Z1506 26),(R (R Z5276 u36 36) u100 100),(R u26 Z1506 26),(R u26 Z1506 26)⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z6211 u82 82),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3248 127),(R (R Z6942 u70 70) u110 110),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3528,(R (R Z7091 u88 88) u110 110),(R u1 Z43 1)⟩,⟨Z985,(R Z4806 u72 72),Z7692,Z985⟩,⟨(R Z1892 u38 38),(R (R Z5713 u36 36) u100 100),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨Z2658,Z6491,Z2658,Z2658⟩⟩,⟨⟨(R u79 Z343 79),Z3716,(R (R Z7210 u82 82) u88 88),(R u79 Z343 79)⟩,⟨(R u22 Z1183 22),(R Z4920 u76 76),(R u22 Z1183 22),(R u22 Z1183 22)⟩,⟨Z2134,(R Z5852 u124 124),Z2134,Z2134⟩,⟨Z2881,Z6711,Z2881,Z2881⟩⟩,⟨⟨Z567,Z3886,(R (R Z7287 u82 82) u110 110),Z567⟩,⟨Z1392,(R (R Z5149 u36 36) u100 100),Z1392,Z1392⟩,⟨Z2248,(R Z6092 u70 70),Z2248,Z2248⟩,⟨(R u63 Z3125 63),Z6875,(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u79 Z748 79),Z4550,(R Z7520 u88 88),(R u79 Z748 79)⟩,⟨Z1536,Z5440,Z1536,Z1536⟩,⟨Z2479,Z6248,Z2479,Z2479⟩,⟨(R u63 Z3265 63),(R Z6972 u70 70),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3589,Z7113,(R u65 Z118 65)⟩,⟨(R (R Z1022 u82 82) u88 88),(R Z4844 u72 72),(R (R Z7823 u104 104) u110 110),(R (R Z1022 u82 82) u88 88)⟩,⟨(R (R (R u102 (R Z1974 u70 70) 102) u104 104) u110 110),(R (R Z5767 u36 36) u100 100),(R (R (R u102 (R Z1974 u70 70) 102) u104 104) u110 110),(R (R (R u102 (R Z1974 u70 70) 102) u104 104) u110 110)⟩,⟨(R u49 Z2705 49),Z6548,(R u49 Z2705 49),(R u49 Z2705 49)⟩⟩,⟨⟨Z378,Z3758,(R Z7229 u82 82),Z378⟩,⟨(R u26 Z1236 26),(R Z4965 u76 76),(R u26 Z1236 26),(R u26 Z1236 26)⟩,⟨Z2150,(R Z5956 u70 70),Z2150,Z2150⟩,⟨(R u113 Z2940 113),(R Z6744 u110 110),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u15 Z630 15),(R Z4032 u72 72),Z7335,(R u15 Z630 15)⟩,⟨Z1411,Z5178,Z1411,Z1411⟩,⟨(R (R (R Z2293 u76 76) u100 100) u124 124),Z6140,(R (R (R Z2293 u76 76) u100 100) u124 124),(R (R (R Z2293 u76 76) u100 100) u124 124)⟩,⟨Z3177,(R (R Z6894 u70 70) u104 104),Z3177,Z3177⟩⟩,⟨⟨(R u15 Z765 15),(R Z4716 u124 124),(R (R Z7547 u88 88) u104 104),(R u15 Z765 15)⟩,⟨Z1606,Z5484,Z1606,Z1606⟩,⟨(R u113 Z2527 113),Z6316,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R Z3316 u124 124),(R Z6989 u70 70),(R Z3316 u124 124),(R Z3316 u124 124)⟩⟩⟩,⟨⟨⟨(R (R Z190 u72 72) u100 100),Z3635,Z7162,(R (R Z190 u72 72) u100 100)⟩,⟨(R u22 Z1083 22),(R (R (R Z4864 u36 36) u72 72) u100 100),(R u22 Z1083 22),(R u22 Z1083 22)⟩,⟨(R Z2024 u104 104),(R (R Z5783 u36 36) u100 100),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R Z2774 u38 38),Z6596,(R Z2774 u38 38),(R Z2774 u38 38)⟩⟩,⟨⟨(R u65 Z450 65),Z3823,(R Z7245 u82 82),(R u65 Z450 65)⟩,⟨(R u26 Z1296 26),(R (R (R Z5017 u36 36) u76 76) u100 100),(R u26 Z1296 26),(R u26 Z1296 26)⟩,⟨Z2178,(R Z6015 u110 110),Z2178,Z2178⟩,⟨(R u26 Z2984 26),Z6767,(R u26 Z2984 26),(R u26 Z2984 26)⟩⟩,⟨⟨Z686,Z4132,Z7439,Z686⟩,⟨Z1479,Z5244,Z1479,Z1479⟩,⟨Z2347,(R (R Z6178 u82 82) u88 88),Z2347,Z2347⟩,⟨(R Z3224 u110 110),(R (R Z6911 u70 70) u82 82),(R Z3224 u110 110),(R Z3224 u110 110)⟩⟩,⟨⟨Z938,(R (R Z4747 u72 72) u76 76),(R Z7564 u88 88),Z938⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5506 u124 124),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2546 49),(R (R Z6375 u88 88) u104 104),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3380,(R (R Z7033 u70 70) u110 110),Z3380,Z3380⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3462,Z7057,(R u65 Z25 65)⟩,⟨Z973,(R (R (R Z4774 u36 36) u72 72) u100 100),Z7661,Z973⟩,⟨(R Z1788 u36 36),(R (R Z5671 u36 36) u100 100),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u113 Z2622 113),(R Z6436 u110 110),(R u113 Z2622 113),(R u113 Z2622 113)⟩⟩,⟨⟨(R u22 Z259 22),Z3689,(R Z7197 u82 82),(R u22 Z259 22)⟩,⟨Z1141,(R Z4898 u72 72),Z1141,Z1141⟩,⟨Z2108,(R Z5835 u124 124),Z2108,Z2108⟩,⟨(R u127 Z2849 127),(R Z6675 u110 110),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u15 Z513 15),Z3868,(R (R Z7272 u82 82) u104 104),(R u15 Z513 15)⟩,⟨Z1364,Z5070,Z1364,Z1364⟩,⟨Z2224,(R Z6063 u70 70),Z2224,Z2224⟩,⟨(R Z3068 u124 124),Z6826,(R Z3068 u124 124),(R Z3068 u124 124)⟩⟩,⟨⟨(R u15 Z731 15),(R Z4362 u124 124),(R (R Z7508 u88 88) u110 110),(R u15 Z731 15)⟩,⟨(R u26 (R u22 Z1511 22) 26),Z5297,(R u26 (R u22 Z1511 22) 26),(R u26 (R u22 Z1511 22) 26)⟩,⟨(R u127 (R u79 Z2437 79) 127),(R (R Z6219 u82 82) u110 110),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u127 Z3252 127),(R (R Z6947 u70 70) u88 88),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3538,Z7095,(R u65 Z65 65)⟩,⟨Z989,(R (R Z4811 u72 72) u124 124),Z7726,Z989⟩,⟨Z1897,Z5726,Z1897,Z1897⟩,⟨(R Z2671 u36 36),Z6504,(R Z2671 u36 36),(R Z2671 u36 36)⟩⟩,⟨⟨Z354,Z3725,(R (R Z7214 u82 82) u88 88),Z354⟩,⟨Z1192,(R Z4934 u76 76),Z1192,Z1192⟩,⟨Z2138,Z5856,Z2138,Z2138⟩,⟨Z2896,(R (R Z6717 u70 70) u88 88),Z2896,Z2896⟩⟩,⟨⟨Z579,(R Z3980 u72 72),(R Z7291 u82 82),Z579⟩,⟨(R u26 Z1396 26),(R (R Z5153 u36 36) u100 100),(R u26 Z1396 26),(R u26 Z1396 26)⟩,⟨Z2255,(R Z6103 u82 82),Z2255,Z2255⟩,⟨(R u63 Z3136 63),(R Z6880 u110 110),(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨(R u79 Z752 79),(R (R Z4577 u36 36) u100 100),(R Z7526 u88 88),(R u79 Z752 79)⟩,⟨(R Z1549 u90 90),Z5451,(R Z1549 u90 90),(R Z1549 u90 90)⟩,⟨(R Z2505 u104 104),Z6264,(R Z2505 u104 104),(R Z2505 u104 104)⟩,⟨(R u63 Z3269 63),(R Z6976 u70 70),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3595,Z7123,(R u65 Z129 65)⟩,⟨Z1064,(R Z4848 u72 72),(R Z7833 u110 110),Z1064⟩,⟨Z1978,(R (R Z5771 u36 36) u100 100),Z1978,Z1978⟩,⟨(R u49 Z2719 49),Z6559,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u1 Z415 1),Z3762,(R Z7233 u82 82),(R u1 Z415 1)⟩,⟨Z1280,(R Z4987 u76 76),Z1280,Z1280⟩,⟨Z2154,(R Z5964 u82 82),Z2154,Z2154⟩,⟨(R u113 Z2952 113),(R (R Z6750 u82 82) u88 88),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u79 Z645 79),(R (R Z4042 u72 72) u124 124),(R Z7398 u88 88),(R u79 Z645 79)⟩,⟨(R (R Z1441 u76 76) u90 90),Z5189,(R (R Z1441 u76 76) u90 90),(R (R Z1441 u76 76) u90 90)⟩,⟨Z2302,Z6151,Z2302,Z2302⟩,⟨Z3196,(R Z6899 u70 70),Z3196,Z3196⟩⟩,⟨⟨(R u79 Z787 79),(R Z4730 u124 124),(R (R Z7551 u88 88) u104 104),(R u79 Z787 79)⟩,⟨Z1629,Z5490,Z1629,Z1629⟩,⟨(R u113 Z2531 113),Z6339,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3320,(R Z6999 u70 70),Z3320,Z3320⟩⟩⟩,⟨⟨⟨Z194,Z3642,(R (R Z7174 u82 82) u88 88),Z194⟩,⟨(R u22 Z1087 22),(R Z4876 u72 72),(R u22 Z1087 22),(R u22 Z1087 22)⟩,⟨Z2029,(R (R Z5787 u36 36) u100 100),Z2029,Z2029⟩,⟨Z2790,Z6611,Z2790,Z2790⟩⟩,⟨⟨(R u26 Z462 26),Z3829,(R Z7254 u82 82),(R u26 Z462 26)⟩,⟨(R u26 Z1300 26),(R Z5030 u76 76),(R u26 Z1300 26),(R u26 Z1300 26)⟩,⟨(R Z2185 u110 110),Z6024,(R Z2185 u110 110),(R Z2185 u110 110)⟩,⟨(R Z3012 u124 124),(R Z6779 u88 88),(R Z3012 u124 124),(R Z3012 u124 124)⟩⟩,⟨⟨Z691,Z4178,(R Z7489 u88 88),Z691⟩,⟨Z1490,(R (R Z5258 u36 36) u100 100),Z1490,Z1490⟩,⟨Z2354,(R Z6186 u82 82),Z2354,Z2354⟩,⟨(R Z3228 u110 110),(R (R Z6915 u70 70) u82 82),(R Z3228 u110 110),(R Z3228 u110 110)⟩⟩,⟨⟨Z948,(R Z4751 u72 72),Z7577,Z948⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5605,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2550 49),(R Z6384 u88 88),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3397,(R Z7038 u82 82),Z3397,Z3397⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3432,(R Z7043 u82 82),(R u1 Z4 1)⟩,⟨Z953,(R (R (R Z4758 u36 36) u72 72) u100 100),Z7604,Z953⟩,⟨(R (R Z1734 u36 36) u38 38),(R (R Z5616 u36 36) u100 100),(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨(R u113 Z2572 113),(R Z6393 u88 88),(R u113 Z2572 113),(R u113 Z2572 113)⟩⟩,⟨⟨(R u1 Z211 1),Z3651,(R (R Z7181 u82 82) u104 104),(R u1 Z211 1)⟩,⟨(R u22 Z1092 22),(R Z4884 u72 72),(R u22 Z1092 22),(R u22 Z1092 22)⟩,⟨(R (R Z2051 u36 36) u38 38),(R Z5821 u124 124),(R (R Z2051 u36 36) u38 38),(R (R Z2051 u36 36) u38 38)⟩,⟨Z2806,Z6627,Z2806,Z2806⟩⟩,⟨⟨(R u26 Z478 26),Z3843,(R Z7259 u82 82),(R u26 Z478 26)⟩,⟨(R u26 Z1305 26),(R (R Z5040 u76 76) u124 124),(R u26 Z1305 26),(R u26 Z1305 26)⟩,⟨Z2191,(R (R Z6036 u70 70) u82 82),Z2191,Z2191⟩,⟨(R (R Z3017 u90 90) u124 124),(R Z6796 u88 88),(R (R Z3017 u90 90) u124 124),(R (R Z3017 u90 90) u124 124)⟩⟩,⟨⟨Z697,Z4206,(R (R Z7497 u88 88) u110 110),Z697⟩,⟨Z1497,(R (R Z5269 u36 36) u100 100),Z1497,Z1497⟩,⟨Z2364,(R Z6196 u82 82),Z2364,Z2364⟩,⟨(R u63 Z3238 63),(R Z6930 u70 70),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3498,(R Z7084 u88 88),(R u1 Z36 1)⟩,⟨Z978,(R Z4781 u72 72),(R Z7668 u104 104),Z978⟩,⟨(R Z1812 u100 100),(R Z5700 u124 124),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u113 Z2634 113),Z6448,(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨(R u15 Z309 15),Z3696,(R (R Z7203 u82 82) u88 88),(R u15 Z309 15)⟩,⟨Z1168,(R (R Z4903 u72 72) u124 124),Z1168,Z1168⟩,⟨Z2116,Z5843,Z2116,Z2116⟩,⟨Z2860,Z6688,Z2860,Z2860⟩⟩,⟨⟨(R u15 Z531 15),Z3878,(R (R Z7277 u82 82) u104 104),(R u15 Z531 15)⟩,⟨Z1375,Z5097,Z1375,Z1375⟩,⟨Z2237,(R (R Z6076 u70 70) u104 104),Z2237,Z2237⟩,⟨Z3091,Z6845,Z3091,Z3091⟩⟩,⟨⟨(R u15 Z741 15),(R Z4464 u124 124),(R Z7513 u88 88),(R u15 Z741 15)⟩,⟨Z1516,(R Z5310 u124 124),Z1516,Z1516⟩,⟨Z2465,(R Z6228 u82 82),Z2465,Z2465⟩,⟨(R u127 Z3258 127),(R (R (R Z6955 u70 70) u88 88) u110 110),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3564,Z7104,(R u1 Z90 1)⟩,⟨Z1006,(R Z4833 u72 72),Z7758,Z1006⟩,⟨(R u102 Z1906 102),(R Z5750 u124 124),(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R (R Z2694 u100 100) u124 124),Z6527,(R (R Z2694 u100 100) u124 124),(R (R Z2694 u100 100) u124 124)⟩⟩,⟨⟨Z365,Z3739,(R (R Z7220 u82 82) u104 104),Z365⟩,⟨(R u22 Z1197 22),(R Z4958 u76 76),(R u22 Z1197 22),(R u22 Z1197 22)⟩,⟨Z2143,Z5870,Z2143,Z2143⟩,⟨(R (R Z2910 u88 88) u104 104),(R (R Z6727 u70 70) u110 110),(R (R Z2910 u88 88) u104 104),(R (R Z2910 u88 88) u104 104)⟩⟩,⟨⟨Z588,(R Z3998 u72 72),(R Z7311 u88 88),Z588⟩,⟨Z1404,Z5169,Z1404,Z1404⟩,⟨Z2265,(R Z6116 u88 88),Z2265,Z2265⟩,⟨(R u127 Z3154 127),(R Z6886 u70 70),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z758,(R (R Z4587 u36 36) u100 100),(R (R Z7532 u88 88) u104 104),Z758⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z5466 u36 36) u100 100),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2515 49),Z6288,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u63 Z3274 63),(R Z6981 u70 70),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩⟩,⟨⟨⟨Z152,Z3616,Z7136,Z152⟩,⟨Z1075,(R Z4855 u72 72),Z1075,Z1075⟩,⟨Z1990,(R (R Z5776 u36 36) u100 100),Z1990,Z1990⟩,⟨(R u113 Z2738 113),Z6572,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u65 Z434 65),Z3773,(R Z7238 u82 82),(R u65 Z434 65)⟩,⟨(R u26 Z1289 26),(R (R (R Z5002 u36 36) u76 76) u100 100),(R u26 Z1289 26),(R u26 Z1289 26)⟩,⟨Z2165,Z5992,Z2165,Z2165⟩,⟨Z2961,(R (R Z6757 u82 82) u104 104),Z2961,Z2961⟩⟩,⟨⟨(R u79 Z657 79),(R Z4064 u76 76),(R Z7406 u88 88),(R u79 Z657 79)⟩,⟨(R (R (R Z1446 u76 76) u90 90) u124 124),Z5215,(R (R (R Z1446 u76 76) u90 90) u124 124),(R (R (R Z1446 u76 76) u90 90) u124 124)⟩,⟨Z2319,Z6163,Z2319,Z2319⟩,⟨Z3208,(R (R Z6904 u70 70) u82 82),Z3208,Z3208⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R (R Z4739 u72 72) u76 76),(R (R Z7557 u88 88) u110 110),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1648,(R Z5497 u124 124),Z1648,Z1648⟩,⟨(R u113 Z2538 113),(R Z6363 u88 88),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3327,(R (R (R Z7018 u70 70) u104 104) u110 110),Z3327,Z3327⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3445,(R Z7047 u82 82),(R u1 Z15 1)⟩,⟨Z965,(R Z4764 u72 72),Z7631,Z965⟩,⟨(R u102 Z1755 102),(R Z5650 u124 124),(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨Z2594,Z6404,Z2594,Z2594⟩⟩,⟨⟨(R u65 Z233 65),Z3666,(R Z7187 u82 82),(R u65 Z233 65)⟩,⟨(R u22 Z1096 22),(R Z4888 u72 72),(R u22 Z1096 22),(R u22 Z1096 22)⟩,⟨(R Z2055 u36 36),(R Z5826 u124 124),(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨(R u63 Z2826 63),Z6656,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R (R Z506 u76 76) u90 90),Z3858,(R Z7264 u82 82),(R (R Z506 u76 76) u90 90)⟩,⟨(R u26 Z1310 26),(R Z5050 u76 76),(R u26 Z1310 26),(R u26 Z1310 26)⟩,⟨Z2198,(R Z6044 u70 70),Z2198,Z2198⟩,⟨(R u63 Z3036 63),(R Z6803 u88 88),(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R Z720 u110 110),Z4318,(R Z7501 u88 88),(R Z720 u110 110)⟩,⟨(R u22 Z1502 22),(R (R Z5273 u36 36) u100 100),(R u22 Z1502 22),(R u22 Z1502 22)⟩,⟨(R Z2373 u38 38),(R Z6203 u82 82),(R Z2373 u38 38),(R Z2373 u38 38)⟩,⟨(R u63 Z3244 63),(R Z6935 u70 70),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3508,(R (R Z7088 u88 88) u104 104),(R u1 Z40 1)⟩,⟨Z982,(R Z4801 u72 72),(R Z7682 u110 110),Z982⟩,⟨Z1817,(R (R Z5710 u36 36) u100 100),Z1817,Z1817⟩,⟨Z2647,Z6472,Z2647,Z2647⟩⟩,⟨⟨Z323,Z3703,(R (R Z7207 u82 82) u88 88),Z323⟩,⟨(R Z1177 u88 88),(R Z4916 u76 76),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2130,(R Z5848 u124 124),Z2130,Z2130⟩,⟨Z2875,(R Z6700 u110 110),Z2875,Z2875⟩⟩,⟨⟨(R u79 Z556 79),Z3882,(R Z7284 u82 82),(R u79 Z556 79)⟩,⟨Z1388,Z5101,Z1388,Z1388⟩,⟨Z2242,(R Z6084 u70 70),Z2242,Z2242⟩,⟨Z3096,(R Z6868 u104 104),Z3096,Z3096⟩⟩,⟨⟨(R u79 Z745 79),(R Z4506 u124 124),(R Z7517 u88 88),(R u79 Z745 79)⟩,⟨(R u22 Z1520 22),Z5436,(R u22 Z1520 22),(R u22 Z1520 22)⟩,⟨Z2476,(R Z6240 u88 88),Z2476,Z2476⟩,⟨(R u127 Z3262 127),(R Z6960 u70 70),(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3575,Z7110,(R u65 Z115 65)⟩,⟨(R (R Z1019 u82 82) u88 88),(R Z4837 u72 72),Z7766,(R (R Z1019 u82 82) u88 88)⟩,⟨(R (R (R u102 Z1971 102) u104 104) u110 110),(R (R Z5764 u36 36) u100 100),(R (R (R u102 Z1971 102) u104 104) u110 110),(R (R (R u102 Z1971 102) u104 104) u110 110)⟩,⟨(R (R Z2698 u100 100) u124 124),Z6539,(R (R Z2698 u100 100) u124 124),(R (R Z2698 u100 100) u124 124)⟩⟩,⟨⟨Z372,Z3746,(R Z7225 u82 82),Z372⟩,⟨Z1202,(R Z4962 u76 76),Z1202,Z1202⟩,⟨Z2147,Z5918,Z2147,Z2147⟩,⟨(R u49 Z2921 49),Z6735,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨Z618,(R Z4006 u72 72),(R Z7318 u88 88),Z618⟩,⟨(R u26 Z1408 26),Z5175,(R u26 Z1408 26),(R u26 Z1408 26)⟩,⟨(R (R Z2290 u76 76) u100 100),Z6132,(R (R Z2290 u76 76) u100 100),(R (R Z2290 u76 76) u100 100)⟩,⟨(R u127 Z3165 127),(R Z6890 u70 70),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u15 Z762 15),Z4698,(R Z7541 u88 88),(R u15 Z762 15)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R (R Z5471 u36 36) u100 100) u124 124),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2524 49),(R Z6296 u88 88),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u127 Z3298 127),(R (R Z6985 u70 70) u104 104),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩⟩,⟨⟨⟨(R Z167 u36 36),Z3620,(R Z7157 u104 104),(R Z167 u36 36)⟩,⟨(R u22 Z1080 22),(R (R (R Z4861 u36 36) u72 72) u100 100),(R u22 Z1080 22),(R u22 Z1080 22)⟩,⟨Z2016,(R (R Z5780 u36 36) u100 100),Z2016,Z2016⟩,⟨(R u113 Z2745 113),(R Z6587 u110 110),(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u65 Z446 65),Z3800,(R Z7242 u82 82),(R u65 Z446 65)⟩,⟨(R u26 Z1293 26),(R (R (R Z5014 u36 36) u76 76) u100 100),(R u26 Z1293 26),(R u26 Z1293 26)⟩,⟨Z2172,Z6008,Z2172,Z2172⟩,⟨Z2977,(R Z6762 u82 82),Z2977,Z2977⟩⟩,⟨⟨Z669,(R (R Z4116 u76 76) u124 124),Z7412,Z669⟩,⟨Z1470,(R Z5220 u124 124),Z1470,Z1470⟩,⟨(R Z2343 u110 110),(R Z6172 u82 82),(R Z2343 u110 110),(R Z2343 u110 110)⟩,⟨Z3216,(R (R Z6908 u70 70) u82 82),Z3216,Z3216⟩⟩,⟨⟨(R u26 (R u22 Z875 22) 26),(R (R Z4744 u72 72) u76 76),(R (R Z7561 u88 88) u110 110),(R u26 (R u22 Z875 22) 26)⟩,⟨(R Z1656 u88 88),Z5503,(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R u49 Z2543 49),(R Z6371 u88 88),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3357,(R Z7026 u70 70),Z3357,Z3357⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3456,(R Z7051 u82 82),(R u65 Z21 65)⟩,⟨Z970,(R Z4769 u72 72),(R Z7653 u104 104),Z970⟩,⟨Z1765,(R (R Z5668 u36 36) u100 100),Z1765,Z1765⟩,⟨(R u49 Z2598 49),Z6416,(R u49 Z2598 49),(R u49 Z2598 49)⟩⟩,⟨⟨(R Z244 u70 70),Z3684,(R Z7191 u82 82),(R Z244 u70 70)⟩,⟨Z1129,(R Z4895 u72 72),Z1129,Z1129⟩,⟨Z2104,(R Z5830 u124 124),Z2104,Z2104⟩,⟨(R u127 Z2841 127),Z6667,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R Z510 u90 90),Z3863,(R (R Z7268 u82 82) u110 110),(R Z510 u90 90)⟩,⟨Z1343,(R (R Z5054 u76 76) u124 124),Z1343,Z1343⟩,⟨Z2218,(R Z6052 u70 70),Z2218,Z2218⟩,⟨(R u127 Z3061 127),Z6818,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u15 Z726 15),Z4343,(R (R Z7505 u88 88) u104 104),(R u15 Z726 15)⟩,⟨(R u26 Z1507 26),Z5288,(R u26 Z1507 26),(R u26 Z1507 26)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6212 u82 82),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3249 127),(R Z6944 u70 70),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3530,(R Z7092 u88 88),(R u1 Z44 1)⟩,⟨Z986,(R Z4808 u72 72),Z7696,Z986⟩,⟨(R Z1893 u38 38),(R (R Z5714 u36 36) u100 100),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨Z2665,Z6492,Z2665,Z2665⟩⟩,⟨⟨(R u79 Z344 79),Z3719,(R (R (R Z7211 u82 82) u88 88) u110 110),(R u79 Z344 79)⟩,⟨(R u22 Z1184 22),(R Z4922 u76 76),(R u22 Z1184 22),(R u22 Z1184 22)⟩,⟨Z2135,Z5853,Z2135,Z2135⟩,⟨Z2883,(R Z6713 u70 70),Z2883,Z2883⟩⟩,⟨⟨Z569,(R (R Z3974 u72 72) u76 76),(R (R Z7288 u82 82) u110 110),Z569⟩,⟨Z1393,(R (R Z5150 u36 36) u100 100),Z1393,Z1393⟩,⟨Z2249,(R Z6095 u70 70),Z2249,Z2249⟩,⟨(R u63 Z3126 63),Z6876,(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R u79 Z749 79),(R (R Z4561 u36 36) u100 100),(R Z7521 u88 88),(R u79 Z749 79)⟩,⟨Z1542,(R Z5441 u124 124),Z1542,Z1542⟩,⟨(R (R Z2501 u104 104) u110 110),Z6252,(R (R Z2501 u104 104) u110 110),(R (R Z2501 u104 104) u110 110)⟩,⟨(R u63 Z3266 63),(R Z6973 u70 70),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3591,Z7117,(R u65 Z126 65)⟩,⟨Z1023,(R Z4845 u72 72),(R Z7824 u104 104),Z1023⟩,⟨(R (R u102 (R Z1975 u70 70) 102) u110 110),(R (R Z5768 u36 36) u100 100),(R (R u102 (R Z1975 u70 70) 102) u110 110),(R (R u102 (R Z1975 u70 70) 102) u110 110)⟩,⟨(R u49 Z2706 49),Z6551,(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨Z406,Z3759,(R Z7230 u82 82),Z406⟩,⟨Z1273,(R Z4980 u76 76),Z1273,Z1273⟩,⟨Z2151,Z5959,Z2151,Z2151⟩,⟨(R u113 Z2943 113),Z6747,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u15 Z631 15),(R Z4034 u72 72),(R Z7336 u104 104),(R u15 Z631 15)⟩,⟨Z1413,Z5183,Z1413,Z1413⟩,⟨(R (R (R Z2294 u76 76) u100 100) u124 124),(R Z6144 u104 104),(R (R (R Z2294 u76 76) u100 100) u124 124),(R (R (R Z2294 u76 76) u100 100) u124 124)⟩,⟨Z3183,(R Z6895 u70 70),Z3183,Z3183⟩⟩,⟨⟨(R u15 Z766 15),Z4718,(R (R (R Z7548 u88 88) u104 104) u110 110),(R u15 Z766 15)⟩,⟨Z1617,Z5485,Z1617,Z1617⟩,⟨(R u113 Z2528 113),Z6320,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3317,(R Z6990 u70 70),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u100 100),Z3637,Z7166,(R (R Z191 u76 76) u100 100)⟩,⟨(R u22 Z1084 22),(R (R (R Z4865 u36 36) u72 72) u100 100),(R u22 Z1084 22),(R u22 Z1084 22)⟩,⟨(R Z2025 u104 104),(R (R (R Z5784 u36 36) u100 100) u124 124),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨Z2781,Z6599,Z2781,Z2781⟩⟩,⟨⟨(R u65 Z452 65),Z3826,(R Z7246 u82 82),(R u65 Z452 65)⟩,⟨(R u26 Z1297 26),(R (R (R Z5018 u36 36) u76 76) u100 100),(R u26 Z1297 26),(R u26 Z1297 26)⟩,⟨Z2182,(R Z6016 u110 110),Z2182,Z2182⟩,⟨Z2986,(R Z6772 u104 104),Z2986,Z2986⟩⟩,⟨⟨Z688,Z4138,(R Z7440 u110 110),Z688⟩,⟨Z1480,(R Z5245 u124 124),Z1480,Z1480⟩,⟨Z2349,(R (R Z6179 u82 82) u88 88),Z2349,Z2349⟩,⟨Z3225,(R (R Z6912 u70 70) u82 82),Z3225,Z3225⟩⟩,⟨⟨Z939,(R (R Z4748 u72 72) u76 76),(R Z7565 u88 88),Z939⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5507,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2547 49),(R Z6379 u88 88),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3384,(R Z7034 u70 70),Z3384,Z3384⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3463,(R Z7068 u88 88),(R u65 Z26 65)⟩,⟨Z974,(R Z4776 u72 72),Z7662,Z974⟩,⟨(R Z1789 u36 36),(R Z5685 u124 124),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u113 Z2623 113),Z6439,(R u113 Z2623 113),(R u113 Z2623 113)⟩⟩,⟨⟨(R u22 Z261 22),Z3690,(R (R Z7198 u82 82) u110 110),(R u22 Z261 22)⟩,⟨Z1150,(R (R Z4899 u72 72) u124 124),Z1150,Z1150⟩,⟨Z2110,Z5836,Z2110,Z2110⟩,⟨(R u127 Z2850 127),(R Z6676 u110 110),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u15 Z517 15),Z3873,(R (R Z7273 u82 82) u104 104),(R u15 Z517 15)⟩,⟨Z1366,Z5089,Z1366,Z1366⟩,⟨Z2225,(R Z6064 u70 70),Z2225,Z2225⟩,⟨Z3085,Z6828,Z3085,Z3085⟩⟩,⟨⟨(R u15 Z732 15),(R Z4364 u124 124),(R Z7509 u88 88),(R u15 Z732 15)⟩,⟨(R u26 Z1512 26),Z5298,(R u26 Z1512 26),(R u26 Z1512 26)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R (R Z6220 u82 82) u110 110),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3253 127),(R (R Z6948 u70 70) u88 88),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3539,Z7096,(R u65 Z70 65)⟩,⟨Z990,(R Z4812 u72 72),(R Z7729 u110 110),Z990⟩,⟨(R u102 Z1899 102),Z5727,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R Z2672 u36 36),Z6512,(R Z2672 u36 36),(R Z2672 u36 36)⟩⟩,⟨⟨Z356,Z3726,(R Z7215 u82 82),Z356⟩,⟨(R u22 Z1193 22),(R Z4953 u76 76),(R u22 Z1193 22),(R u22 Z1193 22)⟩,⟨Z2139,Z5863,Z2139,Z2139⟩,⟨(R Z2906 u104 104),(R Z6719 u70 70),(R Z2906 u104 104),(R Z2906 u104 104)⟩⟩,⟨⟨Z580,(R Z3982 u72 72),(R Z7292 u82 82),Z580⟩,⟨(R u26 Z1397 26),(R (R Z5154 u36 36) u100 100),(R u26 Z1397 26),(R u26 Z1397 26)⟩,⟨Z2258,(R Z6104 u82 82),Z2258,Z2258⟩,⟨(R u63 Z3140 63),Z6881,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u79 Z753 79),(R (R Z4579 u36 36) u100 100),(R (R Z7527 u88 88) u110 110),(R u79 Z753 79)⟩,⟨(R Z1550 u86 86),(R Z5452 u124 124),(R Z1550 u86 86),(R Z1550 u86 86)⟩,⟨(R u49 Z2509 49),(R Z6268 u104 104),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u63 Z3270 63),(R Z6977 u70 70),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3596,Z7127,(R u65 Z130 65)⟩,⟨(R Z1070 u86 86),(R (R (R Z4849 u36 36) u72 72) u100 100),Z7836,(R Z1070 u86 86)⟩,⟨Z1980,(R (R (R Z5772 u36 36) u100 100) u124 124),Z1980,Z1980⟩,⟨(R u113 Z2727 113),Z6563,(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨(R u1 Z423 1),Z3763,(R (R Z7234 u82 82) u110 110),(R u1 Z423 1)⟩,⟨(R Z1282 u90 90),(R Z4988 u76 76),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2155,Z5968,Z2155,Z2155⟩,⟨(R u113 Z2953 113),(R Z6751 u82 82),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u79 Z646 79),(R (R Z4044 u72 72) u124 124),(R Z7399 u88 88),(R u79 Z646 79)⟩,⟨(R (R Z1442 u90 90) u124 124),(R Z5190 u124 124),(R (R Z1442 u90 90) u124 124),(R (R Z1442 u90 90) u124 124)⟩,⟨Z2303,Z6152,Z2303,Z2303⟩,⟨Z3199,(R Z6900 u70 70),Z3199,Z3199⟩⟩,⟨⟨(R u79 Z788 79),(R (R Z4733 u72 72) u76 76),(R Z7552 u88 88),(R u79 Z788 79)⟩,⟨Z1630,Z5491,Z1630,Z1630⟩,⟨(R u113 Z2533 113),Z6343,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3321,(R Z7007 u70 70),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u1 Z199 1),Z3644,(R Z7176 u82 82),(R u1 Z199 1)⟩,⟨(R u22 Z1088 22),(R Z4877 u72 72),(R u22 Z1088 22),(R u22 Z1088 22)⟩,⟨Z2038,(R (R (R Z5788 u36 36) u100 100) u124 124),Z2038,Z2038⟩,⟨(R u102 Z2791 102),Z6612,(R u102 Z2791 102),(R u102 Z2791 102)⟩⟩,⟨⟨(R u26 Z471 26),Z3830,(R Z7255 u82 82),(R u26 Z471 26)⟩,⟨(R u26 Z1301 26),(R Z5031 u76 76),(R u26 Z1301 26),(R u26 Z1301 26)⟩,⟨Z2186,Z6027,Z2186,Z2186⟩,⟨(R (R Z3013 u90 90) u124 124),Z6782,(R (R Z3013 u90 90) u124 124),(R (R Z3013 u90 90) u124 124)⟩⟩,⟨⟨Z692,(R Z4182 u124 124),(R Z7490 u88 88),Z692⟩,⟨Z1493,Z5260,Z1493,Z1493⟩,⟨Z2355,(R Z6189 u82 82),Z2355,Z2355⟩,⟨(R Z3229 u110 110),(R (R Z6916 u70 70) u82 82),(R Z3229 u110 110),(R Z3229 u110 110)⟩⟩,⟨⟨Z949,(R Z4753 u72 72),Z7583,Z949⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5606 u124 124),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2551 49),(R (R Z6387 u88 88) u110 110),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3399,(R (R Z7039 u82 82) u88 88),Z3399,Z3399⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3433,(R Z7044 u82 82),(R u1 Z6 1)⟩,⟨Z960,(R Z4760 u72 72),(R Z7617 u104 104),Z960⟩,⟨(R (R Z1735 u36 36) u38 38),(R Z5636 u124 124),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R u113 Z2573 113),(R Z6394 u88 88),(R u113 Z2573 113),(R u113 Z2573 113)⟩⟩,⟨⟨(R u1 Z212 1),Z3661,(R Z7183 u82 82),(R u1 Z212 1)⟩,⟨(R u22 Z1093 22),(R Z4885 u72 72),(R u22 Z1093 22),(R u22 Z1093 22)⟩,⟨(R (R Z2052 u36 36) u38 38),Z5823,(R (R Z2052 u36 36) u38 38),(R (R Z2052 u36 36) u38 38)⟩,⟨(R u63 Z2814 63),Z6628,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨Z481,Z3847,(R Z7260 u82 82),Z481⟩,⟨(R u26 Z1306 26),(R Z5042 u76 76),(R u26 Z1306 26),(R u26 Z1306 26)⟩,⟨Z2192,(R Z6040 u70 70),Z2192,Z2192⟩,⟨Z3018,(R (R Z6799 u88 88) u104 104),Z3018,Z3018⟩⟩,⟨⟨Z703,(R (R Z4214 u36 36) u100 100),(R Z7498 u88 88),Z703⟩,⟨Z1499,(R (R Z5270 u36 36) u100 100),Z1499,Z1499⟩,⟨Z2367,(R Z6197 u82 82),Z2367,Z2367⟩,⟨(R u63 Z3239 63),(R Z6931 u70 70),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3500,(R Z7085 u88 88),(R u1 Z37 1)⟩,⟨Z979,(R (R Z4782 u72 72) u124 124),(R (R Z7669 u104 104) u110 110),Z979⟩,⟨(R Z1813 u100 100),(R Z5703 u124 124),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u113 Z2635 113),Z6456,(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨(R u15 Z315 15),Z3697,(R (R Z7204 u82 82) u88 88),(R u15 Z315 15)⟩,⟨Z1171,(R Z4906 u76 76),Z1171,Z1171⟩,⟨Z2119,(R Z5845 u124 124),Z2119,Z2119⟩,⟨Z2869,(R Z6691 u110 110),Z2869,Z2869⟩⟩,⟨⟨(R u79 Z550 79),Z3879,(R (R Z7279 u82 82) u110 110),(R u79 Z550 79)⟩,⟨Z1376,Z5098,Z1376,Z1376⟩,⟨Z2238,(R Z6079 u70 70),Z2238,Z2238⟩,⟨Z3093,(R Z6864 u104 104),Z3093,Z3093⟩⟩,⟨⟨(R u79 Z742 79),Z4466,(R Z7514 u88 88),(R u79 Z742 79)⟩,⟨(R u26 (R u22 Z1517 22) 26),(R Z5312 u124 124),(R u26 (R u22 Z1517 22) 26),(R u26 (R u22 Z1517 22) 26)⟩,⟨Z2466,(R Z6231 u82 82),Z2466,Z2466⟩,⟨(R u127 Z3259 127),(R (R Z6956 u70 70) u88 88),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3566,Z7106,(R u1 Z91 1)⟩,⟨Z1016,(R Z4834 u72 72),(R Z7759 u110 110),Z1016⟩,⟨Z1911,(R (R Z5761 u36 36) u100 100),Z1911,Z1911⟩,⟨(R Z2695 u124 124),Z6532,(R Z2695 u124 124),(R Z2695 u124 124)⟩⟩,⟨⟨Z366,Z3742,(R Z7222 u82 82),Z366⟩,⟨(R u22 Z1198 22),(R Z4959 u76 76),(R u22 Z1198 22),(R u22 Z1198 22)⟩,⟨Z2144,(R Z5872 u124 124),Z2144,Z2144⟩,⟨(R (R Z2911 u88 88) u104 104),(R Z6729 u70 70),(R (R Z2911 u88 88) u104 104),(R (R Z2911 u88 88) u104 104)⟩⟩,⟨⟨Z589,(R Z4000 u72 72),(R (R Z7313 u88 88) u104 104),Z589⟩,⟨(R u26 Z1405 26),(R Z5170 u124 124),(R u26 Z1405 26),(R u26 Z1405 26)⟩,⟨(R Z2266 u36 36),Z6120,(R Z2266 u36 36),(R Z2266 u36 36)⟩,⟨(R u127 Z3162 127),(R (R Z6887 u70 70) u88 88),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u15 Z759 15),Z4634,(R (R Z7535 u88 88) u110 110),(R u15 Z759 15)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z5467 u36 36) u100 100),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2516 49),Z6291,(R u49 Z2516 49),(R u49 Z2516 49)⟩,⟨(R u127 Z3292 127),(R Z6982 u70 70),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩⟩,⟨⟨⟨Z158,Z3617,Z7144,Z158⟩,⟨(R u22 Z1077 22),(R Z4856 u72 72),(R u22 Z1077 22),(R u22 Z1077 22)⟩,⟨Z2001,(R (R (R Z5777 u36 36) u100 100) u124 124),Z2001,Z2001⟩,⟨(R u113 Z2739 113),Z6579,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u65 Z437 65),Z3793,(R Z7239 u82 82),(R u65 Z437 65)⟩,⟨(R u26 Z1290 26),(R Z5008 u76 76),(R u26 Z1290 26),(R u26 Z1290 26)⟩,⟨Z2166,Z5995,Z2166,Z2166⟩,⟨Z2965,(R Z6759 u82 82),Z2965,Z2965⟩⟩,⟨⟨(R u79 Z658 79),(R (R (R Z4082 u36 36) u76 76) u100 100),(R Z7408 u88 88),(R u79 Z658 79)⟩,⟨Z1467,Z5217,Z1467,Z1467⟩,⟨Z2338,Z6164,Z2338,Z2338⟩,⟨Z3210,(R (R Z6905 u70 70) u82 82),Z3210,Z3210⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R (R Z4740 u72 72) u76 76),(R Z7558 u88 88),(R u113 (R u65 Z853 65) 113)⟩,⟨(R Z1653 u88 88),Z5499,(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨(R u113 Z2540 113),(R Z6364 u88 88),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3328,(R (R Z7020 u70 70) u104 104),Z3328,Z3328⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3451,(R Z7048 u82 82),(R u1 Z18 1)⟩,⟨Z966,(R Z4765 u72 72),Z7640,Z966⟩,⟨(R u102 Z1756 102),(R (R Z5653 u36 36) u100 100),(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨(R u49 Z2595 49),Z6408,(R u49 Z2595 49),(R u49 Z2595 49)⟩⟩,⟨⟨(R u65 Z237 65),Z3668,(R (R Z7188 u82 82) u88 88),(R u65 Z237 65)⟩,⟨(R u22 Z1098 22),(R Z4890 u72 72),(R u22 Z1098 22),(R u22 Z1098 22)⟩,⟨(R (R Z2056 u36 36) u38 38),Z5827,(R (R Z2056 u36 36) u38 38),(R (R Z2056 u36 36) u38 38)⟩,⟨(R u127 Z2834 127),(R Z6659 u110 110),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R Z507 u76 76),Z3859,(R (R Z7265 u82 82) u104 104),(R Z507 u76 76)⟩,⟨(R u26 Z1311 26),(R Z5051 u76 76),(R u26 Z1311 26),(R u26 Z1311 26)⟩,⟨Z2212,(R (R Z6046 u70 70) u88 88),Z2212,Z2212⟩,⟨(R u63 Z3037 63),(R Z6804 u88 88),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R (R Z721 u70 70) u110 110),Z4320,(R Z7502 u88 88),(R (R Z721 u70 70) u110 110)⟩,⟨Z1504,(R (R Z5274 u36 36) u100 100),Z1504,Z1504⟩,⟨(R Z2374 u38 38),(R Z6204 u82 82),(R Z2374 u38 38),(R Z2374 u38 38)⟩,⟨(R u63 Z3245 63),(R (R Z6939 u70 70) u104 104),(R u63 Z3245 63),(R u63 Z3245 63)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3510,(R Z7089 u88 88),(R u1 Z41 1)⟩,⟨Z983,(R Z4802 u72 72),(R Z7684 u110 110),Z983⟩,⟨Z1871,(R (R Z5711 u36 36) u100 100),Z1871,Z1871⟩,⟨Z2652,Z6476,Z2652,Z2652⟩⟩,⟨⟨(R u79 Z340 79),Z3706,(R (R (R Z7208 u82 82) u88 88) u104 104),(R u79 Z340 79)⟩,⟨(R Z1179 u88 88),(R Z4917 u76 76),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2131,Z5849,Z2131,Z2131⟩,⟨Z2877,Z6703,Z2877,Z2877⟩⟩,⟨⟨(R u79 Z557 79),Z3883,(R Z7285 u82 82),(R u79 Z557 79)⟩,⟨Z1389,(R (R Z5128 u36 36) u100 100),Z1389,Z1389⟩,⟨Z2245,(R (R Z6087 u70 70) u110 110),Z2245,Z2245⟩,⟨Z3097,(R Z6870 u110 110),Z3097,Z3097⟩⟩,⟨⟨(R u79 Z746 79),(R Z4508 u124 124),(R (R Z7518 u88 88) u110 110),(R u79 Z746 79)⟩,⟨Z1529,Z5438,Z1529,Z1529⟩,⟨Z2477,Z6244,Z2477,Z2477⟩,⟨(R u127 Z3263 127),(R Z6969 u70 70),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3578,(R Z7111 u104 104),(R u65 Z116 65)⟩,⟨(R Z1020 u82 82),(R (R (R Z4839 u36 36) u72 72) u100 100),(R (R Z7819 u104 104) u110 110),(R Z1020 u82 82)⟩,⟨(R (R (R u102 (R Z1972 u70 70) 102) u104 104) u110 110),(R (R Z5765 u36 36) u100 100),(R (R (R u102 (R Z1972 u70 70) 102) u104 104) u110 110),(R (R (R u102 (R Z1972 u70 70) 102) u104 104) u110 110)⟩,⟨(R (R Z2699 u100 100) u124 124),Z6540,(R (R Z2699 u100 100) u124 124),(R (R Z2699 u100 100) u124 124)⟩⟩,⟨⟨Z374,Z3749,(R Z7226 u82 82),Z374⟩,⟨Z1207,(R Z4963 u76 76),Z1207,Z1207⟩,⟨Z2148,Z5934,Z2148,Z2148⟩,⟨(R u49 Z2926 49),Z6736,(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨(R u15 Z621 15),(R Z4008 u72 72),(R Z7319 u88 88),(R u15 Z621 15)⟩,⟨(R u26 Z1409 26),(R Z5176 u124 124),(R u26 Z1409 26),(R u26 Z1409 26)⟩,⟨(R (R Z2291 u76 76) u124 124),Z6136,(R (R Z2291 u76 76) u124 124),(R (R Z2291 u76 76) u124 124)⟩,⟨(R u127 Z3166 127),(R Z6892 u70 70),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u15 Z763 15),Z4706,(R Z7544 u88 88),(R u15 Z763 15)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z5472 u36 36) u100 100),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2525 113),Z6300,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u127 Z3299 127),(R Z6987 u70 70),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩⟩,⟨⟨⟨(R (R Z188 u72 72) u76 76),Z3632,Z7158,(R (R Z188 u72 72) u76 76)⟩,⟨(R u22 Z1081 22),(R (R (R Z4862 u36 36) u72 72) u100 100),(R u22 Z1081 22),(R u22 Z1081 22)⟩,⟨Z2019,(R (R (R Z5781 u36 36) u100 100) u124 124),Z2019,Z2019⟩,⟨Z2753,(R Z6588 u110 110),Z2753,Z2753⟩⟩,⟨⟨(R u65 Z447 65),Z3810,(R Z7243 u82 82),(R u65 Z447 65)⟩,⟨(R u26 Z1294 26),(R (R (R Z5015 u36 36) u76 76) u100 100),(R u26 Z1294 26),(R u26 Z1294 26)⟩,⟨Z2176,Z6011,Z2176,Z2176⟩,⟨(R u26 Z2978 26),(R Z6763 u82 82),(R u26 Z2978 26),(R u26 Z2978 26)⟩⟩,⟨⟨Z671,(R Z4118 u76 76),Z7423,Z671⟩,⟨Z1471,Z5221,Z1471,Z1471⟩,⟨(R Z2344 u110 110),(R Z6174 u82 82),(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨Z3218,(R (R Z6909 u70 70) u82 82),Z3218,Z3218⟩⟩,⟨⟨Z917,(R (R Z4745 u72 72) u76 76),(R (R Z7562 u88 88) u110 110),Z917⟩,⟨(R Z1657 u88 88),(R Z5504 u124 124),(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R u49 Z2544 49),(R Z6372 u88 88),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3359,(R Z7029 u70 70),Z3359,Z3359⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3458,(R Z7052 u82 82),(R u65 Z22 65)⟩,⟨Z971,(R Z4772 u72 72),Z7654,Z971⟩,⟨(R Z1786 u36 36),(R (R Z5669 u36 36) u100 100),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u49 Z2610 49),Z6428,(R u49 Z2610 49),(R u49 Z2610 49)⟩⟩,⟨⟨Z249,Z3686,(R Z7193 u82 82),Z249⟩,⟨Z1130,(R (R Z4896 u72 72) u124 124),Z1130,Z1130⟩,⟨Z2105,(R Z5833 u124 124),Z2105,Z2105⟩,⟨(R u127 Z2846 127),Z6671,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R (R Z511 u76 76) u90 90),Z3864,(R Z7270 u82 82),(R (R Z511 u76 76) u90 90)⟩,⟨Z1355,Z5058,Z1355,Z1355⟩,⟨Z2219,(R Z6056 u70 70),Z2219,Z2219⟩,⟨(R u127 Z3062 127),(R Z6822 u104 104),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u15 Z727 15),Z4354,(R Z7506 u88 88),(R u15 Z727 15)⟩,⟨(R u22 Z1508 22),Z5289,(R u22 Z1508 22),(R u22 Z1508 22)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6215 u82 82),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3250 127),(R Z6945 u70 70),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3531,(R Z7093 u88 88),(R u1 Z45 1)⟩,⟨Z987,(R Z4809 u72 72),(R Z7713 u104 104),Z987⟩,⟨(R Z1894 u38 38),(R (R (R Z5715 u36 36) u100 100) u124 124),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R Z2668 u36 36),Z6496,(R Z2668 u36 36),(R Z2668 u36 36)⟩⟩,⟨⟨(R u79 Z346 79),Z3722,(R (R Z7212 u82 82) u88 88),(R u79 Z346 79)⟩,⟨(R u22 Z1185 22),(R Z4926 u76 76),(R u22 Z1185 22),(R u22 Z1185 22)⟩,⟨Z2136,Z5854,Z2136,Z2136⟩,⟨Z2884,(R (R Z6714 u70 70) u82 82),Z2884,Z2884⟩⟩,⟨⟨Z576,(R (R Z3976 u72 72) u76 76),(R (R Z7289 u82 82) u110 110),Z576⟩,⟨Z1394,(R (R Z5151 u36 36) u100 100),Z1394,Z1394⟩,⟨Z2252,(R Z6099 u70 70),Z2252,Z2252⟩,⟨(R u63 Z3127 63),Z6877,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u79 Z750 79),(R (R Z4570 u36 36) u100 100),(R (R Z7524 u88 88) u104 104),(R u79 Z750 79)⟩,⟨(R (R Z1547 u86 86) u90 90),Z5442,(R (R Z1547 u86 86) u90 90),(R (R Z1547 u86 86) u90 90)⟩,⟨(R (R Z2502 u104 104) u110 110),Z6256,(R (R Z2502 u104 104) u110 110),(R (R Z2502 u104 104) u110 110)⟩,⟨(R u63 Z3267 63),(R Z6974 u70 70),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3593,Z7118,(R u65 Z127 65)⟩,⟨(R u22 Z1025 22),(R Z4846 u72 72),(R Z7825 u104 104),(R u22 Z1025 22)⟩,⟨(R (R (R u102 (R Z1976 u70 70) 102) u104 104) u110 110),(R (R Z5769 u36 36) u100 100),(R (R (R u102 (R Z1976 u70 70) 102) u104 104) u110 110),(R (R (R u102 (R Z1976 u70 70) 102) u104 104) u110 110)⟩,⟨(R u49 Z2707 49),Z6552,(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R u1 Z411 1),Z3760,(R (R Z7231 u82 82) u104 104),(R u1 Z411 1)⟩,⟨Z1274,(R (R (R Z4981 u36 36) u76 76) u100 100),Z1274,Z1274⟩,⟨Z2152,Z5960,Z2152,Z2152⟩,⟨(R u113 Z2946 113),(R Z6748 u82 82),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u15 Z634 15),(R Z4036 u72 72),Z7340,(R u15 Z634 15)⟩,⟨Z1414,(R Z5185 u124 124),Z1414,Z1414⟩,⟨Z2295,Z6147,Z2295,Z2295⟩,⟨Z3189,(R Z6896 u70 70),Z3189,Z3189⟩⟩,⟨⟨(R u15 Z767 15),(R Z4722 u124 124),(R (R Z7549 u88 88) u104 104),(R u15 Z767 15)⟩,⟨Z1627,(R Z5486 u124 124),Z1627,Z1627⟩,⟨(R u113 Z2529 113),Z6328,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3318,(R Z6991 u70 70),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R (R (R Z192 u72 72) u76 76) u100 100),Z3639,(R Z7169 u110 110),(R (R (R Z192 u72 72) u76 76) u100 100)⟩,⟨(R u22 Z1085 22),(R (R (R (R Z4866 u36 36) u72 72) u100 100) u124 124),(R u22 Z1085 22),(R u22 Z1085 22)⟩,⟨(R Z2027 u104 104),(R (R Z5785 u36 36) u100 100),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u102 Z2782 102),Z6600,(R u102 Z2782 102),(R u102 Z2782 102)⟩⟩,⟨⟨Z455,Z3827,(R Z7247 u82 82),Z455⟩,⟨(R u26 Z1298 26),(R (R (R (R Z5019 u36 36) u76 76) u100 100) u124 124),(R u26 Z1298 26),(R u26 Z1298 26)⟩,⟨(R Z2183 u110 110),Z6019,(R Z2183 u110 110),(R Z2183 u110 110)⟩,⟨Z2997,Z6774,Z2997,Z2997⟩⟩,⟨⟨Z689,Z4142,Z7442,Z689⟩,⟨Z1481,Z5255,Z1481,Z1481⟩,⟨Z2351,(R (R Z6180 u82 82) u88 88),Z2351,Z2351⟩,⟨(R Z3226 u110 110),(R (R (R Z6913 u70 70) u82 82) u110 110),(R Z3226 u110 110),(R Z3226 u110 110)⟩⟩,⟨⟨Z940,(R (R (R Z4749 u72 72) u76 76) u124 124),(R Z7566 u88 88),Z940⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5508 u124 124),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2548 49),(R Z6380 u88 88),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3392,(R Z7036 u70 70),Z3392,Z3392⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3464,Z7071,(R u65 Z28 65)⟩,⟨Z975,(R Z4777 u72 72),(R Z7663 u110 110),Z975⟩,⟨Z1791,(R Z5691 u124 124),Z1791,Z1791⟩,⟨(R u113 Z2624 113),Z6443,(R u113 Z2624 113),(R u113 Z2624 113)⟩⟩,⟨⟨(R Z269 u38 38),Z3691,(R Z7200 u82 82),(R Z269 u38 38)⟩,⟨Z1153,(R Z4900 u72 72),Z1153,Z1153⟩,⟨Z2112,(R Z5837 u124 124),Z2112,Z2112⟩,⟨(R u127 Z2852 127),Z6679,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u15 Z518 15),Z3874,(R (R (R Z7274 u82 82) u104 104) u110 110),(R u15 Z518 15)⟩,⟨Z1369,Z5090,Z1369,Z1369⟩,⟨Z2229,(R Z6067 u70 70),Z2229,Z2229⟩,⟨Z3086,(R Z6832 u104 104),Z3086,Z3086⟩⟩,⟨⟨(R u15 Z735 15),Z4422,(R Z7510 u88 88),(R u15 Z735 15)⟩,⟨(R u26 Z1513 26),(R Z5305 u124 124),(R u26 Z1513 26),(R u26 Z1513 26)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6223 u82 82),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3254 127),(R (R Z6949 u70 70) u88 88),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩,⟨⟨⟨(R (R Z87 u70 70) u82 82),Z3543,Z7097,(R (R Z87 u70 70) u82 82)⟩,⟨Z991,(R Z4827 u72 72),(R (R Z7750 u104 104) u110 110),Z991⟩,⟨(R u102 Z1900 102),Z5729,(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R Z2673 u36 36),Z6516,(R Z2673 u36 36),(R Z2673 u36 36)⟩⟩,⟨⟨Z359,Z3727,(R Z7216 u82 82),Z359⟩,⟨(R u22 Z1194 22),(R Z4954 u76 76),(R u22 Z1194 22),(R u22 Z1194 22)⟩,⟨Z2140,(R Z5864 u124 124),Z2140,Z2140⟩,⟨(R Z2907 u88 88),(R Z6720 u70 70),(R Z2907 u88 88),(R Z2907 u88 88)⟩⟩,⟨⟨Z581,(R Z3984 u72 72),(R Z7293 u88 88),Z581⟩,⟨(R u26 Z1398 26),(R (R (R Z5155 u36 36) u100 100) u124 124),(R u26 Z1398 26),(R u26 Z1398 26)⟩,⟨Z2261,Z6108,Z2261,Z2261⟩,⟨(R u127 Z3151 127),Z6882,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u79 Z754 79),(R (R (R Z4582 u36 36) u100 100) u124 124),(R Z7528 u88 88),(R u79 Z754 79)⟩,⟨(R (R Z1551 u86 86) u90 90),(R (R Z5454 u36 36) u100 100),(R (R Z1551 u86 86) u90 90),(R (R Z1551 u86 86) u90 90)⟩,⟨(R u49 Z2510 49),Z6272,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u63 Z3271 63),(R (R Z6978 u70 70) u110 110),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩⟩,⟨⟨⟨Z139,Z3613,Z7131,Z139⟩,⟨(R Z1071 u86 86),(R Z4852 u72 72),(R Z7839 u110 110),(R Z1071 u86 86)⟩,⟨Z1981,(R (R Z5773 u36 36) u100 100),Z1981,Z1981⟩,⟨(R u113 Z2731 113),Z6567,(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨(R u1 Z424 1),Z3764,(R Z7235 u82 82),(R u1 Z424 1)⟩,⟨(R Z1283 u90 90),(R (R Z4989 u76 76) u124 124),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2156,(R Z5975 u88 88),Z2156,Z2156⟩,⟨(R u113 Z2955 113),(R Z6752 u82 82),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u79 Z647 79),(R Z4046 u72 72),(R Z7400 u88 88),(R u79 Z647 79)⟩,⟨(R (R (R Z1443 u76 76) u90 90) u124 124),Z5211,(R (R (R Z1443 u76 76) u90 90) u124 124),(R (R (R Z1443 u76 76) u90 90) u124 124)⟩,⟨Z2304,(R Z6155 u110 110),Z2304,Z2304⟩,⟨Z3200,(R (R Z6901 u70 70) u82 82),Z3200,Z3200⟩⟩,⟨⟨(R u79 Z794 79),(R (R Z4734 u72 72) u76 76),(R (R Z7553 u88 88) u110 110),(R u79 Z794 79)⟩,⟨Z1631,(R Z5492 u124 124),Z1631,Z1631⟩,⟨(R u113 Z2534 113),Z6344,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3324,(R Z7008 u70 70),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3645,(R Z7177 u82 82),(R u1 Z200 1)⟩,⟨(R u22 Z1089 22),(R Z4879 u72 72),(R u22 Z1089 22),(R u22 Z1089 22)⟩,⟨Z2039,Z5818,Z2039,Z2039⟩,⟨(R u102 Z2793 102),(R Z6615 u110 110),(R u102 Z2793 102),(R u102 Z2793 102)⟩⟩,⟨⟨Z472,Z3831,(R Z7256 u82 82),Z472⟩,⟨(R u26 Z1302 26),(R Z5032 u76 76),(R u26 Z1302 26),(R u26 Z1302 26)⟩,⟨(R Z2187 u110 110),Z6028,(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨(R (R Z3014 u90 90) u124 124),(R Z6793 u88 88),(R (R Z3014 u90 90) u124 124),(R (R Z3014 u90 90) u124 124)⟩⟩,⟨⟨Z693,Z4186,(R Z7491 u88 88),Z693⟩,⟨Z1494,Z5264,Z1494,Z1494⟩,⟨Z2358,(R Z6191 u82 82),Z2358,Z2358⟩,⟨(R u63 Z3233 63),(R (R Z6918 u70 70) u88 88),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨Z950,(R Z4755 u72 72),(R Z7584 u110 110),Z950⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5609 u36 36) u100 100),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2568 113),(R (R Z6388 u88 88) u110 110),(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3403,(R Z7040 u82 82),Z3403,Z3403⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3434,(R Z7045 u82 82),(R u1 Z8 1)⟩,⟨Z961,(R Z4761 u72 72),Z7626,Z961⟩,⟨(R Z1736 u36 36),(R Z5645 u124 124),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u113 Z2575 113),(R Z6395 u88 88),(R u113 Z2575 113),(R u113 Z2575 113)⟩⟩,⟨⟨(R u1 Z213 1),Z3663,(R Z7185 u82 82),(R u1 Z213 1)⟩,⟨(R u22 Z1094 22),(R Z4886 u72 72),(R u22 Z1094 22),(R u22 Z1094 22)⟩,⟨(R (R Z2053 u36 36) u38 38),Z5824,(R (R Z2053 u36 36) u38 38),(R (R Z2053 u36 36) u38 38)⟩,⟨(R u63 Z2815 63),(R Z6636 u104 104),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨Z492,Z3848,(R (R Z7261 u82 82) u110 110),Z492⟩,⟨(R u26 Z1307 26),(R Z5047 u76 76),(R u26 Z1307 26),(R u26 Z1307 26)⟩,⟨Z2193,(R Z6042 u70 70),Z2193,Z2193⟩,⟨(R u63 Z3024 63),(R Z6801 u88 88),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z709,(R Z4246 u124 124),(R Z7499 u88 88),Z709⟩,⟨Z1500,(R (R Z5271 u36 36) u100 100),Z1500,Z1500⟩,⟨(R Z2369 u38 38),(R Z6199 u82 82),(R Z2369 u38 38),(R Z2369 u38 38)⟩,⟨(R u63 Z3241 63),(R (R Z6932 u70 70) u88 88),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3505,(R Z7086 u88 88),(R u1 Z38 1)⟩,⟨Z980,(R Z4783 u72 72),(R Z7672 u104 104),Z980⟩,⟨(R Z1814 u100 100),(R Z5705 u124 124),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u113 Z2636 113),Z6460,(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨(R u15 Z318 15),Z3699,(R (R Z7205 u82 82) u88 88),(R u15 Z318 15)⟩,⟨Z1174,(R Z4910 u76 76),Z1174,Z1174⟩,⟨Z2121,Z5846,Z2121,Z2121⟩,⟨Z2871,(R Z6695 u110 110),Z2871,Z2871⟩⟩,⟨⟨(R u79 Z551 79),Z3880,(R Z7281 u82 82),(R u79 Z551 79)⟩,⟨Z1382,Z5099,Z1382,Z1382⟩,⟨Z2240,(R Z6080 u70 70),Z2240,Z2240⟩,⟨Z3094,(R (R Z6865 u104 104) u110 110),Z3094,Z3094⟩⟩,⟨⟨(R u79 Z743 79),Z4470,(R (R Z7515 u88 88) u104 104),(R u79 Z743 79)⟩,⟨(R u26 (R u22 Z1518 22) 26),(R (R Z5433 u36 36) u100 100),(R u26 (R u22 Z1518 22) 26),(R u26 (R u22 Z1518 22) 26)⟩,⟨Z2467,(R Z6232 u82 82),Z2467,Z2467⟩,⟨(R u127 Z3260 127),(R (R Z6957 u70 70) u88 88),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3572,Z7107,(R u1 Z92 1)⟩,⟨(R (R Z1017 u82 82) u88 88),(R Z4835 u72 72),Z7762,(R (R Z1017 u82 82) u88 88)⟩,⟨Z1923,(R (R Z5762 u36 36) u100 100),Z1923,Z1923⟩,⟨(R Z2696 u100 100),Z6535,(R Z2696 u100 100),(R Z2696 u100 100)⟩⟩,⟨⟨Z368,Z3743,(R (R Z7223 u82 82) u110 110),Z368⟩,⟨Z1199,(R Z4960 u76 76),Z1199,Z1199⟩,⟨Z2145,Z5890,Z2145,Z2145⟩,⟨Z2912,(R Z6731 u82 82),Z2912,Z2912⟩⟩,⟨⟨Z590,(R Z4002 u72 72),(R Z7315 u88 88),Z590⟩,⟨(R u26 Z1406 26),Z5173,(R u26 Z1406 26),(R u26 Z1406 26)⟩,⟨Z2269,Z6128,Z2269,Z2269⟩,⟨(R u127 Z3163 127),(R Z6888 u70 70),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u15 Z760 15),(R Z4665 u124 124),(R Z7537 u88 88),(R u15 Z760 15)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z5469 u36 36) u100 100),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2517 49),Z6292,(R u49 Z2517 49),(R u49 Z2517 49)⟩,⟨(R u127 Z3293 127),(R Z6983 u70 70),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3618,(R Z7152 u104 104),(R Z164 u36 36)⟩,⟨(R u22 Z1078 22),(R (R Z4857 u72 72) u124 124),(R u22 Z1078 22),(R u22 Z1078 22)⟩,⟨Z2002,(R (R Z5778 u36 36) u100 100),Z2002,Z2002⟩,⟨(R u113 Z2743 113),Z6580,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u65 Z440 65),Z3794,(R Z7240 u82 82),(R u65 Z440 65)⟩,⟨(R u26 Z1291 26),(R (R Z5010 u76 76) u124 124),(R u26 Z1291 26),(R u26 Z1291 26)⟩,⟨Z2170,Z5996,Z2170,Z2170⟩,⟨Z2966,(R (R Z6760 u82 82) u110 110),Z2966,Z2966⟩⟩,⟨⟨(R u79 Z659 79),(R Z4110 u76 76),(R Z7409 u88 88),(R u79 Z659 79)⟩,⟨Z1468,Z5218,Z1468,Z1468⟩,⟨Z2340,Z6167,Z2340,Z2340⟩,⟨Z3212,(R (R Z6906 u70 70) u82 82),Z3212,Z3212⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R (R (R (R Z4741 u36 36) u72 72) u76 76) u100 100),(R Z7559 u88 88),(R u113 (R u65 Z856 65) 113)⟩,⟨(R Z1654 u88 88),Z5500,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨Z2541,(R Z6367 u88 88),Z2541,Z2541⟩,⟨Z3351,(R (R Z7021 u70 70) u104 104),Z3351,Z3351⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3452,(R (R Z7049 u82 82) u110 110),(R u65 Z19 65)⟩,⟨Z967,(R (R Z4766 u72 72) u124 124),Z7642,Z967⟩,⟨(R u102 Z1757 102),(R (R Z5664 u36 36) u100 100),(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨(R u49 Z2596 49),Z6411,(R u49 Z2596 49),(R u49 Z2596 49)⟩⟩,⟨⟨(R u65 Z238 65),Z3670,(R Z7189 u82 82),(R u65 Z238 65)⟩,⟨(R u22 Z1101 22),(R (R Z4892 u72 72) u124 124),(R u22 Z1101 22),(R u22 Z1101 22)⟩,⟨Z2083,Z5828,Z2083,Z2083⟩,⟨(R u127 Z2837 127),(R Z6660 u110 110),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R (R Z508 u76 76) u90 90),Z3860,(R Z7266 u82 82),(R (R Z508 u76 76) u90 90)⟩,⟨(R u26 Z1314 26),(R (R Z5052 u76 76) u124 124),(R u26 Z1314 26),(R u26 Z1314 26)⟩,⟨Z2214,(R (R Z6047 u70 70) u88 88),Z2214,Z2214⟩,⟨(R u127 Z3056 127),(R Z6805 u88 88),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R (R Z722 u70 70) u110 110),(R (R Z4330 u36 36) u100 100),(R Z7503 u88 88),(R (R Z722 u70 70) u110 110)⟩,⟨(R u26 (R u22 Z1505 22) 26),(R (R (R Z5275 u36 36) u100 100) u124 124),(R u26 (R u22 Z1505 22) 26),(R u26 (R u22 Z1505 22) 26)⟩,⟨Z2401,(R (R Z6207 u82 82) u104 104),Z2401,Z2401⟩,⟨(R u63 Z3247 63),(R Z6941 u70 70),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3514,(R Z7090 u88 88),(R u1 Z42 1)⟩,⟨Z984,(R (R (R Z4803 u36 36) u72 72) u100 100),Z7687,Z984⟩,⟨Z1885,(R (R Z5712 u36 36) u100 100),Z1885,Z1885⟩,⟨Z2656,Z6489,Z2656,Z2656⟩⟩,⟨⟨(R u79 Z341 79),Z3710,(R (R Z7209 u82 82) u88 88),(R u79 Z341 79)⟩,⟨(R Z1180 u88 88),(R Z4918 u76 76),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2133,(R Z5850 u124 124),Z2133,Z2133⟩,⟨Z2878,Z6707,Z2878,Z2878⟩⟩,⟨⟨(R Z562 u76 76),Z3885,(R Z7286 u82 82),(R Z562 u76 76)⟩,⟨Z1390,(R (R Z5138 u36 36) u100 100),Z1390,Z1390⟩,⟨Z2246,(R Z6091 u70 70),Z2246,Z2246⟩,⟨Z3124,Z6873,Z3124,Z3124⟩⟩,⟨⟨(R u79 Z747 79),Z4510,(R Z7519 u88 88),(R u79 Z747 79)⟩,⟨Z1530,Z5439,Z1530,Z1530⟩,⟨Z2478,Z6246,Z2478,Z2478⟩,⟨Z3264,(R Z6971 u70 70),Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3579,Z7112,(R u65 Z117 65)⟩,⟨(R Z1021 u88 88),(R Z4842 u72 72),(R Z7822 u104 104),(R Z1021 u88 88)⟩,⟨(R (R u102 (R Z1973 u70 70) 102) u104 104),(R (R (R Z5766 u36 36) u100 100) u124 124),(R (R u102 (R Z1973 u70 70) 102) u104 104),(R (R u102 (R Z1973 u70 70) 102) u104 104)⟩,⟨Z2700,Z6547,Z2700,Z2700⟩⟩,⟨⟨Z377,Z3756,(R Z7227 u82 82),Z377⟩,⟨Z1235,(R (R Z4964 u76 76) u124 124),Z1235,Z1235⟩,⟨Z2149,(R Z5955 u70 70),Z2149,Z2149⟩,⟨(R u49 Z2932 49),Z6742,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u15 Z622 15),(R (R (R Z4010 u36 36) u72 72) u100 100),Z7332,(R u15 Z622 15)⟩,⟨(R u26 Z1410 26),Z5177,(R u26 Z1410 26),(R u26 Z1410 26)⟩,⟨(R (R (R Z2292 u76 76) u100 100) u124 124),Z6139,(R (R (R Z2292 u76 76) u100 100) u124 124),(R (R (R Z2292 u76 76) u100 100) u124 124)⟩,⟨Z3175,(R Z6893 u70 70),Z3175,Z3175⟩⟩,⟨⟨(R u15 Z764 15),(R Z4714 u124 124),(R (R Z7546 u88 88) u104 104),(R u15 Z764 15)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5481,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2526 113),Z6312,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u127 Z3300 127),(R (R Z6988 u70 70) u110 110),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩⟩,⟨⟨⟨(R (R (R Z189 u72 72) u76 76) u100 100),Z3633,(R Z7159 u110 110),(R (R (R Z189 u72 72) u76 76) u100 100)⟩,⟨(R u22 Z1082 22),(R (R (R Z4863 u36 36) u72 72) u100 100),(R u22 Z1082 22),(R u22 Z1082 22)⟩,⟨Z2022,(R (R Z5782 u36 36) u100 100),Z2022,Z2022⟩,⟨(R u22 Z2768 22),Z6595,(R u22 Z2768 22),(R u22 Z2768 22)⟩⟩,⟨⟨(R u65 Z449 65),Z3811,(R (R Z7244 u82 82) u110 110),(R u65 Z449 65)⟩,⟨(R u26 Z1295 26),(R (R (R Z5016 u36 36) u76 76) u100 100),(R u26 Z1295 26),(R u26 Z1295 26)⟩,⟨Z2177,Z6012,Z2177,Z2177⟩,⟨(R u26 Z2981 26),(R Z6765 u88 88),(R u26 Z2981 26),(R u26 Z2981 26)⟩⟩,⟨⟨Z680,Z4130,(R Z7437 u104 104),Z680⟩,⟨Z1478,Z5236,Z1478,Z1478⟩,⟨(R Z2345 u110 110),(R Z6176 u82 82),(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨Z3221,(R (R (R Z6910 u70 70) u82 82) u104 104),Z3221,Z3221⟩⟩,⟨⟨Z922,(R (R Z4746 u72 72) u76 76),(R (R Z7563 u88 88) u110 110),Z922⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5505,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2545 49),(R (R Z6373 u88 88) u104 104),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3372,(R Z7030 u70 70),Z3372,Z3372⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3460,(R Z7054 u88 88),(R u65 Z24 65)⟩,⟨Z972,(R Z4773 u72 72),(R Z7660 u104 104),Z972⟩,⟨(R Z1787 u36 36),(R (R (R Z5670 u36 36) u100 100) u124 124),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u113 Z2621 113),Z6432,(R u113 Z2621 113),(R u113 Z2621 113)⟩⟩,⟨⟨(R u22 Z250 22),Z3688,(R (R Z7195 u82 82) u104 104),(R u22 Z250 22)⟩,⟨Z1135,(R Z4897 u72 72),Z1135,Z1135⟩,⟨Z2107,Z5834,Z2107,Z2107⟩,⟨(R u127 Z2847 127),Z6672,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨Z512,Z3866,(R Z7271 u82 82),Z512⟩,⟨Z1363,(R (R Z5063 u36 36) u100 100),Z1363,Z1363⟩,⟨Z2223,(R Z6060 u70 70),Z2223,Z2223⟩,⟨(R u127 Z3063 127),(R Z6825 u110 110),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u15 Z730 15),Z4356,(R Z7507 u88 88),(R u15 Z730 15)⟩,⟨(R u22 Z1509 22),(R Z5296 u124 124),(R u22 Z1509 22),(R u22 Z1509 22)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6216 u82 82),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3251 127),(R (R Z6946 u70 70) u88 88),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3536,(R Z7094 u88 88),(R u65 Z63 65)⟩,⟨Z988,(R Z4810 u72 72),(R Z7717 u104 104),Z988⟩,⟨(R Z1896 u38 38),(R (R Z5716 u36 36) u100 100),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R Z2670 u36 36),Z6500,(R Z2670 u36 36),(R Z2670 u36 36)⟩⟩,⟨⟨(R Z349 u72 72),Z3724,(R (R Z7213 u82 82) u88 88),(R Z349 u72 72)⟩,⟨(R u22 Z1186 22),(R (R (R Z4927 u36 36) u76 76) u100 100),(R u22 Z1186 22),(R u22 Z1186 22)⟩,⟨Z2137,(R Z5855 u124 124),Z2137,Z2137⟩,⟨Z2886,(R Z6716 u70 70),Z2886,Z2886⟩⟩,⟨⟨Z578,(R Z3978 u72 72),(R Z7290 u82 82),Z578⟩,⟨(R u26 Z1395 26),(R (R Z5152 u36 36) u100 100),(R u26 Z1395 26),(R u26 Z1395 26)⟩,⟨Z2254,(R Z6100 u70 70),Z2254,Z2254⟩,⟨(R u63 Z3128 63),(R Z6878 u110 110),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u79 Z751 79),(R (R Z4574 u36 36) u100 100),(R Z7525 u88 88),(R u79 Z751 79)⟩,⟨(R (R Z1548 u86 86) u90 90),Z5450,(R (R Z1548 u86 86) u90 90),(R (R Z1548 u86 86) u90 90)⟩,⟨(R (R Z2504 u104 104) u110 110),Z6260,(R (R Z2504 u104 104) u110 110),(R (R Z2504 u104 104) u110 110)⟩,⟨(R u63 Z3268 63),(R (R Z6975 u70 70) u104 104),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3594,(R Z7121 u104 104),(R u65 Z128 65)⟩,⟨Z1063,(R (R Z4847 u72 72) u124 124),(R (R Z7829 u104 104) u110 110),Z1063⟩,⟨Z1977,(R (R Z5770 u36 36) u100 100),Z1977,Z1977⟩,⟨(R u49 Z2717 49),(R Z6555 u110 110),(R u49 Z2717 49),(R u49 Z2717 49)⟩⟩,⟨⟨(R u1 Z414 1),Z3761,(R Z7232 u82 82),(R u1 Z414 1)⟩,⟨Z1277,(R Z4983 u76 76),Z1277,Z1277⟩,⟨Z2153,(R Z5963 u82 82),Z2153,Z2153⟩,⟨(R u113 Z2947 113),(R Z6749 u82 82),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨Z643,(R Z4038 u72 72),Z7389,Z643⟩,⟨Z1425,Z5186,Z1425,Z1425⟩,⟨Z2300,Z6148,Z2300,Z2300⟩,⟨Z3194,(R (R Z6897 u70 70) u110 110),Z3194,Z3194⟩⟩,⟨⟨(R u15 Z768 15),Z4726,(R (R Z7550 u88 88) u104 104),(R u15 Z768 15)⟩,⟨Z1628,Z5487,Z1628,Z1628⟩,⟨(R u113 Z2530 113),(R Z6336 u110 110),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3319,(R (R Z6997 u70 70) u110 110),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R (R (R Z193 u72 72) u76 76) u100 100),Z3641,Z7171,(R (R (R Z193 u72 72) u76 76) u100 100)⟩,⟨(R u22 Z1086 22),(R (R (R Z4867 u36 36) u72 72) u100 100),(R u22 Z1086 22),(R u22 Z1086 22)⟩,⟨(R Z2028 u104 104),(R (R (R Z5786 u36 36) u100 100) u124 124),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u102 Z2787 102),Z6607,(R u102 Z2787 102),(R u102 Z2787 102)⟩⟩,⟨⟨Z459,Z3828,(R (R Z7250 u82 82) u104 104),Z459⟩,⟨(R u26 Z1299 26),(R (R (R Z5020 u36 36) u76 76) u100 100),(R u26 Z1299 26),(R u26 Z1299 26)⟩,⟨(R Z2184 u110 110),Z6023,(R Z2184 u110 110),(R Z2184 u110 110)⟩,⟨Z3008,Z6776,Z3008,Z3008⟩⟩,⟨⟨Z690,Z4146,Z7443,Z690⟩,⟨Z1482,(R Z5256 u124 124),Z1482,Z1482⟩,⟨Z2352,(R Z6184 u82 82),Z2352,Z2352⟩,⟨(R Z3227 u110 110),(R (R Z6914 u70 70) u82 82),(R Z3227 u110 110),(R Z3227 u110 110)⟩⟩,⟨⟨Z941,(R (R Z4750 u72 72) u76 76),Z7567,Z941⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5598 u36 36) u100 100),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2549 49),(R Z6383 u88 88),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3395,(R Z7037 u82 82),Z3395,Z3395⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3465,(R Z7082 u88 88),(R u65 Z31 65)⟩,⟨Z976,(R Z4779 u72 72),Z7666,Z976⟩,⟨Z1808,Z5693,Z1808,Z1808⟩,⟨(R u113 Z2632 113),Z6444,(R u113 Z2632 113),(R u113 Z2632 113)⟩⟩,⟨⟨Z300,Z3692,(R Z7201 u82 82),Z300⟩,⟨Z1154,(R (R Z4901 u72 72) u124 124),Z1154,Z1154⟩,⟨Z2113,Z5838,Z2113,Z2113⟩,⟨Z2855,Z6683,Z2855,Z2855⟩⟩,⟨⟨(R u15 Z519 15),Z3875,(R (R Z7275 u82 82) u104 104),(R u15 Z519 15)⟩,⟨Z1370,Z5094,Z1370,Z1370⟩,⟨Z2235,(R Z6068 u70 70),Z2235,Z2235⟩,⟨Z3087,Z6836,Z3087,Z3087⟩⟩,⟨⟨(R u15 Z737 15),Z4458,(R Z7511 u88 88),(R u15 Z737 15)⟩,⟨(R u22 Z1514 22),Z5307,(R u22 Z1514 22),(R u22 Z1514 22)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6224 u82 82),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3255 127),(R (R (R Z6952 u70 70) u88 88) u104 104),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩⟩,⟨⟨⟨Z88,Z3551,Z7098,Z88⟩,⟨Z1004,(R (R (R Z4828 u36 36) u72 72) u100 100),Z7754,Z1004⟩,⟨(R u102 Z1901 102),Z5738,(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨Z2680,(R Z6520 u110 110),Z2680,Z2680⟩⟩,⟨⟨Z360,Z3729,(R Z7217 u82 82),Z360⟩,⟨(R u22 Z1195 22),(R Z4955 u76 76),(R u22 Z1195 22),(R u22 Z1195 22)⟩,⟨Z2141,Z5865,Z2141,Z2141⟩,⟨(R (R Z2908 u88 88) u104 104),(R Z6721 u70 70),(R (R Z2908 u88 88) u104 104),(R (R Z2908 u88 88) u104 104)⟩⟩,⟨⟨Z585,(R Z3990 u72 72),(R Z7308 u88 88),Z585⟩,⟨Z1400,(R (R Z5156 u36 36) u100 100),Z1400,Z1400⟩,⟨(R Z2263 u36 36),Z6111,(R Z2263 u36 36),(R Z2263 u36 36)⟩,⟨(R u127 Z3152 127),(R (R Z6884 u70 70) u82 82),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u79 Z755 79),(R (R Z4585 u36 36) u100 100),(R Z7529 u88 88),(R u79 Z755 79)⟩,⟨(R (R Z1552 u86 86) u90 90),Z5461,(R (R Z1552 u86 86) u90 90),(R (R Z1552 u86 86) u90 90)⟩,⟨(R u49 Z2511 49),Z6276,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u63 Z3272 63),(R Z6979 u70 70),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩⟩,⟨⟨⟨Z141,Z3614,Z7132,Z141⟩,⟨(R Z1072 u86 86),(R Z4853 u72 72),(R Z7845 u110 110),(R Z1072 u86 86)⟩,⟨Z1984,(R (R Z5774 u36 36) u100 100),Z1984,Z1984⟩,⟨(R u113 Z2732 113),Z6568,(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨(R u1 Z426 1),Z3765,(R Z7236 u82 82),(R u1 Z426 1)⟩,⟨(R Z1285 u90 90),(R (R (R Z4992 u36 36) u76 76) u100 100),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2162,(R Z5976 u88 88),Z2162,Z2162⟩,⟨(R u113 Z2956 113),(R Z6753 u82 82),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u79 Z648 79),(R Z4048 u72 72),(R Z7401 u88 88),(R u79 Z648 79)⟩,⟨(R (R (R Z1444 u76 76) u90 90) u124 124),(R (R Z5212 u36 36) u100 100),(R (R (R Z1444 u76 76) u90 90) u124 124),(R (R (R Z1444 u76 76) u90 90) u124 124)⟩,⟨Z2314,(R Z6156 u110 110),Z2314,Z2314⟩,⟨Z3201,(R (R Z6902 u70 70) u82 82),Z3201,Z3201⟩⟩,⟨⟨(R (R Z810 u72 72) u76 76),(R (R Z4736 u72 72) u76 76),(R Z7555 u88 88),(R (R Z810 u72 72) u76 76)⟩,⟨Z1644,Z5493,Z1644,Z1644⟩,⟨(R u113 Z2536 113),(R Z6352 u88 88),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3325,(R Z7015 u70 70),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3647,(R Z7179 u82 82),(R u1 Z201 1)⟩,⟨(R u22 Z1090 22),(R (R Z4881 u72 72) u124 124),(R u22 Z1090 22),(R u22 Z1090 22)⟩,⟨Z2040,Z5819,Z2040,Z2040⟩,⟨(R u102 Z2796 102),Z6619,(R u102 Z2796 102),(R u102 Z2796 102)⟩⟩,⟨⟨(R u26 Z473 26),Z3832,(R Z7257 u82 82),(R u26 Z473 26)⟩,⟨(R u26 Z1303 26),(R Z5033 u76 76),(R u26 Z1303 26),(R u26 Z1303 26)⟩,⟨(R Z2188 u110 110),(R Z6031 u70 70),(R Z2188 u110 110),(R Z2188 u110 110)⟩,⟨(R (R Z3015 u90 90) u124 124),(R Z6794 u88 88),(R (R Z3015 u90 90) u124 124),(R (R Z3015 u90 90) u124 124)⟩⟩,⟨⟨Z694,Z4194,(R (R Z7494 u88 88) u104 104),Z694⟩,⟨Z1495,Z5265,Z1495,Z1495⟩,⟨Z2360,(R Z6192 u82 82),Z2360,Z2360⟩,⟨(R u63 Z3235 63),(R Z6920 u70 70),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨Z951,(R Z4756 u72 72),Z7587,Z951⟩,⟨Z1712,(R (R Z5613 u36 36) u100 100),Z1712,Z1712⟩,⟨(R u113 Z2569 113),(R Z6391 u88 88),(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3412,(R Z7041 u82 82),Z3412,Z3412⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31636 ok31636)
