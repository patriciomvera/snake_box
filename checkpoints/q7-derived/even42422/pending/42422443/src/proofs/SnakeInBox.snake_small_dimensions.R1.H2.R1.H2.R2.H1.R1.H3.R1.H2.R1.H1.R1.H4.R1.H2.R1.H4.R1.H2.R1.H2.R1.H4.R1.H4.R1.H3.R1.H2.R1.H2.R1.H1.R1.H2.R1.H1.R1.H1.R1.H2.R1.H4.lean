import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1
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
private def s19596 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 981897974504865816) (lf 90117) (lf 90117)) (node (lf 26940786663433) (lf 122608834625572) (lf 26940786663433) (lf 26940786663433)) (node (lf 134704470204565) (lf 891816085010481164) (lf 134704470204565) (lf 134704470204565)) (lf 3342663)) (node (node (lf 1138699) (lf 864786790262095916) (lf 1138699) (lf 1138699)) (node (lf 837769598262853778) (lf 105015709139000) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 1827031) (lf 8117477200926966628372) (lf 1827031) (lf 1827031)) (lf 3506559)) (node (node (lf 10182981044251920580612) (lf 13825212494) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 12886450332) (lf 828737101985054728) (lf 12886450332) (lf 12886450332)) (node (lf 16645005554) (lf 7453313359374526644262) (lf 16645005554) (lf 16645005554)) (lf 981891932828155950)) (node (node (lf 270359) (lf 1004423672310235144) (lf 270359) (lf 270359)) (node (lf 1810635) (lf 7748542312855034740744) (lf 1810635) (lf 1810635)) (node (lf 3318163) (lf 118759604486200) (lf 3318163) (lf 3318163)) (lf 92368640737296))) (node (node (node (lf 1335443) (lf 1116978477548273692) (lf 1335443) (lf 1335443)) (node (lf 32438747488267) (lf 1004410480183771174) (lf 32438747488267) (lf 32438747488267)) (node (lf 9076798002144061571222) (lf 828743699055018004) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3424599)) (node (node (lf 5301739535) (lf 1116992771199516716) (lf 5301739535) (lf 5301739535)) (node (lf 1515577) (lf 1004418178778546244) (lf 1515577) (lf 1515577)) (node (lf 1990851) (lf 118758396182564) (lf 1990851) (lf 1990851)) (lf 1597464)) (node (node (lf 14429642899) (lf 8043645207327418089526) (lf 14429642899) (lf 14429642899)) (node (lf 869299194305118368) (lf 7748299118475156291592) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 66528440393785) (lf 118759201587248) (lf 66528440393785) (lf 66528440393785)) (lf 16644333688)) (node (node (lf 1826967) (lf 108864469516300) (lf 1826967) (lf 1826967)) (node (lf 53331750412305) (lf 846758097832804364) (lf 53331750412305) (lf 53331750412305)) (node (lf 3424537) (lf 972892981386952772) (lf 3424537) (lf 3424537)) (lf 783705506442493968))) (node (node (node (lf 13221666949) (lf 819747494782402600) (lf 13221666949) (lf 13221666949)) (node (lf 26941055082509) (lf 101159298072624) (lf 26941055082509) (lf 26941055082509)) (node (lf 121510733439179) (lf 801722100888240148) (lf 121510733439179) (lf 121510733439179)) (lf 3514795)) (node (node (lf 26939175837705) (lf 136347495694380) (lf 26939175837705) (lf 26939175837705)) (node (lf 136352328261814) (lf 1004418179181199434) (lf 136352328261814) (lf 136352328261814)) (node (lf 2039977) (lf 120952453464100) (lf 2039977) (lf 2039977)) (lf 107212853706780)) (node (node (lf 6107389979) (lf 14497079391) (lf 6107389979) (lf 6107389979)) (node (lf 1630279) (lf 6789149491433807593480) (lf 1630279) (lf 1630279)) (node (lf 8389615707) (lf 945863679390810160) (lf 8389615707) (lf 8389615707)) (lf 927847087293972544)) (node (node (lf 303139) (lf 1004393986301149204) (lf 303139) (lf 303139)) (node (lf 8929188018558074372242) (lf 14495809548) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 3211559) (lf 9002956974950468698186) (lf 3211559) (lf 3211559)) (lf 1116971880478933008))) (node (node (node (lf 13356032135) (lf 119858042454056) (lf 13356032135) (lf 13356032135)) (node (lf 26941189365777) (lf 134153237332016) (lf 26941189365777) (lf 26941189365777)) (node (lf 53332555767837) (lf 846758099175309332) (lf 53332555767837) (lf 53332555767837)) (lf 3449251)) (node (node (lf 1543675923) (lf 136351656640566) (lf 1543675923) (lf 1543675923)) (node (lf 1548349) (lf 134155384815696) (lf 1548349) (lf 1548349)) (node (lf 16443662547) (lf 118759872757796) (lf 16443662547) (lf 16443662547)) (lf 107214866432044)) (node (node (lf 33537050976269) (lf 1004410478170505224) (lf 33537050976269) (lf 33537050976269)) (node (lf 5436383241) (lf 945830694041813000) (lf 5436383241) (lf 5436383241)) (node (lf 115457138689183988937637950) (lf 7748515314347014651954) (lf 115457138689183988937637950) (lf 115457138689183988937637950)) (lf 117660831416406)) (node (node (lf 30239724199943) (lf 122610043224084) (lf 30239724199943) (lf 30239724199943)) (node (lf 134704738771155) (lf 111055640854540) (lf 134704738771155) (lf 134704738771155)) (lf 3424567) (lf 136347495268376)))) (node (node (node (node (lf 77978150488493595035746308) (lf 8322285592) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 31338833158153) (lf 14965932068) (lf 31338833158153) (lf 31338833158153)) (node (lf 9003002017000365523092) (lf 118760409694220) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3162443)) (node (node (lf 5033517067) (lf 12214255660) (lf 5033517067) (lf 5033517067)) (node (lf 8929061901273685835922) (lf 122610043519032) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 12987084341976450695200) (lf 990873288056635412) (lf 12987084341976450695200) (lf 12987084341976450695200)) (lf 13087408144)) (node (node (lf 117108525670533) (lf 136353669906516) (lf 117108525670533) (lf 117108525670533)) (node (lf 516151) (lf 909801896485683208) (lf 516151) (lf 516151)) (node (lf 8121147479) (lf 118758396526630) (lf 8121147479) (lf 8121147479)) (lf 13087719478)) (node (node (lf 86441664369572614215221262) (lf 122605478772748) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 44535523139655) (lf 990866690986868744) (lf 44535523139655) (lf 44535523139655)) (node (lf 3293449) (lf 9002902924058358759484) (lf 3293449) (lf 3293449)) (lf 7895963147455695224848))) (node (node (node (lf 872488965) (lf 105563585773596) (lf 872488965) (lf 872488965)) (node (lf 102816082649227) (lf 1004418176765280294) (lf 102816082649227) (lf 102816082649227)) (node (lf 136354006221012) (lf 81369229459476) (lf 136354006221012) (lf 136354006221012)) (lf 3391835)) (node (node (lf 9731956871) (lf 105559559241772) (lf 9731956871) (lf 9731956871)) (node (lf 31339772715033) (lf 1098986074036666436) (lf 31339772715033) (lf 31339772715033)) (node (lf 7852564549) (lf 882798990016725028) (lf 7852564549) (lf 7852564549)) (lf 105564055535640)) (node (node (lf 963870385950048390) (lf 927841585239539766) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 565315) (lf 74770012209160) (lf 565315) (lf 565315)) (node (lf 1693419988264583224) (lf 909828284765110320) (lf 1693419988264583224) (lf 1693419988264583224)) (lf 864791194952532022)) (node (node (lf 2214830105) (lf 115461539381260) (lf 2214830105) (lf 2214830105)) (node (lf 102158438020456222141603906) (lf 945837291111350284) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 3522845) (lf 9003002007648207601732) (lf 3522845) (lf 3522845)) (lf 116557896908816))) (node (node (node (lf 4764803079) (lf 92365419544616) (lf 4764803079) (lf 4764803079)) (node (lf 26941189349415) (lf 122608700391472) (lf 26941189349415) (lf 26941189349415)) (node (lf 8191345281055680184474) (lf 891794094777827348) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 3309923)) (node (node (lf 44533509398541) (lf 116559910174766) (lf 44533509398541) (lf 44533509398541)) (node (lf 1531963) (lf 1098989367538040895) (lf 1531963) (lf 1531963)) (node (lf 7181262891) (lf 846777889042399268) (lf 7181262891) (lf 7181262891)) (lf 13087604776)) (node (node (lf 14698127515) (lf 1004384089891045384) (lf 14698127515) (lf 14698127515)) (node (lf 5839052807) (lf 6567806576947399835656) (lf 5839052807) (lf 5839052807)) (node (lf 16846315707) (lf 118760543928368) (lf 16846315707) (lf 16846315707)) (lf 954876383787122766)) (node (node (lf 1368227) (lf 1004403881905946644) (lf 1368227) (lf 1368227)) (node (lf 51132995625029) (lf 846767993437601804) (lf 51132995625029) (lf 51132995625029)) (node (lf 3326247) (lf 118761349333072) (lf 3326247) (lf 3326247)) (lf 981870486713761816))) (node (node (node (lf 1677860873) (lf 9150404808059149271080) (lf 1677860873) (lf 1677860873)) (node (lf 35737416605737) (lf 1004411580500721714) (lf 35737416605737) (lf 35737416605737)) (node (lf 12839492372788973043740) (lf 7748515297854340235284) (lf 12839492372788973043740) (lf 12839492372788973043740)) (lf 3187075)) (node (node (lf 5570224147) (lf 136351925076026) (lf 5570224147) (lf 5570224147)) (node (lf 68723570860077) (lf 1098993770618060882) (lf 68723570860077) (lf 68723570860077)) (node (lf 16846315731) (lf 14496170020) (lf 16846315731) (lf 16846315731)) (lf 116561319460908)) (node (node (lf 85837127663781805736280084) (lf 1004413776705437704) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 180325276221448) (lf 801715505831755784) (lf 180325276221448) (lf 180325276221448)) (node (lf 2023615) (lf 882806687403638840) (lf 2023615) (lf 2023615)) (lf 13087244384)) (node (node (lf 100617059377319) (lf 105014500835364) (lf 100617059377319) (lf 100617059377319)) (node (lf 134704470319301) (lf 120952453464076) (lf 134704470319301) (lf 134704470319301)) (lf 3350935) (lf 1116988373152940056)))) (node (node (node (node (lf 1335429) (lf 7084306414808068325404) (lf 1335429) (lf 1335429)) (node (lf 101716168335497) (lf 14967046180) (lf 101716168335497) (lf 101716168335497)) (node (lf 119311441748167) (lf 120952453726220) (lf 119311441748167) (lf 119311441748167)) (lf 3342667)) (node (node (lf 909820593553129611) (lf 14362001452) (lf 909820593553129611) (lf 909820593553129611)) (node (lf 93696104730989123407757334) (lf 118760075132988) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 876645) (lf 9002956945263654748180) (lf 876645) (lf 876645)) (lf 963877532305375248)) (node (node (lf 954848892909928580) (lf 14630518874) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 1564855) (lf 990866690986311688) (lf 1564855) (lf 1564855)) (node (lf 16712130791) (lf 93463857463338) (lf 16712130791) (lf 16712130791)) (lf 13087801408)) (node (node (lf 1564833) (lf 105014769303564) (lf 1564833) (lf 1564833)) (node (lf 100949364644900102929432590) (lf 1098997065461956616) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 3326221) (lf 8117459212916736180292) (lf 3326221) (lf 3326221)) (lf 9664036880))) (node (node (node (lf 1409392645) (lf 136349911810076) (lf 1409392645) (lf 1409392645)) (node (lf 837765199679471754) (lf 1098983323579875366) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 16644776150) (lf 1098959680723779604) (lf 16644776150) (lf 16644776150)) (lf 3277149)) (node (node (lf 13892706443) (lf 113256140750892) (lf 13892706443) (lf 13892706443)) (node (lf 66524816023593) (lf 118760544919622) (lf 66524816023593) (lf 66524816023593)) (node (lf 2023655) (lf 101158828245028) (lf 2023655) (lf 2023655)) (lf 119859854393368)) (node (node (lf 10330320810210796666888) (lf 105561438552128) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 1614019) (lf 891787497707962376) (lf 1614019) (lf 1614019)) (node (lf 16712130777) (lf 990893079265738800) (lf 16712130777) (lf 16712130777)) (lf 107214598307894)) (node (node (lf 2214797329) (lf 14967046156) (lf 2214797329) (lf 2214797329)) (node (lf 120410953392339) (lf 91262015537164) (lf 120410953392339) (lf 120410953392339)) (node (lf 3522847) (lf 118760544010310) (lf 3522847) (lf 3522847)) (lf 9150404794865009737744))) (node (node (node (lf 9597689991) (lf 7084333443002902364200) (lf 9597689991) (lf 9597689991)) (node (lf 91277957943850287122137102) (lf 12818448432) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 1810525) (lf 118757188304916) (lf 1810525) (lf 1810525)) (lf 3482023)) (node (node (lf 82209907429036952849072136) (lf 7600923345159537033262) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 103916399648939) (lf 14496170047) (lf 103916399648939) (lf 103916399648939)) (node (lf 7986913395) (lf 101160438923300) (lf 7986913395) (lf 7986913395)) (lf 954870334661230632)) (node (node (lf 14698111115) (lf 1004393985495842824) (lf 14698111115) (lf 14698111115)) (node (lf 1035945575865442498) (lf 8117333079141820743688) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 70926889558109) (lf 990902974870536240) (lf 70926889558109) (lf 70926889558109)) (lf 113262784675918)) (node (node (lf 10773096719422698307588) (lf 1004411578487455764) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 46734814781461) (lf 846770192460890124) (lf 46734814781461) (lf 46734814781461)) (node (lf 3359023) (lf 1098997070428012626) (lf 3359023) (lf 3359023)) (lf 11274616856))) (node (node (node (lf 92918464454791) (lf 9150449844055423057960) (lf 92918464454791) (lf 92918464454791)) (node (lf 11215841098488869093392) (lf 122610043469874) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 14832803997) (lf 7453376399873705295892) (lf 14832803997) (lf 14832803997)) (lf 3416479)) (node (node (lf 10403094675) (lf 117660629778496) (lf 10403094675) (lf 10403094675)) (node (lf 68723839311901) (lf 134154915668084) (lf 68723839311901) (lf 68723839311901)) (node (lf 2007157) (lf 765703199339659302) (lf 2007157) (lf 2007157)) (lf 10939531308)) (node (node (lf 103914654638229) (lf 945860934235734024) (lf 103914654638229) (lf 103914654638229)) (node (lf 12175328513094792527882) (lf 972878683709046792) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 8658067521) (lf 7748524324844804292664) (lf 8658067521) (lf 8658067521)) (lf 819734300642705424)) (node (node (lf 8486285992611741450374) (lf 14965669924) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 134705007239381) (lf 891813885987192844) (lf 134705007239381) (lf 134705007239381)) (lf 3522881) (lf 16643981336)))) (node (node (node (node (lf 1335431) (lf 864776894657429532) (lf 1335431) (lf 1335431)) (node (lf 101166412513416) (lf 122606686961702) (lf 101166412513416) (lf 101166412513416)) (node (lf 135804116164807) (lf 747678904554389524) (lf 135804116164807) (lf 135804116164807)) (lf 3277139)) (node (node (lf 9887652997286160605194) (lf 1015852) (lf 9887652997286160605194) (lf 9887652997286160605194)) (node (lf 9076653869361651925158) (lf 909834889686761540) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 942187) (lf 91262686642212) (lf 942187) (lf 942187)) (lf 10939105304)) (node (node (lf 3691192343) (lf 1015904) (lf 3691192343) (lf 3691192343)) (node (lf 96718788228421268288241696) (lf 666607514862911496) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 16577880247) (lf 972885283060613162) (lf 16577880247) (lf 16577880247)) (lf 14631067738)) (node (node (lf 1564827) (lf 122607894986764) (lf 1564827) (lf 1564827)) (node (lf 122059683840142) (lf 765693303332175884) (lf 122059683840142) (lf 122059683840142)) (node (lf 3277077) (lf 9002920942854914785348) (lf 3277077) (lf 3277077)) (lf 79171280011280))) (node (node (node (lf 4630683653) (lf 8043708243428550230044) (lf 4630683653) (lf 4630683653)) (node (lf 33538124898341) (lf 105014769614890) (lf 33538124898341) (lf 33538124898341)) (node (lf 67626072694859) (lf 9002758786880050085908) (lf 67626072694859) (lf 67626072694859)) (lf 3408225)) (node (node (lf 7600842263877932630150) (lf 116554675683372) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 136902151184567) (lf 1098987168514752575) (lf 136902151184567) (lf 136902151184567)) (node (lf 16577781927) (lf 111055640854564) (lf 16577781927) (lf 16577781927)) (lf 10940022812)) (node (node (lf 1269787) (lf 113258019946574) (lf 1269787) (lf 1269787)) (node (lf 1613893) (lf 118756382900232) (lf 1613893) (lf 1613893)) (node (lf 136905641107641) (lf 990895278289027120) (lf 136905641107641) (lf 136905641107641)) (lf 927848738104918074)) (node (node (lf 6510092321) (lf 134155384815628) (lf 6510092321) (lf 6510092321)) (node (lf 133605361377491) (lf 103358119837708) (lf 133605361377491) (lf 133605361377491)) (node (lf 3260709) (lf 9003002008747719229510) (lf 3260709) (lf 3260709)) (lf 8043708236831480463376))) (node (node (node (lf 11208351879) (lf 102265856147496) (lf 11208351879) (lf 11208351879)) (node (lf 104465350082702) (lf 14497079344) (lf 104465350082702) (lf 104465350082702)) (node (lf 68725718605909) (lf 828743700665794580) (lf 68725718605909) (lf 68725718605909)) (lf 3342709)) (node (node (lf 10738606222) (lf 981880382721572910) (lf 10738606222) (lf 10738606222)) (node (lf 138001260109995) (lf 120959097602128) (lf 138001260109995) (lf 138001260109995)) (node (lf 8255332435) (lf 1098979471933243428) (lf 8255332435) (lf 8255332435)) (lf 1335340)) (node (node (lf 15944730714125) (lf 1004400582565707784) (lf 15944730714125) (lf 15944730714125)) (node (lf 8486466157489704943750) (lf 882780298319101960) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 14020102025499227422780) (lf 134148203872304) (lf 14020102025499227422780) (lf 14020102025499227422780)) (lf 116561319559252)) (node (node (lf 10773348923200854310916) (lf 81370236452884) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 64327672045589) (lf 118758664650764) (lf 64327672045589) (lf 64327672045589)) (lf 3195187) (lf 360472))) (node (node (node (lf 756683911430455428) (lf 8043708250025619996712) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 11289920813158002606098) (lf 1004410481391730744) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 778331) (lf 9002902902068126203924) (lf 778331) (lf 778331)) (lf 3359103)) (node (node (lf 7748434236364146507923) (lf 12885917760) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12886450362) (lf 74769206706184) (lf 12886450362) (lf 12886450362)) (node (lf 13724936101522781798484) (lf 91264834207782) (lf 13724936101522781798484) (lf 13724936101522781798484)) (lf 878301994572759086)) (node (node (lf 990895282853224602) (lf 118756383383560) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 13893197963) (lf 972886380290555912) (lf 13893197963) (lf 13893197963)) (node (lf 3162371) (lf 909828285167910968) (lf 3162371) (lf 3162371)) (lf 7600761199080276983824)) (node (node (lf 26940786663461) (lf 122607894986788) (lf 26940786663461) (lf 26940786663461)) (node (lf 134704738771093) (lf 118759604289548) (lf 134704738771093) (lf 134704738771093)) (lf 3293509) (lf 1116992771199516696))))) (node (node (node (node (node (lf 155653) (lf 119853210615832) (lf 155653) (lf 155653)) (node (lf 31338833174537) (lf 122609103093796) (lf 31338833174537) (lf 31338833174537)) (node (lf 9003002018649834406084) (lf 909830483788398604) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 3375433)) (node (node (lf 2885787659) (lf 95663954444332) (lf 2885787659) (lf 2885787659)) (node (lf 1089973376620322978) (lf 122607895183416) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 1827023) (lf 9002920916466635718676) (lf 1827023) (lf 1827023)) (lf 107212047581200)) (node (node (lf 10182981046450943836164) (lf 136353267253326) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 1564735) (lf 846751500762972168) (lf 1564735) (lf 1564735)) (node (lf 136355885498580) (lf 828753596270444582) (lf 136355885498580) (lf 136355885498580)) (lf 95668451147822)) (node (node (lf 221207) (lf 1098983321566609416) (lf 221207) (lf 221207)) (node (lf 1810629) (lf 8117477194329896861704) (lf 1810629) (lf 1810629)) (node (lf 3350935) (lf 990893079265935416) (lf 3350935) (lf 3350935)) (lf 7084306408210998558736))) (node (node (node (lf 1597587) (lf 85770228826140) (lf 1597587) (lf 1597587)) (node (lf 90067113590792198824411146) (lf 1004411579695415334) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 9076798002144061472918) (lf 846758097832935444) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 3473751)) (node (node (lf 3154239499) (lf 100063880069164) (lf 3154239499) (lf 3154239499)) (node (lf 35737953558569) (lf 118760409915460) (lf 35737953558569) (lf 35737953558569)) (node (lf 1990819) (lf 93461709930532) (lf 1990819) (lf 1990819)) (lf 100066497314840)) (node (node (lf 12282159239) (lf 864791190456238134) (lf 12282159239) (lf 12282159239)) (node (lf 106115624304824) (lf 8117233999950018412552) (lf 106115624304824) (lf 106115624304824)) (node (lf 70926621122617) (lf 846777889042399280) (lf 70926621122617) (lf 70926621122617)) (lf 16644595832)) (node (node (lf 1564815) (lf 111063492804620) (lf 1564815) (lf 1564815)) (node (lf 6510223377) (lf 891794094777597964) (lf 6510223377) (lf 6510223377)) (node (lf 3490073) (lf 9002956971651933814852) (lf 3490073) (lf 3490073)) (lf 100065222246416))) (node (node (node (lf 107762072748165) (lf 864783491727196200) (lf 107762072748165) (lf 107762072748165)) (node (lf 33538393350157) (lf 105015708942384) (lf 33538393350157) (lf 33538393350157)) (node (lf 138003407855819) (lf 828743699055116308) (lf 138003407855819) (lf 138003407855819)) (lf 3539297)) (node (node (lf 44531361882121) (lf 8322285612) (lf 44531361882121) (lf 44531361882121)) (node (lf 136351858475176) (lf 118760812396607) (lf 136351858475176) (lf 136351858475176)) (node (lf 16644882600) (lf 134148203610148) (lf 16644882600) (lf 16644882600)) (lf 107213658357800)) (node (node (lf 10537361555) (lf 105012487356424) (lf 10537361555) (lf 10537361555)) (node (lf 5839118407) (lf 747672310303211528) (lf 5839118407) (lf 5839118407)) (node (lf 8389615675) (lf 118760409694256) (lf 8389615675) (lf 8389615675)) (lf 105564055797824)) (node (node (lf 319523) (lf 105013292957716) (lf 319523) (lf 319523)) (node (lf 8929206032956583854226) (lf 765703198936973324) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 3227943) (lf 990910678834053194) (lf 3227943) (lf 3227943)) (lf 79173159485456))) (node (node (node (lf 1122313) (lf 11275075624) (lf 1122313) (lf 1122313)) (node (lf 35737416622121) (lf 1004403883919212594) (lf 35737416622121) (lf 35737416622121)) (node (lf 68725987057693) (lf 7748479269057321205780) (lf 68725987057693) (lf 68725987057693)) (lf 3473785)) (node (node (lf 1812111379) (lf 12214829110) (lf 1812111379) (lf 1812111379)) (node (lf 35738222026797) (lf 118761350226002) (lf 35738222026797) (lf 35738222026797)) (node (lf 16443662515) (lf 118760409694244) (lf 16443662515) (lf 16443662515)) (lf 105564055535660)) (node (node (lf 51129237020685) (lf 891817738707189768) (lf 51129237020685) (lf 51129237020685)) (node (lf 180325276237892) (lf 118756382998536) (lf 180325276237892) (lf 180325276237892)) (node (lf 2056439) (lf 972885283597484082) (lf 2056439) (lf 2056439)) (lf 119859854442586)) (node (node (lf 88859811120685952419553314) (lf 1004423673115541524) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 119311307530389) (lf 5369102348) (lf 119311307530389) (lf 119311307530389)) (lf 3359035) (lf 8321859608)))) (node (node (node (node (lf 1106053) (lf 756690502258327580) (lf 1106053) (lf 1106053)) (node (lf 31339370061833) (lf 115461539381284) (lf 31339370061833) (lf 31339370061833)) (node (lf 1761367) (lf 118760543928332) (lf 1761367) (lf 1761367)) (lf 3244363)) (node (node (lf 11476787339) (lf 12482723884) (lf 11476787339) (lf 11476787339)) (node (lf 1499191) (lf 1098983324787834936) (lf 1499191) (lf 1499191)) (node (lf 106390194929471084095471648) (lf 1098959680724140052) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (lf 878301992559493136)) (node (node (lf 85771907383428) (lf 14228095060) (lf 85771907383428) (lf 85771907383428)) (node (lf 516143) (lf 74772159496200) (lf 516143) (lf 516143)) (node (lf 8121147447) (lf 828755793683021866) (lf 8121147447) (lf 8121147447)) (lf 12483584058)) (node (node (lf 1319067) (lf 12818087948) (lf 1319067) (lf 1319067)) (node (lf 61028331806795) (lf 1098953083654373384) (lf 61028331806795) (lf 61028331806795)) (node (lf 3178765) (lf 990895278289190972) (lf 3178765) (lf 3178765)) (lf 756683908678221840))) (node (node (node (lf 1409359877) (lf 113260167282716) (lf 1409359877) (lf 1409359877)) (node (lf 102266259726498) (lf 118760074952742) (lf 102266259726498) (lf 102266259726498)) (node (lf 14564376788) (lf 945837291111481364) (lf 14564376788) (lf 14564376788)) (lf 3490139)) (node (node (lf 11745239183) (lf 1116998268757737516) (lf 11745239183) (lf 11745239183)) (node (lf 66524279136297) (lf 1099000917779185732) (lf 66524279136297) (lf 66524279136297)) (node (lf 7852564517) (lf 891806189405683748) (lf 7852564517) (lf 7852564517)) (lf 113262784528408)) (node (node (lf 31337759301653) (lf 927847082797678656) (lf 31337759301653) (lf 31337759301653)) (node (lf 581699) (lf 801715503818375176) (lf 581699) (lf 581699)) (node (lf 1693423836756623416) (lf 101160438923312) (lf 1693423836756623416) (lf 1693423836756623416)) (lf 927848737836482614)) (node (node (lf 2214830097) (lf 122609640030220) (lf 2214830097) (lf 2214830097)) (node (lf 102157552558725185994768402) (lf 118757188075532) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 3359007) (lf 7748542346939895201862) (lf 3359007) (lf 3359007)) (lf 9664462864))) (node (node (node (lf 4764852231) (lf 1116985074618040360) (lf 4764852231) (lf 4764852231)) (node (lf 26941189316623) (lf 108864469516336) (lf 26941189316623) (lf 26941189316623)) (node (lf 9224371956933029675162) (lf 909808493555744788) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3342691)) (node (node (lf 44533509398537) (lf 136351119769646) (lf 44533509398537) (lf 44533509398537)) (node (lf 33539064487979) (lf 1099000918181838922) (lf 33539064487979) (lf 33539064487979)) (node (lf 13355992209000575352874) (lf 882806686598234148) (lf 13355992209000575352874) (lf 13355992209000575352874)) (lf 878301994170105896)) (node (node (lf 12550627475) (lf 105012487553032) (lf 12550627475) (lf 12550627475)) (node (lf 98531217821735768159698950) (lf 7453250292487068925960) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16846119099) (lf 990900775847247920) (lf 16846119099) (lf 16846119099)) (lf 963883583041880142)) (node (node (lf 1400995) (lf 882810540257738772) (lf 1400995) (lf 1400995)) (node (lf 64327672045651) (lf 118758396182540) (lf 64327672045651) (lf 64327672045651)) (node (lf 3424553) (lf 120960775323728) (lf 3424553) (lf 3424553)) (lf 85768349646872))) (node (node (node (lf 2751602697) (lf 7600923341861002149928) (lf 2751602697) (lf 2751602697)) (node (lf 26941055115281) (lf 97862910869554) (lf 26941055115281) (lf 26941055115281)) (node (lf 14832853205) (lf 972885281584218132) (lf 14832853205) (lf 14832853205)) (lf 3219847)) (node (node (lf 5570256915) (lf 12483264570) (lf 5570256915) (lf 5570256915)) (node (lf 68723570860061) (lf 1099000918718709842) (lf 68723570860061) (lf 68723570860061)) (node (lf 16846315699) (lf 118761349333028) (lf 16846315699) (lf 16846315699)) (lf 117660831105068)) (node (node (lf 85837127663781805736280076) (lf 105012487913480) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1663051) (lf 7231952413996934955016) (lf 1663051) (lf 1663051)) (node (lf 137455464071358) (lf 972885284000137272) (lf 137455464071358) (lf 137455464071358)) (lf 136352529088632)) (node (node (lf 96218610196615) (lf 122606686879780) (lf 96218610196615) (lf 96218610196615)) (node (lf 117112149942421) (lf 118759201587212) (lf 117112149942421) (lf 117112149942421)) (lf 3375425) (lf 12214255640)))) (node (node (node (node (lf 1597573) (lf 783712100156801052) (lf 1597573) (lf 1597573)) (node (lf 12416524455) (lf 122610311200804) (lf 12416524455) (lf 12416524455)) (node (lf 135804250415315) (lf 118761349333004) (lf 135804250415315) (lf 135804250415315)) (lf 3457359)) (node (node (lf 24740957921293) (lf 14630469676) (lf 24740957921293) (lf 24740957921293)) (node (lf 101717107957927) (lf 122610043551804) (lf 101717107957927) (lf 101717107957927)) (node (lf 827459) (lf 1098997066267262996) (lf 827459) (lf 827459)) (lf 981891930814890000)) (node (node (lf 1237015) (lf 136354072559706) (lf 1237015) (lf 1237015)) (node (lf 1564847) (lf 1098953083653816328) (lf 1564847) (lf 1564847)) (node (lf 16712130775) (lf 945849385739485226) (lf 16712130775) (lf 16712130775)) (lf 13826023502)) (node (node (lf 1826977) (lf 12818186252) (lf 1826977) (lf 1826977)) (node (lf 113813078204559) (lf 9003001974662858768392) (lf 113813078204559) (lf 113813078204559)) (node (lf 3440913) (lf 9002902928456405270596) (lf 3440913) (lf 3440913)) (lf 864770297587662864))) (node (node (node (lf 2483134469) (lf 10469998620) (lf 2483134469) (lf 2483134469)) (node (lf 26941055131685) (lf 1099000915765919782) (lf 26941055131685) (lf 26941055131685)) (node (lf 16644776148) (lf 747678905225494548) (lf 16644776148) (lf 16644776148)) (lf 3293533)) (node (node (lf 11745222791) (lf 113258019799084) (lf 11745222791) (lf 11745222791)) (node (lf 66524816023577) (lf 118760544133190) (lf 66524816023577) (lf 66524816023577)) (node (lf 1892551) (lf 103358119936036) (lf 1892551) (lf 1892551)) (lf 13087014936)) (node (node (lf 10330428900450345598996) (lf 963883576398102606) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 1630403) (lf 909801896485879816) (lf 1630403) (lf 1630403)) (node (lf 16712130745) (lf 1098979471933243440) (lf 16712130745) (lf 16712130745)) (lf 1116992774085738550)) (node (node (lf 4362346521) (lf 120959097602060) (lf 4362346521) (lf 4362346521)) (node (lf 133605092925651) (lf 93461307228172) (lf 133605092925651) (lf 133605092925651)) (node (lf 3178789) (lf 972892981521170502) (lf 3178789) (lf 3178789)) (lf 7600923328666862616592))) (node (node (node (lf 10134560903) (lf 783718700582027304) (lf 10134560903) (lf 10134560903)) (node (lf 96218744414351) (lf 6375997488) (lf 96218744414351) (lf 96218744414351)) (node (lf 53332555817045) (lf 990873288056373268) (lf 53332555817045) (lf 53332555817045)) (lf 3178869)) (node (node (lf 87970662170760) (lf 864786792409727022) (lf 87970662170760) (lf 87970662170760)) (node (lf 138001394393267) (lf 14497079376) (lf 138001394393267) (lf 138001394393267)) (node (lf 8255348851) (lf 945857082320945188) (lf 8255348851) (lf 8255348851)) (lf 963877533915988008)) (node (node (lf 14698373275) (lf 105012487651336) (lf 14698373275) (lf 14698373275)) (node (lf 963883583311200390) (lf 801715503818473480) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 68727329235005) (lf 115454224498736) (lf 68727329235005) (lf 68727329235005)) (lf 113262784905294)) (node (node (lf 10773348923201055662114) (lf 909808493555867668) (lf 10773348923201055662114) (lf 10773348923201055662114)) (node (lf 64327135158293) (lf 882798990016725004) (lf 64327135158293) (lf 64327135158293)) (node (lf 3440943) (lf 9003002015344788996178) (lf 3440943) (lf 3440943)) (lf 819747494782369816))) (node (node (node (lf 92918464454789) (lf 864783495753891880) (lf 92918464454789) (lf 92918464454789)) (node (lf 11215908654132547092496) (lf 1004423675128807474) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 121510666338460) (lf 891794095449096212) (lf 121510666338460) (lf 121510666338460)) (lf 3441021)) (node (node (lf 12013707411) (lf 119859653066816) (lf 12013707411) (lf 12013707411)) (node (lf 68723570745373) (lf 134155385634932) (lf 68723570745373) (lf 68723570745373)) (node (lf 68727597867109) (lf 6789167522324991524902) (lf 68727597867109) (lf 68727597867109)) (lf 13087014956)) (node (node (lf 121508719730837) (lf 945830694914506760) (lf 121508719730837) (lf 121508719730837)) (node (lf 12175328519691862294538) (lf 8117396129536604045320) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 8658034785) (lf 972886383511781432) (lf 8658034785) (lf 8658034785)) (lf 864770297587499024)) (node (node (lf 8486322021408760414342) (lf 105015306240036) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 121510599237781) (lf 909828284765110284) (lf 121510599237781) (lf 121510599237781)) (lf 3547567) (lf 864791188308672536)))) (node (node (node (node (lf 1597575) (lf 927827290380140572) (lf 1597575) (lf 1597575)) (node (lf 1400875) (lf 860285396503117862) (lf 1400875) (lf 1400875)) (node (lf 118211661586583) (lf 765693303332306964) (lf 118211661586583) (lf 118211661586583)) (lf 3342675)) (node (node (lf 9887652997285959254020) (lf 864791188308672556) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 9076653869361651925142) (lf 1004413780731969604) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 106994141370981130044981282) (lf 828753594659684388) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 13086588952)) (node (node (lf 5838675991) (lf 16644014200) (lf 5838675991) (lf 5838675991)) (node (lf 96718788228421268288176160) (lf 7305577260705321746440) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 16577781975) (lf 118758664962090) (lf 16577781975) (lf 16577781975)) (lf 14631329882)) (node (node (lf 1826971) (lf 105015977410572) (lf 1826971) (lf 1826971)) (node (lf 999912930287337614) (lf 81367081844748) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 3293461) (lf 945863679390908484) (lf 3293461) (lf 3293461)) (lf 79173159059472))) (node (node (node (lf 4630814725) (lf 927827291588378652) (lf 4630814725) (lf 4630814725)) (node (lf 24741897609229) (lf 118760074985514) (lf 24741897609229) (lf 24741897609229)) (node (lf 104576584825608357357961290) (lf 765693303735009300) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (lf 3440993)) (node (node (lf 1187857) (lf 117654187327532) (lf 1187857) (lf 1187857)) (node (lf 136901614297257) (lf 1098987173548294214) (lf 136901614297257) (lf 136901614297257)) (node (lf 15503777959) (lf 5369102372) (lf 15503777959) (lf 15503777959)) (lf 13087506460)) (node (node (lf 3959660571) (lf 981902372954128470) (lf 3959660571) (lf 3959660571)) (node (lf 11953940565910645915652) (lf 990866690986508296) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 16711884985) (lf 891820483057057840) (lf 16711884985) (lf 16711884985)) (lf 954870335869190202)) (node (node (lf 10805813393) (lf 105013292859412) (lf 10805813393) (lf 10805813393)) (node (lf 133605092909203) (lf 107756703219724) (lf 133605092909203) (lf 133605092909203)) (node (lf 3309861) (lf 118760812445770) (lf 3309861) (lf 3309861)) (lf 927820694518611984))) (node (node (node (lf 13355835527) (lf 105564391079976) (lf 13355835527) (lf 13355835527)) (node (lf 104465350049934) (lf 14496292912) (lf 104465350049934) (lf 104465350049934)) (node (lf 51133398294557) (lf 972878684514353172) (lf 51133398294557) (lf 51133398294557)) (lf 3252619)) (node (node (lf 87970662170760) (lf 105565330604086) (lf 87970662170760) (lf 87970662170760)) (node (lf 7010609527555859234970) (lf 120952655151184) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 7718199347) (lf 882808885621522468) (lf 7718199347) (lf 7718199347)) (lf 1597484)) (node (node (lf 51129237069845) (lf 860288693024784392) (lf 51129237069845) (lf 51129237069845)) (node (lf 5436399685) (lf 891787497708060680) (lf 5436399685) (lf 5436399685)) (node (lf 14020102025498824769596) (lf 118761349333040) (lf 14020102025498824769596) (lf 14020102025498824769596)) (lf 116561319788628)) (node (node (lf 1368103) (lf 122605479264276) (lf 1368103) (lf 1368103)) (node (lf 64327135043605) (lf 101158828245004) (lf 64327135043605) (lf 64327135043605)) (lf 3277107) (lf 100059182366744))) (node (node (node (lf 92368171745412) (lf 927833888658145320) (lf 92368171745412) (lf 92368171745412)) (node (lf 11289920815357025861650) (lf 891817741928415288) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 778327) (lf 909808493958610964) (lf 778327) (lf 778327)) (lf 3383707)) (node (node (lf 1220629) (lf 116562057658446) (lf 1220629) (lf 1220629)) (node (lf 105565801365660) (lf 765686706262343688) (lf 105565801365660) (lf 105565801365660)) (node (lf 13724936103172250566740) (lf 118758396264486) (lf 13724936103172250566740) (lf 13724936103172250566740)) (lf 927848737299611694)) (node (node (lf 990895282651873428) (lf 122610043125768) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 14698504331) (lf 8117459179931387346952) (lf 14698504331) (lf 14698504331)) (node (lf 3187075) (lf 972888582535069752) (lf 3187075) (lf 3187075)) (lf 702640713149677584)) (node (node (lf 31338833174565) (lf 107764957872164) (lf 31338833174565) (lf 31338833174565)) (node (lf 134705007206597) (lf 990893079265738764) (lf 134705007206597) (lf 134705007206597)) (lf 3342661) (lf 981890277923356696))))) (node (node (node (node (node (lf 155659) (lf 119855089664024) (lf 155659) (lf 155659)) (node (lf 31339370061861) (lf 12818448420) (lf 31339370061861) (lf 31339370061861)) (node (lf 9003002018649834406036) (lf 103359462211596) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 3424585)) (node (node (lf 5033271307) (lf 1116988373152940076) (lf 5033271307) (lf 5033271307)) (node (lf 1089971177395601554) (lf 1004418177973239864) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 12987084341976450695248) (lf 945837291111841812) (lf 12987084341976450695248) (lf 12987084341976450695248)) (lf 878294295977984016)) (node (node (lf 10182981046451145187332) (lf 119860995244116) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 532543) (lf 882780298318807048) (lf 532543) (lf 532543)) (node (lf 16443654356) (lf 972885282792177702) (lf 16443654356) (lf 16443654356)) (lf 107214061436974)) (node (node (lf 221199) (lf 1099000913752653832) (lf 221199) (lf 221199)) (node (lf 14765605060) (lf 9002920909869565952008) (lf 14765605060) (lf 14765605060)) (node (lf 3211529) (lf 1098979471933440056) (lf 3211529) (lf 3211529)) (lf 7600815242275805528080))) (node (node (node (lf 7158066364012550996100) (lf 7084333436405832597532) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 90068884478223274941366282) (lf 105014501179430) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 9076798001593970114710) (lf 891794094777729044) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3490135)) (node (node (lf 5301985295) (lf 927847081589604396) (lf 5301985295) (lf 5301985295)) (node (lf 35737953558553) (lf 122610043617348) (lf 35737953558553) (lf 35737953558553)) (node (lf 1597603) (lf 828755793682972708) (lf 1597603) (lf 1597603)) (lf 107214597963800)) (node (node (lf 14429642887) (lf 9150449851752004452406) (lf 14429642887) (lf 14429642887)) (node (lf 106115624304800) (lf 9002677715489687502856) (lf 106115624304800) (lf 106115624304800)) (node (lf 1693423836756623476) (lf 882806686598234160) (lf 1693423836756623476) (lf 1693423836756623476)) (lf 1335420)) (node (node (lf 1826959) (lf 122609103093772) (lf 1826959) (lf 1826959)) (node (lf 1728595) (lf 909808493555515404) (lf 1728595) (lf 1728595)) (node (lf 3375389) (lf 990910678431400004) (lf 3375389) (lf 3375389)) (lf 105562780467216))) (node (node (node (lf 1105927) (lf 927833887449907240) (lf 1105927) (lf 1105927)) (node (lf 33538124849165) (lf 105015977410608) (lf 33538124849165) (lf 33538124849165)) (node (lf 138003407855771) (lf 846758097833033748) (lf 138003407855771) (lf 138003407855771)) (lf 3162467)) (node (node (lf 26940249612301) (lf 136347764326444) (lf 26940249612301) (lf 26940249612301)) (node (lf 1116998273120780456) (lf 118760813355082) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 7449960523) (lf 828760191729549348) (lf 7449960523) (lf 7449960523)) (lf 878297596123529256)) (node (node (lf 10537361547) (lf 122604673400840) (lf 10537361547) (lf 10537361547)) (node (lf 5302181895) (lf 972868788104249352) (lf 5302181895) (lf 5302181895)) (node (lf 8255135803) (lf 1098986069003108400) (lf 8255135803) (lf 8255135803)) (lf 1116998271643877440)) (node (node (lf 352291) (lf 1004400583371014164) (lf 352291) (lf 352291)) (node (lf 8929206034056095482002) (lf 91262686642188) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 3260711) (lf 1098997069891141706) (lf 3260711) (lf 3260711)) (lf 85764859985944))) (node (node (node (lf 22541666164743) (lf 136350717116456) (lf 22541666164743) (lf 22541666164743)) (node (lf 26941189333009) (lf 882810542271004722) (lf 26941189333009) (lf 26941189333009)) (node (lf 68725718556701) (lf 8117414150532183326740) (lf 68725718556701) (lf 68725718556701)) (lf 3506553)) (node (node (lf 3422724115) (lf 105565599039546) (lf 3422724115) (lf 3422724115)) (node (lf 35738222026781) (lf 122610043732050) (lf 35738222026781) (lf 35738222026781)) (node (lf 16577880275) (lf 118760543928356) (lf 16577880275) (lf 16577880275)) (lf 113260637044780)) (node (node (lf 51131384569877) (lf 1004411577682149384) (lf 51131384569877) (lf 51131384569877)) (node (lf 180324605132808) (lf 990866690986606600) (lf 180324605132808) (lf 180324605132808)) (node (lf 2056383) (lf 118759201833010) (lf 2056383) (lf 2056383)) (lf 119859854671962)) (node (node (lf 88859811084653856798556166) (lf 1098983322371915796) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 134705007206611) (lf 115454224236556) (lf 134705007206611) (lf 134705007206611)) (lf 3506491) (lf 11677319192)))) (node (node (node (node (lf 1138821) (lf 6420223628153316507676) (lf 1138821) (lf 1138821)) (node (lf 10920724715757726105608) (lf 122609640030244) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 12618104422856248672278) (lf 118760812396556) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 3260747)) (node (node (lf 11476885643) (lf 12885426220) (lf 11476885643) (lf 11476885643)) (node (lf 31339772796967) (lf 1099000916973879352) (lf 31339772796967) (lf 31339772796967)) (node (lf 12987084341976450596896) (lf 972892978165727252) (lf 12987084341976450596896) (lf 12987084341976450596896)) (lf 927848735286345744)) (node (node (lf 954848892909928580) (lf 14362083414) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 1581247) (lf 945830694041518088) (lf 1581247) (lf 1581247)) (node (lf 7986667575) (lf 846770192460939306) (lf 7986667575) (lf 7986667575)) (lf 13087752250)) (node (node (lf 1319063) (lf 14965571596) (lf 1319063) (lf 1319063)) (node (lf 61028331806791) (lf 972892977360420872) (lf 61028331806791) (lf 61028331806791)) (node (lf 3244301) (lf 7748524331441874059332) (lf 3244301) (lf 3244301)) (lf 9150341744470226436112))) (node (node (node (lf 2483101701) (lf 119857237147676) (lf 2483101701) (lf 2483101701)) (node (lf 95668988559498) (lf 122610043371558) (lf 95668988559498) (lf 95668988559498)) (node (lf 136354006221012) (lf 118757188206612) (lf 136354006221012) (lf 136354006221012)) (lf 3178845)) (node (node (lf 13892722831) (lf 105561438289964) (lf 13892722831) (lf 13892722831)) (node (lf 66524279136281) (lf 108858027147334) (lf 66524279136281) (lf 66524279136281)) (node (lf 6778560549) (lf 93463857414180) (lf 6778560549) (lf 6778560549)) (lf 117658683621400)) (node (node (lf 31338296188949) (lf 9150566950839874437184) (lf 31338296188949) (lf 31338296188949)) (node (lf 614467) (lf 828737101985251336) (lf 614467) (lf 614467)) (node (lf 1693423836756607032) (lf 945857082320945200) (lf 1693423836756607032) (lf 1693423836756607032)) (lf 954870335600754742)) (node (node (lf 4362346525) (lf 14497079308) (lf 4362346525) (lf 4362346525)) (node (lf 102158438002440724053245970) (lf 990873288056143884) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 3440927) (lf 972888583474593862) (lf 3440927) (lf 3440927)) (lf 136349106503696))) (node (node (node (lf 4764917767) (lf 92367298592808) (lf 4764917767) (lf 4764917767)) (node (lf 61026184060967) (lf 122608834625584) (lf 61026184060967) (lf 61026184060967)) (node (lf 9224371956933029609626) (lf 81369229557780) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3457387)) (node (node (lf 82209907356971112272592904) (lf 11677958190) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 94905178124558541550665754) (lf 115455096930384) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 7449731119) (lf 891813885987192868) (lf 7449731119) (lf 7449731119)) (lf 878304193193394216)) (node (node (lf 14698111123) (lf 122604673597448) (lf 14698111123) (lf 14698111123)) (node (lf 127008023109831) (lf 7748398197666958622728) (lf 127008023109831) (lf 127008023109831)) (node (lf 138004951417018) (lf 111056043720752) (lf 138004951417018) (lf 138004951417018)) (lf 981897981551394894)) (node (node (lf 1466531) (lf 1004410478975811604) (lf 1466531) (lf 1466531)) (node (lf 51132995624981) (lf 93461709930508) (lf 51132995624981) (lf 51132995624981)) (node (lf 3162411) (lf 134154915053648) (lf 3162411) (lf 3162411)) (lf 85770228695064))) (node (node (node (lf 2751668233) (lf 7896071247040891846696) (lf 2751668233) (lf 2751668233)) (node (lf 35737416605713) (lf 945860937054306354) (lf 35737416605713) (lf 35737416605713)) (node (lf 121510733455517) (lf 8117450179329202356244) (lf 121510733455517) (lf 121510733455517)) (lf 3375485)) (node (node (lf 5570453523) (lf 113262583201856) (lf 5570453523) (lf 5570453523)) (node (lf 35738221912093) (lf 120960776134748) (lf 35738221912093) (lf 35738221912093)) (node (lf 16309182643) (lf 120960775323684) (lf 16309182643) (lf 16309182643)) (lf 119859854393388)) (node (node (lf 103914386186389) (lf 74773166686216) (lf 103914386186389) (lf 103914386186389)) (node (lf 58829979607051) (lf 7305739390291907379208) (lf 58829979607051) (lf 58829979607051)) (node (lf 8658067577) (lf 7453376419664914595896) (lf 8658067577) (lf 8658067577)) (lf 79167790186512)) (node (node (lf 100616656707719) (lf 105014769303588) (lf 100616656707719) (lf 100616656707719)) (node (lf 134704470319253) (lf 846777889042399244) (lf 134704470319253) (lf 134704470319253)) (lf 3440961) (lf 12885426200)))) (node (node (node (node (lf 1138823) (lf 10469343260) (lf 1138823) (lf 1138823)) (node (lf 11342766217) (lf 134155384815652) (lf 11342766217) (lf 11342766217)) (node (lf 135804250415303) (lf 120960775323660) (lf 135804250415303) (lf 135804250415303)) (lf 3162451)) (node (node (lf 9887580933094851559428) (lf 786476) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 101717107859607) (lf 891820491177246788) (lf 101717107859607) (lf 101717107859607)) (node (lf 876647) (lf 9003001981259928535060) (lf 876647) (lf 876647)) (lf 89619862126608)) (node (node (lf 1677910035) (lf 14630748250) (lf 1677910035) (lf 1677910035)) (node (lf 1581121) (lf 666607514057605128) (lf 1581121) (lf 1581121)) (node (lf 16712130743) (lf 118758664699946) (lf 16712130743) (lf 16712130743)) (lf 14228676692)) (node (node (lf 1269911) (lf 105015306240012) (lf 1269911) (lf 1269911)) (node (lf 122059683872966) (lf 81366276538380) (lf 122059683872966) (lf 122059683872966)) (node (lf 3457297) (lf 972888583340376132) (lf 3457297) (lf 3457297)) (lf 927820693310373904))) (node (node (node (lf 4630618117) (lf 8043645193033766928412) (lf 4630618117) (lf 4630618117)) (node (lf 33538393350187) (lf 105014769352746) (lf 33538393350187) (lf 33538393350187)) (node (lf 1794139) (lf 7453232284685629177876) (lf 1794139) (lf 1794139)) (lf 3318163)) (node (node (lf 13892706439) (lf 963886874261880876) (lf 13892706439) (lf 13892706439)) (node (lf 66524279021593) (lf 122610043633734) (lf 66524279021593) (lf 66524279021593)) (node (lf 1892519) (lf 107756703318052) (lf 1892519) (lf 1892519)) (lf 136350381572120)) (node (node (lf 10330428900450345598984) (lf 981897974907617358) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 1663171) (lf 74772159692808) (lf 1663171) (lf 1663171)) (node (lf 16712114393) (lf 103359462211632) (lf 16712114393) (lf 16712114393)) (lf 107214598537270)) (node (node (lf 6509830169) (lf 122610311200780) (lf 6509830169) (lf 6509830169)) (node (lf 133605361361107) (lf 3221520396) (lf 133605361361107) (lf 133605361361107)) (node (lf 3195173) (lf 9002956972751445442630) (lf 3195173) (lf 3195173)) (lf 864770299735310352))) (node (node (node (lf 11208302727) (lf 783718702461075496) (lf 11208302727) (lf 11208302727)) (node (lf 855780147877691534) (lf 14965932080) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 68725987057755) (lf 1098959680723877908) (lf 68725987057755) (lf 68725987057755)) (lf 3277173)) (node (node (lf 87970662170760) (lf 864786794288775214) (lf 87970662170760) (lf 87970662170760)) (node (lf 103916399583387) (lf 14496292944) (lf 103916399583387) (lf 103916399583387)) (node (lf 7852679251) (lf 118759604289572) (lf 7852679251) (lf 7852679251)) (lf 107213658783784)) (node (node (lf 8043618171440365453450) (lf 122604673695752) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1035941177349128326) (lf 828737101985349640) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 14020102025499227619420) (lf 14496170032) (lf 14020102025499227619420) (lf 14020102025499227619420)) (lf 963886881576763476)) (node (node (lf 88255274378863047984037892) (lf 1004413777510744084) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 64327672045637) (lf 891806189405683724) (lf 64327672045637) (lf 64327672045637)) (node (lf 3244337) (lf 1098999269853921372) (lf 3244337) (lf 3244337)) (lf 864783491727163416))) (node (node (node (lf 756683911430455428) (lf 7822347321140702724136) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 1466419) (lf 1099000916571226162) (lf 1466419) (lf 1466419)) (node (lf 1826911) (lf 7748524305053594992660) (lf 1826911) (lf 1826911)) (lf 3506557)) (node (node (lf 14161191059) (lf 12885688384) (lf 14161191059) (lf 14161191059)) (node (lf 11658900736126696652828) (lf 1099000919389798492) (lf 11658900736126696652828) (lf 11658900736126696652828)) (node (lf 68727597867093) (lf 6936741474914936373286) (lf 68727597867093) (lf 68727597867093)) (lf 13087244332)) (node (node (lf 846764701413228692) (lf 1004418174752014344) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 99740291233317385788735498) (lf 972885280778911752) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 8658034753) (lf 8117459206319666413624) (lf 8658034753) (lf 8658034753)) (lf 1116971880478343184)) (node (node (lf 8486322024707295297670) (lf 122607492284452) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 134704738771141) (lf 101160438923276) (lf 134704738771141) (lf 134704738771141)) (lf 3178821) (lf 981884780365135896)))) (node (node (node (node (lf 1204363) (lf 981870486713892892) (lf 1204363) (lf 1204363)) (node (lf 32438747504683) (lf 860288695038050342) (lf 32438747504683) (lf 32438747504683)) (node (lf 9076798002144061571270) (lf 81367081975828) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 3359063)) (node (node (lf 9887652997286160605188) (lf 954863182198259756) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 9076653869361651826838) (lf 107764957970500) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1990887) (lf 846767993437601828) (lf 1990887) (lf 1990887)) (lf 107214061027352)) (node (node (lf 5838921751) (lf 7084387493895012302902) (lf 5838921751) (lf 5838921751)) (node (lf 96718788228421268019740704) (lf 7453151213295266594824) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 16577650871) (lf 828760191729549360) (lf 16577650871) (lf 16577650871)) (lf 1335392)) (node (node (lf 1237135) (lf 107764957872140) (lf 1237135) (lf 1237135)) (node (lf 6510223439) (lf 801722100888010764) (lf 6510223439) (lf 6510223439)) (node (lf 3326229) (lf 118760409792580) (lf 3326229) (lf 3326229)) (lf 95667175669776))) (node (node (node (lf 10000343173) (lf 783718697226567720) (lf 10000343173) (lf 10000343173)) (node (lf 33538124898317) (lf 1004423674591936554) (lf 33538124898317) (lf 33538124898317)) (node (lf 104576584825608357357961242) (lf 7453250299084138692628) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 3473761)) (node (node (lf 26939175854093) (lf 119853210615852) (lf 26939175854093) (lf 26939175854093)) (node (lf 136902151184553) (lf 1099000917913403462) (lf 136902151184553) (lf 136902151184553)) (node (lf 2040039) (lf 115454224236580) (lf 2040039) (lf 2040039)) (lf 864780749122306076)) (node (node (lf 6107144219) (lf 12818571276) (lf 6107144219) (lf 6107144219)) (node (lf 14295801989) (lf 1098953083654012936) (lf 14295801989) (lf 14295801989)) (node (lf 1121531563521802424) (lf 909834881834975280) (lf 1121531563521802424) (lf 1121531563521802424)) (lf 981891933633462330)) (node (node (lf 12953329821) (lf 122605478903828) (lf 12953329821) (lf 12953329821)) (node (lf 8929206034056162730178) (lf 108856349065228) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 3326245) (lf 972892981789605962) (lf 3326245) (lf 3326245)) (lf 927820696397660176))) (node (node (node (lf 11208417415) (lf 113260972589096) (lf 11208417415) (lf 11208417415)) (node (lf 26941189365801) (lf 14967046192) (lf 26941189365801) (lf 26941189365801)) (node (lf 68725718605853) (lf 9002839851673342902292) (lf 68725718605853) (lf 68725718605853)) (lf 3375481)) (node (node (lf 10738606216) (lf 113261912113206) (lf 10738606216) (lf 10738606216)) (node (lf 9224227824150620029082) (lf 122610311200848) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 16577896691) (lf 891816085010481188) (lf 16577896691) (lf 16577896691)) (lf 100066497314860)) (node (node (lf 51129237069837) (lf 1004403881100640264) (lf 51129237069837) (lf 51129237069837)) (node (lf 4765294601) (lf 909801896485978120) (lf 4765294601) (lf 4765294601)) (node (lf 1056887) (lf 120960775323696) (lf 1056887) (lf 1056887)) (lf 981902379597906006)) (node (node (lf 30239724216359) (lf 1004418175557320724) (lf 30239724216359) (lf 30239724216359)) (node (lf 121510599237843) (lf 103358119936012) (lf 121510599237843) (lf 121510599237843)) (lf 3326259) (lf 105557411594264))) (node (node (node (lf 92368641532038) (lf 11677319212) (lf 92368641532038) (lf 92368641532038)) (node (lf 133603213631667) (lf 1004411580903374904) (lf 133603213631667) (lf 133603213631667)) (node (lf 778319) (lf 7748542319452104507412) (lf 778319) (lf 778319)) (lf 3408255)) (node (node (lf 46731190542357) (lf 117661569302606) (lf 46731190542357) (lf 46731190542357)) (node (lf 105565801365660) (lf 74770012012552) (lf 105565801365660) (lf 105565801365660)) (node (lf 136905641320661) (lf 7231952430489609371686) (lf 136905641320661) (lf 136905641320661)) (lf 954870335063883822)) (node (node (lf 990895282853224596) (lf 990866690986729480) (lf 990895282853224596) (lf 990895282853224596)) (node (lf 981897982089117834) (lf 9002902895471056437256) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 3260675) (lf 8117477220718175928376) (lf 3260675) (lf 3260675)) (lf 756683905188560912)) (node (node (lf 22542605918217) (lf 122608700391460) (lf 22542605918217) (lf 22542605918217)) (node (lf 121510330671253) (lf 1098979471933243404) (lf 121510330671253) (lf 121510330671253)) (lf 3162439) (lf 105559559241752))))) (node (node (node (node (node (lf 286739) (lf 136347495694360) (lf 286739) (lf 286739)) (node (lf 26940786647049) (lf 6375997476) (lf 26940786647049) (lf 26940786647049)) (node (lf 9002984002601856041108) (lf 118759872757772) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 3457353)) (node (node (lf 5033287691) (lf 95665833492524) (lf 5033287691) (lf 5033287691)) (node (lf 1089973376418857106) (lf 118760075100216) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 12986944728738600452128) (lf 118757188567060) (lf 12986944728738600452128) (lf 12986944728738600452128)) (lf 10939924496)) (node (node (lf 117108525670547) (lf 14227865684) (lf 117108525670547) (lf 117108525670547)) (node (lf 516155) (lf 891787497707765768) (lf 516155) (lf 516155)) (node (lf 16645005524) (lf 972888581327110182) (lf 16645005524) (lf 16645005524)) (lf 12215148598)) (node (node (lf 188431) (lf 105013292728332) (lf 188431) (lf 188431)) (node (lf 1695823) (lf 118756383260680) (lf 1695823) (lf 1695823)) (node (lf 3260681) (lf 1098997068683182136) (lf 3260681) (lf 3260681)) (lf 7822176171160722800656))) (node (node (node (lf 1089541) (lf 102265050841116) (lf 1089541) (lf 1089541)) (node (lf 90068884532266470469812234) (lf 945860936248999974) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 136903762043093) (lf 909808493555646484) (lf 136903762043093) (lf 136903762043093)) (lf 3359067)) (node (node (lf 9731956875) (lf 981890277923356716) (lf 9731956875) (lf 9731956875)) (node (lf 66524816023607) (lf 1004423676336767044) (lf 66524816023607) (lf 66524816023607)) (node (lf 133056343589026) (lf 846770192460890148) (lf 133056343589026) (lf 133056343589026)) (lf 107214866432024)) (node (node (lf 14429905047) (lf 864791192335286326) (lf 14429905047) (lf 14429905047)) (node (lf 106115624272032) (lf 747672307484622856) (lf 106115624272032) (lf 106115624272032)) (node (lf 13872528070710259515448) (lf 891813885987192880) (lf 13872528070710259515448) (lf 13872528070710259515448)) (lf 1597564)) (node (node (lf 8191210140627507527822) (lf 6375997452) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 50033618231379) (lf 81369229328396) (lf 50033618231379) (lf 50033618231379)) (node (lf 3391773) (lf 1098997069488488516) (lf 3391773) (lf 3391773)) (lf 113259361976336))) (node (node (node (lf 2617319431) (lf 963862685005742120) (lf 2617319431) (lf 2617319431)) (node (lf 1433647) (lf 107764957872176) (lf 1433647) (lf 1433647)) (node (lf 9224371956933029675210) (lf 882786895388868628) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3195235)) (node (node (lf 44532435656717) (lf 100067235512366) (lf 44532435656717) (lf 44532435656717)) (node (lf 136352328261800) (lf 1004423676739420234) (lf 136352328261800) (lf 136352328261800)) (node (lf 8255266891) (lf 118759201587236) (lf 8255266891) (lf 8255266891)) (lf 11275624488)) (node (node (lf 12550643867) (lf 860268901815189512) (lf 12550643867) (lf 12550643867)) (node (lf 6912925767) (lf 765686706665242632) (lf 6912925767) (lf 6912925767)) (node (lf 16846315739) (lf 108857020432432) (lf 16846315739) (lf 16846315739)) (lf 105564056027200)) (node (node (lf 417827) (lf 860288693830090772) (lf 417827) (lf 417827)) (node (lf 1744981) (lf 828753594659684364) (lf 1744981) (lf 1744981)) (node (lf 3309863) (lf 9003002010946742485066) (lf 3309863) (lf 3309863)) (lf 864776894657298456))) (node (node (node (lf 22541666230281) (lf 7084369471799921393704) (lf 22541666230281) (lf 22541666230281)) (node (lf 35737416622097) (lf 1004410480989077554) (lf 35737416622097) (lf 35737416622097)) (node (lf 12839366271999406669852) (lf 7305793440084505690132) (lf 12839366271999406669852) (lf 12839366271999406669852)) (lf 3539321)) (node (node (lf 5570207763) (lf 116560715481146) (lf 5570207763) (lf 5570207763)) (node (lf 68723839311931) (lf 1004423677276291154) (lf 68723839311931) (lf 68723839311931)) (node (lf 16577880243) (lf 118760812396580) (lf 16577880243) (lf 16577880243)) (lf 113262784528428)) (node (node (lf 51131384569869) (lf 909832137216704520) (lf 51131384569869) (lf 51131384569869)) (node (lf 180325276237832) (lf 1098953083654111240) (lf 180325276237832) (lf 180325276237832)) (node (lf 2023647) (lf 7305793459875714990136) (lf 2023647) (lf 2023647)) (lf 136352529055840)) (node (node (lf 88859811120682653817520134) (lf 1099000914557960212) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 121510330785941) (lf 14495907852) (lf 121510330785941) (lf 121510330785941)) (lf 3309885) (lf 819750793317302296)))) (node (node (node (node (lf 1204357) (lf 92369446043676) (lf 1204357) (lf 1204357)) (node (lf 10920724719606218145800) (lf 14497079332) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 12618104422856248573974) (lf 14496169996) (lf 12618104422856248573974) (lf 12618104422856248573974)) (lf 3293515)) (node (node (lf 13624500363) (lf 13825065004) (lf 13624500363) (lf 13624500363)) (node (lf 93696104730989123407855638) (lf 105015977574460) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 843877) (lf 8117513229723985657876) (lf 843877) (lf 843877)) (lf 954870333050617872)) (node (node (lf 116558232961156) (lf 136353804124246) (lf 116558232961156) (lf 116558232961156)) (node (lf 1564859) (lf 118756382703624) (lf 1564859) (lf 1564859)) (node (lf 16712130803) (lf 909820588183650346) (lf 16712130803) (lf 16712130803)) (lf 12886237248)) (node (node (lf 1319055) (lf 105014500835340) (lf 1319055) (lf 1319055)) (node (lf 61028197556295) (lf 8117513223126915891208) (lf 61028197556295) (lf 61028197556295)) (node (lf 3293453) (lf 972886384317087812) (lf 3293453) (lf 3293453)) (lf 783705503087034384))) (node (node (node (lf 4630585349) (lf 10469769244) (lf 4630585349) (lf 4630585349)) (node (lf 102266058326154) (lf 1004423674323501094) (lf 102266058326154) (lf 102266058326154)) (node (lf 136354006221012) (lf 990873288056274964) (lf 136354006221012) (lf 136354006221012)) (lf 3244381)) (node (node (lf 11745222795) (lf 954876376337989676) (lf 11745222795) (lf 11745222795)) (node (lf 35737953443865) (lf 1004418178912763974) (lf 35737953443865) (lf 35737953443865)) (node (lf 6912794663) (lf 118758664650788) (lf 6912794663) (lf 6912794663)) (lf 117660831105048)) (node (node (lf 31337759285257) (lf 1116998268757999680) (lf 31337759285257) (lf 31337759285257)) (node (lf 680003) (lf 846751500763168776) (lf 680003) (lf 680003)) (node (lf 16712130805) (lf 118759604289584) (lf 16712130805) (lf 16712130805)) (lf 981891933365026870)) (node (node (lf 6509830173) (lf 14496292876) (lf 6509830173) (lf 6509830173)) (node (lf 102158438020455122562727954) (lf 1098959680723648524) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 3490079) (lf 9002920943954426413126) (lf 3490079) (lf 3490079)) (lf 7084369458605781860368))) (node (node (node (lf 4765048839) (lf 95668786282536) (lf 4765048839) (lf 4765048839)) (node (lf 91277957943850287122169870) (lf 111063492804656) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 9224371956382669815962) (lf 945837291111579668) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3285391)) (node (node (lf 82209907429036952849072140) (lf 9150404811357684154414) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 94905178124558541550600218) (lf 122609640030288) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1990771) (lf 909828284765110308) (lf 1990771) (lf 1990771)) (lf 927848736896958504)) (node (node (lf 12550627467) (lf 860278797419986952) (lf 12550627467) (lf 12550627467)) (node (lf 118211393151111) (lf 972870987127537672) (lf 118211393151111) (lf 118211393151111)) (node (lf 68727732084829) (lf 118760812396592) (lf 68727732084829) (lf 68727732084829)) (lf 113260637192270)) (node (node (lf 55528357437477) (lf 891817739512496148) (lf 55528357437477) (lf 55528357437477)) (node (lf 64327135158341) (lf 828755793682972684) (lf 64327135158341) (lf 64327135158341)) (node (lf 3195179) (lf 990910679370924114) (lf 3195179) (lf 3195179)) (lf 92361929850904))) (node (node (node (lf 79790579942186610048679940) (lf 864783493874843688) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 35737416572945) (lf 118760075051058) (lf 35737416572945) (lf 35737416572945)) (node (lf 14832853149) (lf 9002893894868871446548) (lf 14832853149) (lf 14832853149)) (lf 3391869)) (node (node (lf 10134659219) (lf 116561118134336) (lf 10134659219) (lf 10134659219)) (node (lf 68723839311917) (lf 122610312216668) (lf 68723839311917) (lf 68723839311917)) (node (lf 9224480056519836713138) (lf 134154915053604) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 6442811427)) (node (node (lf 121508719730843) (lf 122604673957896) (lf 121508719730843) (lf 121508719730843)) (node (lf 12175256455500754599946) (lf 828737103596027912) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 8658067553) (lf 891813886658396216) (lf 8658067553) (lf 8658067553)) (lf 9663873040)) (node (node (lf 8486322024707362447522) (lf 12818186276) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 121510599237829) (lf 882806686598234124) (lf 121510599237829) (lf 121510599237829)) (lf 3506497) (lf 13825064984)))) (node (node (node (node (lf 1204359) (lf 819740897712635932) (lf 1204359) (lf 1204359)) (node (lf 12416524425) (lf 105014500917286) (lf 12416524425) (lf 12416524425)) (node (lf 119311441649815) (lf 134154915053580) (lf 119311441649815) (lf 119311441649815)) (lf 3227987)) (node (node (lf 9887652990688889487364) (lf 16643981356) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 7010591510958326464662) (lf 1004411581708681284) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 942183) (lf 765703198936973348) (lf 942183) (lf 942183)) (lf 107213658325016)) (node (node (lf 1677910023) (lf 16643981408) (lf 1677910023) (lf 1677910023)) (node (lf 35738222010417) (lf 6272559592575707807752) (lf 35738222010417) (lf 35738222010417)) (node (lf 16577880279) (lf 990885382684278826) (lf 16577880279) (lf 16577880279)) (lf 14362894422)) (node (node (lf 1269903) (lf 105015708942348) (lf 1269903) (lf 1269903)) (node (lf 122059683872910) (lf 747678904554258444) (lf 122059683872910) (lf 122059683872910)) (node (lf 3178773) (lf 8117477227315245695044) (lf 3178773) (lf 3178773)) (lf 954842291477250064))) (node (node (node (lf 2483200005) (lf 864776896805077020) (lf 2483200005) (lf 2483200005)) (node (lf 26941055131661) (lf 882810541734133802) (lf 26941055131661) (lf 26941055131661)) (node (lf 51133398278219) (lf 747678907372978196) (lf 51133398278219) (lf 51133398278219)) (lf 3375457)) (node (node (lf 13892968591) (lf 981901273039798316) (lf 13892968591) (lf 13892968591)) (node (lf 106115288719529) (lf 1004423676470984774) (lf 106115288719529) (lf 106115288719529)) (node (lf 16577781959) (lf 108856349163556) (lf 16577781959) (lf 16577781959)) (lf 13087244312)) (node (node (lf 10330428900450345582600) (lf 1117005965339394126) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 1728707) (lf 945830694041714696) (lf 1728707) (lf 1728707)) (node (lf 16712114361) (lf 118759872757808) (lf 16712114361) (lf 16712114361)) (lf 864793393975787578)) (node (node (lf 6509830161) (lf 134153237331980) (lf 6509830161) (lf 6509830161)) (node (lf 120410819158163) (lf 101158828146700) (lf 120410819158163) (lf 120410819158163)) (node (lf 3227941) (lf 990910678565617734) (lf 3227941) (lf 3227941)) (lf 9150449830861283524624))) (node (node (node (lf 13355786375) (lf 100066832859176) (lf 13355786375) (lf 13355786375)) (node (lf 104465350082726) (lf 115461539381296) (lf 104465350082726) (lf 104465350082726)) (node (lf 53332555816989) (lf 7453313349478921994260) (lf 53332555816989) (lf 53332555816989)) (lf 3309941)) (node (node (lf 9731948680) (lf 927837187193028654) (lf 9731948680) (lf 9731948680)) (node (lf 138001394393259) (lf 14967046224) (lf 138001394393259) (lf 138001394393259)) (node (lf 7852679219) (lf 990893079265738788) (lf 7852679219) (lf 7852679219)) (lf 107213659013160)) (node (node (lf 1286173) (lf 860285394489851912) (lf 1286173) (lf 1286173)) (node (lf 1035945575395639430) (lf 846751500763267080) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 114852675792889672658288700) (lf 120952453726256) (lf 114852675792889672658288700) (lf 114852675792889672658288700)) (lf 981901280086278228)) (node (node (lf 10773348921001831055364) (lf 81369229680660) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 51132995510293) (lf 93463857414156) (lf 51132995510293) (lf 51132995510293)) (lf 3162419) (lf 1116985074618007576))) (node (node (node (lf 79174032212100) (lf 7896134297435675148328) (lf 79174032212100) (lf 79174032212100)) (node (lf 11289668611578869858322) (lf 882810542673657912) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 794719) (lf 972886381095862292) (lf 794719) (lf 794719)) (lf 3539325)) (node (node (lf 14161436819) (lf 136352327729216) (lf 14161436819) (lf 14161436819)) (node (lf 106115557187741) (lf 666607512983797768) (lf 106115557187741) (lf 106115557187741)) (node (lf 13724918087124272316500) (lf 828753594659766310) (lf 13724918087124272316500) (lf 13724918087124272316500)) (lf 11678277678)) (node (node (lf 990879889489084564) (lf 118760074706952) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 14698537163) (lf 891787498379329544) (lf 14698537163) (lf 14698537163)) (node (lf 8657838145) (lf 9002902921859335503928) (lf 8657838145) (lf 8657838145)) (lf 85771570872336)) (node (node (lf 1384489) (lf 105015708942372) (lf 1384489) (lf 1384489)) (node (lf 119311307415701) (lf 945857082320945164) (lf 119311307415701) (lf 119311307415701)) (lf 3260741) (lf 100062001020952)))) (node (node (node (node (lf 1597579) (lf 85768349777948) (lf 1597579) (lf 1597579)) (node (lf 58827026571307) (lf 882810541465698342) (lf 58827026571307) (lf 58827026571307)) (node (lf 8191327264458147414166) (lf 801722100888141844) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 3408215)) (node (node (lf 3154255887) (lf 100062001020972) (lf 3154255887) (lf 3154255887)) (node (lf 9076653868811560468630) (lf 107758515519556) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1892547) (lf 91264834125860) (lf 1892547) (lf 1892547)) (lf 1335320)) (node (node (lf 12282159251) (lf 7822284278442500816950) (lf 12282159251) (lf 12282159251)) (node (lf 106115557171361) (lf 666607517010395144) (lf 106115557171361) (lf 106115557171361)) (node (lf 2039929) (lf 97861903990832) (lf 2039929) (lf 2039929)) (lf 1597536)) (node (node (lf 1564823) (lf 122608700391436) (lf 1564823) (lf 1564823)) (node (lf 5436465169) (lf 828743699054886924) (lf 5436465169) (lf 5436465169)) (node (lf 3375385) (lf 1098986069003206724) (lf 3375385) (lf 3375385)) (lf 7084333429808762830864))) (node (node (node (lf 13221568645) (lf 11274649640) (lf 13221568645) (lf 13221568645)) (node (lf 33538393350181) (lf 105015306240048) (lf 33538393350181) (lf 33538393350181)) (node (lf 104576584825608357357895706) (lf 765693305882492948) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 3490145)) (node (node (lf 44531361898509) (lf 119855089664044) (lf 44531361898509) (lf 44531361898509)) (node (lf 105565532897448) (lf 111057050402890) (lf 105565532897448) (lf 105565532897448)) (node (lf 1892521) (lf 14495907876) (lf 1892521) (lf 1892521)) (lf 981891931620196380)) (node (node (lf 6107127819) (lf 12818571312) (lf 6107127819) (lf 6107127819)) (node (lf 116561454579844) (lf 747672308155727880) (lf 116561454579844) (lf 116561454579844)) (node (lf 2056315) (lf 107757508788272) (lf 2056315) (lf 2056315)) (lf 107214866972730)) (node (node (lf 12953329809) (lf 860278798225293332) (lf 12953329809) (lf 12953329809)) (node (lf 8043744303020015894674) (lf 5369004044) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 3162407) (lf 8117513259410799607882) (lf 3162407) (lf 3162407)) (lf 981863890047156240))) (node (node (node (lf 13355901063) (lf 116559507521576) (lf 13355901063) (lf 13355901063)) (node (lf 35737416622125) (lf 122610311200816) (lf 35737416622125) (lf 35737416622125)) (node (lf 68725987057749) (lf 7453331363877431509012) (lf 68725987057749) (lf 68725987057749)) (lf 3424633)) (node (node (lf 1204243) (lf 116560447045686) (lf 1204243) (lf 1204243)) (node (lf 9224227823600260169882) (lf 134148203995216) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 16846332147) (lf 103359462211620) (lf 16846332147) (lf 16846332147)) (lf 107214597963820)) (node (node (lf 18143888187405) (lf 882810539452432392) (lf 18143888187405) (lf 18143888187405)) (node (lf 5436399625) (lf 74772159791112) (lf 5436399625) (lf 5436399625)) (node (lf 1056879) (lf 134154915053616) (lf 1056879) (lf 1056879)) (lf 117660831187030)) (node (node (lf 56628003282983) (lf 118760074805268) (lf 56628003282983) (lf 56628003282983)) (node (lf 119311307530437) (lf 107756703318028) (lf 119311307530437) (lf 119311307530437)) (lf 3359031) (lf 6442811416))) (node (node (node (lf 92368641532036) (lf 837765192095219756) (lf 92368641532036) (lf 92368641532036)) (node (lf 133602945163411) (lf 1004413779926663224) (lf 133602945163411) (lf 133602945163411)) (node (lf 1827035) (lf 972888580119150612) (lf 1827035) (lf 1827035)) (lf 3473791)) (node (node (lf 10182981046451145187346) (lf 119860592590926) (lf 10182981046451145187346) (lf 10182981046451145187346)) (node (lf 12685099164) (lf 801715503818178568) (lf 12685099164) (lf 12685099164)) (node (lf 136355885498580) (lf 7305739406784581795878) (lf 136355885498580) (lf 136355885498580)) (lf 963877534318641198)) (node (node (lf 270363) (lf 990896930509520904) (lf 270363) (lf 270363)) (node (lf 1663173) (lf 909801896888844296) (lf 1663173) (lf 1663173)) (node (lf 3285391) (lf 9002920936257845018680) (lf 3285391) (lf 3285391)) (lf 6420223621556246741008)) (node (node (lf 31339370061863) (lf 108864469516324) (lf 31339370061863) (lf 31339370061863)) (node (lf 134705007206549) (lf 882808885621522444) (lf 134705007206549) (lf 134705007206549)) (lf 3260743) (lf 1116998268757737496))))))
set_option maxRecDepth 524288 in
private def p19596 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x75e0e081d683a707040e941d98382076213dc1c704f517ce1828dd686330c1418c433b86520cea1d6c32f07590d2e195834a87530cbc1d443ab865e0eaa21fc479087d10ee23c843a8b5b17cc2d645f18be617c20c4c641031117a6320862a8b4719042d145bd8bd216f22c8c5e90b2117762f485dc8c6718d4319458f8c6a163a265c6510995184e32886128c0f194430346218cc21882302c6610c09193e338866e8c5319c431446478cf6191a2bec67b0af9189e33d86268c3b19ec30e45e38cf6178a2efc67b0bbd193632786548c63193c318462f8cb618ba305c65b0c15175632d85d48b1b196c2c646458cd219122bcc6690af1185633486148ac319fc2b0464b8cfa1582324c6810ac1191e33c856089971934265449b8c8e126a322c645093516c6325849a8b5f192424d41898b5e06222d6c5b1031116ae2d681888afb16ac0c440098afa00222bcc57900110b3618382cc859f0c1c167443d88f210f2206c47b0819103e23d840e872311f41c8436f865a0dba1b9c32d06e50ebe19783ae9cb311dc244448588ee1212243c477090d31ae0dc8c6a867f0cc419f4e4b8392392a727c3371c9d37a625d8de8863b15dc18e4e31899238c2724c1bf1c51387e2768e1e9c130ca47044e1388fe384a12bc31304ad08b60e5822c8457072c115444788fe111a1bec33506f90e5624183948733120c1cc429986220a6214ec31105390a7e188829e877b0cdc1de42df861e0b7a16dc30f05b507ce0e481f283df07240f741f5839207d2117c1cb045d0a060e68280878b0cdc1e243bf866e0efa1abc33306ad109624084248847120421144218902108214bc311052d0a6e188829a9bc70c3c6f14289839a0a22141c1cd05050a1e0e682868463072c118435586660d521a8c33306a10d4e199835287870cdc1e1441d8902107220fc481083d0c8e186832286430c34190444f88fe113a225c47f0895112623f8448889b11fc226435986660d6271ec3371c911ffe0e58e3c894b12943ff4e05890238120bec1cd02f938361888e0c80bb072402e4e578c76168633085a09cab127428045cb8cc2172a312c6410c49178633085e09ca713dc2fc86569ca3166c32b435980c212ec1ac4dd3816602bc0124c8d893e006c0f84c6b88ee15dc244487198a634e40b08be888c315dc23080fd0faa386c4384925924a0f4c1e78c6a924b32341ed8da087830cdc1e0425b862602ac12d4871835a0b9409d81688c3f15cc23d8545074e189c314867b0ce218dc30f8489030210322d4c5f30b5121a60dc88688a8b05042a283a70879123623b848c867f00fc19f4867896a130a3f9c63b0cbf198432f47d588ee06bc23084888fa71fcc43387d5054e1f4a433c2b3055a219a3f9c2b505560ac43f947f9992a36a41e88dd2878313b41e047d78ff21f5a1e0c0f7078121a623b85770912384418d47ff893e006c0f942dd861e0b723fcc7f9055e0a9443447f990e20aa449247d78ff21f5c15187fe9c9f03d41e14e4d8026006c03a4e4b80aa07ca724c47f09020ef213cc1c704f1391e19b80f50781391619b83c08b1318d42c44e43807a01ea720c29d024601ea6cfc33309660d526c9cd931b320e246cf4e3f839212d40f74e3d811e08ba71dc1bb01b138e6189825a8447071404182229c6f2fe40978baa9c6b38d45aa80c317b538d606480cb160138ce7198e3511b60acc4704e35854a0ab447b4e338fe21fac15387ec9c63071404482268bf318d42fc459b8c6a166a717c3f10a0d38b619481631c1219ac2fd859d8bd21672715c49d0a99379e25d8de69c5302ac06c4e278ae20c62712c1bf0649388e06e85968baf14cc2b540dd8cd2175a06bc0dd031e035a710c0ad01a9387e07b83c4851f0c24147431d860a0c726f4c2931bcd09fe0128de904fe0a6a2e8c67b0ba138760c881a301a9386e31c85a78ce2169a70cccbb19f207f45af41f1839207c26f3c1c91bcd0c9e18682b9064d385e1868326819f06140674e15827a10fa1cbc483016e0e5a709c547076a112a708c5ef0c7f190431f431d83720c72142c47f061e152c2b5417d89da03dc14240d3837e034a0bdc17b031605f2335c3db01ca040a2c2c5b50cd616122cfc61d0cf6167a707c1570219383628e81270535182630486690be9382e00a800d00ed3826254803907b60cea703c3d301ce040a702c51d024e1082701c1031c0316e42ccc64f0b3137fe30486690b1514be297856a9bfb046c2848dfb826a37e62958df78b4619043324295831e096a03fc5df0cf6197203ec07f001601f2078c5310ad5017625a8213052a01740f940ef81e203bc0d34259862609621cdc4830735377e0e68dde8b93120c1cb45838b06172230cc6530bfb19a4304457b8af617f22e6c6690b9915fe2bf86188bb715fc2ed460f8c16196c30b45c18cd6170212ac31304a916062c0860e8b9f170433585ce9beb0fdc6f945bf8cd216fa6f9c331067d37c607a83e3022137be31e85958ca216526f6c1bb02ed37ae0908125004937a6091811f00490c9618683249bcf01840f94de588fe0ddc1cb4de385ee06f4192431b860a0c6a6f0c07100e600926efc0f309c60a126eec18f032e05e20eac1c103a9376e0e4849d04fa07d26eccdd91bb600a40168b949bb7376458a803315ed37660158031006e2be26ebc1b90631) (ReplayFast.packedGroup 6 0x2fb622f81b51211246e0798280922f049c21149099cb2330c2ab48f78ade375a474cdd31c71232e05b8e38912f0e5c3ff807290d3005c0854865823a143433f4831856e385a3d6c24f02d51c8e12785568be307a412b42ed83d238e40ce829c826f12ec030835680e702dc12c40718be21eb40388e2511ee01cc09b81bb05da20c2039c1370be21eb40c780711c4a23dc03980d7112e097c13488cb10ca38e40f482111c660c6e5f68241199104de2f887ad00e2389447b872300e704dc2f887ad1cda01cc18d47f1861e1fc23eaccc31cb104de48b891b026e23dc3ea883100e223a23eac917026e23dc41887d505db0bb444b47d588a204dc43488f6826f34e448440fd835e03f409b87d492131eb42f8c31b0746245a18dc5f10636398c47b890903761c8e71488cb04be225a33dc1b90cf51c86079810e8be3242418d81bb00e21c8c3908e3b01ae065c05380a902ea00f401281070866355218dc91b10620c6c038889705e630141208cde863720c473b88310636033c48b431b8c8617c418d88f71cc7242469cc0711c4918a6314863892131eb448488f7112e01c41368d38921301c433489089a7334d465d824517c524263d68071064a0c8c0c78897121209ac13088651196084c71c490990621eb444b809317c505160a181450049240e08c813491d3118c1788d38826f395c09b48e18a2e15aa3f8c54905ba139e273856a8cd306f419246558af216cc0ec431b85e215c418d40cf88c615bc245407180e219a447081bb01b202b44818073873a245a038c65511ee19a447081bb019e1c8c3908e2901ae0364465807100e6065c0538025112e097c3f881771aae041c07a89091aa60f246f98d3e8fe319a447081bb1c52232c32a88f70fe206cc44b825f05c2114433d89168cab19a417b88e9112e23840dd865501b2232c053821d046232b46888bd784822f5a470c9171d061eb448b8e6311c223dc13688969cff08741674e6391c223dc2bb81b71cc5238633480cf037a385c48d82a1056e1fc42b788e1023239f60db80691cdf123472b81349cc70b847168e628b470c642d181349c5b17bc31f848c8cd3246c4188917112e0c043f886690f5a39fc44b80cf0fe219a43d684630ade06bc245863b0b4206fc70b82b711c20a843f88119035e04d403180d68cef152c227466988c615bc1d18093035e0b8424586390c7a169c2ca816b030a01a406645d18686143408e840e8b532efc5eb823317c5036e05480da849f16a433b40cf849e19a4067886511ee17447374913828210fa334c917049e3a0c0dd8e7c8ba3098c13788cb0f5a0c160558e3a849f0c04067c91b1d02033c17b8865112e06f41868917060a093c3d6826b1aae117c22a8909122605243f88a5500ce38b45af424f837a093c432430585ee23a444b81bd060a245c43282e108a2093c3d681b704d62f8c11d8e84849f23a444b8e4901b2232c053825d043a08c468840cf9d02246c4188897019e093c3d640cf90ca09ac067424f922e246c7408831035e15bc231848b060a225c31b85d1037e399448186691c92232c05284cd049e08ec5f14e858a8615bc237891302820b3c2f2863f1cb13a0648b8e811d070e8c3d64e81922e39fe0df8e7d9cca0e744814e7b81a2165431e848c9baf375c24540cf922e06dc2b782e108c6122c31c863d0b4e16540678093112d033e067816a9cdf23dc73788649cf312d40f84e7783521fc2334c89710ca219c3344e75827a1174739c541087d39c62f486749cdf1fc416382af1a5539b64818e6b83763992734c1530a961132733c0fd02d1399605680d89cc715dc18d4e619c3605aa72dc0ab04b119ee2bb831b1c22122a2adc0ad1bc90c1633d84510ab6246c48b845f08aa2424489847f029215bc43282e10fe201b40da83050f5a0e8c246863b0c7a190c2d085950be2396c47b889704d603440c381bd1c2e0a8409a43058fe206d443281bb02ee03ec084830511ee0c3406b868100f50c161578305026e168e2d185ee9cbf0d0c1b3467b8fe2246c43282e1122e15bc0da8e590c8617c433d88f71cb70abc2f9467b9236245c2b787f1036a396431c864f0ab60b8417b88e90cf3150c2ac455b860221943f8855b0cf2385c0df807d0cf509462668250921f12cc261455b85420b0c43287f100da20c40d4891b05c2245c2b784631cb218ec31b86390b42189c3278135026e044c0c1811b01f603f448789090a3a396c2128e5f1676015c03d803f081213c42ad4e5f8fe2118c0d4856f1cb218e432782e11212118c2b7846b122639762a085589cb70e941d889131c83150421e4e2d8d0201d4713c10902ed192e327864a9c2b39646ebc5591987193c31c47d78c8e18da3e9c1bd1c2d1a060288053034d19fe0c486488cfb005403a467b837e1eb40338b288cf3385c0df87ad04d6225a338c5410c6919be65a84a9198519ae2318e588cd3097413588cb04b61eb2330c0f709da0a1a13fc31104fd187e284861e8cb70c4472044898ae6122232ac1bd1c51151623c85448ca31f4c3eb4305860a389a320c0391c5918d623c8e14852b064414a462b807219aa13bc1c704ed07460e081d0849f0c2c1274227838a089a112c1c504490dd61968374891711dc245429186120a420f3c1c303cd078e0e181e283cb070c0f24251861609421b8c32d06e1)) (q (ReplayFast.packedGroup 6 0x8542c481c1096a07d400b804500163aa42d985bb12ee255c4af857906fe250c042896692ef25c454e8a9485130c4401383131c7e08544b1858903ee0a240eb4589806e3ab44a342898512009c18883131c7e084c10a858912ed25fe1fa8df292af03940738ecd12ad25de505895a8b1316ec2c4828912c6009c1888313096a07d40228e3f03ee3aa4756896b12ee0d744e7812f1d8925de0138963051216ec2c4896b06220c4c71f8ead096a07d4022800b03ee25c452389cb025e01bc060899c92e3166c6f98977078e2bc44ef83e9025e25c45714977878e0fd41ef89e515d204bc4b8c0e7020125ae18883131c7e12d40fa800b04262a2c7618a771be60fd4543428992c60c4401383131c7e07dc4b58ead03ae258c4b585bb0bf225dc2dc864d0622009c1898e3f042625c453b8311004e0c4c71f8213096a07d40058df3150e0f1c1444977804e3aa4704835d139d25c62dc864d12e22a644b54971804e0c4418984b503ea002c6f983c709e20c4401383131c7e084c2b4830d051214f471942898622009c189819f096a07d400b800b1d520c3c2b48df307be1094218851f09ee133c1448a6c92d7258c0138311062612d40fa800b1c7e07dc10a8947006e075c2d985bb0b7218542cd85f90c9a38244af89771be60f1c1ef83ef12e225fc26a80e71c0e13e422e83ae92c70c4401383131c7e08547548ab11306257c4b1835b12d5260e4c189ff09560c4401383131c7e07dc01681d713fe00b455889830956009c1888313096a07d400b800b0b7617e454c8ed306752a662dd858f005a291c767899d01822a6404b4ab1804e0c4418984b503ea002c6fa8ab112ef0c4401383131c7e08544bb4ab1804e0c4418984b503ea002c6fa8ea915620d7c5694abb861a38ca4ffc02706220c4c25a81f5001638fc10a8ea913fe3b244fd8df5141d260e1888027062612d40fa800b130637d457880170016100408749839306009c1888313096a07d400b800b1c7e07dc10a89fb12be291c0168ecf03a216ec2c7895f0216055c4ce80c1153202624c1c02706220c4c25a81f5002e002c71f82151576260c08783f912ed3b4629a843295773aa4768835d15753b4e1e3810e9da30c4418984b503ea005c0058ea906ba2ac41fc810e9d9f08cc70e8a36953b0d7c54e4ecd861e0c4474c828909c62ba2505c311061a25dc50589829d970c441898e3f042a3aa44ff8ec986ba252a505c5351c6527ce07280e713e63a645054a998106021451b8eb315313b1e4f780c113150bd62a982f49d8b01bc1ae8a4b01822682761c311062638fc109821512b63aa41ae8a7a9d830ab4159889a9d7f1e4443e826711193af641e826710853aee07685789d7337dc0994eb78c9a13da311c62310ad2aa60058017021d2996187831115520a0c5324eb58106025a759c30f06263ac6047823094db135c26a8a6f07be29b2757c4c906e13ab6016802b13753aae2bc85b303ad16162c281d48ee711f405281888ee31dc415387729d530c441898ea7897601840fa4ea5810a3a6a751c4111d43015c1ab4e9f810a026a74ec5f906753a6e2dd858f0135140e29a85029d330c3c1888e9581ee13b41444e8f808237d2723c1d10b1a025a450c8ab054a228270ec30f062608aa4f4c2a7054a040472884f6804f009c4f4428389c60a0a518c2e511d528ae041809a8b1b16342db4a279d2a075a512c311061a0b02013c02714560c44186853b0581140e2708502906705d40b088279052209c1738832943f147c1604a1d806e040470081d69437104472349bf8822263e2598356929f136c07683ac804f2874188830d1c66009c29a8a2a8bd70fd419f402786220c3450e8e330ad228c429e894f137e17ac013803b1bea287a2f5ca1d14620c441868e33129e26fc2f58e8f1436135c255851f03ee075c2dc864d09ee0f1c4c7833f007a287c08783cf01ea289a4c7c2190bd5253e188830d1c6617ac7478a1b09ae12ac28f81f7006e075c2dc864d09ee0f1c1ed8a1f067e253c4c7812f144a3874061876e9d1f17ac0fb830f06220c34141817d1236138c51389bf14620f4c01b84ab03ae16e43268e8f0a3e0b047198a1c9d2f076474ac4f71c9f19342dc45eb8622393c18688db10ae0c4c2f54e9388023a460208df28bd717ac4634e4f86220c3415f8e4e9d1f0c3c1888283099e138c27b8a309c9f0c343118a1c942f138472746238c460a8c15487ec8c471f44152885a8bd7098c50b45df8bbe17aa1ddc49d06aa0eea275c1cb0392095a1ddc3bb0849139e27584e68c2700dc0e8455f8142188c30e86130c6e0e442af82909d1b054c2a5844a921315bc4844e8b814e02a4012457d8276150c166450d835618dc31e857d0b2a05640664291836e0e8c246411d8a1a047414842bd837e0af470b4e8988c605aa730c1af027a115c7308e589cdf0ab47374823855a04642858290903b207445f84571045207622a846310393a1e09384248f9b11543e64e858a8223da741c1b5026939be08c8e6e9d0300fc03d4e7b8762107273bc00d002a01ea737c5731cdb06d47374e63861e051c0d34e298a92129a481c0691205389e2388e2702860092686c0b7073132ce11d89ee926f32cc5ee823b1a1903be0b880ee8f831f041cf89369baf06dc73d4d39807a01da664c6130c79050e0a1810702ed) (ReplayFast.packedGroup 6 0x142c4ca4099813a000404c4ed780ae367a12ac0ab04a93b560428a0a859b0b340814ed3823639b2767c05706a93b36081800501353b2e0728dfc80df00b403745b1865e16c2505c1c71415078e26d81e284ff128413f4a9981062a624b3c03312cd1f362b687cc9d0b1154742455f873e157a744c1af1d112fb62b78bec920706c44814e7d874639f2701c4571c053b2601b81d69d8f0f3448f4ec5806a0cea244c47709113aa610a8ea883db048c0f645b5807616d250dc3e31435033e0d780ce8be715dc2f94a1787da285a761c0ad07313ab60c5819701b11b96372839d0de1255e25683d712ad200e1e988029d5700f408749178a3a245a754c53510cd3326258856a851f142c1474391891633241c84db78292112a6d9cdb71b6610dc6d647bf8f7e0e8c1cf89348f7f1efc1ce87b89b1f01b41548e8296f32de41b0835f1b1d2de65bc835b16e93a8e0ca818d02ed0eee00b812107753a7610b807c9d0f016c0d341ed83da0a72495c39f125524a61cf89289ca33944730ce610186032c5f34e61961e03245b14e519aaa393e5c380c1181d38f60dd80a9034d38be0728dd68b0b1e4444783a1112901be0fe858500dd388e01381fd03f2254a357c4e7050d04ce0d981328d5b1ab435784a69c4306ec7104e1f837a0c82701c13d035e05aa403c2a7054a201a401c037100537f626b8278923f039c48f4df589c614026ebc0371c06075a32ec61d0cb92c162b98e6092e310dc4b884929343075c2dc864d13412ba61e984f69563393c0eb4a9d80aa3a022d8c0ed09b616c254cc23d02ce026a4d4c3e513512a561f98808951703b413d43e782e611fc1ff8472877f0f9c1df45af874202846eb4007886e0cb4249860d0b0215fc2d78007075d282e1968a0b01da002253bc481090628b41ac8ab494db12042184a65945e0d6455b4a0b886e249a4ffc24114b9239e27188e6900713544018e06907311fc2418389086e20e2004c57f0011012e025857893f70f8c1df49f3890226864d084f693cb0fa44d449cf8902120c4cd49cb88fe120c4e3c08f06f926ee2718286919323242fd4809890210aa402c48108fe268a332c03b0cc9200e72884f88f931f24404880308c62012404c45708ba20224dbc9a3081126ce02a807a877f120423f83be9353138471e43bf81ea0efa4d1c3371c3d268628f84309337015c1a949978bda265632f852a8f9b11dc22f84f509121fcc29347c98f921f343e5498787d20cfa4c1c0e509ae0404711827a92ef013c0f2497189320eba4b3c24512cd25ae12281d892cf058470181d892bf021404b493d8ad610cc289842a91cf0b44143442f881610ba464c59d020118ae1d684f70816147c21745c38a3a3a1a2dac033005a2c120f1c0ed04f6078c0ec45a583ca09c42ea85c28b0f07e40ea45398b8216d224bc17305f50ef62dd85f905cb00ec256833a83c3262c0c481e1078e267401d84ad04ee0ef44ca89871336257c07281d90b6616ec06e859b0206059417289b304f60f9426d89a8877b0f1c256803b132a261c4cd895f136e03940ec84d70b6616ec2dc80dd0b36193413d862b05d613e213bc30f061a0be20f0c1e11339088625584d703ae09e40f1c0dd0b6507864c58189004e00ec2568995130e03940f0899103c6265c14681fb03ae16cc2df80dd04f2125c26784db03ce26a402789a1135a0c3c18984111c8a007411841e383c60f6c4d6893d136d078e256803b004e161c2d281d683c303940f18027061e0c4418988df11ce078446441e381ca12b401d83d107ae0f6c4d489b3135a26dc27081e3132e14e471741e3804e0a340fd81d70b6616fc06e85fd04f209dc24c849703c6079c1108045009e26842088353077a0e1c21a844106ea268a0f0c221095a00ec19481c303ba0784755492781da249a4b1c4ad12af00ec4ab492789b60eba3b9c7730c910b96165899101ca0ca41888313061a0bac172892711aa009c0e1830f062607842bc80810461257e11c8e1d1321255e2c381d8928f0b9c446493d8a72141a2d8c27b0bba16c248fc437075d24762598ea2831306244c542cd8af2165a13ac5bf03c9062613a8189095a12ac5324189928e26744a189871d3226a41e880e7127a00ec1878311061a135448e81d7031216ec2dc859b0c9a040408184f709f206a4166491d804e16960fc89928b1300ec2c4457d83fa075a166c2ad05660b34175891c859b13c474c8275061e0c4418682ad0566247448f813b081211440b585a50bc60b342be84d309f1251e14189b68ccb161c0ea41898312075a21fc21706220c34181c53b05890a0e18783110505062626a83d301ce0cbc01381c3060616cc2dd85b90c2a166c32683ad075e381c08084f709f2142408d854108ba04f40d4856d0a5637f433280470bd206242bc8087087d250e187831112351f9e15382b30fcd16260eb85879d3a16ea249c085086e0dca144c58b0bfa0dc2013c02706220c4c71f84b5042a084c0fb81f5001601144b18289129627dc4dd8ead025e27cc24985870b3204042c48ecb13f516261e38df289273b1c037428992c6009c1888313096a07d40058e3f03ee084c10a8589051212b4255894303a216ec24989cb128e25c44e349439c3a250c51a823b1325250e70e824104662642249c02712c60c441898e3f051212ac4b584ad0926))) (q (q (ReplayFast.packedGroup 6 0x10444b94f4588fa11e47a24f4981ca0a346fe4f4788f211ec26a83a89c1f383c04d4f45810a0dba7a1c16308cd3d0623c847b01ce0eaa316c36f0bfa18b226dc4db04f1088e12182cb0492088a2d5c3c912c5161e256858681c3038c07080e50b553cfe18885150ad53cf625e84a69e771e0403487d09e7301b4035876e9e6f146c2114f3585ae08ba796ce391e5a095a74bc4ab1d2d3cc63938f310e293b967728e389e67005405781f31c713cc627a807089cb13a4272856a9e5f145c2b584e908493cb6057822e91a7367c25988d300c238e2786c4b503e5137626f84dd0ad50846108807c9513084c4334a878a8211642aa4251814a0942288ca89150e069a287c5110a1e129a20dc11b1e190d5e20d805f06ad3cae28984229e5337cc1c24f27826e38e2792c4eb004a374c02a8e389e47004400c80788b1b16345154f2180b60e524a3c07900a2015c1cc405b86ae016c2e449099116251c44c41058372242207fc105000603fa78fc2951c2d358607380e51ac13c0e0b1816718891fde15782a30fed200e25588028c3f114c30f47b18ae61ec2147c2ad051d0eee28b83ba876b151c1da4eff8a3a3c0a6fcc4bb1bf13bbe02b8eee9d73395c14e4131836a04c22f6c00f002e01ea107c20f0b9617b264bc011003201ea5d8cbb1047a325a757c1630206001404a4e6f8476258a425c8430f9e0acc4254841908221243e78e6f109502260448eae9787091411c8bc29ccf082459f466f8cde12ac2568d4496b3135427c4847908e34fc7338b58908f211c733835b16b5211e4238b5e9ccf0d7c1b08d3a9c5b2d8c67d81fd197d37be6f78d5480df011c0374def96c60d846a14c8f985a04bc66a477589da1dd2636c0830476391a423c35d1a8d1f1e6928d2706ba2d520d6c1ad0f8d20c641887dc8fc320c442387e0926310cc428ceb9086120de15688508f8f1f1c41b492b991e0f3c63649099c5a0c72351c2b3054e1a8a41ac23b1dfd1f2e1f98432835b1f1c0d981ad0f9505a60b485588f6f13d422f89088cc319842e14743809e079a381c4651ccd19ae2b6866a8d2b1a543a182670e051ec62ba89308f5f115441a448d83721232245cdef09151dd607b83c28633142c15383188ee31dd43b882b3055a1eba3bac7b70eea0a943d847bd873a1ef23dac92b0f693c7659c835f19c93c6e78c80c1169e09245a24f19979609245ec4e6187460e7c48047a7873a1e9a727ce611c9d2a2e26b8a8a9e23395c14f49318ada24c25bccd811ad60d6c6b947d588c61f5218cc57506311f1e0dc81af036a1f1a13fcb79170e36741ae8db083db07b413f48378ffa06a441b4f058f160e743c248d380b60d52468c8d111a53bee7888ce89d8309045d54e89866a0cc41c24e57831a395a70dc3371d1a1d92463c2ad118d14ae284852a8c97118c70d8e8888db150432543b588da0ed264fc23f04862eda3f9c2ad0fe52d0e67481f91a1126565a18207193d01fe03f899489df0ee42774ebd840e2d12428c1190a162142375c3370666170c375412385360a6409181f09d1722644468f131029205e78988168b573bec2d5414388e2035c06c8ead028605dc01e8e8a9caf067406c47f3836a1e4c3f98573132916c60e385b09b6f0d542e147cd836a1f32294c7f30a51149e2b684f50a4d04c672b8130876b0ed46db41339bee04ca6c7c33706661bac2e186de91ab13f429e48a188421074092835490633b0445046f3906207a414a455d8d321a6c253452d8de21bcc25342558396072412a45298a5a157429448d1873a2342439c26310f921be045822c90ab21bc42a825f04ba21ca42ac8d504d22152437c887109a098c456424f8232363a0b4c24f02d1168e08d85a290a7214c12e886e90a7234c13488528fab1f5433c486f84be21ba736c56f1cd93ae61ef8424903f0bc440f488f873a223a428ceb90a4d1e7e168822a8f2715cc24647839e0a01c23bfc8510efe1e0c134825d0f3d1e0e3c982630f1d1dfe428877d0efe097c3c1485190a209ac13782651101214675e826d04c22142427c127053d1e76427826b04ba1e72427c78104c2213a78bc791107e099443e4e1b9c3639625e7cf17176e08cc5e74f17848208dc6524f15846e2eea787c23f04862f02783c1191e0d167e08d8f0f0b3e04d2789c46305e23842788c241181d3c3e08d8f0e851f04641474f0f86863c36284840e9e1700ec19d4f098a160ab42954f078aee39b26fdc50b023237ea782ce6f11113c0e093829c9e0300ec0eb427584ea16ca6f7cdef019925de25789769dff00cc77e8eb4813300cc04c8efd8b1a07523d6c13d0f5a397277dc5e1051d3be61ed89629def10cc21883dd08493bd6038876f055a1e8a779c20b03fe2c9a2d1c1b30b453bc61248c1a9ddf014c2124eed967233a41b08ce29bf301840f849979672080465049038a1637e448145df8aea06cc2ef4319932e0c62775c29f05853ba60648bc09dcf39dc1164ee580ba069a771c05500a60a7a770c5730c3b06d424645cf823239b20f2c5cf03c9180e30e8602904701846cf45df9046177c18c4847854e1f6a422c8471089198e29586070cc5211e1a188469dbf01b44214edb911a1f640d98edb11293b76038888d05661f62708cc6b1c2217ca76dc5771c5a17ca76cc1bf1c2d027604e848c932b142c295409d8c76) (ReplayFast.packedGroup 6 0x3ae22e6c8131e26220a230c463035e23da1ccc0571d0104e64e78333073214ec2598ed71db23a840568427192e03640c881bb127a38a409c86610fa2173442f880f08c22162330c26910e50e6619984b31dae3a840568c971cae036479e8399032213a4470461382320ab474145cd90a6212214ac295064916ae446879104de20fa2c6cee919d1125e2398384889733841208c0688832124421880b1e26213221dcf350ad50e66289842086ef032475a42fb845e08ac0458e38859703241208033010a391a141ce010c2509ee05685c882ff077446d41399d9e01f447a80ad0b9202b424188f90e221c3c1b5837706f223cc2a0845504f618ec31b85a10c4e10ec3388e73122620a40c1817f027223940dd8e21061e398c03186811c4e23bc1d388f10242049c3f68de111b604d4154885a84f70ddc47988f908aa15bc72c81b50fd909de0db8792844f089c3be806d0ed9089e03580690f9d088e28e884e80b307cc71f805904b1078e02a821500f505ae09d82eb02d5076622e87ac83130d3c1cc41798cc23832088c2171b01020e04182771521020e04189df05c20c3c0c88199061a20cc4d64083941e020c49081d901062484088840105c215940c8819908a214142708ae308960dfc4d68179158a059c21b882c8223020c490804105c206440cc818915c603d41f5811102f2020c1c1892083132bc41878311010624840138313061a06240ecc38315d9062625585531ea223e447188cd0cb223ac0ee85bd05c6074a041c9ad0106387451d8a0f0076009c187830d04760bec0ab8a590b1a161a041c223141e0624537803b095a0c3c1898a91135a091414181d90b76163c0418a3b0462020452c809701922b4a041c24503b216cc06e85cd01060b2c11381e31c6212645718ac504f613841f2844101be0f0a141caed141e088c01d84ad0aca066412281d90b56255c2dd8ae313be163c50b8a99089a3acc51d422384462bc2140c3d51d89088e5078281135a0c3c186828307aa2bb411184971521088e14183cf15c603d41e3818914de00ec1878313048a25ac2d985bb0b9a163c1118a3b046200340408e0e8447009c1118a58850738747378a3a8503283c0c48a6f095a0ce4013830f061a277c0f083db01ca259c54882fb02ae29640fc8dd683133a64571828315e213541e78339031200ec256819f061e068c0c8819906220c4c186891b0502277c20380df003a237c477823113d228ec288823b1281272e605835b1811238624088e0876f1274261414d829a0edc224496b895625aa4dac2151c7116b618481190b5926be013894b040227ba4cec2c7053926060fd81fd16a925e67338cf689b703b426d483186fa0e123f0c7e1106125ce6ce8dcd079e3722099c575023604cc295494187a6287c74b49338182025a490c99d148e38744908313146e08dc43e4921804e092451b47e1862a1f823fdc53509851e567818b9b02ca2f720e2c1c5010615e21acc3591425125624084830e050d661ac8aa7092a1fec4b1435989060d644c087fb1dae2adc1bf8add136a2b1c0d281930712248406c84830f2924860648a5e89c7085454e4495878e125457a8ed115dd12561ed83cf15de278c4fd8ae686b326d41ac8af50956138c5638921139628f424a883489c70d6457a84ab136a138c490c20714bd138e04280330ff607542dd858f012e12560608a5e86b326d401987fb0382297c10380c106b22adc19584e3158e02144908aa7012e24cc2c58579092a3a4c4f144e3939628f441a84ad06fe2a9a1acc207126600cc3fd848109060d6451784e3158e272c51e824903c9138e2718921154d138e042832d0666030449980330ff607044f28ae7012e162c2bc849501da278c53984010966138c4a049338902120c023804914c92486240848306ba1c0c55b47fb94be09044da47f589562ac45ac449581ce0394539880515cd123e07383d3044b13541d741e581061254248848f03ca089224ac1d504ea16cc24a85cd044909d613a81d48a8b11642a2474f831a385a391c513083913f627e84a68e0712cc1a84695837e0c82227c44f05660a9c3fa444f8ff60ab4490441f866a0ccc1ca43b989663a821d8c4650e461c0a06acf4f1e9a11f423d8477083e24cc3a7875101aa146c1dc84a681ab3d3423b847d083e0ec4227847b12663d3c73d8423067e06340ce80d5135e25e406187ba87730ee44b943b188ee11f420f847b12663d3425983b10d2a25ce28b88a08d2b11dc23e841f0ea21d3c25343b186aa002c7a78f4d074a0ec46f9897306c22a8a20fcf4f083e0ddc1ca444f95460d6c559441f9e9e0ddc227834d083e3d3c1dc83b1066e1a544a0cdf30022129a34ac397089e0d3420f84191e9e0cdc7a6847508ee2504551836112f217240c780ad1e46130c10b8e1714b61a542a3856a9e4713042b58f230a8d113e7a78377131d107e23d8477121a3d3c20f819d1bc9107e7a6841f1e9e10842b18de5032e0e4c227441f883e06741cc4903855a240a7a6c47908ee244423d8477121a3d347aa8477072a0ccc38e8f529eab11f423b89008cef054c33b498f8b920e5405a898e9ea70e542e48411069a065c22785478a8e129a7a8c4ab0796154c5ac4f4f88f211dc4884f4d88ee3d3423c89109e9b11f423b837712013d2e2588517094d25ce1a88ecf12f2)) (q (ReplayFast.packedGroup 6 0xcc419a80d11e623662068c4a1014213fc19a8337030206e46e083c901a211bc25080a109fe0cd40dc83371b820f241e883331b5e2b246e280d500e202841998335066e10b42e18395043615b40da86d30ec60a2c3a841b580e215b415886a50e5e06d45438cc309110ac6038856d01aa027428581410d561a9c145c38d08da2a1a0a0c50b0281086e3b486b70e6a15cc0da883683730284798418186660cd419b8181079e0d6c6d541818942028427f802300260cd419b8dc107a2043464140d186620cd419b8d971b7e0f3c6e3409d813a1aec0688e8882830ab43e640d188a201c4393856d0a860c1c050846f030203443a587590e5a11dc10d841f00d61d243b086fc81a301c4393854309ea1c7c0dc8711037a050406882b117d905060dc806b08de114414581410e021334167c41f0e990a2e23b84f50ada150c18386470cda15520a0c14103721c440de84510a86107c14582b185c20c92145c4f50ada1edc2ab81b70ce619d432f863f0bd2149c2428e7305420e2c76c868c8373150c0dc87ce84370b9c1538e10830301c4393856d0a860c1c0508333066e170c358828b0e961d643ab87550282107c3a481810bca17bc32484cd0dfa01ac17385f305620b3c368821b0be1060631f86250bd239642428e7303020e24207428b86660cdc2e186b100e21c9c2b685430942028427f8307066a13d4145875f0da61d8c2a283a70bd237046da8649071e107c3a8428b8e4e01c427a8333066e170c145856d0a86187c3ae81410db60ba43db8557037219b403585e31cfe19e230fc0710c3e1c6a09dc5730dce121204ec72705d601c42b685430276028404e86a08e9701c40508333066e1d2a3b3cbc317611c5605087148ec313343238637073a12123a5c5090a16208238bc3890e2d1d0e2b782ef18d6330c72e471786620ccc63c83cf18cd1bd630a865316b103f619983370a1203f2050c0a10e4d1bae5e786fe8d5b0cd419b85430a821c3433b871a81a3128424f8333066e142428586ad0b861a92050c0710662128428083370026008c37a810b08121bac23586bb0e36028438f40cf8e3e1aec06880ce8e270ad403846ff9a1632c411d8bda8deb0cc419a847107091bae37587110db60ba4179870d1bc61aea375c2ef0db51b9e1ce86e1883e1d4a36fc2b11e251b4e19983370a12142c42646b188f611e43ae46a7866a0cdc353469b86660cdc39585c30e951a261998337109503f628580fc8cf30ccc19b86f90b861bfa332c4cd0ee5195665f864b8c962f641208d148c9708cc11d8be6830b066c2b5410f821e0612321c3ff021d169e2d3820503fe32822d3ccbf03f633ea2cfc4ad1e010b6e28a8298810f051c16d404b810e012a2cac1c10066021432a4593895a19922aec5fd09250bc6178880a83cb00cc0f2452d8ade192a252c6d306861b3a243c331066609fa1d8c99703f23af2193c4ad03a9093e2b1853c836312bc3a1418586620cdc0b5c9251b4e324c1e88dd081fb1cd42e1876081a3107c1ce8712819f1c9c17081a9066a0cdc06786771d0a1c6a067c70d0ade0b840d484870c72193c33c40cd97c210dc5f2406b80d6392438840a1835e19ac31c864f08c615bc72e409d83521c9c79883b10e2901ae388806b013a0a2c35d81bd1bc6385c79682130949027603587110d421a244138333066e1aec3898709037a170c37987170d9202741938070813b019c0d882b50b3d01ae3888e890d1206ac41384a1093e01ac37386f508fa028404e86f30dbe14b41d080cf0c8603342d6869a819b0cd419b813d02761bb433b86e0813b1a2403586f508a2128424f80cd01fa14b436188270dce02840d583a1019e18f42ca809d01a103f634486c3104e1b9c050847d0356128424f80c1019214b42b780cf0c76190c2d08e4d0aba05ac10280fd0dd211ac376813d0b5a1b7c76986ea82d70ccc5988343049e363a066c6c3104e1b9c05086f50356128424f852d074215bc245809d80ce1a6a035c689104e027438f8093002606ac228801b00f2033405083a102d601ac034869682d72bf4245826b0ade1b5a066c8330d9d027634480930356114441386f3019a02743a986ab05e615bc1d180690c96061424540cd8ea21cc4359884f01420e7c03480cd0b2616842608135055a1d9a04ec1ab013a0bcc050809308a20cd419b83a10ade033c24586390b4e05ac70180690d4f1ac433b86a6813b1bcc39a87690d6e0e84260876b0ae60ab404e484f86660cdc08c811b109b1cc42e1875e90971a2c2e18690908715cc242483380d609ac57e455f8686157c2e8482786660cd4413439b86660cd41cd48299b9e36941e78dd4904f02dc1cd48218e5a170c3aa480f98be319421b8c628f5b0ae428a829b031a0c9a25bc84b088109f67878ce08423379c465416f918223147898820827304e40b784bb0f5905be4e781391d9e232c6f384b700e639dc117831302de0b5c2b5416f82723b3c03988cb1bce05bc2758e7704fa3b3c0398e77042208ba13ec22f0666383413e84a684233b3c4658de909d60ccc1088ead1c520b72178c2f1104d202e51888268f9f0b9c3db47ad84b601f20b7c1371196266a0aac00f001a05bc0aa47938ad6110c3b64139827201f23b6c4e507851a0614e84b7896e147475046719b3a37341ed8c86827304e44874661858e) (q (ReplayFast.packedGroup 6 0x4c474448d802613f2245c0130a8d12260098f4a890f004c792414580260512242c0130a1d11ce0098f3c8287004c0a1446d8026389a232c0131c51116e0098dea804b004c01244578026129a213c42704662f5a213ccad046e2efa20fc2c50ca21baa20dc71d08aa1c620c2c19903090a1e0d78286881f06bc296440d807a190a178c31505e10e6e0fc8980807700ec2c341ed894607b2128c3b304a10c9e01d8326871f15dc246438d9c4626ba0c4c0b503110a062548280871703544ec433781aa294a19ac0d5153d0cce06a896c8663035456d431d81aa29aa184c0d5140d0c1e06a89a685ef035455f42e781aa2b32167c0d515bd0af606a8aac8577035456a42b18026091c0a98dd2851700c475741b7836e122a143c56f0fa909be0198c6c83db14640f64251893a36da10dc1a90cd5083e15285de83e7050464c8cb104062ca20dcc1530e16087436c4173979a08e45da41358d4606e4399410d88ae18d2043c087021a1b62043c7250db205cc0e681cb05de0bcc09a80870d7906e615282a70d6905ce39286690d721b64179810c82a713ac37b41358dc61d1c1748736823b0e8c33d410d839604340878113977208dc653410f846609045e8410d839624da00fc153003d041625a82151c9503462138f2a814314ac32e841a80f300fc03c409d8026152479e406b8f2a21c2011cc051b16058c630401f839a072c2a582de8037049c28e8ef7122d004e086806b021e05cc04e801f0026006c050401f8036127c0f9801f06663b0c12d81050e22098c37c86fb0e0a15dc1ce85cf004502760b9810f003601ac04e8013043606e400d849f03e60ccc761825b02261cc4068872a822704740ee8112823b1c1437d80d1873a0342089c11d02261c1208ec01f041e0c72089c01f013a0ccc19b875104a2174c2d085e1023a1d7c28984250d66044c0d9813484371c4400d809d002604140dcc0790372121a082c09d0036004c0828ed8837314ec00f8b54814301e4243801f013a0cc4199853b16d602845b64173821e01ac36581b90d0a05cc1cf841f0d9d05ce34b81190daa007c0b941b98d2e04641998ec30d9e007c36a839d02e739b436b40d1803e0342087c10f02e6007c198835d06be35a2087c063090e14ec04e406b813a01ac15d80130036041603d853b090d03462bb810480d70434035809d06660cdc2e181b9021e033c646882701a1043e0ce839b06660cdc2e180d19c9a007c199821b01a21a5c34284a5021d034600f833304de1a4434180d10d19086e726801f06620ccc3e341b9821a006c00981b580f6035a0c1c35d12b9034603680d082e7007c19883331ace0d846b7410f80d22db2068c34316d902861ad8b6e80d70274388806b021a32343a780ce80471a5c131869c803f1a8400f80a1054202742508023093e0a1c0688515021e01ac38882bd0245034600f809d02e60af4068418187e210aa068c0d10e2105ce36482a90e1105064c08978803f028400d801300ee04340a08c8d003e0abc15487110542027419883331c2e0634067868b0df20994423401f803e08c400d801300ee1b3434286c50d8601a410e8261168d0506086806b055e1b2209dc1b10a72167a050c0a1021f0abc364810d89820272068c2a50e110286150871101420c8a067c5150539028619b83350cee1c4415080a10d761c9c38d845d019d028617b8e1e813b1c7c199833701420274386807101a21c54393845f108618ec32f863f0ae6043423e810f0612142c0a08527054e01ac09d86ad0c9104ee266869c821f0cdc19a86770e5e06e403885730e4e1c54068845f108618e43278a868143170c38a84a1014213fc0118013085a043a086c71500e2043427a86e0821b107c38a80d1013a01c419a83370ea61ce43a8867708be210c3a6863b0c6e188432f8627021a1a6c28483a7081a060c720410d8ada142c29240d1813a02841988335066e034439d875b0cee1d6420f8749092e0cdc19a86770eae11541d0868f0dd21d0c38882f71c4903f6185866481a3128405084ff0302034407e813b06b60f44050802300260ccc0868c788277060419980fd0942028427f833706b636d207ec0d103020284011801306660cdc1e783db06b6043463a40d19d12028479880d10942028427f807106660cd419b80fd1ba236d41c4842d08160e540da40fd88de060406884a1014213fc03883d101fa0b3c1d3821a81fb11441998389157231e40b98d8901fa1d943b183a10d26389438882ef0dd903f61c580d508720e9c14580fd0ed215cc3eb813a851703542b68a870cea19b431f86470a161b4c1d08c6b0d123894388418183023a2423780a11e62128405084ff06620cdc6d183350666364c16783a700e2086e20f81b58ea61a6c3a881410d55060606884a1014213fc038833106660cd40c081b504360a2c27a86c11c36116c6c88389072a1d4a145c331066e36a46d184370d7e119470d421b8942028427f809d00e20cc439f873d09ea11646d441b58942028427f809d00e20cc41998335066e19dc1ca873f0e7213d46c9418181a2128405084ff00e20cc419983370302368c6c684f507121b820c0c4a1014213fc04e833106660cd419b81811b2611cc33b841f0e71060606884a1014213fc038802300260ccc19a84f507a60e543a9810d0e2d034625080a109fe) (ReplayFast.packedGroup 6 0x844ba812f032611440cd847f02ee1f22010c283083603f41ef8021025a2832010c41b050603f419e81e307be0fdc1fa84950a160f1c0c18a7d157a27445578a23006e00840fd87f48307056c01b841b050603f419e81e307be0fdc1fa850b08a2064c0cd848306fe04b40bb8a8515d628a44d58ac1159e12ac0fd8163010a0e240eb883b0b760e8c2c7809482b7106c14180fd07be0fdc0ad89dc825b008407e837f025a280c010812d141210dc0c981a508fe120c06c87be82b7008409680fd0506106c1fb89bc825b03f41bf828308360fdc1fa8495078e04b44e889e71312276c4ea84ab071210dc0428b590c320dba096c45103360a0c20d80fd07ee064c0bb837f07ea1254096816310062af4565883915c104b620d83c71372269426a84ab0dea3b1a095c5fd0c2a25c2010c283083603f4228819b07ee064c0bb847f004103f6141850b08360f1c24080fd07f20f8c0958a7915422aac26a815b0862147c4fe84ab09ee19642de899f00663a5c0eb824103ee04b20adc12b12c20a0c20d80fd07f22aac1f18aa109aa142c53c83c7090227f401684ab04122682010c02108c61154416412b825603f40ad84a709520a0c24084310a3e106c1e384f70cae17e4140898c82b70a0c20d83f9142904ae20d83c7095a162409581f7041208144aa812d8506106c07e83f9007a26cc251412b81fa0a0c20d83f90a162a341f18a8509aa0f1c24084310a3e11644fc40fd8a4e142c20d84510a8a102440285570306151c07e8a8d14c619044cc40fd8a8e00e40d0850b0ace201414d810508360f1c07e8a7514660a34095833b095a2852095c0e5090211fc2fa85bf01ba06c413c81f7099e17b41e240fd8342142c2b3880505360414141841b078e120423f84a91c1217dc326857701fa037c1e2849d099e13dc28f84c303ee16244fa40fd88360f1c70485f70c9a17ec2ce84a900720694240847508fe120c2528103025604b40b1815b02ca10c428f84f709f638e426984d10aa2103c0ec88d901fa24d22bbce090bea037407285768a8f06842858567100a0a6c082841b078e27244f389c5138212a414685471e1626f22a3c4d7090211fc2fa85f70b7e037432681b11bfa13dc0fb80df0a3e0edc1e241838aae106c22885450812149c2a3818306ba25220c1c50b030620142c380e506ba25622c3c5a10b0e106c1e385970bea0404704812f1309168620d83c712b229d409784a48b0f037420d83c70b0e15de26b85771d95161e1ae89848aef12a470484a50bee0ab475b45578342142c2b3841b08a2151420488050536149c19583c708fe120c53c89cd1556299c0e380e50aae15dc4b08049025e04042cb857901020df454d8085133d15de072850b14f2149c0828a21095e013c1468dfd0bb217040f381ff1491155e4e6803713f9151e2a38039005e25222a3c9cd005625822a2c2830a8714d45364527892a280424a8a9708360f1c25685890a160a0c24a8a7d083611440d084810ace11fc0fb81fb0412288c4b28ea9020a015414d8e43136d143e14684da894727c450c81fb0a1d0a0e28581a50342064c0cd84a305061442251c4a3097a150c2608c9708ad0a0e29384a30a8a142c2b381a1053a114c50881930a16385c32881f70a8e106c1e3896305062a92293c1930a16385c2b381a10a8a0a7429e85868947142c0d081931c2e159c2a2829d092a106c2c3853d0982149c2008a5d09460ec43e845478aee2842293c5470a4e155c50845478a8e29322c3c1a50342064c0cd8e330a2115de20d84010aaf106c1e383bd15490a0e4c3841b078e26c42298ae513c200cc07381630506040a2aac19b034a06840c985108a8b155410a85448aab12d40e4850b0836159c433848d0a79128e0d281a10326066c251454792f60d74552454583b6144c53b45438a16106c2b388d48a730a4c161452d86fa2a6a295c0331d2d149e293894d03f22542293c201040e27aa292c893112a115444c450f88360f1c33789f10b122922285c50f0a1613d4289c97b06be2b5a287c1a50326036474e450b892a13d455a44fd800a089227ac48109d5129e26a84d7094e2832275c53b0861129e40289f4894b382401c88c8894714444bd812f13c10ef61de859e89430c5c52e445f8686243222cc4a91ca63c2a229c9b113fe284220dc4a10836116422989188837106c229c4a108fe117c2298914894311fc482890b08aa241a20dc47f12210d8e49c839f0f850c66331836284cf135426b8aa1100a299a0d9c1b3063108763b38cf5179208ec64e41df8ade39f20e7c00d0cf904460888b86837306cc2ba8dfa823b0c34272407581ce0f441d64021905e1174488401f839607240a9811d0d0e099436c801f0e0e07746788c9904762f1200fc1cd0392088c36c811d02a61a1c13281f70946073401080190392072c00880750d3e019c5a98b29168e2cfc0e781b9043a087c0ef85b1003e0f145b0411d8e4a1b1c08e81530d0e099c20d870e823b1a1c363811d083700640e48011098201dc10c80710d3e0adc2b689030e0d047608e84a1003e106a08ec70f010e0b8408e871c87270e4c1c244a185f2021a237c199032205da0a4c46f029237b202fc05f1d0d05160a28176893f023c11640b5816a009203cc3971045015e02b8078875f039c1d744979a122d141b08d048027))))) (q (q (q (ReplayFast.packedGroup 6 0x312a001c6010bfe16f42bf800283db25fc2008c50825b0cfc096818b989a0fdc6aa4003875a000c0eb413b891a04ea096c12d0316015410a803f1c72014403b412d80aa130400f8217007e01dc705812d043e130425f801f08ae07b469783a30ee1087e10f833e825b00fc03b80550982007c10b833f1c2e06f4096821f87be10c42448eee825b04b4628418b803e015410b833f043e12fc21d8e171c16062c22b8c5107fa0fac7098d5d1ab61efc1be84371a9d10ee02a82171a5e130425f803f003e382c21d81ed08ad10ee3da880712521dc210fc055042a085c76b833f07ea3a3c1f783df18aa30cc629821f183910960f68e32843f3a3c6278c431892007c0fb84c1043e1ed470b8431031a0a9e2448424843f1354255832b095e070c24087c1054e06c42e285bf0b8219342ed85b309363d4426d81d3188a310410f879f1875015603e8e8100a203640df8019067e050c76b805301a2015471c8015025a1294218843b045a30b4325884518ed12967408019067e050c096805101b206fc0c88ead1dae014c06884a500aa38e400a8063067212f41c1837f08ae08b47098301090a0a0c0d0819b1dc61114178821d188a308c40781f910c110ee21882c70b4e316a068c33f01a210ec26183df09621092268c85d073a218a252ce8100a2015471c801500fa12946268c37185207e4269883d04921342269c23309a308b461f44a59d02006419f81430259128e6688d2b03f2340a250cb431aa9125675a81c50b15109e2d48427197608ec68844838f4e1eaa222c88f1129061622281848903235c1cf87a086c70d8c1d187bc88ff122c22644758f3a3c5a22fc30f013a0602081c0e702c600c409585970205114e18681a486f72edc66b816318410d961bd84488297053c0a5802485e30bc446d88ed06ca23c220dc03f08350d961a185d10c060d9221dcf371e56130a216cf05073e0e8c43d4429805224ca20dcec3128d103e72e8e711c81103626a807487e70fcc2068c9107aa31a2206c3c9079631ba1f9c92b19290f9e2e4839710dd041625a810508ca115c28c8180877f15cc7848df70c250e9e18687ad071f068422b411d991e2ce2010c02102390db6010879286b300843b64355804210ea078c02101e10d260108f2e868f0084357432180423b92141c02109c909e601084dc84cf008479f41a7804238f20d2c0211991068601084e681df0084077419b80421fc20c9c0210bad060e010852e830300842b541598042069a0a1c1bb028504ee242853c81fb331c1468ca080bf008402f8354800b0014001809681c7038c0ac8102804304ec0c08183004203f42418ed706b627420c1c181004203f4240847f09060d6c4cd8ab509ea150c53e8abd09520f6c70485770bee29a432689a3155e13544f940218306282401084f51506081452a418383060f1c1418a0883072024010413b89a200860c0802106b204ec5798453094606044b18a108277120c24080fd13362ad40108359034a06840c9819b04f2278401e83ff068e14440c18215142228b4390842d0275060e0cd81a50342064c13c89e1068e14445088267032600841ac827913c20f9c241848101fa266c55a83470642066c0d281a10a222a4c1ff89a915ca060c1a184a110d90d1e07e802106b2085c2f6840c84f300841ac89a915ca06040d281a10326066c1e88a11050607dc13c85110a6e0edc2804279830200841ac89a915ca0f440738a11095a26c44b38a9305060a840fd827914590a0e1de818084f303f40d281a10ace041410a81e3053617b44738258827706040fd813a84cf081452e41e380aa085473c418180420d641c18aa500420d64240842b07e627341ee8aa101ce0f1c218851f01fa273c54b828303022aac133847f090613d40f189fd068e0d0c1a481c1095600dc47f84f70ca619142bc808106da14b20f1c0fd139e2a5c2078483090223f41ce80fd00c6064c1b486070c7a0e3c70b88f08307120423f848310f221d41d3887683030604240818308562a920c0c02106b2078c07ec18101fa25ec0108359090209e407e898509a600841ac848112c2117c1df83f312ea106c21484d50a3e116222fc0fd12c2134c4c284ab08be00841ac8481129210ac21884a507ba147c4ba84d509ee19642de859f040a255207ec4d308be00841ac8481005a08240c084750a160f1c1f783dd0862147c24a80fd0956289c13384d506ba2aba285c80908e9060601083590902060423a44d394222534010835909a60fbc40444d393fa12541ae8a0089a3008454a835888bf11d427a845e894f22347088894894b00841ac83db07a226144d4897489470f3c1ed8ae5077e278223ac4950a262ad222fc1a50342064c0cd895d0a221204215802106b215541f78a79092a0d7453e442d851a29c220dc98512ea0f3c4b0440f8902120c22f8900878b11c4216428386520cac54b427987de10aa0f1c3fb067d060e010835907e20fec552415b8a6e0b1a096c00b10d103f64c28aab06ba2af2010c41b08a2064c0cd847f050603f41fb817702b600840f187c88043056c228819b0506106c07e83f7032605dc1bf812d004212544b28969128a060c4b741e388a2066c141841b01fa0fdc0c9817706fe04b424a850b025e29f453f89991506060e0b18838825b0a0c20d80fd07ee0f7c4ee850b150a) (ReplayFast.packedGroup 6 0xc0fb8e8109c6014471c801500020e0c1bf8007012a08b40028cb1176e33446678ca500620e2404b8376800b00dc00281f91a022f1c6818cf30712132409640059a5634a45ed80051a160e2451580979bfe022204acccd19fe07e46934007845a1baa001c37f00050016698816317b5000e1c1800300020014668803700aa16ec2c78d791a56360c5fa808502c6090404d40058706000c2718001067e0f1c76b8005000e333c6be8d2900aa16ec2cd858f17e60324145405589563b22003c389065603ec0038c9b176e0dec65881c3009e12bc0188085019202542c5857b0bfa15e41a5836f01ce0394205843519a6268c6624007871203541e384ab006e075c2d985bb0b7216fc2fe859b0b1e1934003808505960dc46988cf7148212641458163036213dc05f80c701c2375a003c615078e2fec5fc83df17ee135448f40059ada333469382cb17e1000e1bf803f000636144bf8d8080070e0c01f80031a6625fc6974003807e000c6bf897f1af5000e000833f078e3b5c01f800312fe0fa40028ccd1ae235d45f880370482039c04280c9012e04ac2c5400587122fe405d8cd4800735dc66c800717f9000601f833f00aa085c00080030009001e1c480ba800b001462e897f18b500161fb84011b0d000e0008055042e0cfc031800318b20fdc08840038002015410b833f000600141bf8c56800b0fdc1bf8d7a8007000402a8217067e000c61083f719a9000e02a81f7000612ac0098001042e00147478b9e800b01540fb80030956004c000821717f100060038005067e00041f5840107fa0fdc0018055042a07dc1e38ed7013237346d88c0f095600cc120808503ae16cc2dd85fd0b1e3d140c5809b017a03146e484ab0066075c2d986150b7e090426a87f51d2e15b46848ad11b9625dc0d8843702ba153c12688650751026604c8c170482004c06480bb0922062c1c4858b1b6a15746dc40bb84820a2204cc3c70956004c6058c1518260e2421b80990c22186c0744099979612ac2c185dd0b7a25dc28781d3048e3c645f5823f0f3e112a003c33f00020fdc76b8099000e0dfc6d64099867e00041fb837f1b75001e1958005000e12ac0e0833f00020fac1fe83f70006015410a81f7078e03541bf8dc31b7a2b0c6838c0d09aa013c25780330482032413a4007867e000420083f706fe3712002c33f00020fdc002837f19cd001619f800107ee2f040008099067e0fac1fe83f70006015410a81f7078e3b5c6768ce519d6328421b804f095e001c24884930c2218342c685830b2215fc0f38977044a03f41238249000a02ec6574007895e013c042843709aa001c2648ce90b1a32bc1c4836f0c2218342c185910afe079c4bb822501fa091c00280bb8f3e09f204cc33f08020fdc6774001800601540fb833f01760fd41ef809906fe00046488c2b18fa12ac5d4801384820bd2000ced7067e01540fb8215000602ec1f783df013200041bf801f007e03ac6178c251832309c1c48437172a032404287b903da05342248e690b8e004c0a882311de225da075ced7067e0f1c02a81f7042a000c05d83f507de0f7c04c837f071603ac120823317462eb45d28b99071210dc17d8e8d11fd03ae0e0832f049603ac6388c83186a274c5d284ab09aa013c25780c9006609d629581d304de09d43fa85230a4216cc126854f0ac2132c32240eb886e03ac63c8baf07120a2617a8491025903ae25582f503a62e8c2d9838901d5092e64a8bad190212ac17a40eb8bfa1854074c4fd06dd026605d800300aa08540fb8ed718e630dc614832b009e12bc04c837f18f5026619f83df190a0fd464584d509560fbc64489d707160f1c5d38033048216540038e9704ea026407580e9098a131c29185210496031433f40bb990e02ec001805503ee0dfc6168ec118fe0a242488bab05eb03240198efd03150a261c48bab025b03240428289031502ee76b8c768003000c02a81f7067e02ec0008c29174e0904643809980660f1c1fa83ef07be322c6448c8509561fd404c81d508ba16cc2dd86150b1e00141124001800201542608e57042e04b476c8e32825b085410b8df5052d0006096838300aa02ec001821503ee3b5c19f837f1d5a00046178c25172a3064613808503da171c2f381b112ee0a341238c1f0876092460d879f18460c5c0b382f48877090c11b8c230f3e306a0f6c3890b020dbc21b8c2d07be30aa000c4ab0876090411f823317462e5c5d68ba517322e841c481ed03ae000424085c70b020dbc21b8bab07be2ea2240c1b112ee0a34123879f173910ee25581d30b6616ec2df858f087631c45d28c35006620d404b8977187a0204123822c887712ac0e985bb0b1e062c5cb8ba303db2eb42dc864d0b6617f42df84ab078e0e240448b99036225dc1468b9d03da091c3cf84fb0aa62e820f6cbad17560f7c2248ba9055a10dc400418b8066257a096c0bb000601540fb8ed7186231e41bf8baf190600cc1208389010a025c2c5858f0bfa16ec1b8849103a9000e02a8215042e3b5c19f803f025a0e0c0f6800307ee33ec1fb81f7031634bc21d81b11a9110ee1468d21039a03cc0a1810a8317357c2df85b3197e12ac0eb803317cd000e0c581ed1866312400183df18a1000e60e8c55095e013c0fb83c7080a313c001840b098210c2001c4d50956000c1a5838906fe)) (q (ReplayFast.packedGroup 6 0x4740ad805d04670d24218415b80f20014077816b09820354170821903b607a4719812b1c6a056a08ec079000a007c07784c1023a051e109805d04aa3cb208ec005003e03bc0b584bf08ae042c68684c101aa086408e81e91c6604ac3b7839f0fdd047608e8241028d05ae077807902d608cc0aec15d049b0c4c0a9824b834a130a119c07311a6079a0b5c4bf098203bc1898005003e01e422b82c1000a007c07784bf08ae0c4c141827904d605ac125410b8626234c05b8897049a3c9a077c233000a1dfc26080ef021612fc00f80790862238423282f885830b0407e843285831304219843108e202ae05588e082170014152877e81df12fc002801f00f2020c1608129045a08ac437823508ae003400a801d04ba238428c80ef02150b0604180050252007c116886f093e115c00680151c16172413c82831b3e09fc6f9838308090a9600f801880430c34010827908110a26002879c81f3068407c405d833a017471c4269897a14cc134407b800a01ea13ec22f1e5a12d47994261862638e412b80f1015e3cd212ac2c1029b0b4405f829e81fb09e40a640d9965a0d84665403f800a3bd4130803e815712fc2b1825d05f9001603c8005062602ac12a825b1c92035c06c810503760bf2002c0d701fa04e476180051cee08b40f3427588be0bf207ec0fd01c23b62136c46505bd09ae13c8283080d09a612e82f884bf12cc79b425d861e11940c0419f8ad2067c211424d88ca23820f6cd6b1b020d845b840fd81ae395c05e84c1042a096c10b807903da3b5c1dc868104f6399424f81bb0dd603f40898129082a060417f88f90a9615bc12641ed817a01e4761800103ce072c11a8181091210c477d89cb0482338c1ad8ce483cf079c0f6835b084d029e116808d1c3a029c0ac42339c3a08ca126c1ad01fa093447c811308c61eba126c07905c203f447c81131cb218e43278e5d089e24b211bc43310a23bdc1c24233849a08cc11b898a849b27b4120899083cf079c119824117a9092e477826d0f51090e2168426847f383409b41ed83da08cc1208bd2846b0b5c115423185063912112c3790b9105260a4854c843f158c169829e843b02fc0c040e9802a03a20a9c24702a60c4c242818083db3c5465441e7977a08dc65541d387ae0fca0e7c3f307b61fe20dac0c901962be41198afa81d3002c074417f91c2146c22b415d85ae0be20adc7a500e21e8c107876e8227248c089892e829b0a0c20441479c6e2c3a09dc48b09dd03e614180f8826304c430e412d879e1622095cbf504823342094c64b178208dc65740ef81de05c40b680c6811b0b54046822e82270ab43fe411196022fbc1ae8bf0821f3bfc21840fd84be1f9c46782a50fd103ae0ed8027071d03a600b848680f710b4134826b0f6a0e743d9407981fa090c03c807b177e03ac5dd80d515f20d7c0748bbc81ab000406a88ca81d701e407e8243177e03ac1b08af881d701e407e8243177e03ac03d8313010e03444658ed706b62ef207ec07900f6043c4658cdf01fa3b5c0008cdd06b6336a087c07901d601ec189808701a203f6597807900f6337c1b0835f19b63374074c37f072e234a06ac215000204e420d40c78252056203cc07b018e090411f808700f2096c7968e3911962f241148197031e07e419280d50336115c25884b3050a0df4074878504da21aa03cc07b018e08fc1208c050626021c0688b0306c20d7c5ff8c0106fe01e2068c215020a39dc11740c7847e043a03dc0fd064a063c712807b01a2044424f822d0b9200546cf80c704862efc57c835f1779031e59780c719bd044606880ea81fb0344075822d01fa03140068015036a1dfa03dc07b042e034407581cf045903ae089823504862eca068c0d100f608fc087822d001a00540da80e1842e035a068c241047e043c24f822d01fa022c5e481f9018a30142e4842c818b08b407082fa80f701ec06b80d080f70314116800d002a023411580d500f5034606280d101d6086407ec4b5010e08b400a808d0456115c6ed854905b903ae0628e0b045903a66018c0107123012063c35f19b903160628113021e031611f823504862ecc0748695045608b4046808b018e035418b885505e638ec412825d018903a6068822b045a038604680d5810e12fc0cd845681a30c8c3bf40c7993e0c6a062c81104be2032029c1bb028e05da01fc071118e1f92001ccb9198232f40818bb48003000407d8003000a014c062801f007e130400c82a11c161092062c01f07060cfc01f830d09820064010807704f2087c202405380060a8476c8e57000a000c15084e3018a073414b8052818b395c00280030542138c029829d017f12c428c8456817b06440d180d8812304d43a286a9055a1ca2029c4c11c6501460488024803312fc22b400580060a84271800101f63b5c19f806306723a0400a801900a2014c71c80d1045a0e0c03e81431db200142188531019e117c17e82f1017e134422280bd043a05fc46840bf884e008c40a40058542001205ec7f705460e7446e4005807e0014258865b097a194204dc48b088d0266018859b0b1e3b3204bce9b03a1000e001821700fa3b5c00182171d02014c06884eb0006085c740805101b206fc0ad8191067e0064000838301f610141638533097a115c2748180800f15942264005867e04ec26140039dae) (q (ReplayFast.packedGroup 6 0x360409a83911b060d0406c401b8042038476c812d021a018c0298441012a11146c0843301a2036c28e81270b86006c49883e31b0633446b4895718b1036e07080211db204b408680630252048c06b40d181c2208c76b8218812b034421887031b0235cc08e835f01e60252031c0e11db200840dd80db01ae000403181e316f210cc21881431dfe1b94090410d825a038476c802104f639ac2ad836b025204e445488ab115a2064453821b0a8218a4086413981c23b0c09c814101ad04e6761802100a604b40708ed91cd611040948ea70432048e0b780630272048c08940db9b3e3b5c06d414183c63bfc1dc413983720efc45441359152226c3f988aa825b014c01084c1107d04960bf818081c30384092412982521f7a095c2eb050d04a63ee87e31e261f12092c053004220fa091c8171145048636e86990de23c1c371411d873a22944598f131035044e45488c1113e03cc0d9411181d232c459682011935042e1888457017e068414f40f3821622a2074c1410736081c1028b408153290c0fc89f680a7014c06b405f876238b2029c053096a07dc02f84c280a707dc02f8c970bda014c18884c3017e06940548e251cae0a7c10f83468153014c0fb8c9700be02fc330409591521f7c2d188ba80bf07dc02980d70a2a0c4425e8e77192e11cc05381a1045e3b8c72d81f11e21014e04a81f701d20254029802103ee1f7444d88ab1152017c1df409583ee008409180951db206fc29d8e65088a128204ac1f70246096c02980210fba220444d82a903ba017c05480f30a76128c5a081391d860254000835b19f903ce0fb802109422d144548139073a0442054ccf70a7633ea029c0f300a600840898121023a02a412d411d84c60c540fb8855110a1b7c409411381e6014c010810b022503ce0fb812304b6014c010811d062a03cc090c121004204740298315024a3a2c0854125862a0c046914123839238fc72d80a704f904860fb8315057d03ce13185cd10a902a60fb886680a7014c17081bb03ee38ec0cb80a901e6035a029c3150042047444a8e1108a2014c71d82f91bb9014e0fb8e1108a238ec05480531c86035a08ec2af05461f6a089c0210fbe230444f820f03b6077412d888282233b0c452410b903e230a068c5750ae22312048c0270122080c0fd894a8123009c4ad81fd13ed017e76f87dc8043035c02f808b0082021c01080d10121001e0cc800682070f34081410585b208aa079ce4302e903be2b78e1481d30b0c76c40bd86923cdc22b405f80be035a053c48508bd017e0748e5700be392476c81bf014e14ec01f405f817a395c75680e9097a008473b8c97090a115c12e8275045e06ec73581a708da017c1a4842b007d03a601080d71cae02f40748e491db2078c0828de301de158c7758347034203cc0a4410581de035c0748e4903c63b6472b802105fe087c16140e99cae035c01080e91cb6078c0778563133a107a077c021017a092a074ce5701d206ec18280a681d3072c01080d7017a0bf4082809184b6024206cc01b086103565a783611a310316111843081570c4422b80bf0342048a048cee701ad0236799822a8043035c010808b042a096c062408b800a022c0468245047a328a046c00502e5000e0018c1c80833874020408b800a24da010c4c1004101ee6aa8d4306b63522010c02101ad01060028a351966264a010c0211cb6001410b81e3017a395c76c86ff0082085c76c84bf1cae02f47618e6507721a040dd80910156115a020c005042e1bfc2138ed7008200fc2188349003204d4089839d0e81010677f8431007f001432a40219c3a072c0fb8005097e115c06b82790506085412d8235093e238413d8431000232fc6af8d5b0cde04b46a140058042001403e807b004201042608217042a2f3c78f808b08623bfc01f40218042023403d8005003e022c29d84c3121e12c40f3837f046e10cc2188051832a06740908125067a0142046c02100f6010470b818f04b20a2203cc1a108e5008603d804100f2023418f8427036a022c25f84c100820c340028079086610c415288e10a920bfc2388021032e06740bb83491d1e0e4c02f402180f6109c002802106fe17242414021886601e4020830d086223842a482ff08e201ec010816d02b2105c0f340c7914206742e4408d80f2001400f80410fa6022c2608431097e122412e82fe811704a403dc041000a007c03c830d018e01ec046831f0642022c79a8355091208bc0a9805d04a6053405b82c3042e10c477d8e4f0905031e020807b1c2e01e4002801f031e38e425a818d08ae031c12684c31e6a0e9c79940c79c7212d4020830d000a007c26089b502160d242188efb1e3a0904605835f161d01ee03c808d00820c34002801f045a21bc11a8015003a060422980bf091207d403d831f018d01ee002879d1c160862020c07901de01ec07780050982010412b8427042608540f4815a8083130403c80ef000a007c0a38005003e03bc25f84570216130406a80e9043201040f48e8f1c6604ac088824101b103a60748d388083001400f80ef097e115c0858079011a035410c81eb04fe01046f9830105f205c4114846c81ab03bc03c80d500f70574039807b084d0356077800502d60354260811d04ae084c0f4842702b72f3c0da8770823b12fc26080ef0626001400f84570216) (ReplayFast.packedGroup 6 0x1b400f8867017a054402f82c5031a01740f28235064902de04184b3098601b4299801b003e064c23984e9013701bc1bf806280df12cc02d80c70135018e041827f0966006c00f806f039e0a0c13c81a100c607c405981bb11c211943ff40639dda37bc002827f0306017c24b8063016e0d840cf8592816f16d46d08d6316ea369c60481d101da011c25585b301b603746ca8a8b05923ac2037cdef000a09fc00d817f00de017c24b806301aa0924728878e80df05fc2598199030604dc05b821306ae1064075829a80c7020c7768def000a09fc25983411b3a2e1c01784ad064e16cc2dc85b70c2a17540378c871ca2018c1248d1b039e0a0c13c8dc91b9a19c4050840c80df2e1c07d8e51000a0c9c2db85d50b661854256802f0106048403780630492346c0e784cf050609e40d08dc91b9a35941e78e970246253a101c4b501d1028626a80e70b3219345ac810109ee15b409780a083ff12ac016820903ad03de07b84ed08220f7c72241fd807a37c208ec53b0985015e02b811c83ab05b4150801b000a02564448899112a1e4404a87d882db006c23a82b901e601740a68a891e5a087c14a41318a523b8208dc01b10ce01f4048403380663a940ea409f8ae61f6428f811b00361e4423b87d9074601a414881311cfa056c150816d1dba1bcc3e9887d102a0c2c04f850c83f7022c035881483f30bfc3e982f883e7006c00f826883e3232c46940c5818a0b0a0b3c1671c3107be03382b51cd907b61ed83bc826b04d467441eb8a120d0c18c41d5806607520f3c4c708720ebc307837483cb00fc113877d107a3c6c5b141e3917a1174461416782ce26520efc35b14f5008e011881483a73a3411741bf800a3afa095c899112a2054095888a834720ac41783a10eed0656443881310fe04ac441417185e603ba0b5cd811a5e2fe466a8d7b037e361a070c16b015305c405440cb83de38ac07040c3832a032c0614149834611440a44129895604a20e7c1cb08ad042e079810a81d7073407541a38672073a0a4c33903a505060a080d0812f00cc04b4109913220542318894820f042408380248047008c0a440cb81960324588402183461722003c49d000e00820a1c1431aad07766268d571a9a2f8c0818d52839335642a98d56837f12ac0094031837e00c401b8bbe837f30a40198ba6837330ec6878bcd1a26040c68b402382ca008a061cb6501862fa2024c1b9009106ee4118397030501265af8cbb1a8e355c68f8d4d17c6354c01680491da906e66ac8d570796354a0dac217025906ce69f8593197506b605d8c8281a3034467441a7804a02c411240b782fe3a9a059cf27016602dc1a94167840207e459a416582ca059c5d3419f97220f3c5c6419982fe37e20cacd57182203045c44183826e3814753417f80e6208c12b41758092282a05ac2b104b102c605880b482e70ca41978d9a8283372c6e683d51b390466414814107aa04620a0c1411b4d047e2b1812482330f2c6d04111802a08ba067c41306d9025608c81de81230444048831105b6033c28a811f0036007c22f834681230444260801b012a05cc048806d04c21dfa048c111098205cc048817482e70444260801b1c2e063c71c84750222385c0de80950036007c6f7853108be0bfa04ac1110982006c00f832301220254239415380361dfa0a7c9090a4a129a088c219022201b42188eff02a504460f68175000a044400d84311dfe08640b9409580360c8c0a782570efe2f6c6918d0b047a02520a7c2fb0336065c0a78e39045905ce0b9884907461df20bacd2516aa0d846954173844e2102086c283021902566928a4316aa33dc6958bdb1a160ca414181a1005e011c71a8d2d012a347204dc25f08ae122404d4171840a082c59a40918122188a02dc05b0e0505be11c8cbe82d732ec5af82091a5503a60f9811101d23bca02cc4b500b102fe05f829882d304f40b4409181221fb415187ea81230abc15488da80db05bc0b5816f107e05bc3ec806d01220aa41278267111105be002816f000a05c20b5c16d003605aa048c01b003e12f404884df08ad0246048818282e3006c79c8b6282df006c3c087d100d22d8a0b6c7d90e2620fa0b5c22716e105760b1809882a701c40a9807110ae0ab43e84153856a054a0adc8950f061f6209cc17b102900e609c8039006a2e6a093c249024d05661cc811c82a70aac3f54151833e04920a6c311043905266c58c1102c232220a3c2111a19050e62683d91ab105061e48dd082732f7c0188c46826b346c1378c0e8267001465f8be7048a34da096c01b00f904a6016857c80970cac02541278476079200cc0f30031038e01880e282470acc0994121800a09ca031c00504e1014e0318052823b106c000411382a20d92086c0f308ad00ee002803a81e7006c00f40e18972060206dc32d0b29036600285a481a30ef46ce40a996de081c6684079839a01e2052c43104a210ca04dc283084101b60368b70812b03b424a4063804e07ec0ff89ee80a702a401340218506026a00dc0e11db2014c010801b04b60c14096806303d212da031c02100360c140708ed9025a1f840948e8b0225006e09680e11db2008400d87e101ae395c0f1829d052e12c40e6810a803704b40708ed90042043403181ad0252006c45488ab115a22044528819023a1ec405284cd08c6)))) (q (q (ReplayFast.packedGroup 6 0x15c1c381f7186231541bf81ad175d001e0bd81fa800700a426080030f96001a00ac9c307a2295a003c00300520e0c260801b0702001c00580431d3a08542188eff002a0c3449080210082367c3f081df15010056003800d0036007c25f80190052130400184310a2e0974117827903420054012813b02a900560148007001600546cf80030032006c1c180431d3a068410a800d098212fc00f8023136a08b413681f9004b000c00c801b0706001c0218e9d0342007c10a80bf0982022c19187e10129008e00d818f033a02e470b83491e5a0f1405e40158006006400d8383000e010c74e81a1003e085405f8381098212fc1f385c9032e063c1368e1705f238cc01140078032000c1c0801b003e001c2e48021032e067407c80b0800f00640018029070613040fb801b000e011400a80271c3a07840208585140a29440938a38802b006c01484bf0982000c00c8007002a0e0c00f8283086210cc28b845b013611c412e8eef00c208bc048810b05420bfc011c08b0129001e0fb801f000e00941dd8430800f0e041c184331b3e0f1c1f8846b08e20f7400387bf0b0a001402080390cde06840118cb5188e34f469d8bdf1a8a35046b083890fea10e46eb809302be02dc3dd4023877a0d6c65b4007878e00c40038005003b34fc004c3bd1975001e1ee8173078e11440d98815000e0b8402e812a800f0f1c0408007118a230c3cd88bf04ee2c1431d80c10c0a0da42c98e0b1669001e2678893027a150423088c10dde1e64458856d03561564207806303b219cc07380c10c0a397c1b3836900ea0d1400440038052130400d801f0006003400a801d0032069c6cf805f1d1e37cc1bf83df000e008c170806b00b6161440a808f013d016e00f8007000a077400087bf06c602941ce83a300b606bc3bc40a5814a0e7c3bd845d1aa20e246a540a590761eec22e80c280d7005400681451d4606441194023804600140ee806b02f6068a011c17b0b0a008a02fc01b003e00a425f84c100060054006801d034e006402f82830226031c05a80b31c16024415080a501f9031e4e3838480bf006c00f801d002a00340d3801b061e0c3402f82f9151e041c52240b3951207d40638430800712fc2608003005210c4014801b003e122412e82ff01a9016e2a0845501dd000e25f801901a200a426083b501d603641bf805b067a0f1c00d801f086212241d9825d045e026c4118ecf043207dc00d810d01661efc2c28005000606e411d80cc821b006c04f80c30b0a001400181b904de2fa2083c0050b0903f604a842701f7398424140eb8036007c747810710620624218405b8036007c1ca85c900b60d3c0cb818f020e05da06cc46f01f902ce21380b281ab006c00f843109120974117808b0255034626084330051031e70680eb1dfd02ce04f80291d1e02cc06382a1056e3b6a063c01b05420252059c2e102ca04e204fc01b1aae001404f8e9d01861e4204fcd57000a006c05980c71aae00a400d84c1013e043c0f481be818f360c6ab8005018e130404f87e0818f355c002801b016704b41138b88813f2b6404f81810a7e355c00283231c2e0b840de8815112a118444c409f805214c400d801f091210c204dc45b054d023e40e81e2810f071c75d407d83ee04b41c6407b804e076c188830d025a3a3c181809080df14d40414063918605a445e405f80be23e444c82e311d5017e48482e905de239202ec0870296066a024c071112a027c448403f89aa2ba2014c08300be12fc01f81cf04f20684141805d04260bec037821703ee018c1c1837f1d1a016c1ca8029048e394406a80491b62342402784af01b100a6037805f097e018c1bf805b010600fc0e7828300ba084c17d83831d1a068410b80290459018e041805f097e00fc0e7828300de017410b821300f60e0424f808f03a6232c418403f80de017c02e8217097e07dc00d806306fe3c8401f407b80b609fa037c05f00ba085c041801b003e00641418517013601f202ec0b300be020c00d801f00320a0c02e811f00de107202ec08300be006413c82830166017425f81f70036016c1ca80c7070601ec1e3810d0b0a034203dc01b00f600142c2897301f50436002807a81f71e5c44e88b9116a157c457403f800200fc7288585026900a600680811e520f1c1ca80d5181e36c46dd8b871b9235946e5802902e9035600d85850f7e00146d9835f16c5031e059805f097e016c1ca8083003209e402e84c103ee006c1c2800102d6394477a40b380be12fc041801b003e115c14180c70ffe127c0478465024a02cc686838103a60df2063c05f0106006c00f84bf08ae0a0c13c837f03ee0e0408c8403007e1e5c45c83a30281017602f84bf0106006c00f805d0032068428c80bf04ba0bb410a822b007e39443c8405d8036007c02f84bf056e084c1508019021614640a6805d04ba122c11582f9029e06fc68a816f1a6d02f6180819a80fb047c20e405f803601f402f40b788c605c202fc05f016e09fa04ec01b003e06040d284850985017e00d8057016e394419c806d054202f404e886700be0dfc3c4878b0f1a0e54216857303d61e1204ec01b00ae01b405b8e510106007c0c9809d06fe0e5406a80c7057207cc099879081ab394402f82fb04861df2063cf0d0222016205ec01b00ae02dc04180bd097a043439140bd922e) (ReplayFast.packedGroup 6 0x354c26a80190b66185401783f707de31346ab8ec706fe3532017c5bb0bf200641e3800916be34fc01784a9067500666a98ed11ab232ec2558019189a00f42d985b90c2a193401f403d8032313465d8ed11ab200245af81ff00aa34ac016c1f702ce007629d8866803300245af8cbb005a3b446ac8d531d1e34fc1e780191a3e03b400e8cf902ce04a411085b3051a1854695894f0a7610ba00eced11aa635647478d3f079e135425a8d3f1976116428f80488033354c7688d591d1e34fc1e78009003200740fb80e10a7614e200ccd591d1e34fc1e7800902ce3a3c00e4009801200642f58159067e07dc1e383ef07be018c6ab4019801200646264009803600f403b8aa9078e0fdc69f812d03ee0022038c01d123a0382035c847003301ac00c8cbb1a7e07b46ac406d87823bfc74a40679e723cea031cd531ab232ec01b8c4c80c32e141c48b7c80b3005c72240498006130a01cc4b3006b000c3fd4021800a20fc01a80050fb2018c01c8071003600143c8801b08ea018c01c8049003600842614049800a22640318039000a01242b68067056a00146f188150072056c44a81090a3a086c09881ef00860a1431d863709e6061c08a811703b6224c2e58627036e39d406d820c806b018c01c8005006a20543e9816d058500d600d805902ae00d41328005112e065202cc06303aa018c096803901d201b44118431025a03a40bc820300c20162031c01b00c5008600280210b09018e00285aa807301d40fb812d00f2007c0228e17031e00e425e8de50156029c03180e8807301d40fb88cb096a01cc01c814680f301d40fb812d015a034a021c04304ad01d600d81f7025a00140228585015101be001812c80c30234117405d96122dfc0648b5c806f00dc037403b8076018402e847f08260612037c0550b76166c2d986150fea123c22e8e0680d7000c2f581b50a6a046a00ac0150cfd019600a8648806b00143c8401580ca00d400a838b07fe0aec2838535002900d6032838b006a005423c847b08ee01ac037830905ce0b942fa861507520eac49384cf01be0c742828ddf13760fe47028e8d127501be1f684e10a0901ae198803507920b9c15d8065071600542708a1b057a0f1c07a835d1d560cca032c01500de0b9c270806507ca01ac27f4065860e00d423c847706620f5c0b1806508cd01be183803507a23d0430b860b0c5e11e423b8f4505ee0e047a18330806b0cd41bf803480d714d415d4035866a0c1c17b80151d260e2c19b8005006a0cfc03a4035802a0f1c1fd80350661019631885f700c900d6042847d08f218b403e401580f20cd403d838b08fa11e400a8307010a0dbc3088591059e12a403583cf006a0aec1738337000a01bc74f833302ae07f200ac01505ed01ee167801500f201ea03ec47908ee3d0a03dc30705ee0cd425483db00d501e600a82cf060e0bdc03c8383066101e623c84771e8a18342bf863100f20e2c1ec8f4280f33a441f583c71e8e0b9a00ac2cf060e00541bf8334802b11e423b83810052000c19b8331002a001414083d50bea17dc30a86311e8e119c173816308860e2c1f188b680eb0ccc037c0851e8a37fc214406b9e8a1824762406980060052032c2e50611005600a809c80c70054065403b802a00ea030c0150461017e00a807880bb00541ac4057802a03c2029c0150301011e1db84fe8087005471c8295015e0d52020cd0d093e0e52006ccbb189a13c46f98383067e2f8c1bf800d001e355c0a18b5f1a9a07740b18085008218440218499099e0dcc21a83c28087196419684ab09e200dc0e084f9039234d402184c91a2208bc16482d11a3e03944c18dd700ca0b32021c0150c220dcc21a83588083058c2ce85910b7a0a2c07f806700a900fe26a83d301ce18aa018c0690f0d009e2dc864d007d0056001830d0626054c00a851f00b900560298a43002a298429b8070802b020c4f7805f138612ac01b80531486009c03e843f00aa254c2d985b90b7e18543268015147e3a6452b84d501ce0f4c3fa803f075a28742b680a1006206c200ac9ef00be270c03e80550b7219342dd859b0b66185406e85bf004e020c0298a43087e254c02384ab006e24fc07284d71d96005452b83d30fea010c1d7894f1c0e00fc50e856d027e02840d48057014625da00ac0270106014c521843f12a6011c4f7805f138601f402a85b3002a12ac01b830f06260f7c6f989930082002c06d89bf149e292c758832b038a28d202fc9ef0082014c5218943147e264c00a805d0a3e14dc53084d70a560f1c748405d80a62894521405380ba017c5308015054215a429e8e8f1386147c01389ef00a612ac02a85b30b720374326803f14ae3a647a48a3e80bf01bc02ec3111575005602e805f138624844f780411df2258c53083c7002a140c041405f800601ec014405d80360c4c18681be80b700145b340578b5a199c78440458a7600a2021c32f010d00ee06782308073072c1d3403180fe0a3a011c4b30006008a010c8cb09763432000cc55004207dc0008b250402082c61c8c5d004b12d4011c11d005100865d7801b00063154645800501921df200cc1f702590006618812d000231bc64580191dae0d6c63c4019975e08541c3800118de315461c803b0b7617e40fb8c8b0176320c1ad82e5192631e448e838102910006645801b0002)) (q (ReplayFast.packedGroup 5 0x25a002c00b004a0dfc016800b1d1e00941c1837f000a00345c183d916390036255800d07b22e240098b64801b12ac00840059d1e376400584ab03ae16cc2fe802507060dfc0078023010a00145918b21163e2c6c21b8034800b021419684ab03ae16ec2cd85b30bfa070400c80e3000a2dcc4be8b7b17122e3c1c480e71c0e003400e83710af2012c0af85210a4613140268014800b058c0818099000a2d82011cb83163a009c5c0400f9d1e376400584ab03ae16ec2c7859b004a0e0c1bf83df001e2e0c58e805d0515003e2558019001e2ddc0098b5a801f02141d28dd90956075c2dc864d0b76166c2d985fd001e2dcc4be8b231712038c1c4837106de126426284c7087a13dc2f485210a460192007c4ab001e004658f80131631003e0428dd90956075c2dd86330b1e166c2d985fd02c60a2c04b8e2f000a003c3ba843506de11a423385510b5d003e5b480230712010447d400b9d1e376400c802507060dfc5998b15167a2cec042816302060f6459b83df1be6002c0078011137e2cc401884b5007500c6599832d164e070c02782cd01ca2cac3ba8e6900d900b65c58061170a02ec5b340259d1e0e0c588802507be37cc5898383162200941ef8af707b20dfc5848b0b001626fc5838389072a23ea012caf7161a2c4c0138af880472bfc5a4823b165500660018018803f0f7c20880308033008400d801f004600a4012804500d20064016843108660b1c0218235006e0dfc0288930806f04b40118846806b0e241b74019805214ec00c8003004a00b40298035020a031201ac53b005e000c01081b5006a006c0458815044e2d5c57e816116323a3c4234035800600a429d8669058d006600c8003004a0a5200cc045003100c61a88353093a0162017c4b3009100b62588048805714d472a8034804f0f2c01b401d89b2079a00cc003058d005e11f82da801b009c02a40099aaa000c00e83c7005635640048e8f0019002600c801d078e005c0048846805714d40234017882226fc00b8e4509d2015c1db401d803a3134747802b0032002403888468057002400e8c4d1d1e006429d8847076e286a00ec01900122d7c00e812f1a5614ec0158411086100ae0048b5f003a04bc695853b0032211c1ef886701ae059c018401d803200245af802b003a166408080e51a3e13b40e6802f005a006400483df108d00be2598456805b217c0be81670526038200ec019003a35641f08502803b32ec2dc800900aa059c00e80e0803300640168d5907f20fd4626803900d500b600c800916be00bc65d81ff1a5600f41fb8c4d005a015201ec02f00122d7c65d81ff1a5634fc016859e805f) (q (ReplayFast.packedGroup 3 0x19c000400780060084423806f000600a400c802f00be005c6f380911d1e001a002c005000f0064079801b07060dfc0018021001203ec4c783e7072a17241a68007032e09b40fc40059d1e00a2000c38306fe00947478dd90016001400084ab03ae16ec0068011169608ec00740119bb212ac0eb85bb0b1e16cc2fe8013002208ec5a8816307b2040c7178b4d01ee2d22009cb23162e022426483870926007c59040118066062c06181630021003e5c18b1d07b20572006ce8f0032002c012800500020e0c1bf800d1046007c011821900422d9458c810316c100361bf83e680030e0c1bf8b9300022e140b1808500b6) (ReplayFast.packedGroup 0 0x14801b0032000c015812d000e001402f886701d2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok19596 : (runProg 6 (evenMask 217) (s19596,get4 s19596 0) p19596).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.H4 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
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
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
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
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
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
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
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
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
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
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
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
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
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
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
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
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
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
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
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
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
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
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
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
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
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
  have Z2512 := (m.upC 48 0 [49, 32] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2532 := (m.upC 48 1 [50, 32] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2538 := (m.upC 48 1 [56, 16] (by decide))
  have Z2539 := (m.upC 48 1 [32, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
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
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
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
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3084 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3189 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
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
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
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
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4297 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [30, 46] 1 0 (by decide))
  have Z5899 := (m.poolC false [23] [30, 46] 1 0 (by decide))
  have Z5935 := (m.poolC false [43] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6013 := (m.poolC false [3, 45] [30] 0 0 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6137 := (m.poolC false [9, 36] [30] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6141 := (m.poolC false [9, 39] [30] 0 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6180 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6240 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6353 := (m.poolC false [23, 27] [30] 0 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6376 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6382 := (m.poolC false [23, 43] [30] 1 0 (by decide))
  have Z6383 := (m.poolC false [23, 43] [46] 0 0 (by decide))
  have Z6384 := (m.poolC false [23, 43] [46] 0 1 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6506 := (m.poolC false [29, 39] [30] 1 0 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 43] [30] 1 0 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6597 := (m.poolC false [34, 57] [30] 0 0 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6609 := (m.poolC false [36, 43] [30] 0 0 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6625 := (m.poolC false [36, 57] [30] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6633 := (m.poolC false [39, 43] [30] 0 0 (by decide))
  have Z6634 := (m.poolC false [39, 43] [30] 1 0 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [39, 45] [30] 1 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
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
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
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
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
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
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 23, 40] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 24, 43] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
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
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [20, 23, 40] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [23, 24, 43] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [23, 40, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [27, 34, 40] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 40, 43] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  intro h26 h36 h44 h70 h76 h82 h88 h90 h100 h102 h112 h116 h118 h120
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u38 := (R u102 Z1924 102)
  have u49 := Z2507
  have u113 := Z2508
  have u114 := (R u118 (R u116 (R u113 Z2568 113) 116) 118)
  have u52 := (R u116 Z2647 116)
  have u54 := (R u118 Z2753 118)
  have u117 := (R u120 (R u118 (R u102 Z2782 102) 118) 120)
  have u126 := (R u120 (R u118 (R u102 Z2793 102) 118) 120)
  have u86 := (R u120 (R u118 (R u102 Z2795 102) 118) 120)
  have u56 := (R u120 Z2859 120)
  have u119 := (R u120 (R u118 (R u116 Z2886 116) 118) 120)
  have u128 := (R u120 (R u118 (R u116 Z2896 116) 118) 120)
  have u104 := (R u120 (R u118 (R u116 Z2897 116) 118) 120)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s19596 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z5031 u76 76),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z976,(R Z6200 u82 82),Z976,Z976⟩,⟨Z2182,(R Z6983 u70 70),Z2182,Z2182⟩,Z3651⟩,⟨⟨Z194,(R Z5316 u86 86),Z194,Z194⟩,⟨(R Z1282 u90 90),(R Z6466 u104 104),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z7148,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,Z3885⟩,⟨⟨(R Z483 u26 26),(R (R (R Z5562 u26 26) u90 90) u112 112),(R Z483 u26 26),(R Z483 u26 26)⟩,⟨(R (R (R Z1552 u86 86) u90 90) u126 126),(R Z6719 u70 70),(R (R (R Z1552 u86 86) u90 90) u126 126),(R (R (R Z1552 u86 86) u90 90) u126 126)⟩,⟨(R (R (R Z3013 u90 90) u114 114) u126 126),Z7335,(R (R (R Z3013 u90 90) u114 114) u126 126),(R (R (R Z3013 u90 90) u114 114) u126 126)⟩,Z4352⟩,⟨⟨(R u15 Z727 15),Z6016,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u118 (R u102 Z1958 102) 118),Z6857,(R u118 (R u102 Z1958 102) 118),(R u118 (R u102 Z1958 102) 118)⟩,⟨Z3326,(R (R Z7668 u44 44) u104 104),Z3326,Z3326⟩,(R (R Z4770 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z5086 u86 86),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1037,Z6256,Z1037,Z1037⟩,⟨Z2238,(R Z7041 u82 82),Z2238,Z2238⟩,Z3719⟩,⟨⟨(R u15 Z309 15),(R Z5350 u86 86),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1394,Z6548,Z1394,Z1394⟩,⟨(R u113 Z2537 113),(R (R Z7183 u44 44) u82 82),(R u113 Z2537 113),(R u113 Z2537 113)⟩,(R (R (R Z4068 u26 26) u76 76) u90 90)⟩,⟨⟨(R u79 Z551 79),Z5603,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R Z1653 u88 88),Z6742,(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨Z3075,(R (R Z7496 u44 44) u88 88),Z3075,Z3075⟩,(R (R Z4414 u26 26) u90 90)⟩,⟨⟨(R u79 Z753 79),(R Z6066 u70 70),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z2039,(R Z6890 u70 70),Z2039,Z2039⟩,⟨Z3434,(R Z7754 u44 44),Z3434,Z3434⟩,(R Z4809 u112 112)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z5195 u86 86),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1088,(R Z6353 u88 88),Z1088,Z1088⟩,⟨Z2326,(R Z7082 u88 88),Z2326,Z2326⟩,Z3763⟩,⟨⟨Z365,(R (R Z5413 u86 86) u112 112),Z365,Z365⟩,⟨(R (R Z1443 u76 76) u90 90),Z6608,(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨(R u120 (R u116 Z2691 116) 120),(R (R Z7211 u82 82) u88 88),(R u120 (R u116 Z2691 116) 120),(R u120 (R u116 Z2691 116) 120)⟩,(R Z4188 u126 126)⟩,⟨⟨(R u15 Z634 15),(R Z5935 u44 44),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1765,Z6767,Z1765,Z1765⟩,⟨(R u63 Z3127 63),(R Z7525 u88 88),(R u63 Z3127 63),(R u63 Z3127 63)⟩,Z4522⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z6108,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z2133,(R (R (R Z6912 u44 44) u70 70) u82 82),Z2133,Z2133⟩,⟨Z3500,Z7807,Z3500,Z3500⟩,(R Z4899 u112 112)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z5230 u26 26) u90 90),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1185,(R Z6398 u88 88),Z1185,Z1185⟩,⟨Z2361,(R Z7121 u104 104),Z2361,Z2361⟩,Z3861⟩,⟨⟨(R u1 Z408 1),(R (R Z5519 u26 26) u90 90),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1500,(R Z6652 u104 104),Z1500,Z1500⟩,⟨(R u113 Z2946 113),(R (R Z7243 u44 44) u82 82),(R u113 Z2946 113),(R u113 Z2946 113)⟩,(R Z4268 u86 86)⟩,⟨⟨Z688,Z5992,Z688,Z688⟩,⟨(R u36 Z1831 36),(R Z6800 u88 88),(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨(R u63 Z3247 63),Z7591,(R u63 Z3247 63),(R u63 Z3247 63)⟩,(R Z4692 u126 126)⟩,⟨⟨Z934,(R Z6152 u44 44),Z934,Z934⟩,⟨Z2165,(R (R Z6951 u70 70) u88 88),Z2165,Z2165⟩,Z3575,(R (R Z4950 u76 76) u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R (R Z5053 u76 76) u112 112) u126 126),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z984,(R (R Z6208 u82 82) u104 104),Z984,Z984⟩,⟨Z2187,(R (R Z6996 u44 44) u70 70),Z2187,Z2187⟩,Z3661⟩,⟨⟨(R u1 Z213 1),(R (R (R Z5327 u26 26) u86 86) u90 90),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1287,(R Z6476 u44 44),Z1287,Z1287⟩,⟨(R Z2477 u44 44),(R Z7154 u104 104),(R Z2477 u44 44),(R Z2477 u44 44)⟩,(R (R Z3996 u26 26) u90 90)⟩,⟨⟨Z503,(R (R Z5570 u26 26) u90 90),Z503,Z503⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z6723 u70 70),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u63 Z3024 63),(R (R Z7378 u44 44) u104 104),(R u63 Z3024 63),(R u63 Z3024 63)⟩,(R (R Z4372 u26 26) u90 90)⟩,⟨⟨(R u15 Z741 15),(R Z6032 u70 70),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1978,(R Z6865 u104 104),Z1978,Z1978⟩,⟨Z3357,Z7704,Z3357,Z3357⟩,Z4778⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z5104 u26 26) u90 90),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1063,Z6272,Z1063,Z1063⟩,⟨(R (R Z2289 u100 100) u112 112),(R (R Z7046 u82 82) u104 104),(R (R Z2289 u100 100) u112 112),(R (R Z2289 u100 100) u112 112)⟩,Z3735⟩,⟨⟨(R u79 Z331 79),(R (R Z5369 u86 86) u112 112),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1402,Z6566,Z1402,Z1402⟩,⟨(R u49 Z2549 49),(R Z7192 u82 82),(R u49 Z2549 49),(R u49 Z2549 49)⟩,(R Z4078 u76 76)⟩,⟨⟨(R Z562 u76 76),(R Z5628 u112 112),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z6750 u82 82) u88 88),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R (R Z3095 u44 44) u52 52),(R Z7504 u88 88),(R (R Z3095 u44 44) u52 52),(R (R Z3095 u44 44) u52 52)⟩,Z4426⟩,⟨⟨(R u15 Z759 15),(R Z6078 u70 70),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z2104,(R Z6895 u70 70),Z2104,Z2104⟩,⟨Z3458,Z7765,Z3458,Z3458⟩,(R (R Z4819 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z5204 u86 86) u112 112),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1130,(R Z6364 u88 88),Z1130,Z1130⟩,⟨Z2343,(R Z7086 u88 88),Z2343,Z2343⟩,Z3773⟩,⟨⟨Z369,(R (R Z5424 u26 26) u90 90),Z369,Z369⟩,⟨Z1447,Z6625,Z1447,Z1447⟩,⟨(R u49 Z2719 49),(R Z7227 u82 82),(R u49 Z2719 49),(R u49 Z2719 49)⟩,(R (R Z4200 u26 26) u90 90)⟩,⟨⟨(R u79 Z648 79),Z5960,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u36 Z1774 36),Z6780,(R u36 Z1774 36),(R u36 Z1774 36)⟩,⟨(R u127 Z3163 127),(R (R Z7534 u44 44) u88 88),(R u127 Z3163 127),(R u127 Z3163 127)⟩,Z4624⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z6124,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z2141,(R Z6921 u70 70),Z2141,Z2141⟩,⟨Z3506,(R (R Z7818 u44 44) u104 104),Z3506,Z3506⟩,(R Z4916 u76 76)⟩⟩,⟨⟨⟨(R u36 Z159 36),Z5245,(R u36 Z159 36),(R u36 Z159 36)⟩,⟨Z1193,Z6416,Z1193,Z1193⟩,⟨(R Z2373 u38 38),Z7131,(R Z2373 u38 38),(R Z2373 u38 38)⟩,Z3866⟩,⟨⟨(R u1 Z421 1),(R (R Z5530 u26 26) u90 90),(R u1 Z421 1),(R u1 Z421 1)⟩,⟨Z1509,Z6670,Z1509,Z1509⟩,⟨(R u113 Z2955 113),(R (R (R Z7273 u44 44) u82 82) u104 104),(R u113 Z2955 113),(R u113 Z2955 113)⟩,(R Z4288 u86 86)⟩,⟨⟨Z694,Z6000,Z694,Z694⟩,⟨(R (R (R u36 Z1844 36) u44 44) u52 52),(R Z6811 u104 104),(R (R (R u36 Z1844 36) u44 44) u52 52),(R (R (R u36 Z1844 36) u44 44) u52 52)⟩,⟨(R u127 Z3259 127),(R Z7645 u104 104),(R u127 Z3259 127),(R u127 Z3259 127)⟩,(R (R Z4720 u112 112) u126 126)⟩,⟨⟨Z948,(R Z6170 u82 82),Z948,Z948⟩,⟨Z2170,(R (R Z6955 u70 70) u88 88),Z2170,Z2170⟩,Z3613,(R Z4964 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z5062,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1004,(R (R Z6216 u44 44) u82 82),Z1004,Z1004⟩,⟨Z2217,(R (R Z7018 u70 70) u104 104),Z2217,Z2217⟩,Z3670⟩,⟨⟨(R Z244 u70 70),(R (R (R Z5334 u26 26) u86 86) u90 90),(R Z244 u70 70),(R Z244 u70 70)⟩,⟨Z1366,(R Z6514 u44 44),Z1366,Z1366⟩,⟨(R u49 Z2510 49),Z7162,(R u49 Z2510 49),(R u49 Z2510 49)⟩,Z4028⟩,⟨⟨(R Z510 u90 90),(R (R (R Z5577 u26 26) u90 90) u112 112),(R Z510 u90 90),(R Z510 u90 90)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z6727 u70 70),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u127 Z3049 127),(R (R Z7404 u88 88) u104 104),(R u127 Z3049 127),(R u127 Z3049 127)⟩,(R (R Z4380 u26 26) u90 90)⟩,⟨⟨(R u79 Z745 79),(R Z6042 u70 70),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z2002,(R Z6877 u44 44),Z2002,Z2002⟩,⟨Z3380,Z7737,Z3380,Z3380⟩,(R (R (R Z4785 u26 26) u86 86) u90 90)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z5113 u26 26) u90 90),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1075 u117 117),Z6290,(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨(R (R (R Z2293 u76 76) u100 100) u112 112),(R Z7052 u82 82),(R (R (R Z2293 u76 76) u100 100) u112 112),(R (R (R Z2293 u76 76) u100 100) u112 112)⟩,Z3746⟩,⟨⟨(R u79 Z341 79),(R (R Z5393 u86 86) u112 112),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1412,(R Z6582 u44 44),Z1412,Z1412⟩,⟨(R u116 (R u113 Z2622 113) 116),(R (R Z7203 u82 82) u88 88),(R u116 (R u113 Z2622 113) 116),(R u116 (R u113 Z2622 113) 116)⟩,(R Z4104 u76 76)⟩,⟨⟨(R Z587 u44 44),(R (R Z5749 u112 112) u126 126),(R Z587 u44 44),(R Z587 u44 44)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z6755 u82 82),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u116 Z3105 116),(R Z7508 u88 88),(R u116 Z3105 116),(R u116 Z3105 116)⟩,(R Z4456 u112 112)⟩,⟨⟨(R u15 Z763 15),(R (R Z6084 u44 44) u70 70),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z2110,(R (R Z6901 u70 70) u82 82),Z2110,Z2110⟩,⟨Z3467,(R (R Z7777 u44 44) u104 104),Z3467,Z3467⟩,Z4836⟩⟩,⟨⟨⟨(R u65 Z115 65),Z5211,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1154,(R (R Z6374 u88 88) u104 104),Z1154,Z1154⟩,⟨Z2348,(R (R Z7090 u44 44) u88 88),Z2348,Z2348⟩,Z3830⟩,⟨⟨Z378,Z5456,Z378,Z378⟩,⟨Z1478,(R (R Z6633 u44 44) u104 104),Z1478,Z1478⟩,⟨(R u49 Z2914 49),(R (R Z7231 u82 82) u104 104),(R u49 Z2914 49),(R u49 Z2914 49)⟩,Z4228⟩,⟨⟨(R u79 Z659 79),Z5968,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R Z1812 u100 100),Z6789,(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨Z3189,(R Z7542 u88 88),Z3189,Z3189⟩,(R Z4636 u112 112)⟩,⟨⟨(R Z885 u26 26),Z6136,(R Z885 u26 26),(R Z885 u26 26)⟩,⟨Z2145,(R Z6935 u70 70),Z2145,Z2145⟩,⟨Z3536,(R Z7836 u44 44),Z3536,Z3536⟩,(R (R (R Z4923 u26 26) u76 76) u90 90)⟩⟩,⟨⟨⟨Z173,Z5266,Z173,Z173⟩,⟨(R Z1205 u56 56),(R Z6432 u44 44),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R u102 Z2392 102),Z7137,(R u102 Z2392 102),(R u102 Z2392 102)⟩,Z3875⟩,⟨⟨(R u65 Z437 65),(R (R Z5536 u26 26) u90 90),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1516,(R Z6686 u44 44),Z1516,Z1516⟩,⟨Z2965,(R Z7293 u88 88),Z2965,Z2965⟩,(R (R Z4298 u86 86) u112 112)⟩,⟨⟨Z709,Z6006,Z709,Z709⟩,⟨(R Z1894 u38 38),(R Z6824 u44 44),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u63 Z3268 63),Z7654,(R u63 Z3268 63),(R u63 Z3268 63)⟩,(R Z4738 u76 76)⟩,⟨⟨Z966,(R (R Z6180 u82 82) u88 88),Z966,Z966⟩,⟨Z2174,(R Z6973 u70 70),Z2174,Z2174⟩,Z3619,(R (R (R Z4977 u26 26) u76 76) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z5077 u86 86),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R (R Z1017 u82 82) u88 88),(R Z6240 u88 88),(R (R Z1017 u82 82) u88 88),(R (R Z1017 u82 82) u88 88)⟩,⟨Z2229,(R Z7037 u82 82),Z2229,Z2229⟩,Z3703⟩,⟨⟨(R Z271 u38 38),(R (R (R (R Z5339 u26 26) u86 86) u90 90) u126 126),(R Z271 u38 38),(R Z271 u38 38)⟩,⟨Z1389,Z6538,Z1389,Z1389⟩,⟨(R u49 Z2518 49),(R (R Z7174 u82 82) u88 88),(R u49 Z2518 49),(R u49 Z2518 49)⟩,(R (R Z4058 u76 76) u86 86)⟩,⟨⟨(R u15 Z518 15),(R (R (R (R Z5583 u26 26) u90 90) u112 112) u126 126),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1629,(R Z6734 u88 88),Z1629,Z1629⟩,⟨(R u127 Z3057 127),(R Z7448 u44 44),(R u127 Z3057 127),(R u127 Z3057 127)⟩,(R (R Z4402 u26 26) u90 90)⟩,⟨⟨(R u79 Z749 79),(R Z6056 u70 70),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R (R Z2028 u104 104) u119 119),(R Z6886 u70 70),(R (R Z2028 u104 104) u119 119),(R (R Z2028 u104 104) u119 119)⟩,⟨Z3417,Z7747,Z3417,Z3417⟩,(R (R Z4795 u86 86) u112 112)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z5167,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1081,(R Z6322 u104 104),Z1081,Z1081⟩,⟨Z2312,Z7067,Z2312,Z2312⟩,Z3759⟩,⟨⟨Z349,(R (R Z5399 u86 86) u112 112),Z349,Z349⟩,⟨Z1427,Z6597,Z1427,Z1427⟩,⟨(R u113 Z2635 113),(R (R Z7207 u82 82) u88 88),(R u113 Z2635 113),(R u113 Z2635 113)⟩,(R (R Z4134 u26 26) u90 90)⟩,⟨⟨Z618,(R (R Z5834 u112 112) u126 126),Z618,Z618⟩,⟨Z1712,(R (R Z6759 u44 44) u82 82),Z1712,Z1712⟩,⟨Z3113,(R Z7518 u88 88),Z3113,Z3113⟩,Z4484⟩,⟨⟨(R u15 Z768 15),(R Z6100 u70 70),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z2121,(R (R Z6906 u70 70) u82 82),Z2121,Z2121⟩,⟨Z3493,Z7793,Z3493,Z3493⟩,Z4878⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z5223 u26 26) u90 90),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R (R Z1179 u88 88) u119 119),(R (R Z6382 u44 44) u88 88),(R (R Z1179 u88 88) u119 119),(R (R Z1179 u88 88) u119 119)⟩,⟨Z2354,(R Z7111 u104 104),Z2354,Z2354⟩,Z3849⟩,⟨⟨(R (R (R Z403 u70 70) u88 88) u104 104),(R Z5499 u112 112),(R (R (R Z403 u70 70) u88 88) u104 104),(R (R (R Z403 u70 70) u88 88) u104 104)⟩,⟨Z1491,(R Z6638 u104 104),Z1491,Z1491⟩,⟨(R u49 Z2929 49),(R Z7237 u82 82),(R u49 Z2929 49),(R u49 Z2929 49)⟩,(R (R (R Z4258 u26 26) u86 86) u90 90)⟩,⟨⟨Z676,Z5980,Z676,Z676⟩,⟨Z1817,(R Z6796 u88 88),Z1817,Z1817⟩,⟨(R Z3201 u54 54),(R (R Z7551 u88 88) u104 104),(R Z3201 u54 54),(R Z3201 u54 54)⟩,(R Z4660 u112 112)⟩,⟨⟨(R Z889 u26 26),(R Z6143 u104 104),(R Z889 u26 26),(R Z889 u26 26)⟩,⟨Z2155,(R (R Z6941 u44 44) u70 70),Z2155,Z2155⟩,Z3555,(R (R (R (R Z4938 u26 26) u76 76) u86 86) u90 90)⟩⟩,⟨⟨⟨(R Z190 u100 100),Z5287,(R Z190 u100 100),(R Z190 u100 100)⟩,⟨(R Z1259 u26 26),Z6456,(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z7144,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,Z3880⟩,⟨⟨Z455,(R (R (R Z5541 u26 26) u90 90) u126 126),Z455,Z455⟩,⟨(R (R (R Z1548 u86 86) u90 90) u126 126),(R (R Z6714 u70 70) u82 82),(R (R (R Z1548 u86 86) u90 90) u126 126),(R (R (R Z1548 u86 86) u90 90) u126 126)⟩,⟨(R Z2990 u26 26),(R (R Z7313 u88 88) u104 104),(R Z2990 u26 26),(R Z2990 u26 26)⟩,Z4320⟩,⟨⟨(R Z721 u70 70),(R Z6011 u44 44),(R Z721 u70 70),(R Z721 u70 70)⟩,⟨(R u102 Z1901 102),(R Z6851 u44 44),(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨Z3317,(R Z7660 u104 104),Z3317,Z3317⟩,Z4760⟩,⟨⟨Z971,(R Z6188 u82 82),Z971,Z971⟩,⟨Z2178,(R (R Z6977 u44 44) u70 70),Z2178,Z2178⟩,Z3639,(R Z4989 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z5047 u76 76) u112 112),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z978,(R Z6204 u82 82),Z978,Z978⟩,⟨Z2183,(R Z6984 u70 70),Z2183,Z2183⟩,Z3652⟩,⟨⟨(R u1 Z200 1),(R (R Z5323 u86 86) u112 112),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R Z1283 u90 90),(R Z6468 u104 104),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨(R u127 (R u79 Z2447 79) 127),Z7151,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,(R Z3976 u76 76)⟩,⟨⟨(R Z484 u26 26),(R (R Z5564 u26 26) u90 90),(R Z484 u26 26),(R Z484 u26 26)⟩,⟨Z1553,(R Z6720 u70 70),Z1553,Z1553⟩,⟨(R (R Z3015 u90 90) u114 114),(R Z7336 u104 104),(R (R Z3015 u90 90) u114 114),(R (R Z3015 u90 90) u114 114)⟩,(R Z4354 u112 112)⟩,⟨⟨(R u15 Z731 15),Z6026,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u118 (R u102 Z1967 102) 118),Z6859,(R u118 (R u102 Z1967 102) 118),(R u118 (R u102 Z1967 102) 118)⟩,⟨Z3328,(R Z7669 u104 104),Z3328,Z3328⟩,Z4773⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z5087 u86 86) u126 126),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1044,Z6260,Z1044,Z1044⟩,⟨Z2240,(R Z7042 u82 82),Z2240,Z2240⟩,Z3721⟩,⟨⟨(R u15 Z314 15),(R (R Z5351 u86 86) u126 126),(R u15 Z314 15),(R u15 Z314 15)⟩,⟨Z1399,(R Z6551 u44 44),Z1399,Z1399⟩,⟨(R u113 Z2538 113),(R (R Z7188 u82 82) u88 88),(R u113 Z2538 113),(R u113 Z2538 113)⟩,(R Z4070 u76 76)⟩,⟨⟨(R u79 Z555 79),(R Z5604 u112 112),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R (R Z1654 u88 88) u128 128),Z6744,(R (R Z1654 u88 88) u128 128),(R (R Z1654 u88 88) u128 128)⟩,⟨Z3084,(R Z7501 u88 88),Z3084,Z3084⟩,(R (R Z4416 u26 26) u90 90)⟩,⟨⟨(R u79 Z754 79),(R Z6070 u70 70),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u36 Z2048 36),(R Z6892 u70 70),(R u36 Z2048 36),(R u36 Z2048 36)⟩,⟨Z3437,Z7758,Z3437,Z3437⟩,(R (R Z4813 u26 26) u90 90)⟩⟩,⟨⟨⟨(R (R Z87 u70 70) u82 82),(R Z5197 u86 86),(R (R Z87 u70 70) u82 82),(R (R Z87 u70 70) u82 82)⟩,⟨Z1090,(R Z6354 u88 88),Z1090,Z1090⟩,⟨Z2338,(R Z7083 u88 88),Z2338,Z2338⟩,Z3764⟩,⟨⟨Z366,(R (R (R Z5414 u86 86) u112 112) u126 126),Z366,Z366⟩,⟨(R (R Z1444 u76 76) u90 90),(R Z6609 u44 44),(R (R Z1444 u76 76) u90 90),(R (R Z1444 u76 76) u90 90)⟩,⟨(R u116 (R (R Z2697 u100 100) u114 114) 116),(R (R Z7214 u82 82) u88 88),(R u116 (R (R Z2697 u100 100) u114 114) 116),(R u116 (R (R Z2697 u100 100) u114 114) 116)⟩,(R Z4192 u86 86)⟩,⟨⟨(R u79 Z645 79),(R Z5954 u70 70),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u36 Z1770 36),(R Z6772 u104 104),(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨(R u63 Z3128 63),(R (R Z7526 u44 44) u88 88),(R u63 Z3128 63),(R u63 Z3128 63)⟩,(R Z4538 u112 112)⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z6114 u88 88),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z2134,(R Z6917 u70 70),Z2134,Z2134⟩,⟨Z3501,(R Z7808 u44 44),Z3501,Z3501⟩,(R (R Z4900 u112 112) u126 126)⟩⟩,⟨⟨⟨Z141,(R (R (R Z5231 u26 26) u90 90) u112 112),Z141,Z141⟩,⟨Z1187,Z6404,Z1187,Z1187⟩,⟨Z2364,Z7122,Z2364,Z2364⟩,Z3862⟩,⟨⟨(R u1 Z411 1),(R (R (R Z5520 u26 26) u90 90) u126 126),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1502,(R Z6654 u44 44),Z1502,Z1502⟩,⟨(R u113 Z2947 113),(R (R Z7252 u44 44) u82 82),(R u113 Z2947 113),(R u113 Z2947 113)⟩,(R Z4270 u86 86)⟩,⟨⟨Z689,Z5994,Z689,Z689⟩,⟨(R (R (R u36 Z1839 36) u44 44) u52 52),(R (R Z6801 u44 44) u88 88),(R (R (R u36 Z1839 36) u44 44) u52 52),(R (R (R u36 Z1839 36) u44 44) u52 52)⟩,⟨(R u127 Z3253 127),(R Z7592 u44 44),(R u127 Z3253 127),(R u127 Z3253 127)⟩,(R Z4696 u112 112)⟩,⟨⟨Z939,Z6156,Z939,Z939⟩,⟨Z2166,(R (R (R Z6952 u70 70) u88 88) u104 104),Z2166,Z2166⟩,Z3589,(R (R (R Z4951 u76 76) u86 86) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z5057 u86 86),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z987,(R Z6210 u82 82),Z987,Z987⟩,⟨Z2189,(R (R Z7004 u44 44) u70 70),Z2189,Z2189⟩,Z3665⟩,⟨⟨(R u65 Z232 65),(R (R (R Z5328 u26 26) u86 86) u90 90),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1341,Z6490,Z1341,Z1341⟩,⟨Z2478,(R Z7157 u104 104),Z2478,Z2478⟩,Z4000⟩,⟨⟨(R (R Z506 u76 76) u90 90),(R (R (R Z5571 u26 26) u90 90) u126 126),(R (R Z506 u76 76) u90 90),(R (R Z506 u76 76) u90 90)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z6724 u70 70) u104 104),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u63 Z3025 63),(R Z7399 u88 88),(R u63 Z3025 63),(R u63 Z3025 63)⟩,(R (R Z4374 u26 26) u90 90)⟩,⟨⟨(R u79 Z742 79),(R (R Z6034 u70 70) u82 82),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1980,(R Z6868 u104 104),Z1980,Z1980⟩,⟨Z3372,(R Z7714 u104 104),Z3372,Z3372⟩,(R Z4780 u112 112)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z5107 u26 26) u90 90),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R Z1071 u86 86) u117 117),(R Z6274 u44 44),(R (R Z1071 u86 86) u117 117),(R (R Z1071 u86 86) u117 117)⟩,⟨(R (R (R Z2290 u76 76) u100 100) u112 112),(R Z7047 u82 82),(R (R (R Z2290 u76 76) u100 100) u112 112),(R (R (R Z2290 u76 76) u100 100) u112 112)⟩,Z3739⟩,⟨⟨(R u79 Z334 79),(R Z5371 u86 86),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1403,Z6568,Z1403,Z1403⟩,⟨(R u49 Z2550 49),(R Z7193 u82 82),(R u49 Z2550 49),(R u49 Z2550 49)⟩,(R Z4092 u76 76)⟩,⟨⟨Z568,(R Z5728 u112 112),Z568,Z568⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z6751 u82 82),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R (R Z3096 u44 44) u52 52),(R (R Z7505 u88 88) u104 104),(R (R Z3096 u44 44) u52 52),(R (R Z3096 u44 44) u52 52)⟩,Z4440⟩,⟨⟨(R u15 Z760 15),(R Z6080 u70 70),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z2105,(R (R Z6896 u44 44) u70 70),Z2105,Z2105⟩,⟨Z3460,Z7770,Z3460,Z3460⟩,(R (R (R Z4822 u26 26) u90 90) u112 112)⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z5206 u86 86),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1135,(R Z6366 u88 88),Z1135,Z1135⟩,⟨Z2344,(R Z7087 u88 88),Z2344,Z2344⟩,Z3774⟩,⟨⟨Z372,(R (R Z5429 u26 26) u90 90),Z372,Z372⟩,⟨Z1452,Z6628,Z1452,Z1452⟩,⟨(R Z2724 u54 54),(R Z7228 u82 82),(R Z2724 u54 54),(R Z2724 u54 54)⟩,Z4204⟩,⟨⟨(R u79 Z656 79),(R Z5962 u82 82),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1791,Z6785,Z1791,Z1791⟩,⟨(R u127 Z3166 127),(R Z7535 u88 88),(R u127 Z3166 127),(R u127 Z3166 127)⟩,Z4628⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z6130,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z2142,(R (R Z6927 u44 44) u70 70),Z2142,Z2142⟩,⟨Z3510,(R (R Z7823 u44 44) u104 104),Z3510,Z3510⟩,(R (R Z4917 u76 76) u112 112)⟩⟩,⟨⟨⟨(R u36 Z160 36),Z5260,(R u36 Z160 36),(R u36 Z160 36)⟩,⟨Z1194,(R Z6423 u104 104),Z1194,Z1194⟩,⟨(R u102 Z2379 102),(R Z7132 u44 44),(R u102 Z2379 102),(R u102 Z2379 102)⟩,Z3868⟩,⟨⟨(R u1 Z424 1),(R (R (R Z5531 u26 26) u90 90) u126 126),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1510,Z6672,Z1510,Z1510⟩,⟨(R u113 Z2956 113),(R (R Z7278 u44 44) u82 82),(R u113 Z2956 113),(R u113 Z2956 113)⟩,(R Z4292 u86 86)⟩,⟨⟨Z695,(R Z6002 u104 104),Z695,Z695⟩,⟨Z1871,Z6819,Z1871,Z1871⟩,⟨(R (R u127 (R Z3263 u119 119) 127) u128 128),(R Z7647 u44 44),(R (R u127 (R Z3263 u119 119) 127) u128 128),(R (R u127 (R Z3263 u119 119) 127) u128 128)⟩,(R Z4732 u126 126)⟩,⟨⟨Z949,(R Z6172 u82 82),Z949,Z949⟩,⟨Z2171,(R (R Z6966 u44 44) u70 70),Z2171,Z2171⟩,Z3614,(R (R (R Z4966 u26 26) u76 76) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z5073 u86 86),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u116 Z1005 116),(R Z6220 u82 82),(R u116 Z1005 116),(R u116 Z1005 116)⟩,⟨Z2218,(R (R Z7022 u44 44) u70 70),Z2218,Z2218⟩,Z3684⟩,⟨⟨Z261,(R (R (R Z5335 u26 26) u86 86) u90 90),Z261,Z261⟩,⟨Z1369,(R Z6516 u44 44),Z1369,Z1369⟩,⟨(R u49 Z2512 49),(R Z7166 u44 44),(R u49 Z2512 49),(R u49 Z2512 49)⟩,Z4032⟩,⟨⟨Z512,(R (R Z5579 u26 26) u90 90),Z512,Z512⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z6730 u70 70),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u127 Z3050 127),(R Z7405 u88 88),(R u127 Z3050 127),(R u127 Z3050 127)⟩,(R (R Z4392 u26 26) u90 90)⟩,⟨⟨(R u79 Z746 79),(R (R Z6046 u70 70) u88 88),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z2016,Z6880,Z2016,Z2016⟩,⟨Z3394,Z7740,Z3394,Z3394⟩,(R Z4788 u86 86)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R (R Z5114 u26 26) u90 90) u126 126),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1077,Z6292,Z1077,Z1077⟩,⟨(R (R (R Z2294 u76 76) u100 100) u112 112),(R Z7054 u88 88),(R (R (R Z2294 u76 76) u100 100) u112 112),(R (R (R Z2294 u76 76) u100 100) u112 112)⟩,Z3747⟩,⟨⟨(R u79 Z343 79),(R (R Z5396 u86 86) u126 126),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1413,(R Z6583 u44 44),Z1413,Z1413⟩,⟨(R u116 (R u113 Z2623 113) 116),(R (R Z7204 u82 82) u88 88),(R u116 (R u113 Z2623 113) 116),(R u116 (R u113 Z2623 113) 116)⟩,(R (R Z4108 u76 76) u112 112)⟩,⟨⟨(R Z588 u44 44),(R Z5824 u112 112),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z6756 u82 82),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u116 Z3106 116),(R Z7511 u88 88),(R u116 Z3106 116),(R u116 Z3106 116)⟩,Z4462⟩,⟨⟨(R u15 Z764 15),(R Z6086 u70 70),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z2112,(R (R Z6902 u70 70) u82 82),Z2112,Z2112⟩,⟨Z3488,(R Z7782 u44 44),Z3488,Z3488⟩,Z4851⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z5218 u112 112),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1167,(R (R Z6375 u88 88) u104 104),Z1167,Z1167⟩,⟨Z2349,(R Z7091 u88 88),Z2349,Z2349⟩,Z3842⟩,⟨⟨(R (R Z400 u70 70) u88 88),(R Z5460 u112 112),(R (R Z400 u70 70) u88 88),(R (R Z400 u70 70) u88 88)⟩,⟨Z1480,(R (R Z6634 u44 44) u104 104),Z1480,Z1480⟩,⟨(R u49 Z2917 49),(R Z7232 u82 82),(R u49 Z2917 49),(R u49 Z2917 49)⟩,Z4232⟩,⟨⟨(R u79 Z660 79),(R Z5974 u88 88),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R Z1813 u100 100),(R Z6793 u88 88),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨Z3196,(R (R Z7546 u88 88) u104 104),Z3196,Z3196⟩,(R Z4648 u126 126)⟩,⟨⟨(R Z886 u26 26),Z6137,(R Z886 u26 26),(R Z886 u26 26)⟩,⟨Z2146,(R Z6936 u70 70),Z2146,Z2146⟩,⟨Z3539,Z7839,Z3539,Z3539⟩,(R Z4924 u76 76)⟩⟩,⟨⟨⟨Z179,(R Z5267 u126 126),Z179,Z179⟩,⟨(R Z1208 u56 56),Z6436,(R Z1208 u56 56),(R Z1208 u56 56)⟩,⟨(R (R Z2397 u112 112) u126 126),(R Z7138 u104 104),(R (R Z2397 u112 112) u126 126),(R (R Z2397 u112 112) u126 126)⟩,Z3876⟩,⟨⟨(R u65 Z440 65),(R (R Z5537 u26 26) u90 90),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1520,(R Z6688 u44 44),Z1520,Z1520⟩,⟨Z2976,Z7295,Z2976,Z2976⟩,(R (R Z4300 u86 86) u112 112)⟩,⟨⟨Z716,Z6007,Z716,Z716⟩,⟨(R Z1896 u38 38),Z6825,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u63 Z3270 63),(R Z7655 u44 44),(R u63 Z3270 63),(R u63 Z3270 63)⟩,(R Z4740 u76 76)⟩,⟨⟨Z967,(R Z6182 u82 82),Z967,Z967⟩,⟨Z2175,(R Z6974 u70 70),Z2175,Z2175⟩,Z3620,(R Z4980 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z5080 u86 86),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1023,Z6242,Z1023,Z1023⟩,⟨Z2230,(R Z7038 u82 82),Z2230,Z2230⟩,Z3706⟩,⟨⟨(R Z272 u38 38),(R Z5341 u86 86),(R Z272 u38 38),(R Z272 u38 38)⟩,⟨Z1390,Z6540,Z1390,Z1390⟩,⟨(R u49 Z2524 49),(R Z7176 u82 82),(R u49 Z2524 49),(R u49 Z2524 49)⟩,(R (R Z4060 u76 76) u86 86)⟩,⟨⟨(R u15 Z519 15),(R (R (R Z5586 u26 26) u90 90) u126 126),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1630,Z6739,Z1630,Z1630⟩,⟨(R u127 Z3061 127),(R (R Z7469 u44 44) u104 104),(R u127 Z3061 127),(R u127 Z3061 127)⟩,(R (R Z4404 u26 26) u90 90)⟩,⟨⟨(R u79 Z750 79),(R Z6058 u70 70),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R Z2029 u119 119),(R (R Z6887 u70 70) u88 88),(R Z2029 u119 119),(R Z2029 u119 119)⟩,⟨Z3418,(R Z7748 u104 104),Z3418,Z3418⟩,(R (R Z4798 u86 86) u126 126)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z5168 u112 112),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1082,(R Z6330 u44 44),Z1082,Z1082⟩,⟨Z2316,(R Z7068 u88 88),Z2316,Z2316⟩,Z3760⟩,⟨⟨Z353,(R (R Z5404 u86 86) u112 112),Z353,Z353⟩,⟨Z1429,Z6598,Z1429,Z1429⟩,⟨(R u113 Z2636 113),(R (R (R Z7208 u82 82) u88 88) u104 104),(R u113 Z2636 113),(R u113 Z2636 113)⟩,(R (R Z4136 u26 26) u90 90)⟩,⟨⟨(R u15 Z621 15),(R Z5853 u112 112),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R Z1737 u38 38),(R Z6760 u82 82),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u116 Z3117 116),(R Z7522 u88 88),(R u116 Z3117 116),(R u116 Z3117 116)⟩,Z4488⟩,⟨⟨(R u79 Z786 79),(R Z6102 u82 82),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z2125,(R (R Z6907 u70 70) u82 82),Z2125,Z2125⟩,⟨Z3495,(R (R Z7798 u44 44) u104 104),Z3495,Z3495⟩,(R Z4879 u112 112)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z5224 u26 26) u90 90),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R (R Z1180 u88 88) u119 119),(R (R Z6383 u44 44) u88 88),(R (R Z1180 u88 88) u119 119),(R (R Z1180 u88 88) u119 119)⟩,⟨Z2355,(R Z7113 u44 44),Z2355,Z2355⟩,Z3854⟩,⟨⟨(R (R Z404 u88 88) u104 104),(R (R Z5510 u26 26) u90 90),(R (R Z404 u88 88) u104 104),(R (R Z404 u88 88) u104 104)⟩,⟨Z1494,(R Z6639 u104 104),Z1494,Z1494⟩,⟨(R u49 Z2932 49),(R Z7238 u82 82),(R u49 Z2932 49),(R u49 Z2932 49)⟩,(R (R (R Z4260 u26 26) u86 86) u90 90)⟩,⟨⟨Z678,Z5982,Z678,Z678⟩,⟨(R u36 Z1819 36),(R Z6797 u88 88),(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨(R Z3203 u54 54),(R (R Z7552 u44 44) u88 88),(R Z3203 u54 54),(R Z3203 u54 54)⟩,(R Z4672 u126 126)⟩,⟨⟨Z917,(R Z6144 u104 104),Z917,Z917⟩,⟨Z2156,(R (R Z6947 u70 70) u88 88),Z2156,Z2156⟩,Z3559,(R (R Z4939 u76 76) u86 86)⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u100 100),(R Z5288 u112 112),(R (R Z191 u76 76) u100 100),(R (R Z191 u76 76) u100 100)⟩,⟨(R Z1260 u26 26),Z6458,(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z7145 u104 104),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,Z3881⟩,⟨⟨Z459,(R (R Z5559 u26 26) u90 90),Z459,Z459⟩,⟨(R (R Z1549 u90 90) u126 126),(R Z6716 u70 70),(R (R Z1549 u90 90) u126 126),(R (R Z1549 u90 90) u126 126)⟩,⟨(R Z2991 u26 26),(R (R Z7315 u44 44) u88 88),(R Z2991 u26 26),(R Z2991 u26 26)⟩,Z4340⟩,⟨⟨(R Z722 u70 70),(R Z6012 u44 44),(R Z722 u70 70),(R Z722 u70 70)⟩,⟨(R u102 Z1906 102),Z6852,(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨Z3318,(R Z7662 u44 44),Z3318,Z3318⟩,(R Z4764 u112 112)⟩,⟨⟨Z972,(R Z6194 u82 82),Z972,Z972⟩,⟨Z2179,(R Z6978 u70 70),Z2179,Z2179⟩,Z3641,(R Z5007 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R (R Z5050 u76 76) u126 126),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z981,(R (R Z6206 u82 82) u104 104),Z981,Z981⟩,⟨Z2185,(R (R Z6985 u70 70) u104 104),Z2185,Z2185⟩,Z3654⟩,⟨⟨(R u1 Z201 1),(R Z5325 u86 86),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R Z1285 u90 90),Z6472,(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨(R Z2475 u44 44),(R Z7152 u104 104),(R Z2475 u44 44),(R Z2475 u44 44)⟩,Z3984⟩,⟨⟨(R Z485 u26 26),(R (R Z5567 u26 26) u90 90),(R Z485 u26 26),(R Z485 u26 26)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z6721 u70 70),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R (R (R Z3016 u90 90) u114 114) u126 126),(R Z7357 u44 44),(R (R (R Z3016 u90 90) u114 114) u126 126),(R (R (R Z3016 u90 90) u114 114) u126 126)⟩,(R Z4356 u112 112)⟩,⟨⟨(R u15 Z732 15),Z6028,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R (R u102 (R Z1972 u70 70) 102) u104 104),Z6862,(R (R u102 (R Z1972 u70 70) 102) u104 104),(R (R u102 (R Z1972 u70 70) 102) u104 104)⟩,⟨Z3352,(R Z7672 u104 104),Z3352,Z3352⟩,Z4776⟩⟩,⟨⟨⟨(R u65 Z34 65),Z5091,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1046,(R Z6266 u104 104),Z1046,Z1046⟩,⟨Z2241,(R Z7044 u82 82),Z2241,Z2241⟩,Z3722⟩,⟨⟨(R u15 Z320 15),(R Z5365 u86 86),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1400,(R Z6552 u44 44),Z1400,Z1400⟩,⟨(R u113 Z2539 113),(R Z7190 u82 82),(R u113 Z2539 113),(R u113 Z2539 113)⟩,(R Z4072 u76 76)⟩,⟨⟨(R u79 Z556 79),Z5606,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R (R Z1656 u88 88) u128 128),Z6747,(R (R Z1656 u88 88) u128 128),(R (R Z1656 u88 88) u128 128)⟩,⟨(R (R Z3092 u44 44) u52 52),(R Z7502 u88 88),(R (R Z3092 u44 44) u52 52),(R (R Z3092 u44 44) u52 52)⟩,(R (R (R Z4418 u26 26) u90 90) u126 126)⟩,⟨⟨(R u79 Z755 79),(R Z6072 u70 70),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z2083,(R Z6893 u70 70),Z2083,Z2083⟩,⟨Z3451,(R Z7759 u44 44),Z3451,Z3451⟩,(R (R Z4815 u26 26) u90 90)⟩⟩,⟨⟨⟨Z88,(R Z5200 u86 86),Z88,Z88⟩,⟨Z1093,(R Z6358 u88 88),Z1093,Z1093⟩,⟨Z2340,(R Z7084 u88 88),Z2340,Z2340⟩,Z3765⟩,⟨⟨Z367,(R (R Z5417 u86 86) u126 126),Z367,Z367⟩,⟨(R Z1445 u76 76),(R Z6610 u44 44),(R Z1445 u76 76),(R Z1445 u76 76)⟩,⟨(R u49 Z2712 49),(R Z7215 u82 82),(R u49 Z2712 49),(R u49 Z2712 49)⟩,Z4196⟩,⟨⟨(R u79 Z646 79),(R Z5956 u70 70),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u36 Z1772 36),(R Z6774 u44 44),(R u36 Z1772 36),(R u36 Z1772 36)⟩,⟨(R u63 Z3140 63),(R Z7530 u88 88),(R u63 Z3140 63),(R u63 Z3140 63)⟩,Z4546⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z6120,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z2135,(R (R Z6918 u70 70) u88 88),Z2135,Z2135⟩,⟨Z3503,(R Z7811 u44 44),Z3503,Z3503⟩,(R (R Z4905 u76 76) u86 86)⟩⟩,⟨⟨⟨Z149,(R (R Z5233 u26 26) u90 90),Z149,Z149⟩,⟨Z1188,Z6410,Z1188,Z1188⟩,⟨Z2367,Z7124,Z2367,Z2367⟩,Z3863⟩,⟨⟨(R u1 Z414 1),(R (R Z5521 u26 26) u90 90),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1503,(R Z6656 u44 44),Z1503,Z1503⟩,⟨(R u113 Z2952 113),(R (R Z7260 u44 44) u82 82),(R u113 Z2952 113),(R u113 Z2952 113)⟩,(R Z4282 u86 86)⟩,⟨⟨Z690,Z5996,Z690,Z690⟩,⟨(R (R (R u36 Z1842 36) u44 44) u52 52),(R Z6802 u88 88),(R (R (R u36 Z1842 36) u44 44) u52 52),(R (R (R u36 Z1842 36) u44 44) u52 52)⟩,⟨(R u127 Z3256 127),(R (R Z7613 u44 44) u104 104),(R u127 Z3256 127),(R u127 Z3256 127)⟩,(R Z4708 u126 126)⟩,⟨⟨Z940,Z6166,Z940,Z940⟩,⟨Z2168,(R (R Z6953 u70 70) u88 88),Z2168,Z2168⟩,Z3595,(R (R (R Z4952 u26 26) u76 76) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z5058,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z994 u52 52),(R Z6212 u82 82),(R Z994 u52 52),(R Z994 u52 52)⟩,⟨(R Z2212 u44 44),(R (R Z7011 u44 44) u70 70),(R Z2212 u44 44),(R Z2212 u44 44)⟩,Z3666⟩,⟨⟨(R u65 Z237 65),(R (R (R Z5329 u26 26) u86 86) u90 90),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1343,Z6492,Z1343,Z1343⟩,⟨(R Z2479 u44 44),(R Z7158 u44 44),(R Z2479 u44 44),(R Z2479 u44 44)⟩,Z4020⟩,⟨⟨(R Z507 u76 76),(R (R (R Z5573 u26 26) u90 90) u112 112),(R Z507 u76 76),(R Z507 u76 76)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z6725 u70 70),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u63 Z3037 63),(R Z7400 u88 88),(R u63 Z3037 63),(R u63 Z3037 63)⟩,(R (R Z4376 u26 26) u90 90)⟩,⟨⟨(R u79 Z743 79),(R (R Z6036 u70 70) u82 82),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1983,(R Z6869 u44 44),Z1983,Z1983⟩,⟨Z3375,Z7735,Z3375,Z3375⟩,Z4782⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z5110 u26 26) u90 90),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R Z1072 u86 86) u117 117),(R Z6276 u44 44),(R (R Z1072 u86 86) u117 117),(R (R Z1072 u86 86) u117 117)⟩,⟨(R (R Z2291 u76 76) u112 112),(R (R Z7048 u44 44) u82 82),(R (R Z2291 u76 76) u112 112),(R (R Z2291 u76 76) u112 112)⟩,Z3742⟩,⟨⟨(R u79 Z335 79),(R (R Z5372 u86 86) u126 126),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1404,(R Z6575 u104 104),Z1404,Z1404⟩,⟨(R u49 Z2551 49),(R (R Z7195 u82 82) u104 104),(R u49 Z2551 49),(R u49 Z2551 49)⟩,(R Z4098 u76 76)⟩,⟨⟨Z577,Z5745,Z577,Z577⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z6752 u82 82),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R (R Z3097 u44 44) u52 52),(R Z7506 u88 88),(R (R Z3097 u44 44) u52 52),(R (R Z3097 u44 44) u52 52)⟩,Z4444⟩,⟨⟨(R u15 Z761 15),(R (R Z6082 u44 44) u70 70),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z2107,(R Z6897 u70 70),Z2107,Z2107⟩,⟨Z3463,(R Z7771 u44 44),Z3463,Z3463⟩,(R (R Z4824 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z5207 u86 86) u126 126),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1136,(R Z6368 u88 88),Z1136,Z1136⟩,⟨Z2345,(R (R Z7088 u88 88) u104 104),Z2345,Z2345⟩,Z3806⟩,⟨⟨Z375,(R (R (R Z5430 u26 26) u90 90) u126 126),Z375,Z375⟩,⟨Z1470,(R Z6631 u104 104),Z1470,Z1470⟩,⟨(R u63 Z2826 63),(R Z7229 u82 82),(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z4208⟩,⟨⟨(R u79 Z657 79),(R Z5964 u82 82),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1808,Z6787,Z1808,Z1808⟩,⟨(R (R Z3175 u117 117) u126 126),(R (R Z7539 u88 88) u104 104),(R (R Z3175 u117 117) u126 126),(R (R Z3175 u117 117) u126 126)⟩,Z4632⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z6132,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z2143,(R (R Z6932 u70 70) u88 88),Z2143,Z2143⟩,⟨Z3517,(R (R Z7826 u44 44) u104 104),Z3517,Z3517⟩,(R (R Z4920 u76 76) u126 126)⟩⟩,⟨⟨⟨(R u36 Z161 36),Z5262,(R u36 Z161 36),(R u36 Z161 36)⟩,⟨Z1196,Z6426,Z1196,Z1196⟩,⟨Z2381,Z7133,Z2381,Z2381⟩,Z3873⟩,⟨⟨(R u1 Z426 1),(R (R Z5534 u26 26) u90 90),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1514,(R Z6674 u44 44),Z1514,Z1514⟩,⟨(R u113 Z2958 113),(R (R Z7283 u44 44) u82 82),(R u113 Z2958 113),(R u113 Z2958 113)⟩,(R Z4296 u86 86)⟩,⟨⟨Z703,(R Z6003 u104 104),Z703,Z703⟩,⟨Z1891,Z6820,Z1891,Z1891⟩,⟨(R u63 Z3265 63),Z7652,(R u63 Z3265 63),(R u63 Z3265 63)⟩,(R (R Z4735 u76 76) u86 86)⟩,⟨⟨Z951,(R Z6174 u82 82),Z951,Z951⟩,⟨Z2172,(R Z6971 u70 70),Z2172,Z2172⟩,Z3616,(R (R (R Z4968 u26 26) u76 76) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R (R Z5074 u26 26) u86 86) u90 90),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u116 Z1006 116),(R Z6232 u82 82),(R u116 Z1006 116),(R u116 Z1006 116)⟩,⟨Z2223,(R (R Z7027 u44 44) u70 70),Z2223,Z2223⟩,Z3697⟩,⟨⟨(R Z269 u38 38),(R (R (R (R Z5336 u26 26) u86 86) u90 90) u112 112),(R Z269 u38 38),(R Z269 u38 38)⟩,⟨Z1375,Z6534,Z1375,Z1375⟩,⟨(R u49 Z2514 49),Z7169,(R u49 Z2514 49),(R u49 Z2514 49)⟩,(R Z4034 u112 112)⟩,⟨⟨(R u15 Z513 15),(R (R (R Z5580 u26 26) u90 90) u126 126),(R u15 Z513 15),(R u15 Z513 15)⟩,⟨Z1606,(R Z6731 u82 82),Z1606,Z1606⟩,⟨(R u127 Z3051 127),(R (R Z7406 u44 44) u88 88),(R u127 Z3051 127),(R u127 Z3051 127)⟩,(R (R Z4396 u26 26) u90 90)⟩,⟨⟨(R u79 Z747 79),(R Z6050 u70 70),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R (R Z2024 u104 104) u119 119),(R (R Z6884 u70 70) u82 82),(R (R Z2024 u104 104) u119 119),(R (R Z2024 u104 104) u119 119)⟩,⟨Z3395,(R Z7743 u44 44),Z3395,Z3395⟩,(R Z4791 u86 86)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z5143,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1078,(R Z6294 u88 88),Z1078,Z1078⟩,⟨Z2295,Z7060,Z2295,Z2295⟩,Z3756⟩,⟨⟨(R u79 Z344 79),(R Z5397 u86 86),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1414,(R Z6584 u44 44),Z1414,Z1414⟩,⟨(R u116 (R u113 Z2624 113) 116),(R (R Z7205 u82 82) u88 88),(R u116 (R u113 Z2624 113) 116),(R u116 (R u113 Z2624 113) 116)⟩,(R Z4114 u76 76)⟩,⟨⟨(R Z590 u44 44),(R Z5828 u112 112),(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z6757 u82 82) u104 104),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u116 Z3111 116),(R (R Z7515 u88 88) u104 104),(R u116 Z3111 116),(R u116 Z3111 116)⟩,(R Z4468 u126 126)⟩,⟨⟨(R u15 Z765 15),(R Z6088 u70 70),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z2115,(R (R (R Z6903 u70 70) u82 82) u88 88),Z2115,Z2115⟩,⟨Z3489,Z7786,Z3489,Z3489⟩,(R Z4855 u112 112)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z5221 u126 126),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z1176 u88 88),(R (R Z6376 u88 88) u104 104),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2351,(R Z7094 u88 88),Z2351,Z2351⟩,Z3847⟩,⟨⟨(R (R Z401 u70 70) u104 104),(R Z5463 u126 126),(R (R Z401 u70 70) u104 104),(R (R Z401 u70 70) u104 104)⟩,⟨Z1481,(R (R Z6635 u44 44) u104 104),Z1481,Z1481⟩,⟨(R u49 Z2920 49),(R (R Z7233 u44 44) u82 82),(R u49 Z2920 49),(R u49 Z2920 49)⟩,(R Z4240 u112 112)⟩,⟨⟨Z669,(R Z5976 u88 88),Z669,Z669⟩,⟨(R Z1814 u100 100),(R Z6794 u88 88),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R Z3198 u54 54),(R (R (R Z7547 u44 44) u88 88) u104 104),(R Z3198 u54 54),(R Z3198 u54 54)⟩,Z4652⟩,⟨⟨Z887,Z6140,Z887,Z887⟩,⟨Z2153,(R Z6937 u70 70),Z2153,Z2153⟩,⟨Z3547,(R Z7845 u44 44),Z3547,Z3547⟩,(R Z4926 u76 76)⟩⟩,⟨⟨⟨(R Z188 u76 76),Z5285,(R Z188 u76 76),(R Z188 u76 76)⟩,⟨Z1235,Z6448,Z1235,Z1235⟩,⟨Z2401,Z7139,Z2401,Z2401⟩,Z3878⟩,⟨⟨(R u65 Z441 65),(R (R (R Z5538 u26 26) u90 90) u112 112),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R Z1526 u26 26),Z6700,(R Z1526 u26 26),(R Z1526 u26 26)⟩,⟨Z2977,Z7296,Z2977,Z2977⟩,(R (R Z4312 u86 86) u126 126)⟩,⟨⟨(R Z718 u70 70),Z6008,(R Z718 u70 70),(R Z718 u70 70)⟩,⟨Z1897,(R Z6843 u44 44),Z1897,Z1897⟩,⟨(R u63 Z3271 63),Z7656,(R u63 Z3271 63),(R u63 Z3271 63)⟩,(R Z4749 u76 76)⟩,⟨⟨Z969,(R Z6184 u82 82),Z969,Z969⟩,⟨Z2176,(R (R Z6975 u70 70) u104 104),Z2176,Z2176⟩,Z3632,(R Z4986 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z5083 u86 86),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1025,Z6246,Z1025,Z1025⟩,⟨Z2236,(R (R Z7039 u82 82) u88 88),Z2236,Z2236⟩,Z3716⟩,⟨⟨(R Z273 u38 38),(R Z5345 u86 86),(R Z273 u38 38),(R Z273 u38 38)⟩,⟨Z1392,(R Z6542 u104 104),Z1392,Z1392⟩,⟨(R u113 Z2531 113),(R Z7177 u82 82),(R u113 Z2531 113),(R u113 Z2531 113)⟩,(R Z4064 u76 76)⟩,⟨⟨(R u15 Z531 15),Z5587,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1631,Z6740,Z1631,Z1631⟩,⟨(R u127 Z3063 127),(R Z7489 u88 88),(R u127 Z3063 127),(R u127 Z3063 127)⟩,(R (R (R Z4406 u26 26) u90 90) u112 112)⟩,⟨⟨(R u79 Z751 79),(R Z6062 u70 70),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u36 Z2035 36),(R Z6888 u70 70),(R u36 Z2035 36),(R u36 Z2035 36)⟩,⟨Z3420,(R (R Z7749 u44 44) u104 104),Z3420,Z3420⟩,(R (R Z4799 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z5193 u86 86),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1084,Z6336,Z1084,Z1084⟩,⟨Z2318,Z7074,Z2318,Z2318⟩,Z3761⟩,⟨⟨Z356,(R (R Z5408 u86 86) u112 112),Z356,Z356⟩,⟨Z1438,Z6600,Z1438,Z1438⟩,⟨(R u120 (R u116 Z2678 116) 120),(R (R Z7209 u82 82) u88 88),(R u120 (R u116 Z2678 116) 120),(R u120 (R u116 Z2678 116) 120)⟩,Z4146⟩,⟨⟨(R u15 Z622 15),(R Z5879 u70 70),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u102 Z1756 102),(R Z6763 u82 82),(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨(R Z3120 u128 128),(R Z7523 u88 88),(R Z3120 u128 128),(R Z3120 u128 128)⟩,Z4496⟩,⟨⟨(R u79 Z787 79),(R Z6104 u82 82),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z2130,(R (R Z6908 u70 70) u82 82),Z2130,Z2130⟩,⟨Z3496,(R Z7803 u44 44),Z3496,Z3496⟩,(R Z4882 u126 126)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z5227 u26 26) u90 90),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1183,(R (R Z6384 u44 44) u88 88),Z1183,Z1183⟩,⟨Z2358,Z7117,Z2358,Z2358⟩,Z3858⟩,⟨⟨(R (R (R Z405 u70 70) u88 88) u104 104),(R (R Z5513 u26 26) u90 90),(R (R (R Z405 u70 70) u88 88) u104 104),(R (R (R Z405 u70 70) u88 88) u104 104)⟩,⟨Z1496,(R Z6640 u104 104),Z1496,Z1496⟩,⟨(R u113 Z2940 113),(R Z7239 u82 82),(R u113 Z2940 113),(R u113 Z2940 113)⟩,(R Z4262 u86 86)⟩,⟨⟨Z680,Z5984,Z680,Z680⟩,⟨(R u36 Z1822 36),(R Z6798 u88 88),(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R u63 Z3233 63),(R (R Z7557 u44 44) u88 88),(R u63 Z3233 63),(R u63 Z3233 63)⟩,Z4676⟩,⟨⟨Z922,Z6148,Z922,Z922⟩,⟨Z2163,(R (R Z6948 u70 70) u88 88),Z2163,Z2163⟩,Z3561,(R (R Z4941 u76 76) u86 86)⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u100 100),(R (R (R Z5313 u26 26) u86 86) u90 90),(R (R Z192 u76 76) u100 100),(R (R Z192 u76 76) u100 100)⟩,⟨Z1274,Z6460,Z1274,Z1274⟩,⟨(R u63 (R u15 Z2421 15) 63),Z7146,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,Z3882⟩,⟨⟨Z472,(R (R Z5560 u26 26) u90 90),Z472,Z472⟩,⟨(R (R Z1550 u86 86) u126 126),(R (R Z6717 u70 70) u88 88),(R (R Z1550 u86 86) u126 126),(R (R Z1550 u86 86) u126 126)⟩,⟨Z2994,Z7333,Z2994,Z2994⟩,Z4344⟩,⟨⟨(R Z723 u70 70),Z6013,(R Z723 u70 70),(R Z723 u70 70)⟩,⟨(R Z1923 u117 117),Z6855,(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨Z3323,Z7663,Z3323,Z3323⟩,(R Z4768 u86 86)⟩,⟨⟨Z973,(R Z6196 u82 82),Z973,Z973⟩,⟨Z2180,(R Z6981 u70 70),Z2180,Z2180⟩,Z3642,(R (R Z5008 u76 76) u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R (R Z5052 u76 76) u112 112),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z982,(R (R Z6207 u82 82) u104 104),Z982,Z982⟩,⟨Z2186,(R (R Z6987 u44 44) u70 70),Z2186,Z2186⟩,Z3656⟩,⟨⟨(R u1 Z207 1),(R (R Z5326 u86 86) u126 126),(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R Z1286 u90 90),(R Z6474 u44 44),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨(R Z2476 u44 44),(R (R Z7153 u44 44) u104 104),(R Z2476 u44 44),(R Z2476 u44 44)⟩,(R (R Z3994 u26 26) u90 90)⟩,⟨⟨Z492,(R (R (R Z5568 u26 26) u90 90) u112 112),Z492,Z492⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z6722 u70 70),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R (R (R Z3017 u90 90) u114 114) u126 126),(R Z7372 u44 44),(R (R (R Z3017 u90 90) u114 114) u126 126),(R (R (R Z3017 u90 90) u114 114) u126 126)⟩,(R (R Z4370 u26 26) u90 90)⟩,⟨⟨(R u15 Z735 15),(R Z6030 u70 70),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1977,(R (R Z6864 u44 44) u104 104),Z1977,Z1977⟩,⟨Z3355,(R Z7681 u44 44),Z3355,Z3355⟩,Z4777⟩⟩,⟨⟨⟨Z35,(R (R Z5103 u26 26) u90 90),Z35,Z35⟩,⟨Z1048,Z6270,Z1048,Z1048⟩,⟨Z2271,(R Z7045 u82 82),Z2271,Z2271⟩,Z3733⟩,⟨⟨(R u79 Z328 79),(R Z5368 u86 86),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1401,Z6556,Z1401,Z1401⟩,⟨(R (R (R u113 Z2540 113) u114 114) u117 117),(R Z7191 u82 82),(R (R (R u113 Z2540 113) u114 114) u117 117),(R (R (R u113 Z2540 113) u114 114) u117 117)⟩,(R Z4076 u76 76)⟩,⟨⟨(R u79 Z557 79),(R Z5607 u126 126),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R (R Z1657 u88 88) u128 128),(R Z6748 u82 82),(R (R Z1657 u88 88) u128 128),(R (R Z1657 u88 88) u128 128)⟩,⟨(R Z3094 u44 44),(R Z7503 u88 88),(R Z3094 u44 44),(R Z3094 u44 44)⟩,(R (R (R Z4420 u26 26) u90 90) u126 126)⟩,⟨⟨(R u79 Z757 79),(R (R Z6075 u70 70) u104 104),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z2084,(R (R Z6894 u70 70) u104 104),Z2084,Z2084⟩,⟨Z3452,(R Z7762 u44 44),Z3452,Z3452⟩,(R (R Z4818 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z5202 u86 86),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1129,(R Z6362 u88 88),Z1129,Z1129⟩,⟨Z2342,(R Z7085 u88 88),Z2342,Z2342⟩,Z3767⟩,⟨⟨Z368,(R (R Z5418 u26 26) u90 90),Z368,Z368⟩,⟨(R (R Z1446 u76 76) u90 90),Z6616,(R (R Z1446 u76 76) u90 90),(R (R Z1446 u76 76) u90 90)⟩,⟨(R u49 Z2717 49),(R (R Z7222 u44 44) u82 82),(R u49 Z2717 49),(R u49 Z2717 49)⟩,(R (R Z4198 u26 26) u90 90)⟩,⟨⟨(R u79 Z647 79),Z5958,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u36 Z1773 36),(R Z6779 u88 88),(R u36 Z1773 36),(R u36 Z1773 36)⟩,⟨(R u127 Z3162 127),(R (R Z7532 u88 88) u104 104),(R u127 Z3162 127),(R u127 Z3162 127)⟩,(R Z4550 u126 126)⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z6122,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z2136,(R Z6920 u70 70),Z2136,Z2136⟩,⟨Z3505,Z7814,Z3505,Z3505⟩,(R Z4910 u76 76)⟩⟩,⟨⟨⟨Z158,Z5236,Z158,Z158⟩,⟨Z1190,Z6412,Z1190,Z1190⟩,⟨(R Z2370 u38 38),Z7128,(R Z2370 u38 38),(R Z2370 u38 38)⟩,Z3864⟩,⟨⟨(R u1 Z415 1),(R (R Z5525 u26 26) u90 90),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1504,Z6660,Z1504,Z1504⟩,⟨(R u113 Z2953 113),(R (R Z7267 u44 44) u82 82),(R u113 Z2953 113),(R u113 Z2953 113)⟩,(R Z4284 u86 86)⟩,⟨⟨Z691,Z5998,Z691,Z691⟩,⟨(R (R (R u36 Z1843 36) u44 44) u52 52),(R Z6805 u88 88),(R (R (R u36 Z1843 36) u44 44) u52 52),(R (R (R u36 Z1843 36) u44 44) u52 52)⟩,⟨(R u127 Z3258 127),Z7643,(R u127 Z3258 127),(R u127 Z3258 127)⟩,(R Z4716 u112 112)⟩,⟨⟨Z941,Z6168,Z941,Z941⟩,⟨Z2169,(R (R (R Z6954 u44 44) u70 70) u88 88),Z2169,Z2169⟩,Z3603,(R Z4953 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z5059 u26 26) u90 90),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z995 u52 52),(R (R Z6214 u44 44) u82 82),(R Z995 u52 52),(R Z995 u52 52)⟩,⟨(R Z2214 u44 44),(R (R (R Z7017 u44 44) u70 70) u104 104),(R Z2214 u44 44),(R Z2214 u44 44)⟩,Z3668⟩,⟨⟨(R u65 Z239 65),(R (R (R Z5332 u26 26) u86 86) u90 90),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1364,(R Z6506 u104 104),Z1364,Z1364⟩,⟨(R u49 Z2509 49),Z7159,(R u49 Z2509 49),(R u49 Z2509 49)⟩,Z4024⟩,⟨⟨(R (R Z509 u76 76) u90 90),(R (R Z5575 u26 26) u90 90),(R (R Z509 u76 76) u90 90),(R (R Z509 u76 76) u90 90)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z6726 u44 44) u70 70),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u127 Z3045 127),(R Z7403 u88 88),(R u127 Z3045 127),(R u127 Z3045 127)⟩,(R (R Z4378 u26 26) u90 90)⟩,⟨⟨(R u79 Z744 79),(R Z6038 u70 70),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1989,Z6870,Z1989,Z1989⟩,⟨Z3378,(R Z7736 u44 44),Z3378,Z3378⟩,(R Z4784 u86 86)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R (R Z5111 u26 26) u90 90) u112 112),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R Z1074 u86 86) u117 117),Z6280,(R (R Z1074 u86 86) u117 117),(R (R Z1074 u86 86) u117 117)⟩,⟨(R (R Z2292 u76 76) u100 100),(R Z7049 u82 82),(R (R Z2292 u76 76) u100 100),(R (R Z2292 u76 76) u100 100)⟩,Z3745⟩,⟨⟨(R u79 Z340 79),(R Z5390 u86 86),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1411,Z6580,Z1411,Z1411⟩,⟨(R u49 Z2610 49),(R (R Z7197 u44 44) u82 82),(R u49 Z2610 49),(R u49 Z2610 49)⟩,(R Z4100 u76 76)⟩,⟨⟨Z579,(R Z5748 u112 112),Z579,Z579⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z6753 u82 82),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u116 Z3099 116),(R (R Z7507 u44 44) u88 88),(R u116 Z3099 116),(R u116 Z3099 116)⟩,Z4452⟩,⟨⟨(R u15 Z762 15),(R (R Z6083 u44 44) u70 70),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z2108,(R Z6900 u70 70),Z2108,Z2108⟩,⟨Z3465,Z7775,Z3465,Z3465⟩,Z4827⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z5208 u26 26) u90 90),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1153,(R Z6370 u88 88),Z1153,Z1153⟩,⟨Z2347,(R Z7089 u88 88),Z2347,Z2347⟩,Z3823⟩,⟨⟨Z377,Z5441,Z377,Z377⟩,⟨Z1471,(R Z6632 u104 104),Z1471,Z1471⟩,⟨Z2912,(R Z7230 u82 82),Z2912,Z2912⟩,Z4224⟩,⟨⟨(R u79 Z658 79),Z5966,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1809,(R Z6788 u44 44),Z1809,Z1809⟩,⟨Z3183,(R (R Z7541 u44 44) u88 88),Z3183,Z3183⟩,(R Z4634 u112 112)⟩,⟨⟨Z877,Z6134,Z877,Z877⟩,⟨Z2144,(R Z6934 u70 70),Z2144,Z2144⟩,⟨Z3519,(R Z7833 u44 44),Z3519,Z3519⟩,(R (R Z4921 u76 76) u86 86)⟩⟩,⟨⟨⟨Z162,(R Z5264 u112 112),Z162,Z162⟩,⟨Z1199,(R Z6430 u44 44),Z1199,Z1199⟩,⟨(R u102 Z2383 102),Z7136,(R u102 Z2383 102),(R u102 Z2383 102)⟩,Z3874⟩,⟨⟨(R u65 Z434 65),(R (R Z5535 u26 26) u90 90),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1515,(R Z6676 u44 44),Z1515,Z1515⟩,⟨Z2961,(R (R Z7286 u44 44) u82 82),Z2961,Z2961⟩,(R (R Z4297 u86 86) u112 112)⟩,⟨⟨Z707,(R Z6004 u104 104),Z707,Z707⟩,⟨(R Z1893 u38 38),(R Z6822 u104 104),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u63 Z3267 63),(R Z7653 u104 104),(R u63 Z3267 63),(R u63 Z3267 63)⟩,(R (R (R Z4737 u26 26) u76 76) u90 90)⟩,⟨⟨Z965,(R (R Z6178 u82 82) u88 88),Z965,Z965⟩,⟨Z2173,(R Z6972 u70 70),Z2173,Z2173⟩,Z3618,(R (R (R Z4971 u26 26) u76 76) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z5075 u86 86),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u116 Z1016 116),(R Z6238 u88 88),(R u116 Z1016 116),(R u116 Z1016 116)⟩,⟨Z2224,(R (R Z7030 u44 44) u70 70),Z2224,Z2224⟩,Z3701⟩,⟨⟨(R Z270 u38 38),(R (R (R Z5338 u26 26) u86 86) u90 90),(R Z270 u38 38),(R Z270 u38 38)⟩,⟨Z1388,Z6536,Z1388,Z1388⟩,⟨(R u49 Z2515 49),(R Z7173 u82 82),(R u49 Z2515 49),(R u49 Z2515 49)⟩,(R Z4056 u76 76)⟩,⟨⟨(R u15 Z517 15),(R (R (R Z5582 u26 26) u90 90) u112 112),(R u15 Z517 15),(R u15 Z517 15)⟩,⟨Z1617,Z6733,Z1617,Z1617⟩,⟨(R u127 Z3056 127),(R Z7407 u88 88),(R u127 Z3056 127),(R u127 Z3056 127)⟩,(R (R Z4400 u26 26) u90 90)⟩,⟨⟨(R u79 Z748 79),(R Z6054 u70 70),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R (R Z2027 u104 104) u119 119),(R Z6885 u70 70),(R (R Z2027 u104 104) u119 119),(R (R Z2027 u104 104) u119 119)⟩,⟨Z3412,Z7744,Z3412,Z3412⟩,(R Z4792 u86 86)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z5144 u112 112),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1079,Z6310,Z1079,Z1079⟩,⟨Z2300,(R Z7061 u104 104),Z2300,Z2300⟩,Z3758⟩,⟨⟨(R u79 Z346 79),(R Z5398 u86 86),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1425,Z6588,Z1425,Z1425⟩,⟨(R u113 Z2634 113),(R (R Z7206 u82 82) u88 88),(R u113 Z2634 113),(R u113 Z2634 113)⟩,(R (R Z4120 u76 76) u126 126)⟩,⟨⟨(R Z591 u44 44),(R Z5833 u112 112),(R Z591 u44 44),(R Z591 u44 44)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z6758 u82 82),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u116 Z3112 116),(R (R Z7517 u44 44) u88 88),(R u116 Z3112 116),(R u116 Z3112 116)⟩,Z4470⟩,⟨⟨(R u15 Z767 15),(R Z6098 u70 70),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z2116,(R (R Z6905 u70 70) u82 82),Z2116,Z2116⟩,⟨Z3491,(R Z7787 u44 44),Z3491,Z3491⟩,Z4857⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z5222 u26 26) u90 90),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R (R Z1177 u88 88) u119 119),(R Z6378 u88 88),(R (R Z1177 u88 88) u119 119),(R (R Z1177 u88 88) u119 119)⟩,⟨Z2352,Z7110,Z2352,Z2352⟩,Z3848⟩,⟨⟨(R (R (R Z402 u70 70) u88 88) u104 104),(R Z5484 u112 112),(R (R (R Z402 u70 70) u88 88) u104 104),(R (R (R Z402 u70 70) u88 88) u104 104)⟩,⟨Z1482,(R (R Z6636 u44 44) u104 104),Z1482,Z1482⟩,⟨(R u49 Z2921 49),(R Z7234 u82 82),(R u49 Z2921 49),(R u49 Z2921 49)⟩,(R Z4252 u126 126)⟩,⟨⟨Z671,Z5978,Z671,Z671⟩,⟨(R Z1815 u100 100),(R Z6795 u88 88),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨Z3200,(R (R Z7548 u88 88) u104 104),Z3200,Z3200⟩,Z4656⟩,⟨⟨(R Z888 u26 26),(R Z6141 u104 104),(R Z888 u26 26),(R Z888 u26 26)⟩,⟨Z2154,(R (R Z6939 u70 70) u104 104),Z2154,Z2154⟩,Z3553,(R Z4935 u76 76)⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),Z5286,(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,⟨(R Z1256 u26 26),Z6454,(R Z1256 u26 26),(R Z1256 u26 26)⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z7140 u44 44),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,Z3879⟩,⟨⟨(R u65 Z452 65),(R (R Z5540 u26 26) u90 90),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1529,(R Z6713 u70 70),Z1529,Z1529⟩,⟨(R Z2989 u26 26),(R Z7308 u88 88),(R Z2989 u26 26),(R Z2989 u26 26)⟩,(R (R Z4314 u26 26) u90 90)⟩,⟨⟨(R Z719 u70 70),(R Z6010 u44 44),(R Z719 u70 70),(R Z719 u70 70)⟩,⟨(R u102 Z1899 102),(R Z6849 u104 104),(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u63 Z3274 63),Z7659,(R u63 Z3274 63),(R u63 Z3274 63)⟩,(R (R Z4754 u26 26) u90 90)⟩,⟨⟨Z970,(R Z6186 u82 82),Z970,Z970⟩,⟨Z2177,(R Z6976 u70 70),Z2177,Z2177⟩,Z3637,(R (R Z4987 u76 76) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z5084 u86 86) u112 112),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1027,Z6254,Z1027,Z1027⟩,⟨Z2237,(R Z7040 u82 82),Z2237,Z2237⟩,Z3718⟩,⟨⟨(R u15 Z308 15),(R (R Z5348 u86 86) u112 112),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1393,(R Z6543 u104 104),Z1393,Z1393⟩,⟨(R u113 Z2532 113),(R (R Z7181 u82 82) u104 104),(R u113 Z2532 113),(R u113 Z2532 113)⟩,(R (R (R Z4066 u26 26) u76 76) u90 90)⟩,⟨⟨(R u79 Z550 79),Z5601,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1644,(R Z6741 u104 104),Z1644,Z1644⟩,⟨Z3071,(R (R Z7494 u88 88) u104 104),Z3071,Z3071⟩,(R (R (R Z4408 u26 26) u90 90) u112 112)⟩,⟨⟨(R u79 Z752 79),(R Z6064 u70 70),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u36 Z2037 36),(R Z6889 u70 70),(R u36 Z2037 36),(R u36 Z2037 36)⟩,⟨Z3432,(R Z7753 u104 104),Z3432,Z3432⟩,Z4802⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R (R Z5194 u26 26) u86 86) u90 90),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1087,(R Z6350 u88 88),Z1087,Z1087⟩,⟨Z2319,(R Z7075 u104 104),Z2319,Z2319⟩,Z3762⟩,⟨⟨Z357,(R (R Z5411 u86 86) u126 126),Z357,Z357⟩,⟨(R (R Z1441 u76 76) u90 90),(R Z6603 u104 104),(R (R Z1441 u76 76) u90 90),(R (R Z1441 u76 76) u90 90)⟩,⟨(R u120 (R u116 Z2680 116) 120),(R (R (R Z7210 u44 44) u82 82) u88 88),(R u120 (R u116 Z2680 116) 120),(R u120 (R u116 Z2680 116) 120)⟩,Z4172⟩,⟨⟨(R u15 Z633 15),(R Z5899 u88 88),(R u15 Z633 15),(R u15 Z633 15)⟩,⟨(R (R Z1762 u100 100) u114 114),(R Z6765 u88 88),(R (R Z1762 u100 100) u114 114),(R (R Z1762 u100 100) u114 114)⟩,⟨Z3124,(R (R Z7524 u88 88) u104 104),Z3124,Z3124⟩,(R Z4512 u126 126)⟩,⟨⟨(R u79 Z792 79),Z6106,(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z2131,(R (R (R Z6910 u70 70) u82 82) u104 104),Z2131,Z2131⟩,⟨Z3498,Z7804,Z3498,Z3498⟩,(R Z4894 u112 112)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z5228 u26 26) u90 90),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1184,(R Z6388 u88 88),Z1184,Z1184⟩,⟨Z2360,Z7120,Z2360,Z2360⟩,Z3860⟩,⟨⟨Z406,(R (R Z5514 u26 26) u90 90),Z406,Z406⟩,⟨Z1499,(R Z6651 u104 104),Z1499,Z1499⟩,⟨(R u113 Z2943 113),(R (R Z7241 u82 82) u104 104),(R u113 Z2943 113),(R u113 Z2943 113)⟩,(R Z4264 u86 86)⟩,⟨⟨Z682,Z5990,Z682,Z682⟩,⟨(R u36 Z1825 36),(R (R Z6799 u88 88) u104 104),(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨(R u63 Z3234 63),(R (R Z7560 u44 44) u88 88),(R u63 Z3234 63),(R u63 Z3234 63)⟩,(R Z4680 u112 112)⟩,⟨⟨Z924,(R Z6150 u44 44),Z924,Z924⟩,⟨Z2164,(R (R Z6949 u70 70) u88 88),Z2164,Z2164⟩,Z3572,(R (R (R Z4948 u76 76) u86 86) u112 112)⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u100 100),(R Z5315 u86 86),(R (R Z193 u76 76) u100 100),(R (R Z193 u76 76) u100 100)⟩,⟨Z1277,Z6464,Z1277,Z1277⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z7147 u44 44),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,Z3884⟩,⟨⟨(R Z482 u26 26),(R (R Z5561 u26 26) u90 90),(R Z482 u26 26),(R Z482 u26 26)⟩,⟨(R (R (R Z1551 u86 86) u90 90) u126 126),(R Z6718 u70 70),(R (R (R Z1551 u86 86) u90 90) u126 126),(R (R (R Z1551 u86 86) u90 90) u126 126)⟩,⟨(R (R Z3012 u114 114) u126 126),Z7334,(R (R Z3012 u114 114) u126 126),(R (R Z3012 u114 114) u126 126)⟩,Z4348⟩,⟨⟨(R u15 Z726 15),Z6014,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u118 (R u102 Z1956 102) 118),(R Z6856 u104 104),(R u118 (R u102 Z1956 102) 118),(R u118 (R u102 Z1956 102) 118)⟩,⟨Z3324,Z7666,Z3324,Z3324⟩,Z4769⟩,⟨⟨Z975,(R Z6198 u82 82),Z975,Z975⟩,⟨Z2181,(R Z6982 u70 70),Z2181,Z2181⟩,Z3647,(R Z5010 u76 76)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p19596 ok19596)
