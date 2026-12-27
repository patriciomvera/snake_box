import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1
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
private def s24618 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3416479) (lf 57349) (lf 57349)) (node (lf 31339370061863) (lf 783712101364776988) (lf 31339370061863) (lf 31339370061863)) (node (lf 114912455614661) (lf 9002749773083725561864) (lf 114912455614661) (lf 114912455614661)) (node (lf 7852679219) (lf 7453286339975785627690) (lf 7852679219) (lf 7852679219))) (node (node (lf 13490266249) (lf 107214597963820) (lf 13490266249) (lf 13490266249)) (node (lf 131403384971431) (lf 927837185984806956) (lf 131403384971431) (lf 131403384971431)) (node (lf 1843409) (lf 738667311950757900) (lf 1843409) (lf 1843409)) (node (lf 68727732084845) (lf 846777892263657528) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 954848892909928580) (lf 981891933365026870) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 66524279136309) (lf 1135030259721961516) (lf 66524279136309) (lf 66524279136309)) (node (lf 51133398294557) (lf 6936741465019331723284) (lf 51133398294557) (lf 51133398294557)) (node (lf 3326229) (lf 13288439878) (lf 3326229) (lf 3326229))) (node (node (lf 8117414157133615939732) (lf 783718697226534936) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 138551150198940) (lf 1116992771199598646) (lf 138551150198940) (lf 138551150198940)) (node (lf 1597603) (lf 7305712384087305895972) (lf 1597603) (lf 1597603)) (lf 3162439))) (node (node (node (lf 1335435) (lf 107214597963800) (lf 1335435) (lf 1335435)) (node (lf 92919941079177) (lf 1134992876326354972) (lf 92919941079177) (lf 92919941079177)) (node (lf 7315529803) (lf 101164197019656) (lf 7315529803) (lf 7315529803)) (node (lf 139104933028083) (lf 11409391658) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 3020136461) (lf 117660831105068) (lf 3020136461) (lf 3020136461)) (node (lf 92487031319406406267060242) (lf 138546787024940) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 51132995624981) (lf 97865930522636) (lf 51132995624981) (lf 51132995624981)) (node (lf 1056891) (lf 101162318364728) (lf 1056891) (lf 1056891))) (node (node (lf 963870385950048390) (lf 109962102112320) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 66524279021593) (lf 954858784151830574) (lf 66524279021593) (lf 66524279021593)) (node (lf 123709890977949) (lf 7453367392674450538516) (lf 123709890977949) (lf 123709890977949)) (node (lf 3195173) (lf 120960238452816) (lf 3195173) (lf 3195173))) (node (node (lf 4362346525) (lf 123151745122328) (lf 4362346525) (lf 4362346525)) (node (lf 96718788228421268019740704) (lf 1135020364117164096) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 134155788124324) (lf 107763145932836) (lf 134155788124324) (lf 134155788124324)) (lf 3293523))) (node (node (node (lf 11074084997) (lf 783715955829489692) (lf 11074084997) (lf 11074084997)) (node (lf 1053944578863022218) (lf 783718697629237288) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 7315628045) (lf 936823496263729160) (lf 7315628045) (lf 7315628045)) (node (lf 8121147479) (lf 103361072824368) (lf 8121147479) (lf 8121147479))) (node (node (lf 14026924169) (lf 927837191689322542) (lf 14026924169) (lf 14026924169)) (node (lf 64324987412501) (lf 1008908577555300396) (lf 64324987412501) (lf 64324987412501)) (node (lf 134705007206549) (lf 8117450174931155845132) (lf 134705007206549) (lf 134705007206549)) (node (lf 8658067577) (lf 134153036005436) (lf 8658067577) (lf 8658067577))) (node (node (lf 10537361547) (lf 954873085252239432) (lf 10537361547) (lf 10537361547)) (node (lf 103916399583387) (lf 8265096203806836424750) (lf 103916399583387) (lf 103916399583387)) (node (lf 778319) (lf 120956211920916) (lf 778319) (lf 778319)) (lf 3506479)) (node (node (lf 1351717) (lf 100059853537304) (lf 1351717) (lf 1351717)) (node (lf 125908377182341) (lf 103360468844592) (lf 125908377182341) (lf 125908377182341)) (node (lf 13282128667113555558440) (lf 90167202086948) (lf 13282128667113555558440) (lf 13282128667113555558440)) (lf 3408225))) (node (node (node (lf 13355786375) (lf 1135014318951071772) (lf 13355786375) (lf 13355786375)) (node (lf 59927477755949) (lf 927833887450071080) (lf 59927477755949) (lf 59927477755949)) (node (lf 8191291231262545068174) (lf 7305577262904345001996) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 1153058410315284664) (lf 14764703792) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 12013707411) (lf 13086752820) (lf 12013707411) (lf 12013707411)) (node (lf 93696104730989123407855638) (lf 954876376337989676) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 104576584825608357357961242) (lf 9396125708) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3252619) (lf 115461874925636) (lf 3252619) (lf 3252619))) (node (node (lf 85837127663781805736280084) (lf 981902379597906006) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 33539064438813) (lf 119852807749684) (lf 33539064438813) (lf 33539064438813)) (node (lf 876647) (lf 6936741473815424745508) (lf 876647) (lf 876647)) (lf 3522871)) (node (node (lf 88859811120682653817520134) (lf 756690503600504860) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 8486466154191170060422) (lf 6124985639985762959368) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 13429788191944845590572) (lf 846767996390572070) (lf 13429788191944845590572) (lf 13429788191944845590572)) (lf 3195245)))) (node (node (node (node (lf 155655) (lf 3359103) (lf 155655) (lf 155655)) (node (lf 57727112241161) (lf 8043564128240474112028) (lf 57727112241161) (lf 57727112241161)) (node (lf 114362699792580) (lf 765686706665242632) (lf 114362699792580) (lf 114362699792580)) (node (lf 16443662515) (lf 7453331375972059414570) (lf 16443662515) (lf 16443662515))) (node (node (lf 5033385995) (lf 10939269164) (lf 5033385995) (lf 5033385995)) (node (lf 1071961176664260750) (lf 1116988373152940076) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 102158438002440724053245970) (lf 765688905688498188) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 114852675792889672658419772) (lf 882806689014251576) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 116558702747780) (lf 102265520652346) (lf 116558702747780) (lf 116558702747780)) (node (lf 31339772715033) (lf 95661807009838) (lf 31339772715033) (lf 31339772715033)) (node (lf 6510321749) (lf 846758097833033748) (lf 6510321749) (lf 6510321749)) (node (lf 3490073) (lf 8117504252211544850506) (lf 3490073) (lf 3490073))) (node (node (lf 270351) (lf 900812289282998296) (lf 270351) (lf 270351)) (node (lf 516151) (lf 963872580610555962) (lf 516151) (lf 516151)) (node (lf 7852597349) (lf 9002812838871671652388) (lf 7852597349) (lf 7852597349)) (lf 3342663))) (node (node (node (lf 7158066364012550996100) (lf 109964249595928) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 101166412513444) (lf 92362466754600) (lf 101166412513444) (lf 101166412513444)) (node (lf 5033730061) (lf 846751503984590856) (lf 5033730061) (lf 5033730061)) (node (lf 139104933028053) (lf 846774590507466800) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 85771370446980) (lf 123158389325868) (lf 85771370446980) (lf 85771370446980)) (node (lf 1089971177395601554) (lf 927841584031383596) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 64327672045637) (lf 101164465455116) (lf 64327672045637) (lf 64327672045637)) (node (lf 2105595) (lf 882808888305942588) (lf 2105595) (lf 2105595))) (node (node (lf 10330320810210796666888) (lf 116559171977280) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 16644513974) (lf 1116988373153087534) (lf 16644513974) (lf 16644513974)) (node (lf 139103322218709) (lf 108861583835156) (lf 139103322218709) (lf 139103322218709)) (node (lf 3326245) (lf 14093713490) (lf 3326245) (lf 3326245))) (node (node (lf 6510092321) (lf 95661806960664) (lf 6510092321) (lf 6510092321)) (node (lf 614467) (lf 1135023662652096576) (lf 614467) (lf 614467)) (node (lf 7047274535) (lf 108862657576996) (lf 7047274535) (lf 7047274535)) (lf 3359063))) (node (node (node (lf 13221601413) (lf 878301993364799516) (lf 13221601413) (lf 13221601413)) (node (lf 26941055131661) (lf 7822203205952626606120) (lf 26941055131661) (lf 26941055131661)) (node (lf 12249124504285802430476) (lf 134149546344456) (lf 12249124504285802430476) (lf 12249124504285802430476)) (node (lf 16712130803) (lf 13153894448) (lf 16712130803) (lf 16712130803))) (node (node (lf 14027071625) (lf 981891932828155950) (lf 14027071625) (lf 14027071625)) (node (lf 64325255864357) (lf 116553870213164) (lf 64325255864357) (lf 64325255864357)) (node (lf 9003002017000365523092) (lf 891789699281633292) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 8658034753) (lf 891820485338775620) (lf 8658034753) (lf 8658034753))) (node (node (lf 14698111123) (lf 1117002671837872200) (lf 14698111123) (lf 14698111123)) (node (lf 9224227824150620029098) (lf 9150593962542034059310) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1827023) (lf 81371109064724) (lf 1827023) (lf 1827023)) (lf 3309873)) (node (node (lf 88255274414894044227608610) (lf 109955995140120) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 1026937276495052932) (lf 14966784056) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1925227) (lf 828753594659766310) (lf 1925227) (lf 1925227)) (lf 3514795))) (node (node (node (lf 13355901063) (lf 107213658357800) (lf 13355901063) (lf 13355901063)) (node (lf 59926403915789) (lf 1008898681950699560) (lf 59926403915789) (lf 59926403915789)) (node (lf 1712209) (lf 666609717912698892) (lf 1712209) (lf 1712209)) (node (lf 2056315) (lf 7248609328) (lf 2056315) (lf 2056315))) (node (node (lf 14161436819) (lf 116561319460916) (lf 14161436819) (lf 14161436819)) (node (lf 101717107859607) (lf 963886874261880876) (lf 101717107859607) (lf 101717107859607)) (node (lf 9224371956933029675210) (lf 1098955282677825548) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3318163) (lf 13154222148) (lf 3318163) (lf 3318163))) (node (node (lf 86322065875085) (lf 1117012567442522202) (lf 86322065875085) (lf 86322065875085)) (node (lf 35738221977629) (lf 954873077803057204) (lf 35738221977629) (lf 35738221977629)) (node (lf 1925349) (lf 765702103586127908) (lf 1925349) (lf 1925349)) (lf 3522875)) (node (node (lf 100616656707719) (lf 85765396987932) (lf 100616656707719) (lf 100616656707719)) (node (lf 57729259987013) (lf 6936642379230459625480) (lf 57729259987013) (lf 57729259987013)) (node (lf 1958119) (lf 107763280150566) (lf 1958119) (lf 1958119)) (lf 3178869)))) (node (node (node (node (lf 1204357) (lf 117660831105059) (lf 1204357) (lf 1204357)) (node (lf 31338833158153) (lf 85766202359836) (lf 31338833158153) (lf 31338833158153)) (node (lf 6107553867) (lf 9002776794681489833992) (lf 6107553867) (lf 6107553867)) (node (lf 68727597867123) (lf 9002857878166480322602) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 11476770955) (lf 109962102112300) (lf 11476770955) (lf 11476770955)) (node (lf 35737416622121) (lf 4295393324) (lf 35737416622121) (lf 35737416622121)) (node (lf 133605092925651) (lf 828739301008605196) (lf 133605092925651) (lf 133605092925651)) (node (lf 114852675792886373586534460) (lf 111063023042616) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 3691192343) (lf 927848738104918074) (lf 3691192343) (lf 3691192343)) (node (lf 35737953542169) (lf 1008901980485484590) (lf 35737953542169) (lf 35737953542169)) (node (lf 6510321693) (lf 97866467393556) (lf 6510321693) (lf 6510321693)) (node (lf 3440925) (lf 945866979670638666) (lf 3440925) (lf 3440925))) (node (node (lf 1319067) (lf 3490021400) (lf 1319067) (lf 1319067)) (node (lf 1564847) (lf 954873077803057216) (lf 1564847) (lf 1564847)) (node (lf 7315693637) (lf 101166076067876) (lf 7315693637) (lf 7315693637)) (lf 3359055))) (node (node (node (lf 2483101701) (lf 117660831105048) (lf 2483101701) (lf 2483101701)) (node (lf 1400875) (lf 900812289283031080) (lf 1400875) (lf 1400875)) (node (lf 7315529797) (lf 107761266884616) (lf 7315529797) (lf 7315529797)) (node (lf 1135043461982863588) (lf 945857082320945200) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 1171591) (lf 138551552344108) (lf 1171591) (lf 1171591)) (node (lf 31339638579237) (lf 1008906378532012076) (lf 31339638579237) (lf 31339638579237)) (node (lf 12544308438262509879364) (lf 7231970430594467725324) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 2105535) (lf 111063291478076) (lf 2105535) (lf 2105535))) (node (node (lf 10330428900450345582600) (lf 119859854393408) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 33539064487979) (lf 8265042160611307880494) (lf 33539064487979) (lf 33539064487979)) (node (lf 1135030266232520916) (lf 111060607123476) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 3326247) (lf 134155183489116) (lf 3326247) (lf 3326247))) (node (node (lf 303139) (lf 981880382318559256) (lf 303139) (lf 303139)) (node (lf 1663171) (lf 1008926169741606976) (lf 1663171) (lf 1663171)) (node (lf 16577781959) (lf 114360215797796) (lf 16577781959) (lf 16577781959)) (lf 3490135))) (node (node (node (lf 1105927) (lf 107212853215260) (lf 1105927) (lf 1105927)) (node (lf 59926403964965) (lf 819747494782468136) (lf 59926403964965) (lf 59926403964965)) (node (lf 100949364644900102929465414) (lf 6051198665889813790732) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 2039929) (lf 108858899480624) (lf 2039929) (lf 2039929))) (node (node (lf 114359947870344) (lf 1135002774548742190) (lf 114359947870344) (lf 114359947870344)) (node (lf 64325524299797) (lf 136347495432236) (lf 64325524299797) (lf 64325524299797)) (node (lf 1108007568553951430) (lf 8117477196528920117260) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 17249050849) (lf 111063828348996) (lf 17249050849) (lf 17249050849))) (node (node (lf 1286173) (lf 1008919579315667022) (lf 1286173) (lf 1286173)) (node (lf 1548349) (lf 1116992771199516724) (lf 1548349) (lf 1548349)) (node (lf 12987084341976450695200) (lf 6789149506826970382372) (lf 12987084341976450695200) (lf 12987084341976450695200)) (lf 3309875)) (node (node (lf 92370051022980) (lf 119852807749656) (lf 92370051022980) (lf 92370051022980)) (node (lf 43435608825863) (lf 6936606350433440595976) (lf 43435608825863) (lf 43435608825863)) (node (lf 16040943819) (lf 11140464678) (lf 16040943819) (lf 16040943819)) (lf 3260771))) (node (node (node (lf 40133852209157) (lf 900827139132686376) (lf 40133852209157) (lf 40133852209157)) (node (lf 1433647) (lf 9150485872852442087464) (lf 1433647) (lf 1433647)) (node (lf 6510223433) (lf 738667307924226060) (lf 6510223433) (lf 6510223433)) (node (lf 8389615675) (lf 9002839868166017318962) (lf 8389615675) (lf 8389615675))) (node (node (lf 46731190542357) (lf 136350381572148) (lf 46731190542357) (lf 46731190542357)) (node (lf 9076653869361651925158) (lf 1135023662652096556) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 9224371956382669815962) (lf 7453223277486374420500) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3383707) (lf 107759388131396) (lf 3383707) (lf 3383707))) (node (node (lf 121508719730843) (lf 1135030264486920288) (lf 121508719730843) (lf 121508719730843)) (node (lf 68723839311901) (lf 1135017065582231604) (lf 68723839311901) (lf 68723839311901)) (node (lf 1925351) (lf 882795691481890852) (lf 1925351) (lf 1925351)) (lf 3440961)) (node (node (lf 8486285992611741450374) (lf 900805692213264412) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 57729259986953) (lf 9002677715489687502856) (lf 57729259986953) (lf 57729259986953)) (node (lf 16040714415) (lf 846770192460939306) (lf 16040714415) (lf 16040714415)) (lf 3424633)))) (node (node (node (node (lf 1204359) (lf 13086588952) (lf 1204359) (lf 1204359)) (node (lf 57728186064937) (lf 954848888547180572) (lf 57728186064937) (lf 57728186064937)) (node (lf 981897982089117834) (lf 74773770403848) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 66528305913909) (lf 909820590465564714) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 13624369291) (lf 113262784528428) (lf 13624369291) (lf 13624369291)) (node (lf 1466419) (lf 117653515960364) (lf 1466419) (lf 1466419)) (node (lf 8929188018558074372242) (lf 9395634188) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 1153060609606975708) (lf 120958627840056) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 14429642899) (lf 1008913531397734458) (lf 14429642899) (lf 14429642899)) (node (lf 66524279119897) (lf 8264961095818015064110) (lf 66524279119897) (lf 66524279119897)) (node (lf 68725718556701) (lf 828743702544842772) (lf 68725718556701) (lf 68725718556701)) (node (lf 3408159) (lf 134153975529546) (lf 3408159) (lf 3408159))) (node (node (lf 1269903) (lf 113254932512792) (lf 1269903) (lf 1269903)) (node (lf 96716463925156082222497824) (lf 1135017065582231616) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 6778560549) (lf 7674692301558441803812) (lf 6778560549) (lf 6778560549)) (lf 3490127))) (node (node (node (lf 4630683653) (lf 138549404860440) (lf 4630683653) (lf 4630683653)) (node (lf 102816082649227) (lf 981877083783659560) (lf 102816082649227) (lf 102816082649227)) (node (lf 7315529741) (lf 108860778528776) (lf 7315529741) (lf 7315529741)) (node (lf 1135043461982748884) (lf 882808885621522480) (lf 1135043461982748884) (lf 1135043461982748884))) (node (node (lf 11745222791) (lf 878304193596047406) (lf 11745222791) (lf 11745222791)) (node (lf 33538661834773) (lf 900822184887795756) (lf 33538661834773) (lf 33538661834773)) (node (lf 121510330785989) (lf 846753703007846412) (lf 121510330785989) (lf 121510330785989)) (node (lf 1958111) (lf 936852083834486844) (lf 1958111) (lf 1958111))) (node (node (lf 6107144219) (lf 136352529055808) (lf 6107144219) (lf 6107144219)) (node (lf 94905178124558541550665754) (lf 8043708253324154880046) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1135030266232471708) (lf 114359142055956) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 3326251) (lf 1098999263142969436) (lf 3326251) (lf 3326251))) (node (node (lf 1351843) (lf 100059182432280) (lf 1351843) (lf 1351843)) (node (lf 5704818693) (lf 1135030259721961536) (lf 5704818693) (lf 5704818693)) (node (lf 66527500754985) (lf 11006705700) (lf 66527500754985) (lf 66527500754985)) (lf 3473755))) (node (node (node (lf 4765048839) (lf 963877533110681628) (lf 4765048839) (lf 4765048839)) (node (lf 33538393350181) (lf 819747495453573160) (lf 33538393350181) (lf 33538393350181)) (node (lf 131405666967755) (lf 6567707499954620760076) (lf 131405666967755) (lf 131405666967755)) (node (lf 13872496543863466164280) (lf 990906273405468720) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 5570207763) (lf 107214866432052) (lf 5570207763) (lf 5570207763)) (node (lf 1499191) (lf 981894675969933356) (lf 1499191) (lf 1499191)) (node (lf 9076798001593970114710) (lf 936825695555420172) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3162371) (lf 114362363281476) (lf 3162371) (lf 3162371))) (node (node (lf 33537050976269) (lf 981901280086278228) (lf 33537050976269) (lf 33537050976269)) (node (lf 68723839311931) (lf 109955995140148) (lf 68723839311931) (lf 68723839311931)) (node (lf 1153045214564941984) (lf 747687705076613156) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 3359031)) (node (node (lf 1368103) (lf 927851479636181016) (lf 1368103) (lf 1368103)) (node (lf 118211393167559) (lf 8117197971152999383048) (lf 118211393167559) (lf 118211393167559)) (node (lf 8389501035) (lf 6936804525309719674918) (lf 8389501035) (lf 8389501035)) (lf 3211625))) (node (node (node (lf 9740205152083657170950) (lf 107214061027372) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 91277957943850287122169870) (lf 819750793317302316) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 1712335) (lf 7231862344203410636812) (lf 1712335) (lf 1712335)) (node (lf 16980598971) (lf 108863597101106) (lf 16980598971) (lf 16980598971))) (node (node (lf 46732801187861) (lf 107214598045750) (lf 46732801187861) (lf 46732801187861)) (node (lf 1515577) (lf 1135024762163740716) (lf 1515577) (lf 1515577)) (node (lf 68725987057755) (lf 9002749779680795328532) (lf 68725987057755) (lf 68725987057755)) (node (lf 3178765) (lf 114362497499206) (lf 3178765) (lf 3178765))) (node (node (lf 121508719730837) (lf 783712100156669976) (lf 121508719730837) (lf 121508719730837)) (node (lf 68723570745373) (lf 1117012562409111604) (lf 68723570745373) (lf 68723570745373)) (node (lf 1925315) (lf 90166933192740) (lf 1925315) (lf 1925315)) (lf 3178821)) (node (node (lf 26940786663461) (lf 1008892084880769052) (lf 26940786663461) (lf 26940786663461)) (node (lf 57729796874249) (lf 6789140484234552836104) (lf 57729796874249) (lf 57729796874249)) (node (lf 17181819088) (lf 93465468076074) (lf 17181819088) (lf 17181819088)) (lf 3187075))))) (node (node (node (node (node (lf 90117) (lf 3441021) (lf 90117) (lf 90117)) (node (lf 26940786663433) (lf 7379481341585722294300) (lf 26940786663433) (lf 26940786663433)) (node (lf 110514274869385) (lf 747672311913824264) (lf 110514274869385) (lf 110514274869385)) (node (lf 7718199347) (lf 6936804527508742930474) (lf 7718199347) (lf 7718199347))) (node (node (lf 900812293645844612) (lf 102265520603180) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 131403384971407) (lf 954858784151683116) (lf 131403384971407) (lf 131403384971407)) (node (lf 1728595) (lf 6936723446222775697420) (lf 1728595) (lf 1728595)) (node (lf 68727329366109) (lf 9002857885863061717048) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 116558702747794) (lf 1008913531129298998) (lf 116558702747794) (lf 116558702747794)) (node (lf 35737953558569) (lf 1135043453861691436) (lf 35737953558569) (lf 35737953558569)) (node (lf 8389369947) (lf 7453250299084138692628) (lf 8389369947) (lf 8389369947)) (node (lf 3375385) (lf 134153707094086) (lf 3375385) (lf 3375385))) (node (node (lf 8117414157133615939724) (lf 92362466721816) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 16912982172) (lf 1135007169977516086) (lf 16912982172) (lf 16912982172)) (node (lf 8929278100447367282850) (lf 7453286336677250744356) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3211591))) (node (node (node (lf 1597579) (lf 107214866432024) (lf 1597579) (lf 1597579)) (node (lf 101716168335497) (lf 9298059818845317169180) (lf 101716168335497) (lf 101716168335497)) (node (lf 5436432397) (lf 828737105206640648) (lf 5436432397) (lf 5436432397)) (node (lf 136905641320661) (lf 134151828045866) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 9887652997285959254020) (lf 119857706909740) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 102816619585683) (lf 837769590141796396) (lf 102816619585683) (lf 102816619585683)) (node (lf 64327135158341) (lf 6936804511016068513804) (lf 64327135158341) (lf 64327135158341)) (node (lf 1056887) (lf 1098979471933669432) (lf 1056887) (lf 1056887))) (node (node (lf 13745439023113) (lf 109964249595968) (lf 13745439023113) (lf 13745439023113)) (node (lf 136901614297257) (lf 963865983540789294) (lf 136901614297257) (lf 136901614297257)) (node (lf 139103053766869) (lf 107762072190996) (lf 139103053766869) (lf 139103053766869)) (node (lf 3227941) (lf 13959495760) (lf 3227941) (lf 3227941))) (node (node (lf 6509830173) (lf 136347495268376) (lf 6509830173) (lf 6509830173)) (node (lf 1597507) (lf 981901273039798336) (lf 1597507) (lf 1597507)) (node (lf 1892455) (lf 882795694166409252) (lf 1892455) (lf 1892455)) (lf 3342675))) (node (node (node (lf 13221568645) (lf 878297595318222876) (lf 13221568645) (lf 13221568645)) (node (lf 8633913991695749628042) (lf 783718698434543656) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 12249124504285802479684) (lf 120955406614536) (lf 12249124504285802479684) (lf 12249124504285802479684)) (node (lf 8121147447) (lf 103361341259824) (lf 8121147447) (lf 8121147447))) (node (node (lf 10805682313) (lf 927848737299611694) (lf 10805682313) (lf 10805682313)) (node (lf 33538930286629) (lf 1135009369000722476) (lf 33538930286629) (lf 33538930286629)) (node (lf 1098999269653364932) (lf 882782500026875916) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 8658067553) (lf 103361341620284) (lf 8658067553) (lf 8658067553))) (node (node (lf 12550643867) (lf 963880284506996808) (lf 12550643867) (lf 12550643867)) (node (lf 138001394393259) (lf 8265105211006091182126) (lf 138001394393259) (lf 138001394393259)) (node (lf 1843423) (lf 9932963860) (lf 1843423) (lf 1843423)) (lf 3178801)) (node (node (lf 29140078370853) (lf 1116992771199516696) (lf 29140078370853) (lf 29140078370853)) (node (lf 1026937276696404162) (lf 12348547128) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 108807751456828358694338600) (lf 6936741474914936373286) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3440993))) (node (node (node (lf 11208351879) (lf 92361929850915) (lf 11208351879) (lf 11208351879)) (node (lf 59926672416781) (lf 954855485616947240) (lf 59926672416781) (lf 59926672416781)) (node (lf 8781650092566125297806) (lf 7453151215494289850380) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 136905708437688) (lf 852016) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 14161191059) (lf 109964249595956) (lf 14161191059) (lf 14161191059)) (node (lf 93696104730989123407757334) (lf 1008919572671741996) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 104576584825608357357895706) (lf 134149814779916) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3260675) (lf 9002956971651933814852) (lf 3260675) (lf 3260675))) (node (node (lf 85837127663781805736280076) (lf 1008923977362178134) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 68723570860077) (lf 123151745286196) (lf 68723570860077) (lf 68723570860077)) (node (lf 942183) (lf 7305676355290286866468) (lf 942183) (lf 942183)) (lf 3359035)) (node (node (lf 100617059377319) (lf 7379454319987958022172) (lf 100617059377319) (lf 100617059377319)) (node (lf 8486466157489704943750) (lf 6272559592575707807752) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1957999) (lf 846767996659007526) (lf 1957999) (lf 1957999)) (lf 3244397)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3383707) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 31339370061861) (lf 8264925057125391384604) (lf 31339370061861) (lf 31339370061861)) (node (lf 110514207752328) (lf 6936741458422261956616) (lf 110514207752328) (lf 110514207752328)) (node (lf 16309182643) (lf 7674692304856976687146) (lf 16309182643) (lf 16309182643))) (node (node (lf 5033517067) (lf 4496818220) (lf 5033517067) (lf 5033517067)) (node (lf 1071961176664227982) (lf 1135002771930857516) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 102158438020455122562727954) (lf 6936741460621285212172) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 114852675792889672658288700) (lf 882806689282687032) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 1237015) (lf 107214866481210) (lf 1237015) (lf 1237015)) (node (lf 66524279136297) (lf 900815587817979950) (lf 66524279136297) (lf 66524279136297)) (node (lf 68725987057749) (lf 9932505108) (lf 68725987057749) (lf 68725987057749)) (node (lf 3277083) (lf 936859780415881290) (lf 3277083) (lf 3277083))) (node (node (lf 221207) (lf 1116985074618007576) (lf 221207) (lf 221207)) (node (lf 516143) (lf 1008908577555349562) (lf 516143) (lf 516143)) (node (lf 7047258181) (lf 6936804524210208047140) (lf 7047258181) (lf 7047258181)) (lf 3424585))) (node (node (node (lf 1089541) (lf 113262784528408) (lf 1089541) (lf 1089541)) (node (lf 92919873962120) (lf 819747494782402600) (lf 92919873962120) (lf 92919873962120)) (node (lf 7315628107) (lf 9002857859474782650376) (lf 7315628107) (lf 7315628107)) (node (lf 136905641205973) (lf 11945787440) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 3154239495) (lf 136350381572140) (lf 3154239495) (lf 3154239495)) (node (lf 1089973376418857106) (lf 954863182198259756) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 51132995510293) (lf 828739304229896204) (lf 51132995510293) (lf 51132995510293)) (node (lf 2105591) (lf 9002893916859104002108) (lf 2105591) (lf 2105591))) (node (node (lf 10330428900450345598996) (lf 116561319460928) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 136351858475176) (lf 1135002771931004974) (lf 136351858475176) (lf 136351858475176)) (node (lf 123709890928797) (lf 891794097328144404) (lf 123709890928797) (lf 123709890928797)) (node (lf 3162407) (lf 134154512400466) (lf 3162407) (lf 3162407))) (node (node (lf 1319069) (lf 900815587817930776) (lf 1319069) (lf 1319069)) (node (lf 680003) (lf 1008923970718318656) (lf 680003) (lf 680003)) (node (lf 6912794663) (lf 891802893421166628) (lf 6912794663) (lf 6912794663)) (lf 3408215))) (node (node (node (lf 11074183301) (lf 837759151358033948) (lf 11074183301) (lf 11074183301)) (node (lf 59926672416811) (lf 8264925063722461151272) (lf 59926672416811) (lf 59926672416811)) (node (lf 1695823) (lf 74774039298056) (lf 1695823) (lf 1695823)) (node (lf 16712130775) (lf 107759387836464) (lf 16712130775) (lf 16712130775))) (node (node (lf 87970460827784) (lf 1008901984982138926) (lf 87970460827784) (lf 87970460827784)) (node (lf 64325255864341) (lf 117653516058668) (lf 64325255864341) (lf 64325255864341)) (node (lf 1761367) (lf 7674755338759085572108) (lf 1761367) (lf 1761367)) (node (lf 8657838145) (lf 9002902928456405270596) (lf 8657838145) (lf 8657838145))) (node (node (lf 12550627467) (lf 954876383787122766) (lf 12550627467) (lf 12550627467)) (node (lf 9224227824150620029082) (lf 9298167915131978907694) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1843297) (lf 1098959680724369428) (lf 1843297) (lf 1843297)) (lf 3162419)) (node (node (lf 88255274378863047984037892) (lf 113254932676632) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1630279) (lf 5460866824533992112136) (lf 1630279) (lf 1630279)) (node (lf 7315742795) (lf 846767993437683750) (lf 7315742795) (lf 7315742795)) (lf 3539297))) (node (node (node (lf 13356032135) (lf 107213658423336) (lf 13356032135) (lf 13356032135)) (node (lf 59927477723149) (lf 1116985074618204200) (lf 59927477723149) (lf 59927477723149)) (node (lf 5436465225) (lf 9002677717688710758412) (lf 5436465225) (lf 5436465225)) (node (lf 8389615731) (lf 134148204101680) (lf 8389615731) (lf 8389615731))) (node (node (lf 1220629) (lf 117660831105076) (lf 1220629) (lf 1220629)) (node (lf 135802102669479) (lf 981901273039798316) (lf 135802102669479) (lf 135802102669479)) (node (lf 8191345281055680184474) (lf 1098955282677858316) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 3326211) (lf 134153572876356) (lf 3326211) (lf 3326211))) (node (node (lf 103914386186389) (lf 1135026963804553306) (lf 103914386186389) (lf 103914386186389)) (node (lf 68723839311925) (lf 981894675969933364) (lf 68723839311925) (lf 68723839311925)) (node (lf 1990885) (lf 765702103854563364) (lf 1990885) (lf 1990885)) (lf 3350935)) (node (node (lf 100617059360903) (lf 819740897712635932) (lf 100617059360903) (lf 100617059360903)) (node (lf 40136939708425) (lf 7453151213295266594824) (lf 40136939708425) (lf 40136939708425)) (node (lf 1958095) (lf 11140923430) (lf 1958095) (lf 1958095)) (lf 3277173)))) (node (node (node (node (lf 1335429) (lf 107212852920344) (lf 1335429) (lf 1335429)) (node (lf 57728185999397) (lf 1116978477548339228) (lf 57728185999397) (lf 57728185999397)) (node (lf 7181295691) (lf 828737101985349640) (lf 7181295691) (lf 7181295691)) (node (lf 68727597867109) (lf 107763548586026) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 13624254603) (lf 109955995164716) (lf 13624254603) (lf 13624254603)) (node (lf 35737416605737) (lf 109955995041836) (lf 35737416605737) (lf 35737416605737)) (node (lf 118211795902611) (lf 846753699786522636) (lf 118211795902611) (lf 118211795902611)) (node (lf 139105067049149) (lf 9002920936257845018680) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 5838675991) (lf 954870335869190202) (lf 5838675991) (lf 5838675991)) (node (lf 66524816023605) (lf 1116988373152989230) (lf 66524816023605) (lf 66524816023605)) (node (lf 68725987057693) (lf 801722104780570644) (lf 68725987057693) (lf 68725987057693)) (node (lf 3490077) (lf 9002956974950468698186) (lf 3490077) (lf 3490077))) (node (node (lf 1319063) (lf 100059182366744) (lf 1319063) (lf 1319063)) (node (lf 70922862567473) (lf 981894675969933376) (lf 70922862567473) (lf 70922862567473)) (node (lf 7315693605) (lf 828752498369429540) (lf 7315693605) (lf 7315693605)) (lf 3408207))) (node (node (node (lf 4630585349) (lf 119859854393368) (lf 4630585349) (lf 4630585349)) (node (lf 32438747504683) (lf 927833887449907240) (lf 32438747504683) (lf 32438747504683)) (node (lf 5436383245) (lf 882780300735184904) (lf 5436383245) (lf 5436383245)) (node (lf 1135043461982863572) (lf 12348489776) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 1433743) (lf 95668450787374) (lf 1433743) (lf 1433743)) (node (lf 31339638579221) (lf 1116992771199516716) (lf 31339638579221) (lf 31339638579221)) (node (lf 12544200348022960848916) (lf 7453331359479384997900) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 2056439) (lf 909830486070214716) (lf 2056439) (lf 2056439))) (node (node (lf 1269787) (lf 123156241842240) (lf 1269787) (lf 1269787)) (node (lf 67624059232307) (lf 9150485876150976970798) (lf 67624059232307) (lf 67624059232307)) (node (lf 1008927827197329564) (lf 8117477200926966628372) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 3162411) (lf 884840) (lf 3162411) (lf 3162411))) (node (node (lf 319523) (lf 1008901980485435416) (lf 319523) (lf 319523)) (node (lf 1728707) (lf 1117012562409111616) (lf 1728707) (lf 1728707)) (node (lf 16577781927) (lf 936838889694953508) (lf 16577781927) (lf 16577781927)) (lf 3359067))) (node (node (node (lf 1006706695) (lf 900827138327379996) (lf 1006706695) (lf 1006706695)) (node (lf 33538124898317) (lf 92363272126504) (lf 33538124898317) (lf 33538124898317)) (node (lf 100949364644900102929465358) (lf 6124985642184786214924) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 66528440393833) (lf 13556596784) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 114359947853960) (lf 1135014320159031342) (lf 114359947853960) (lf 114359947853960)) (node (lf 64324987297813) (lf 138546787123244) (lf 64324987297813) (lf 64324987297813)) (node (lf 999917328870719638) (lf 909804097791148044) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 2105593) (lf 8117477227315245695044) (lf 2105593) (lf 2105593))) (node (node (lf 15944730714125) (lf 1117005970372755534) (lf 15944730714125) (lf 15944730714125)) (node (lf 35738222026805) (lf 102258876825652) (lf 35738222026805) (lf 35738222026805)) (node (lf 106390194929471084095471648) (lf 6936723459416915230756) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (lf 3326259)) (node (node (lf 125355601207458) (lf 123151745286168) (lf 125355601207458) (lf 125355601207458)) (node (lf 98531217821735768226848834) (lf 7305541231908302716936) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 16040943787) (lf 91266444820518) (lf 16040943787) (lf 16040943787)) (lf 3309923))) (node (node (node (lf 40134926082057) (lf 954870334661230632) (lf 40134926082057) (lf 40134926082057)) (node (lf 26941189349415) (lf 9298167911833444024360) (lf 26941189349415) (lf 26941189349415)) (node (lf 14027448521) (lf 6567779557548658819084) (lf 14027448521) (lf 14027448521)) (node (lf 8255135803) (lf 9002857882564526833714) (lf 8255135803) (lf 8255135803))) (node (node (lf 29138736029701) (lf 136352529055796) (lf 29138736029701) (lf 29138736029701)) (node (lf 9076653869361651925142) (lf 981902372551442476) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1810525) (lf 7674584206371291693076) (lf 1810525) (lf 1810525)) (node (lf 3211529) (lf 1098986069003403332) (lf 3211529) (lf 3211529))) (node (node (lf 103914654638229) (lf 1135043456478969976) (lf 103914654638229) (lf 103914654638229)) (node (lf 33538661785629) (lf 1117005965339246644) (lf 33538661785629) (lf 33538661785629)) (node (lf 1990887) (lf 891802890870849572) (lf 1990887) (lf 1990887)) (lf 3506497)) (node (node (lf 8486322021408760414342) (lf 927827290380140572) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 57729796874309) (lf 6125057697579801018376) (lf 57729796874309) (lf 57729796874309)) (node (lf 2097390) (lf 891806189405732906) (lf 2097390) (lf 2097390)) (lf 3449251)))) (node (node (node (node (lf 1335431) (lf 95668450738200) (lf 1335431) (lf 1335431)) (node (lf 57727649128457) (lf 981870486714056732) (lf 57727649128457) (lf 57727649128457)) (node (lf 1053955576127045770) (lf 74774038839304) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 68727329169461) (lf 114360618450986) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 13624500363) (lf 116559171977260) (lf 13624500363) (lf 13624500363)) (node (lf 32439284441139) (lf 119852807651372) (lf 32439284441139) (lf 32439284441139)) (node (lf 8929206032956583854226) (lf 76972793659404) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 1153060609606975676) (lf 12348883000) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 12282159239) (lf 1116999922454822970) (lf 12282159239) (lf 12282159239)) (node (lf 35737953443865) (lf 8264979110216524578862) (lf 35737953443865) (lf 35737953443865)) (node (lf 8389369885) (lf 103364025614356) (lf 8389369885) (lf 8389369885)) (node (lf 3490079) (lf 990902975944425546) (lf 3490079) (lf 3490079))) (node (node (lf 1237135) (lf 116553870049304) (lf 1237135) (lf 1237135)) (node (lf 96718788228421268288241712) (lf 954876376337989696) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 16443547845) (lf 103365099356196) (lf 16443547845) (lf 16443547845)) (lf 3162451))) (node (node (node (lf 4630814725) (lf 138551552344088) (lf 4630814725) (lf 4630814725)) (node (lf 837765199679471754) (lf 1008898681950535720) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 7315628101) (lf 891787499989942280) (lf 7315628101) (lf 7315628101)) (node (lf 2023543) (lf 891816085010481200) (lf 2023543) (lf 2023543))) (node (node (lf 13892968591) (lf 95668450885678) (lf 13892968591) (lf 13892968591)) (node (lf 64325524299827) (lf 927843783054671916) (lf 64325524299827) (lf 64325524299827)) (node (lf 134704470319253) (lf 7453367388276404027404) (lf 134704470319253) (lf 134704470319253)) (node (lf 1958079) (lf 115461338054716) (lf 1958079) (lf 1958079))) (node (node (lf 6107389979) (lf 138549404860480) (lf 6107389979) (lf 6107389979)) (node (lf 94905178124558541550600218) (lf 8265069182209072152622) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 794719) (lf 936830093601931284) (lf 794719) (lf 794719)) (node (lf 3391789) (lf 134148204101736) (lf 3391789) (lf 3391789))) (node (node (lf 1368227) (lf 4295393304) (lf 1368227) (lf 1368227)) (node (lf 97926681115941660810297348) (lf 1135043453861691456) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 66527500509225) (lf 11006738468) (lf 66527500509225) (lf 66527500509225)) (lf 3490139))) (node (node (node (lf 9597689991) (lf 1008913529384468508) (lf 9597689991) (lf 9597689991)) (node (lf 26941055082509) (lf 7379517376979811090472) (lf 26941055082509) (lf 26941055082509)) (node (lf 131405666967751) (lf 6789068428839538032652) (lf 131405666967751) (lf 131405666967751)) (node (lf 13872528070710259417144) (lf 114356457701424) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 5570453523) (lf 4295393315) (lf 5570453523) (lf 5570453523)) (node (lf 31339772796967) (lf 1008916274136809516) (lf 31339772796967) (lf 31339772796967)) (node (lf 1794139) (lf 115458116829196) (lf 1794139) (lf 1794139)) (node (lf 3187075) (lf 936856481612562500) (lf 3187075) (lf 3187075))) (node (node (lf 51129237020685) (lf 1008922877850550356) (lf 51129237020685) (lf 51129237020685)) (node (lf 33539064504365) (lf 113254932676660) (lf 33539064504365) (lf 33539064504365)) (node (lf 9445746397716005126304) (lf 747687705345048612) (lf 9445746397716005126304) (lf 9445746397716005126304)) (lf 3408183)) (node (node (lf 30239724216359) (lf 981894675969933336) (lf 30239724216359) (lf 30239724216359)) (node (lf 8486466157489772093634) (lf 630578721870413832) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 68726792478765) (lf 101166210285606) (lf 68726792478765) (lf 68726792478765)) (lf 3228009))) (node (node (node (lf 9740205152083657170948) (lf 10939170860) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 91277957943850287122137102) (lf 837765192095219756) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 15101206729) (lf 7305649320498383061004) (lf 15101206729) (lf 15101206729)) (node (lf 16846315739) (lf 11946229810) (lf 16846315739) (lf 16846315739))) (node (node (lf 83418980840614172431630340) (lf 900827140072210486) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 35737953558581) (lf 1008926169741606956) (lf 35737953558581) (lf 35737953558581)) (node (lf 53332555816989) (lf 747678905225494548) (lf 53332555816989) (lf 53332555816989)) (node (lf 3178773) (lf 936857581124190278) (lf 3178773) (lf 3178773))) (node (node (lf 121508719730829) (lf 85766202163224) (lf 121508719730829) (lf 121508719730829)) (node (lf 139100906021021) (lf 1117015860944044084) (lf 139100906021021) (lf 139100906021021)) (node (lf 1925283) (lf 90167201628196) (lf 1925283) (lf 1925283)) (lf 3195205)) (node (node (lf 31338833174565) (lf 1116978477548273692) (lf 31338833174565) (lf 31338833174565)) (node (lf 12101424440460528091144) (lf 90169080578056) (lf 12101424440460528091144) (lf 12101424440460528091144)) (node (lf 2097360) (lf 93465736511530) (lf 2097360) (lf 2097360)) (lf 3219847))))) (node (node (node (node (node (lf 155653) (lf 3506557) (lf 155653) (lf 155653)) (node (lf 57727649128487) (lf 7600842270470639566876) (lf 57727649128487) (lf 57727649128487)) (node (lf 114912455614601) (lf 747672312182259720) (lf 114912455614601) (lf 114912455614601)) (node (lf 16846332147) (lf 101166478721066) (lf 16846332147) (lf 16846332147))) (node (node (lf 1138699) (lf 107214866432044) (lf 1138699) (lf 1138699)) (node (lf 855780147877691534) (lf 963865983540641836) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 50033618231379) (lf 747674511205515276) (lf 50033618231379) (lf 50033618231379)) (node (lf 68727329366077) (lf 7305793459875714990136) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 116558232961156) (lf 1135007172595253302) (lf 116558232961156) (lf 116558232961156)) (node (lf 35737953558553) (lf 819750793317351470) (lf 35737953558553) (lf 35737953558553)) (node (lf 6241869853) (lf 93468420816916) (lf 6241869853) (lf 6241869853)) (node (lf 3408153) (lf 9003002008747719229510) (lf 3408153) (lf 3408153))) (node (node (lf 270363) (lf 819747494782369816) (lf 270363) (lf 270363)) (node (lf 532543) (lf 900822184887844922) (lf 532543) (lf 532543)) (node (lf 1876069) (lf 7674647265562168016932) (lf 1876069) (lf 1876069)) (lf 3260743))) (node (node (node (lf 1335443) (lf 10939269144) (lf 1335443) (lf 1335443)) (node (lf 101716168319113) (lf 9298140883638609985564) (lf 101716168319113) (lf 101716168319113)) (node (lf 6241738821) (lf 828737105475076104) (lf 6241738821) (lf 6241738821)) (node (lf 139104664576213) (lf 990885383758381098) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 10537246859) (lf 119859854393388) (lf 10537246859) (lf 10537246859)) (node (lf 133603213631667) (lf 100059853537324) (lf 133603213631667) (lf 133603213631667)) (node (lf 46734814781461) (lf 7231952416195958210572) (lf 46734814781461) (lf 46734814781461)) (node (lf 1007735) (lf 7453367414664683094076) (lf 1007735) (lf 1007735))) (node (node (lf 31337759285257) (lf 113260637044800) (lf 31337759285257) (lf 31337759285257)) (node (lf 12416630952) (lf 981880382318706734) (lf 12416630952) (lf 12416630952)) (node (lf 121510733455517) (lf 882786898073387028) (lf 121510733455517) (lf 121510733455517)) (node (lf 3260709) (lf 134154378182736) (lf 3260709) (lf 3260709))) (node (node (lf 4362346521) (lf 138546786959384) (lf 4362346521) (lf 4362346521)) (node (lf 565315) (lf 1008922871206674496) (lf 565315) (lf 565315)) (node (lf 7449944167) (lf 9002893903664964468772) (lf 7449944167) (lf 7449944167)) (lf 3424597))) (node (node (node (lf 10000375941) (lf 89620667072540) (lf 10000375941) (lf 10000375941)) (node (lf 26941055131685) (lf 7379481348182792060968) (lf 26941055131685) (lf 26941055131685)) (node (lf 12249052440094292082700) (lf 9127657480) (lf 12249052440094292082700) (lf 12249052440094292082700)) (node (lf 7986896951) (lf 1098981670956531760) (lf 7986896951) (lf 7986896951))) (node (node (lf 14026907785) (lf 963877534318641198) (lf 14026907785) (lf 14026907785)) (node (lf 64325524332597) (lf 109955995140140) (lf 64325524332597) (lf 64325524332597)) (node (lf 990909030104334484) (lf 9002893890470824935436) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 8658067521) (lf 7674737355146901635140) (lf 8658067521) (lf 8658067521))) (node (node (lf 14698127515) (lf 981894683016511560) (lf 14698127515) (lf 14698127515)) (node (lf 102816351084699) (lf 8265123225404600696878) (lf 102816351084699) (lf 102816351084699)) (node (lf 1827035) (lf 9932996628) (lf 1827035) (lf 1827035)) (lf 3211569)) (node (node (lf 29140078338053) (lf 102258876825624) (lf 29140078338053) (lf 29140078338053)) (node (lf 954873085387358340) (lf 12819300408) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 13282196222757367775272) (lf 93469628776486) (lf 13282196222757367775272) (lf 13282196222757367775272)) (lf 3473761))) (node (node (node (lf 13355835527) (lf 92369915838504) (lf 13355835527) (lf 13355835527)) (node (lf 33538124849165) (lf 963862685005905960) (lf 33538124849165) (lf 33538124849165)) (node (lf 8781650092566125265038) (lf 81373255860236) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 140754200477880) (lf 884784) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 12013723795) (lf 113262784528436) (lf 12013723795) (lf 12013723795)) (node (lf 101717107957927) (lf 1117005965339246636) (lf 101717107957927) (lf 101717107957927)) (node (lf 104576584825607806998102042) (lf 990868891083964428) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 3285391) (lf 120959433146436) (lf 3285391) (lf 3285391))) (node (node (lf 85837127663780156267462668) (lf 1135024766928781398) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 68723570860061) (lf 136347495432244) (lf 68723570860061) (lf 68723570860061)) (node (lf 106994141370981130044981282) (lf 7674611236765148987428) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3391803)) (node (node (lf 96218610196615) (lf 9297915703657241051164) (lf 96218610196615) (lf 96218610196615)) (node (lf 1646665) (lf 6567707497755597504520) (lf 1646665) (lf 1646665)) (node (lf 7449731119) (lf 9002857875967457067046) (lf 7449731119) (lf 7449731119)) (lf 3285391)))) (node (node (node (node (lf 1106053) (lf 3408255) (lf 1106053) (lf 1106053)) (node (lf 26940786647049) (lf 9150368772665060474908) (lf 26940786647049) (lf 26940786647049)) (node (lf 114362699792520) (lf 93467615510536) (lf 114362699792520) (lf 114362699792520)) (node (lf 9224480056519836713138) (lf 846770195413827626) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 9597722763) (lf 13086752812) (lf 9597722763) (lf 9597722763)) (node (lf 26941189365801) (lf 100059182432300) (lf 26941189365801) (lf 26941189365801)) (node (lf 102158438020456222074355730) (lf 7231889365801174908940) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 114852675792889672121417788) (lf 108863999754296) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 1677910035) (lf 900827140340645946) (lf 1677910035) (lf 1677910035)) (node (lf 66524279136281) (lf 927837185984856110) (lf 66524279136281) (lf 66524279136281)) (node (lf 53332555767837) (lf 81371108605972) (lf 53332555767837) (lf 53332555767837)) (node (lf 3375389) (lf 115462277578826) (lf 3375389) (lf 3375389))) (node (node (lf 188431) (lf 1134999473395925016) (lf 188431) (lf 188431)) (node (lf 1564859) (lf 1116994970222854202) (lf 1564859) (lf 1564859)) (node (lf 7047258149) (lf 7453313358275015016484) (lf 7047258149) (lf 7047258149)) (lf 3457353))) (node (node (node (lf 872488965) (lf 116561319460888) (lf 872488965) (lf 872488965)) (node (lf 101166412513416) (lf 837761893560320040) (lf 101166412513416) (lf 101166412513416)) (node (lf 6241738765) (lf 7305793433487435923464) (lf 6241738765) (lf 6241738765)) (node (lf 139104664461525) (lf 891813885987192880) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 5301985295) (lf 136352529055788) (lf 5301985295) (lf 5301985295)) (node (lf 8929061901273685835922) (lf 963870381587218476) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 64327672045589) (lf 828739304498331660) (lf 64327672045589) (lf 64327672045589)) (node (lf 2105583) (lf 891816087560699964) (lf 2105583) (lf 2105583))) (node (node (lf 10330428896601853558792) (lf 117660831105088) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 16644513960) (lf 7822320302841473335342) (lf 16644513960) (lf 16644513960)) (node (lf 139103322218653) (lf 9002902902068126203924) (lf 139103322218653) (lf 139103322218653)) (node (lf 3211559) (lf 14764802140) (lf 3211559) (lf 3211559))) (node (node (lf 15100813469) (lf 927837185984806936) (lf 15100813469) (lf 15100813469)) (node (lf 1614019) (lf 1117010363385823296) (lf 1614019) (lf 1614019)) (node (lf 16040911047) (lf 111061680865316) (lf 16040911047) (lf 16040911047)) (lf 3424599))) (node (node (node (lf 13221666949) (lf 878304192388087836) (lf 13221666949) (lf 13221666949)) (node (lf 33538124898341) (lf 9150368779262130241576) (lf 33538124898341) (lf 33538124898341)) (node (lf 44535523139655) (lf 1098953083654569992) (lf 44535523139655) (lf 44535523139655)) (node (lf 16712130743) (lf 1098986069003108400) (lf 16712130743) (lf 16712130743))) (node (node (lf 114358739894408) (lf 1008913530592428078) (lf 114358739894408) (lf 114358739894408)) (node (lf 33538661720085) (lf 119852807749676) (lf 33538661720085) (lf 33538661720085)) (node (lf 12618104422856248672278) (lf 7748542315054057996300) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 17249050873) (lf 7674755369545411149892) (lf 17249050873) (lf 17249050873))) (node (node (lf 14698111115) (lf 963883583041880142) (lf 14698111115) (lf 14698111115)) (node (lf 9224227824150619963546) (lf 9298276001523035996206) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 12987084341976450695248) (lf 6272640672762163413028) (lf 12987084341976450695248) (lf 12987084341976450695248)) (lf 3195187)) (node (node (lf 88255274414891845003001860) (lf 116553870213144) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 47834058006599) (lf 630578717843881992) (lf 47834058006599) (lf 47834058006599)) (node (lf 7315742763) (lf 882796790993518630) (lf 7315742763) (lf 7315742763)) (lf 3162467))) (node (node (node (lf 1122313) (lf 92369916002344) (lf 1122313) (lf 1122313)) (node (lf 90671650296583557193433100) (lf 1134999473396121640) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 6510223439) (lf 6125057699778824273932) (lf 6510223439) (lf 6510223439)) (node (lf 8389615723) (lf 6936804531906789441586) (lf 8389615723) (lf 8389615723))) (node (node (lf 46730922074131) (lf 119859854393396) (lf 46730922074131) (lf 46730922074131)) (node (lf 100617327796375) (lf 1008922871206674476) (lf 100617327796375) (lf 100617327796375)) (node (lf 9224371956933029675162) (lf 6567779561946705330196) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3350935) (lf 990899677409542212) (lf 3350935) (lf 3350935))) (node (node (lf 103914386186381) (lf 1135026965952036954) (lf 103914386186381) (lf 103914386186381)) (node (lf 35738221912093) (lf 1008916274136809524) (lf 35738221912093) (lf 35738221912093)) (node (lf 1876163) (lf 828752495148138532) (lf 1876163) (lf 1876163)) (lf 3375425)) (node (node (lf 127005875364007) (lf 837755296490553372) (lf 127005875364007) (lf 127005875364007)) (node (lf 57729796874311) (lf 81372987424776) (lf 57729796874311) (lf 57729796874311)) (node (lf 1958063) (lf 134151559610406) (lf 1958063) (lf 1958063)) (lf 3309941)))) (node (node (node (node (lf 1597573) (lf 107213658325016) (lf 1597573) (lf 1597573)) (node (lf 57727112224777) (lf 900805692213428252) (lf 57727112224777) (lf 57727112224777)) (node (lf 7181393995) (lf 846751500763267080) (lf 7181393995) (lf 7181393995)) (node (lf 68727597867093) (lf 882798992701292586) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 11476787339) (lf 109964249595948) (lf 11476787339) (lf 11476787339)) (node (lf 1369121227842879528) (lf 113254932578348) (lf 1369121227842879528) (lf 1369121227842879528)) (node (lf 133605361361107) (lf 882782497342357516) (lf 133605361361107) (lf 133605361361107)) (node (lf 141304224522429) (lf 114361557975096) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 5838921751) (lf 981886984287633466) (lf 5838921751) (lf 5838921751)) (node (lf 31339638497305) (lf 1135002771930906670) (lf 31339638497305) (lf 31339638497305)) (node (lf 8389369941) (lf 9002812830075578630164) (lf 8389369941) (lf 8389369941)) (node (lf 3522845) (lf 120959835799626) (lf 3522845) (lf 3522845))) (node (node (lf 1319055) (lf 4295327768) (lf 1319055) (lf 1319055)) (node (lf 35737953509409) (lf 1008916274136809536) (lf 35737953509409) (lf 35737953509409)) (node (lf 7852564549) (lf 828752498637864996) (lf 7852564549) (lf 7852564549)) (lf 3440975))) (node (node (node (lf 2483134469) (lf 123158389325848) (lf 2483134469) (lf 2483134469)) (node (lf 90068884478223274941366282) (lf 954855485616783400) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 7315628113) (lf 9002893888271801679880) (lf 7315628113) (lf 7315628113)) (node (lf 1117027414004498644) (lf 101162049536048) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 1695887) (lf 107214061076526) (lf 1695887) (lf 1695887)) (node (lf 64325255864371) (lf 1135007169977434156) (lf 64325255864371) (lf 64325255864371)) (node (lf 12544308438262509879316) (lf 7674692288364302270476) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 2056431) (lf 9002920938456868274236) (lf 2056431) (lf 2056431))) (node (node (lf 1946378259) (lf 123158389325888) (lf 1946378259) (lf 1946378259)) (node (lf 32439015923739) (lf 9298059828740921819182) (lf 32439015923739) (lf 32439015923739)) (node (lf 1135030266232520860) (lf 909808495837659156) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 3195179) (lf 16375513192) (lf 3195179) (lf 3195179))) (node (node (lf 352291) (lf 1116988373152940056) (lf 352291) (lf 352291)) (node (lf 5704851525) (lf 1135026961187029056) (lf 5704851525) (lf 5704851525)) (node (lf 15503777959) (lf 115459727441956) (lf 15503777959) (lf 15503777959)) (lf 3391835))) (node (node (node (lf 2617319431) (lf 927848736091652124) (lf 2617319431) (lf 2617319431)) (node (lf 59927477723179) (lf 900812289283096616) (lf 59927477723179) (lf 59927477723179)) (node (lf 100949364644900102929432590) (lf 6272559594774731063308) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 66528306077753) (lf 111057922768944) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 1204243) (lf 107214597963828) (lf 1204243) (lf 1204243)) (node (lf 93091568025198314593337364) (lf 927851479636181036) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1108007568553951382) (lf 9002920912068589207564) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 17249018081) (lf 909834884116725828) (lf 17249018081) (lf 17249018081))) (node (node (lf 33537051025429) (lf 1135020368882270286) (lf 33537051025429) (lf 33537051025429)) (node (lf 35738222026797) (lf 900822184887795764) (lf 35738222026797) (lf 35738222026797)) (node (lf 12987084341976450596896) (lf 7453232293481722200100) (lf 12987084341976450596896) (lf 12987084341976450596896)) (lf 3391797)) (node (node (lf 1026913085091496068) (lf 136347495432216) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 98531217785703672605851654) (lf 7453115184498247565320) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16846250187) (lf 6936777503711955402790) (lf 16846250187) (lf 16846250187)) (lf 3342691))) (node (node (node (lf 9740205152082650513412) (lf 1134999476013858856) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 25841409253391) (lf 9298275998224501112872) (lf 25841409253391) (lf 25841409253391)) (node (lf 15101206735) (lf 6789140486433576091660) (lf 15101206735) (lf 15101206735)) (node (lf 16980599019) (lf 7674728338052042227762) (lf 16980599019) (lf 16980599019))) (node (node (lf 46730922074117) (lf 138549404860468) (lf 46730922074117) (lf 46730922074117)) (node (lf 9076653869361651826838) (lf 1008923970718318636) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 53332555817045) (lf 90169885884436) (lf 53332555817045) (lf 53332555817045)) (node (lf 3293449) (lf 1098986069003436100) (lf 3293449) (lf 3293449))) (node (node (lf 103914386137229) (lf 1135043458626453624) (lf 103914386137229) (lf 103914386137229)) (node (lf 68723570810925) (lf 1117009263874179124) (lf 68723570810925) (lf 68723570810925)) (node (lf 1892547) (lf 909817289648767012) (lf 1892547) (lf 1892547)) (lf 3522881)) (node (node (lf 8486322024707295297670) (lf 954848888547016732) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 44535120437257) (lf 6272631650169745866760) (lf 44535120437257) (lf 44535120437257)) (node (lf 1949904) (lf 936842186350526506) (lf 1949904) (lf 1949904)) (lf 3506553)))) (node (node (node (node (lf 1597575) (lf 107214061027352) (lf 1597575) (lf 1597575)) (node (lf 57728185999369) (lf 1008892084880932892) (lf 57728185999369) (lf 57728185999369)) (node (lf 1053962173196812426) (lf 9002812823478508863496) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 112434528969722038816768052) (lf 936842188229836842) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 1155085) (lf 116561319460908) (lf 1155085) (lf 1155085)) (node (lf 92487031301390908245950482) (lf 123151745187884) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 1744981) (lf 76973062094860) (lf 1744981) (lf 1744981)) (node (lf 9445872513900345000124) (lf 12348915768) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 14429642887) (lf 1135009371618508858) (lf 14429642887) (lf 14429642887)) (node (lf 66524816023593) (lf 900815587818078254) (lf 66524816023593) (lf 66524816023593)) (node (lf 123709890978005) (lf 846758101054357524) (lf 123709890978005) (lf 123709890978005)) (node (lf 3522847) (lf 9003002010946742485066) (lf 3522847) (lf 3522847))) (node (node (lf 8191210140627507527822) (lf 117653515894808) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 96718788228421268288241696) (lf 1008919572671742016) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 16443547813) (lf 846766897147379748) (lf 16443547813) (lf 16443547813)) (lf 3195219))) (node (node (node (lf 9463472261) (lf 89620667007004) (lf 9463472261) (lf 9463472261)) (node (lf 1053944579064422562) (lf 1116985074618040360) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 6241689613) (lf 9002902895471056437256) (lf 6241689613) (lf 6241689613)) (node (lf 8121147507) (lf 909830483788398640) (lf 8121147507) (lf 8121147507))) (node (node (lf 9597722761) (lf 107214061174830) (lf 9597722761) (lf 9597722761)) (node (lf 29140480991253) (lf 954865381221548076) (lf 29140480991253) (lf 29140480991253)) (node (lf 134705007206597) (lf 7674728317161321299980) (lf 134705007206597) (lf 134705007206597)) (node (lf 9445859000902036996286) (lf 120958896275516) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 85232590957988797898440714) (lf 138551552344128) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 103916399648939) (lf 9150512897748741242926) (lf 103916399648939) (lf 103916399648939)) (node (lf 778331) (lf 9002947938064399990804) (lf 778331) (lf 778331)) (lf 3359023)) (node (node (lf 1400995) (lf 109955995041816) (lf 1400995) (lf 1400995)) (node (lf 125908377215173) (lf 9298086864632337252424) (lf 125908377215173) (lf 125908377215173)) (node (lf 13282196222757368004680) (lf 134151425392676) (lf 13282196222757368004680) (lf 13282196222757368004680)) (lf 3318163))) (node (node (node (lf 10134560903) (lf 1116999920441557020) (lf 10134560903) (lf 10134560903)) (node (lf 59926672416805) (lf 9150404808059149271080) (lf 59926672416805) (lf 59926672416805)) (node (lf 114912858267791) (lf 6936642381429482881036) (lf 114912858267791) (lf 114912858267791)) (node (lf 13872528070710125199416) (lf 14093533232) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 10134659219) (lf 10939269172) (lf 10134659219) (lf 10134659219)) (node (lf 30239992635415) (lf 1117002666804314156) (lf 30239992635415) (lf 30239992635415)) (node (lf 51133398278219) (lf 120955675049996) (lf 51133398278219) (lf 51133398278219)) (node (lf 3195139) (lf 936856481880997956) (lf 3195139) (lf 3195139))) (node (node (lf 85835946946058649289785356) (lf 1117009268907638868) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 33539064504349) (lf 116553870213172) (lf 33539064504349) (lf 33539064504349)) (node (lf 1153045214564843680) (lf 765702099828031524) (lf 1153045214564843680) (lf 1153045214564843680)) (lf 3424567)) (node (node (lf 56628540203047) (lf 1008916274136809496) (lf 56628540203047) (lf 56628540203047)) (node (lf 7896134315035445444742) (lf 9002641686692668473352) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 8389501029) (lf 828753597881057318) (lf 8389501029) (lf 8389501029)) (lf 3309929))) (node (node (node (lf 11342520455) (lf 13086654508) (lf 11342520455) (lf 11342520455)) (node (lf 91277957943849737030778894) (lf 95661806960684) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 15101206729) (lf 90169349013516) (lf 15101206729) (lf 15101206729)) (node (lf 16846119099) (lf 7674692312553558081592) (lf 16846119099) (lf 16846119099))) (node (node (lf 83418980840616371454885892) (lf 927848737836482614) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 31339772813353) (lf 1117012562409111596) (lf 31339772813353) (lf 31339772813353)) (node (lf 6241869909) (lf 6936723450620822208532) (lf 6241869909) (lf 6241869909)) (node (lf 3277077) (lf 115462009143366) (lf 3277077) (lf 3277077))) (node (node (lf 6936696433977169445004) (lf 1008892084880637976) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 12685099164) (lf 1135043453861691444) (lf 12685099164) (lf 12685099164)) (node (lf 1990851) (lf 6789203550022498926628) (lf 1990851) (lf 1990851)) (lf 3293509)) (node (node (lf 22542605918217) (lf 1134992876326191132) (lf 22542605918217) (lf 22542605918217)) (node (lf 12101532530700077023240) (lf 738665112659066888) (lf 12101532530700077023240) (lf 12101532530700077023240)) (node (lf 1990771) (lf 1098971775351783466) (lf 1990771) (lf 1990771)) (lf 3375485))))) (node (node (node (node (node (lf 286725) (lf 3539325) (lf 286725) (lf 286725)) (node (lf 57728185999399) (lf 7822203199355556839452) (lf 57728185999399) (lf 57728185999399)) (node (lf 114912455598217) (lf 9002758780282980319240) (lf 114912455598217) (lf 114912455598217)) (node (lf 16443662547) (lf 7231970447087142141994) (lf 16443662547) (lf 16443662547))) (node (node (lf 2885787659) (lf 4295327779) (lf 2885787659) (lf 2885787659)) (node (lf 1071961176664260774) (lf 1008901980485435436) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 102158438020456222141603906) (lf 9002758782482003574796) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 114852675792889672658419804) (lf 107764488110136) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 954848892909928580) (lf 1135014320695902262) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 66524816023607) (lf 837765192095268910) (lf 66524816023607) (lf 66524816023607)) (node (lf 68725718605853) (lf 765693307761541140) (lf 68725718605853) (lf 68725718605853)) (node (lf 3424537) (lf 114362765934666) (lf 3424537) (lf 3424537))) (node (node (lf 270359) (lf 92363272028184) (lf 270359) (lf 270359)) (node (lf 516155) (lf 927843783054721082) (lf 516155) (lf 516155)) (node (lf 7315726437) (lf 97867541135396) (lf 7315726437) (lf 7315726437)) (lf 3293511))) (node (node (node (lf 1597587) (lf 13086752792) (lf 1597587) (lf 1597587)) (node (lf 828755251310133384) (lf 783718697226567720) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 7315480645) (lf 9002839845076273135624) (lf 7315480645) (lf 7315480645)) (node (lf 139104933028069) (lf 93465736970282) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 10537246853) (lf 123156241842220) (lf 10537246853) (lf 10537246853)) (node (lf 1089973376620322978) (lf 900819985864507436) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 64327135158293) (lf 7305739392490930634764) (lf 64327135158293) (lf 64327135158293)) (node (lf 115457138689183988937637950) (lf 107764756545596) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 84626873552489231146975240) (lf 113262784528448) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 136351858475176) (lf 1008901980485582894) (lf 136351858475176) (lf 136351858475176)) (node (lf 139103053766813) (lf 7453376399873705295892) (lf 139103053766813) (lf 139103053766813)) (node (lf 3309861) (lf 120960372670546) (lf 3309861) (lf 3309861))) (node (node (lf 6509830169) (lf 95661001654296) (lf 6509830169) (lf 6509830169)) (node (lf 581699) (lf 1117009263874179136) (lf 581699) (lf 581699)) (node (lf 7047274567) (lf 7453376408669798318116) (lf 7047274567) (lf 7047274567)) (lf 3490133))) (node (node (node (lf 11074117765) (lf 107212853116956) (lf 11074117765) (lf 11074117765)) (node (lf 33538393350187) (lf 7600842277067709333544) (lf 33538393350187) (lf 33538393350187)) (node (lf 12249124504285802479628) (lf 9127690248) (lf 12249124504285802479628) (lf 12249124504285802479628)) (node (lf 7986667575) (lf 909834881834975280) (lf 7986667575) (lf 7986667575))) (node (node (lf 14027071629) (lf 981880387217866798) (lf 14027071629) (lf 14027071629)) (node (lf 31339638464533) (lf 113254932676652) (lf 31339638464533) (lf 31339638464533)) (node (lf 1098995421161226388) (lf 108861046964236) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 8658034785) (lf 108864805060676) (lf 8658034785) (lf 8658034785))) (node (node (lf 12550627475) (lf 1008916280780783688) (lf 12550627475) (lf 12550627475)) (node (lf 7010609527555859234970) (lf 9150566940944269787182) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1827031) (lf 134150351650836) (lf 1827031) (lf 1827031)) (lf 3244337)) (node (node (lf 55528894341157) (lf 900822184887795736) (lf 55528894341157) (lf 55528894341157)) (node (lf 1026930679425286276) (lf 12348809272) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 13282196222757233557544) (lf 765703203366191142) (lf 13282196222757233557544) (lf 13282196222757233557544)) (lf 3490145))) (node (node (node (lf 11208417415) (lf 92363473387560) (lf 11208417415) (lf 11208417415)) (node (lf 59927477723173) (lf 981877083783823400) (lf 59927477723173) (lf 59927477723173)) (node (lf 8781650092016033906830) (lf 666609717644263436) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 140754200461496) (lf 16375513136) (lf 140754200461496) (lf 140754200461496))) (node (node (lf 12013756563) (lf 116553870114851) (lf 12013756563) (lf 12013756563)) (node (lf 101717107957911) (lf 1135020364117164076) (lf 101717107957911) (lf 101717107957911)) (node (lf 121510733439179) (lf 76973062553612) (lf 121510733439179) (lf 121510733439179)) (node (lf 3293443) (lf 13154189380) (lf 3293443) (lf 3293443))) (node (node (lf 85837127663781805736230924) (lf 1008926176385433690) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 35738221977645) (lf 138546787123252) (lf 35738221977645) (lf 35738221977645)) (node (lf 1892581) (lf 93469494558756) (lf 1892581) (lf 1892581)) (lf 3506491)) (node (node (lf 127005338443943) (lf 783712100156801052) (lf 127005338443943) (lf 127005338443943)) (node (lf 44535120453701) (lf 6789068426640514777096) (lf 44535120453701) (lf 44535120453701)) (node (lf 1958123) (lf 7674728331454972461094) (lf 1958123) (lf 1958123)) (lf 3482023)))) (node (node (node (node (lf 1138821) (lf 3539327) (lf 1138821) (lf 1138821)) (node (lf 57727649128485) (lf 9297942725255005323292) (lf 57727649128485) (lf 57727649128485)) (node (lf 1663051) (lf 765686710691774472) (lf 1663051) (lf 1663051)) (node (lf 2007157) (lf 846770195682263082) (lf 2007157) (lf 2007157))) (node (node (lf 10403029131) (lf 109955994976291) (lf 10403029131) (lf 10403029131)) (node (lf 35737416622125) (lf 102258474123308) (lf 35737416622125) (lf 35737416622125)) (node (lf 120410953392339) (lf 765688909715030028) (lf 120410953392339) (lf 120410953392339)) (node (lf 114852565098911132447113276) (lf 891813888537444408) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 1677910023) (lf 927843788759089210) (lf 1677910023) (lf 1677910023)) (node (lf 35737953542185) (lf 954858784151732270) (lf 35737953542185) (lf 35737953542185)) (node (lf 8389402717) (lf 1098959680723877908) (lf 8389402717) (lf 8389402717)) (node (lf 3391773) (lf 8117513259410799607882) (lf 3391773) (lf 3391773))) (node (node (lf 86441664369572614215221262) (lf 95660598984728) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 1564855) (lf 927851479636181056) (lf 1564855) (lf 1564855)) (node (lf 7852630117) (lf 7674674287159932289060) (lf 7852630117) (lf 7852630117)) (lf 3391821))) (node (node (node (lf 1409359877) (lf 117658683621400) (lf 1409359877) (lf 1409359877)) (node (lf 101166412497032) (lf 92363272060968) (lf 101166412497032) (lf 101166412497032)) (node (lf 7315480589) (lf 7674728314962298044424) (lf 7315480589) (lf 7315480589)) (node (lf 9298276040563618513108) (lf 909828284765110320) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 1171595) (lf 138549404860460) (lf 1171595) (lf 1171595)) (node (lf 33538930286643) (lf 981884780365135916) (lf 33538930286643) (lf 33538930286643)) (node (lf 64327135043605) (lf 9002839847275296391180) (lf 64327135043605) (lf 64327135043605)) (node (lf 2105567) (lf 9002902924058358759484) (lf 2105567) (lf 2105567))) (node (node (lf 10330428900450345598984) (lf 119857706909760) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 1531963) (lf 8043681231726390607918) (lf 1531963) (lf 1531963)) (node (lf 139103053717661) (lf 7748542319452104507412) (lf 139103053717661) (lf 139103053717661)) (node (lf 3309863) (lf 14764834908) (lf 3309863) (lf 3309863))) (node (node (lf 1843361) (lf 954858784151683096) (lf 1843361) (lf 1843361)) (node (lf 1630403) (lf 1135024762163740736) (lf 1630403) (lf 1630403)) (node (lf 16040911015) (lf 909817291930681380) (lf 16040911015) (lf 16040911015)) (lf 3473751))) (node (node (node (lf 13221798021) (lf 89620667170844) (lf 13221798021) (lf 13221798021)) (node (lf 24741897609229) (lf 9297942731852075089960) (lf 24741897609229) (lf 24741897609229)) (node (lf 43435743043599) (lf 1098953083654602760) (lf 43435743043599) (lf 43435743043599)) (node (lf 16577650871) (lf 13288128560) (lf 16577650871) (lf 16577650871))) (node (node (lf 114359947870348) (lf 1116999921649516590) (lf 114359947870348) (lf 114359947870348)) (node (lf 64325524299813) (lf 123151745286188) (lf 64325524299813) (lf 64325524299813)) (node (lf 12618104422856248573974) (lf 111060070252556) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 2105597) (lf 7748542345840383574084) (lf 2105597) (lf 2105597))) (node (node (lf 14698373275) (lf 981897981551394894) (lf 14698373275) (lf 14698373275)) (node (lf 9224227823600260169882) (lf 100059853537332) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 12986944728738600452128) (lf 747687701318516772) (lf 12986944728738600452128) (lf 12986944728738600452128)) (lf 3277107)) (node (node (lf 88255274414894044026257412) (lf 117653516058648) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 56630151028807) (lf 6789032397843495747592) (lf 56630151028807) (lf 56630151028807)) (node (lf 7181262891) (lf 891803990382477350) (lf 7181262891) (lf 7181262891)) (lf 3195235))) (node (node (node (lf 40133852209159) (lf 107213658521640) (lf 40133852209159) (lf 40133852209159)) (node (lf 90673421238059478307651620) (lf 8265042157312772997160) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 53331750412361) (lf 6272631652368769122316) (lf 53331750412361) (lf 53331750412361)) (node (lf 8389615707) (lf 101167015591986) (lf 8389615707) (lf 8389615707))) (node (node (lf 29139004497941) (lf 123158389325876) (lf 29139004497941) (lf 29139004497941)) (node (lf 7010591510958326464662) (lf 1117009263874179116) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 9224371956933029609626) (lf 7305649324896429572116) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3416479) (lf 9003002007648207601732) (lf 3416479) (lf 3416479))) (node (node (lf 121506572230797) (lf 1117015865977405536) (lf 121506572230797) (lf 121506572230797)) (node (lf 68723839311917) (lf 1117002666804314164) (lf 68723839311917) (lf 68723839311917)) (node (lf 1876131) (lf 846766893926055972) (lf 1876131) (lf 1876131)) (lf 3408193)) (node (node (lf 8486322024707362447522) (lf 85766202294300) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 44535120453641) (lf 666607518889443336) (lf 44535120453641) (lf 44535120453641)) (node (lf 16040943791) (lf 1098969576329019430) (lf 16040943791) (lf 16040943791)) (lf 3342709)))) (node (node (node (node (lf 1138823) (lf 10939105304) (lf 1138823) (lf 1138823)) (node (lf 31339370061833) (lf 927827290380304412) (lf 31339370061833) (lf 31339370061833)) (node (lf 1053962173398212802) (lf 9127198728) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 68727597867061) (lf 108863060230186) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 11476885643) (lf 113260637044780) (lf 11476885643) (lf 11476885643)) (node (lf 1369129474381414440) (lf 116553870114860) (lf 1369129474381414440) (lf 1369129474381414440)) (node (lf 133605361377491) (lf 909804095509233676) (lf 133605361377491) (lf 133605361377491)) (node (lf 139104664395965) (lf 115461069619256) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 12282159251) (lf 1008908582051905594) (lf 12282159251) (lf 12282159251)) (node (lf 66524279119913) (lf 819750793988456494) (lf 66524279119913) (lf 66524279119913)) (node (lf 6241820701) (lf 101165002326036) (lf 6241820701) (lf 6241820701)) (node (lf 3359007) (lf 13556875338) (lf 3359007) (lf 3359007))) (node (node (lf 1269911) (lf 109955994976280) (lf 1269911) (lf 1269911)) (node (lf 70922862534705) (lf 1117002666804314176) (lf 70922862534705) (lf 70922862534705)) (node (lf 7852564517) (lf 9002839860469435924516) (lf 7852564517) (lf 7852564517)) (lf 3457359))) (node (node (node (lf 2483200005) (lf 136352529055768) (lf 2483200005) (lf 2483200005)) (node (lf 90068884532266470469812234) (lf 963862685005742120) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 6241787917) (lf 7674737322161552801800) (lf 6241787917) (lf 6241787917)) (node (lf 1135041812513980628) (lf 101162317971504) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 11745222795) (lf 837765199141748782) (lf 11745222795) (lf 11745222795)) (node (lf 33538661834789) (lf 102258876825644) (lf 33538661834789) (lf 33538661834789)) (node (lf 12544308438262509764628) (lf 846753702739410956) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 2023663) (lf 114361826410556) (lf 2023663) (lf 2023663))) (node (node (lf 3959660571) (lf 136350381572160) (lf 3959660571) (lf 3959660571)) (node (lf 67623924949035) (lf 7822347324439237607470) (lf 67623924949035) (lf 67623924949035)) (node (lf 1135028616763703452) (lf 9002920916466635718676) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 3309867) (lf 16375513196) (lf 3309867) (lf 3309867))) (node (node (lf 417827) (lf 1135002771930857496) (lf 417827) (lf 417827)) (node (lf 6778691653) (lf 1117015860944044096) (lf 6778691653) (lf 6778691653)) (node (lf 66527500755017) (lf 120957285662756) (lf 66527500755017) (lf 66527500755017)) (lf 3440987))) (node (node (node (lf 4764803079) (lf 954870333855924252) (lf 4764803079) (lf 4764803079)) (node (lf 59926403964941) (lf 1116985074618105896) (lf 59926403964941) (lf 59926403964941)) (node (lf 114912858300615) (lf 666609713886167052) (lf 114912858300615) (lf 114912858300615)) (node (lf 13872528070710259515448) (lf 13959299120) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 1812111379) (lf 102265520603188) (lf 1812111379) (lf 1812111379)) (node (lf 93091568025198314593222676) (lf 954873077803057196) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 1108007568553853078) (lf 114358605185036) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 2105569) (lf 9002920942854914785348) (lf 2105569) (lf 2105569))) (node (node (lf 18143888187405) (lf 963886881576763476) (lf 18143888187405) (lf 18143888187405)) (node (lf 35738222026781) (lf 1116994970222805044) (lf 35738222026781) (lf 35738222026781)) (node (lf 1013431976714698912) (lf 91270471270436) (lf 1013431976714698912) (lf 1013431976714698912)) (lf 3424565)) (node (node (lf 125355399856260) (lf 138546787123224) (lf 125355399856260) (lf 125355399856260)) (node (lf 98531217821732469624815622) (lf 76974940848136) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15772246187) (lf 97867675353126) (lf 15772246187) (lf 15772246187)) (lf 3178857))) (node (node (node (lf 79791760605869319544422404) (lf 95668450738220) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 61026049810471) (lf 95661001654316) (lf 61026049810471) (lf 61026049810471)) (node (lf 15101206735) (lf 6936714439023520940044) (lf 15101206735) (lf 15101206735)) (node (lf 16980599003) (lf 107764085456946) (lf 16980599003) (lf 16980599003))) (node (node (lf 46732801155093) (lf 138551552344116) (lf 46732801155093) (lf 46732801155093)) (node (lf 9076653868811560468630) (lf 1117010363385823276) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 6510321755) (lf 738671709997269012) (lf 6510321755) (lf 6510321755)) (node (lf 3326217) (lf 909835983628353606) (lf 3326217) (lf 3326217))) (node (node (lf 121506572181645) (lf 85764859985944) (lf 121506572181645) (lf 121506572181645)) (node (lf 68723570810909) (lf 1117010363385823284) (lf 68723570810909) (lf 68723570810909)) (node (lf 1892515) (lf 11006246948) (lf 1892515) (lf 1892515)) (lf 3547567)) (node (node (lf 1384489) (lf 963856087935975452) (lf 1384489) (lf 1384489)) (node (lf 57729259970569) (lf 738665108900970504) (lf 57729259970569) (lf 57729259970569)) (node (lf 17181819088) (lf 11408900138) (lf 17181819088) (lf 17181819088)) (lf 3539321)))) (node (node (node (node (lf 1204363) (lf 13086654488) (lf 1204363) (lf 1204363)) (node (lf 101716168335525) (lf 1116978477548437532) (lf 101716168335525) (lf 101716168335525)) (node (lf 5436432453) (lf 7231952413996934955016) (lf 5436432453) (lf 5436432453)) (node (lf 112434676543674628493180980) (lf 11409358890) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 1946263563) (lf 117658683621420) (lf 1946263563) (lf 1946263563)) (node (lf 92487031319405306755432466) (lf 136347495333932) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 51132995625029) (lf 1098955282677366796) (lf 51132995625029) (lf 51132995625029)) (node (lf 1153060609606779068) (lf 134152767569976) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 14429905047) (lf 1135014320964337722) (lf 14429905047) (lf 14429905047)) (node (lf 66524816023577) (lf 927837185984954414) (lf 66524816023577) (lf 66524816023577)) (node (lf 139103322218715) (lf 9002857866071852417044) (lf 139103322218715) (lf 139103322218715)) (node (lf 3178789) (lf 9002956978249003581520) (lf 3178789) (lf 3178789))) (node (node (lf 2214830105) (lf 119852807585816) (lf 2214830105) (lf 2214830105)) (node (lf 96718788228421268288176160) (lf 1117005965339246656) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 15369543845) (lf 9002857874867945439268) (lf 15369543845) (lf 15369543845)) (lf 3277139))) (node (node (node (lf 10000343173) (lf 107212853051420) (lf 10000343173) (lf 10000343173)) (node (lf 1053937981793255562) (lf 1134999473395957800) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 7315431437) (lf 909801898767892488) (lf 7315431437) (lf 7315431437)) (node (lf 8121147495) (lf 12616958000) (lf 8121147495) (lf 8121147495))) (node (node (lf 14026924173) (lf 900827139535339566) (lf 14026924173) (lf 14026924173)) (node (lf 64324987412517) (lf 981886979388424236) (lf 64324987412517) (lf 64324987412517)) (node (lf 121510330671253) (lf 107761535320076) (lf 121510330671253) (lf 121510330671253)) (node (lf 2105473) (lf 12617351228) (lf 2105473) (lf 2105473))) (node (node (lf 10537361555) (lf 927851487487967304) (lf 10537361555) (lf 10537361555)) (node (lf 103916399648923) (lf 9298086850338686091310) (lf 103916399648923) (lf 103916399648923)) (node (lf 778327) (lf 115458653700116) (lf 778327) (lf 778327)) (lf 3457327)) (node (node (lf 1466531) (lf 136347495333912) (lf 1466531) (lf 1466531)) (node (lf 125907571875973) (lf 1004413778584485924) (lf 125907571875973) (lf 125907571875973)) (node (lf 13282196222757368004648) (lf 990882085223497764) (lf 13282196222757368004648) (lf 13282196222757368004648)) (lf 3375457))) (node (node (node (lf 11208302727) (lf 1134996726765027356) (lf 11208302727) (lf 11208302727)) (node (lf 33538393350157) (lf 900812289283194920) (lf 33538393350157) (lf 33538393350157)) (node (lf 8781650092566125297862) (lf 7231790286609372577804) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 140754200477940) (lf 1098993765584617520) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 10403094675) (lf 4496818228) (lf 10403094675) (lf 10403094675)) (node (lf 93696104730989123407855654) (lf 1135017065582231596) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 104575551798932480008470554) (lf 9396092940) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 3219847) (lf 9002947964452679057476) (lf 3219847) (lf 3219847))) (node (node (lf 85837127537679366701088780) (lf 1135023667417153620) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 68723570860085) (lf 117653516058676) (lf 68723570860085) (lf 68723570860085)) (node (lf 843877) (lf 6789167521225479897124) (lf 843877) (lf 843877)) (lf 3473719)) (node (node (lf 88859811084653856798556166) (lf 756690502258327580) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 8486430125394151096454) (lf 6051198663690790535176) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 8389500973) (lf 7453331373773036159014) (lf 8389500973) (lf 8389500973)) (lf 3342697))) (node (node (node (lf 11342520453) (lf 100066497314860) (lf 11342520453) (lf 11342520453)) (node (lf 96218744414351) (lf 900815587817930796) (lf 96218744414351) (lf 96218744414351)) (node (lf 1712329) (lf 738667311682322444) (lf 1712329) (lf 1712329)) (node (lf 2072701) (lf 103366441533496) (lf 2072701) (lf 2072701))) (node (node (lf 85771907383428) (lf 954870335600754742) (lf 85771907383428) (lf 85771907383428)) (node (lf 31339772813337) (lf 1117015860944044076) (lf 31339772813337) (lf 31339772813337)) (node (lf 68725718605909) (lf 747678909252026388) (lf 68725718605909) (lf 68725718605909)) (node (lf 3293461) (lf 13288407110) (lf 3293461) (lf 3293461))) (node (node (lf 8117288054694580748428) (lf 92361929850904) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 16912982202) (lf 1008906378532094006) (lf 16912982202) (lf 16912982202)) (node (lf 1990819) (lf 6936777502612443775012) (lf 1990819) (lf 1990819)) (lf 3342661)) (node (node (lf 57727112241189) (lf 783712100559470620) (lf 57727112241189) (lf 57727112241189)) (node (lf 12101532530700077006856) (lf 738665112927502344) (lf 12101532530700077006856) (lf 12101532530700077006856)) (node (lf 7852679251) (lf 6936777505910978658346) (lf 7852679251) (lf 7852679251)) (lf 3391869))))))
set_option maxRecDepth 524288 in
private def p24618 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1e6c1d2845d1d3e161407080e31cde3a5c30084a309120eec265805c817b016c6c8803b036216147bc81cc80b73a742cf8e8700b63dfa02ec56d0ace0f941f483e11d19016e74e859f1d0e10c47c4405184823812002c0c3017a0372001c56f0ada003400c8003062e0742001c4991d3a000c73f856f0ad22f145e48d91006a32a40028e0500b60902002c4991b22017c6ed81ff1d3a06cc0308e8d0b4e014471982730e6a3d8a001c05f1bb6000c1028e328007161422e8e9f00a2017c6ed80611d1a169c00c849900ba381406f8d910b3e3a1c1f480030db61f5c2e0400384aa173400181b30ade15ac00240df84aa173400181b308ba3a7c2c2856f0ad607fc16781c90e3e1b6c002c72b0e661d2c0f08237000a0b6419782ad1cdd017602f8ddb0366117474f858500ba36440ff82cf1d3a3df413381c880bb017c6ed80611d1a117474f856f0ad2167c7438e9d07d208fc1388e33040a037a02dc05d00b6030c7c6c3410339126624c805f1bb6072c7438e9d087e10c46548f89818a3a527bfc43f1951072e0d9845d1d3e16142b785690b3e364474e81ff039607341288267057e3dfc702449980c23a34028801909323a1c7c48f8b8b3e36427c4c05100c23a3438f86db0e56017c6ed81b30b4e07fc0ef8f891c0a09cc71944998e4e1ba43be871f0db61e042d383a708ba3a7c2c2856d0ad60fa41eb83bb0996127425184991d2d3e260308e8d0b4e017c6ed871f0db61cac02881b303fe077c1388f838ade15a411f4f7d8ad215bc0308e8d0b4e017c6ed871f0db61cac02881b303fe077c138824303c20b643e683a700ba016c22e85850ada2f145e48f7d07da3a547c185650b963a4420e814f019206727c3c2cf1f0b1a1430f4f8380323a7c2b7856b0c020aa47374f7d8e421b7c3ec80611d1a3dee2d385c088bb3a747be845d0b3a36442cd8e87007616147bd859d1b223a747c0c25d1c653dfe1208e7f067a39ba7bec59b1d0e3dcc74e4f7b9afe3de61078e329ee7109c21f8e91012632a222ec71f0db61e042cd8e87074a3a6c2b685691ee6345c22e8427087e10c47488ca91d2a0314610841b1eef112c22b8e8d0b4e015c1ea445d8b363a1c74d856f0ada159c5e28bc907ca0fcc1f483f71d2a3a34610806107be00fc22e8029019203727b9c7270dd21df42cd8e871ee63dd62138e909ee7166c743856d0ad23dd47b9841c9eeb16746c8859b1d0e00ec1d28e9b0b0a15b42b383bb08620f941f483f71d2a3a34610845700c20f7a7b9c4a509561e7a19fc33f095a129c3cfce9909ce3a5a19fc79f0fd63da430f86831d3105ce74d81b10b0a15bc2b6856b0ace2f145e48f6d1afe073c68b81f7042a07fc167804d01c230846ed82ab055239fc02f82ed03e20cfc01480b7033a05cc07f4f718c9e047c1794bc784ae3a725e1c4e709351bc622b83de8ddf15ac010801f0b36167c74f8d91006a073c15f82ab1cdd12f612882691c0a024465440538b3e36440298d171d3a008c00783c5097e10ac74c40539d3a172c1d4859b1d3e1614042800f03620eb45e18bc7006e0b4c3778ca9012238141e28251093a3db438f87250db61b9436c87330dfa1fac11b842b1d3212e425e8e97026e17fc06c861f0d0a014a377c42f1d39014e07e80fb0016067c08781630e1a1c3c37886ef0e2e1c140c78053025d3dbe25380d901f93db62cb82d3039d3dae327811f09a93da626d84e71d2e0eac2ff80d9091512f60d8849d097a12e474f8e9705a603640e780fd0e4a3d9e3f286fc8e3300d40d8849d17862f1c0ad815702a63a6425e84b91d3e3a5c16983ab0bfe03640e7871f0e4a1b6c37286d90e661e6c37e87eb001608d424580fb0c3e043c055866f09c6063c3da88010e311f8602483c68fb71c243e487f48e8f17b414541098cee13b2081c1090022040a2fdc5430ab915861d885608beb17d435685fa8ac3175c04d841a81bf161c1308685052a1d143a386df0dc21f843ed85e10ac2170206ec0df01ba06727b1c24b1ec50a261c882889b3f06fc6cf4ef39eaa0672231c54908c51e1e2ce8ef28e631bb439843318f7a1e1a0eac6db0f01001e0dc81d4800b001c00282bb06613d963fc87329ec7001c00185cd04693d86372879e9ebf169c1ea4f5d8dbe1f62198c3310c020a7a3a7c6e50e9d1e0e36f87829eb7167c7ab472d8e5a1fec3a647358e6a077a778c59f1de10a161c882848e6b1cb43fd87349eb31fe43954f578372075a7aac119023a00a27a9c11b022e00a231cc677028a13b2319c76310161ff21cfc385073d0c5e03e807f00510c0631c856b0c650bf617e831305f60c3c52e42fd86022e0417e8a6a86030c0418b8a589ea33d447a98319060227027a9cf5117020bfc4ea4f5186260bec18889c29e9f3d3464482691bf53d3612e825b048a323a7a5cdbb1aee098c63e4f4984c609247074d9f81c218241544d97837600742ba81f498730fa41fb8c389aff06c40e54d7d837615cc15281f485870b0c6cb8d7f1b3e0ac473942c39afa0b1415782c31b113a0e35886a902860d2a6bfc2b5059235fa738cd6f057e38a26cbce831afb365c15d82cf1af9365e6cb82b71ce13a0e6c58e6d057e3a0a7a3c311062620da7a2c6b10d5e3d0e031806703393d0602281069e7f09ac13082551911357612a826104ce357279ec1a90739) (q (ReplayFast.packedGroup 6 0x740f9434b871a0d2a39cc76b0e71270e4e1831b060a29724e1ca6b06122e024c5c9c313160c0c4ea4bc59b6a127c6d04bc380be07ca4dcc5b30b5e1af214ec1b705391fee130826b18e11f8e33c834a877b1b3c1de47d98fba1bd63de86f48f8f3b2c76b844d1dbd1e7e2b281e10e621f521a6c38d06991e061c6867906991df60a181828e97175c04d82408e8b1b0430b868a85170e4414541d7837216740eb47358e6a1cf4645824b19711cf679f8247191d1cd66448c9304aa32722e1c25f1e9115762c585c2846f06d4043823688f711ec36b855c8e671ccc77383f11d8d1cce1fb83eb1dfd1c66654812518c910ee21d87191982109c672471988761c642128cc28e570fdc2c583ba8e4706e410f82f303e91c66215843b99a6334421d8cba8e1f10dc21984231da51c067a887010e1e2d3c18f8b508e1f0c141868b648e033d444df89b9060e26ea37fcc05183608146254605871a1814304834e8dfb10b42148eec8de706d404582368dcb06e437246f18f7a1df2377c59d0c611bb63de86fe8dd3011c0e846e5808e075a370c76b0e011b7e02780068db703e40b0467b8166033a333c6c5073906567b2871e81a71fe43a540cd81a6065406646638cc6165c2c98ef48cc7368c2c78da485c30e24170461182e61dea200c3850801178602380068b6f151c7aa8029027e0672273c80b0e79057e29d855302be12f63e084b990021c3a0f8c1bb03e1024e049841a893312e476e84991d9912e625c8429084e336225ccf0b087e332a256c6770a4e1a7a254c13909c5126621784271979124e33d849509d9117629d81a90802154c21ac77308071f243e3440183520e8206ec04501ba00a219cc67302760ce21dec5e70d790ea62a1852b0ab103a630580e905510cfe2c681cc852b01d40e5c72102e71fec37940d58bda17da001c0031d3502161678267039d016e02280fe800b054429b4003800630840428d91042a016c2c280d51d3a3e046bf87230dc21f8c38f86db0f9a001474885cb0362117405e8e9f045e28f42f086150c2228d419f83bd0b6e28c206ac08508ba1682061c6790d7902f633386ab0cc5021674e80031842167c743805b000a3dd202dc03300623e2c7434005800a15b42b4805b074e0eac7468e971d3a107420d84e708ae3a6421a8e9480b700140018c2108ba3a7c2c2856d0ad2016c743859f1b223a7410a841b017a32a402480d50e3e1ca436d86ed0f461e0406180851d2903560d88d7f039a099c16980a91cfe05d468b40c3800630841fc856d0ad2001420e84db08ba3a7c2c2856f0e421b7c3ec85c10ac6169c2d48e8d1bb601ac01480d5086a3a642738e970916129c68b8177015102f610a82691afe1c7c36d8781010a10e474a40859eee115c1f88e8c80bb1ea4405870280b7117474f8005000630841fb805b0ef21b6c3c0856d0ad2106c7bb8e9508623a7202dc5850ada15a41dd84a909461e7c20e4005800a3a72029c2151afd001602980031842024c654802d013638145e381b5003e005c22e8e9f0b0a15b42b3859f1b223a7410a85cd1afe1c7c36d87cd08723a542208e99000a3a5c1d585ff0aca169c74684010de100162b6856b09722f0a001ce9d000600146c8859f00a73dcc74340518ada159c20283de800b000c22e81c10b420014029840708423a52002c45d0382168400184bd1d3e16147488093195200d400287330db61c7c0b980df057e39ba002c0031d22024c6548035013638142e6845d0382168425e81b1010a003c74f85850ada08dc19786ef0e4a1b9437e843908823a5474c8407078a127425c84bf1d2e345c06c82d30e3203f2001c45d1d3e16142b7856d0ad2000c02d8d91036202f402e8e8700863a7401480051a2e00dc14a80511bb616a40e5871f0e4a1b6c37287cd01860cfe1d485cb0ac9014622e8e9f000615bc2b6805b1b2202f402e8e87008600a414a8f7900a1030e0618e90852b17fc3008e9701d239ba0e4c683095a187a028c05b1b22001468b803708ba3a7c00180bd036216140e6871f0db61f3439987250dca15bc2b6805d1d0e010c0148e9d0ace2f240288e050b9a09440e48e910752022c2b282350b4e09c474681f508060f841e284931ed507262c2856d0ad2030e19f841c80a3016c6c880051a2e00dc22e8e9f000602f40d88585039a1c8436f87451d3a3e042b78569052a08fa002c0030ade15b422e8e9f00b6364405e805d1d0e010c01480d51d3a06c42c2856901c239bc30081c9000a1c7c39086db0dbe1d2c3a2829f065e01440618e0504860a5613882951c65030e02d8d910362117474f80030ade15b405e805d1d0e010c01480e11cde180406a85851d3a001438f86db01c63a5c06187cd093a0eac2e685650b4e3a3420183c480a315bc2b4825100a100165e28bc901be001465441c980b63de46c840df836200d413481ce81870eac38f87250db61b943cd87eb0916187c7c384db0cfe1a0c73f8e99097e05e429b40bd8ade15b416982bf1a2e39bc01f80e10051017622e8e9f0ada15a405e871f0db61e6c02e803d007e32a468b8429087a12bc7488e991ed2107202ec0bd0e4e1ba43be805b1b2200ec1d2800308ba3a7c2c2856f0ada159c014805d1a2e12bc1dd83e507e60fa474a8e8d07be031422b8ca908523a4202ec0d50e4e1ba43be871f0db6) (ReplayFast.packedGroup 6 0xf1c20d84989f270f7c26881208e231c44383812a900f1a3438ac715100d396e23480cd019e020405a8e5a9efb11a42fa4e5b96e611ac5b74df5816a03422fbce5b01aa17dc12885e7047a37d25e3cbc7197a2dec52b835116ca2a7c36581a905263df25e3c469178e1b3c65e8b7b0ff711b43fd4bc7997a2dec5b28b7d14ae0d445e342ef85460bba5e3c50f178e3e461498a9e9f1f017c0f84f8b8d86143c2ef898b9316154a65ec4810dae32f27c4c1ad0a5a156a2fdc1ad0bf53e1e0d7847a8ff71fec5b94f81828a13ba7becf710e771dcc201855484df0d440d185111ed62d92136c1a90d960e7c3b7873b04da09bc22084391ed53dde0d486cb073e1dcc20184710aa93dd605982889ee714b46024f718d960e7a7b6c4bd02c52f360598bcc9ed71b2c1cf8f5f886a154a79ec6a10aa53b2e09b81629c9b12f42a94ce5835e156223ec47d197b06bc2fd47098e121dca602c1ad0ab12f362f682889793376c602498b8d1a203e3ea87c0901b1dcc2018bc290171ce438d4809828a2de2400c6eb0f7d11962f584648fff165476547fb8bd617e23fcc04103a11fce5e68c1b04ae30223f5cc9b1cd2095c6fc47e788fe17d2143c5ed050d1f96383812e8f5706ec5e447238e4607c239ec6410f55057e0d1815e8b1f097c39e45518d8e15420e4c58f03911f262cb8f8688bb0e1422e472b8a7a32f237ec42f0df919d6019872a877b19d41de47bd84ce1fea3ddc30b1315199e1c28666895314f425443a7874e3d7a1d0c0371ed90cfe0d8833e84f30e141d04235871609e20dac1b50469154e29d855287a70e9c1e943d7874e0f5a171c38905c507860d981e083bf06cc0ef427b871609ea16fc38905bd09f61c5827c839b06c40e641cf8362073a150c1b705410a7e0db829e8eef0e1479e439d870a0e721cdc38507350e661c2839889130eac24443d5874e0f52243c3ab090d12361d5848c89bf14f426f44e38a7a138a229c54108a51c2e3bb870a8eeb1ddc3ba47698eee1da23b0c7770ec1063e3e4818e8f4f1f243d347138f921c4a3ccc7c90f311dae3e487ba8e131f24384400b8ed6002a394c76b0e511bde3b586f68ea71dac3a946e78f7a1b9a3d0c7bd0f411e5e3f387968f1b1f9c3c6473f8fce1cfa3d2c7f30f491d5e3f987568f5b1fcc3d6478b8fe61e2a3eac8010ffd1ed640087b48f1f20043c7476590021d923aac8010ea91cee400873a8f9f202c3e746eb90161baa3d9c80b0f651ea640587a88f23202c3c8476390161d8a3acc80b0eb104f63f2813c8fa71f943f5471d8ff21c7236cc7f90db11e6e3fc879a8d4f203c35347d1901a1a9a3e7c8090d4d15963e885648f9b1f3c2b2471d8f9a159238dc7d50ac91c5e3e98564831f1c6c0c7470b8e3a063a375c717031d04f6385813c80171bac00546e78dce002a371c6e300151b7636e800a8db31b6400540858362163c04244bf809a12fc1e4433b870e0cea272c53d09c9138629e84e0899b14fc26644cf8a7e133a228c54108a111562a0845489170eac2454c8f8a7615422a6c53b0a99153e29d854e87c715141f14bc38352393252ec22119c9150e1c68c8e82131514084447b8a8611ea3f1c1bb17851f861c687e28dd306e437444018d961002379c5cf0de5037e2c980de875306b41d4405180c2014219cc3870671024e1d880928f0f0eb43f044938a8a124a3a3c3910e8d18e629386388a93167c3c3428787220a1a0e8c1b903a1074e0dc81d288cf1524233423b837a08ea11fc1bd047d08f60de823c878f0eb41e344e98a8a13a21e2c3ad07890f261d683c887870eb41e144198762106220bc3b1082d11862a4846088bf152422f44658a921192178c38f05e10bd61c782f485ef0e3c17b434f871a0d3a1a4c38d06910d1e1c6834683e706ec0f941ef837607ba0fac1bb03e909060de8240855306fc15443e1875e0f8226cc54709b1135e2a384d689ab151c26a42ef871e0bba179c38f05e50ab60df82ac854f06fc15342ab837e0aaa121c1bd04850f7e1d783de87b70ebc1ed43dd875e0f7220dc3b1083510761d8841c89370ecc24d44d18a8e1342269c54709a515662a1855889e3151427844ed8a8a13b2275c54509d513be2a284ee8aaf150c2ab455b8a86156a05cc3af01711d2e0de874a8b03160452e4f698a8e3daa074c1bf01d13d8e1c78f709ea304ac7a4c7c30e0f1fcc3834eed80720eea3d8c7c90f611d763f9875c9dbf018c0ce4edd8bda17ca765c61d07761bc43f643e3829a042205cc06b0b6a0f8a05bc0b9016e00a21ddc3a507753a5600a856d000d397e2ba801d03e1393629d86cb0aa13816365850d01e2261425e8cd89bb7376c25384a31a45376e69f84af1dc1369633b85270d39343e1c880b30e8d33960dc80411786159c0034cd983420d5c09b81608f571b1c29f8cbd090a1ecc3da880b10021efc3d58551030e1332668c1a319971f2c0b087158eee1c525e3c1a9178d32f609d8673090a1382647c6790691155629d8554991317a42f3858294b31f0c3f8c7f30fe1261629d81a30a1a1542185c30b14b2261c183898494b30c7c1868a5886170c84185831d1381270e213843f19a91b7e2cf86de9317270c4c54c4b87660eb42634c059c9a343c2528e5e97931b3c1de89b90b052f1e29d86cb0aa210d41cf4b8192720d5c48d4a5d8aea))) (q (ReplayFast.packedGroup 6 0x3d742ae4235846a0732358c6bb0d6217ca7f9cff309113fd601882bf067d1e167b0878481fb1c7c39386d90dda027c07e4ff38f421c9a7f8c043078d3fbe23c80d09fdb2b441828ab29e8305dc7a04feb812208ea1ebc3f10b4e015c1eb455d87d2169c2ae4fe980821674003446588f211927f3c36b0ccd3f961c386710f9d3f8e3ac876c9fc31b4c2f94fdf8ce21a32672c6d719c92f1e0568bc69fbb10fc6914fdb8d561adc2f94fd988061dac2a9818509c52c4e27c866f0d86068c33d837716253f5e03b81cb839607325a8c6c316a13f5605780b100511b5629586d518093c2627b841108da3c222fbc379046617da7e9c51302c53f4608986410999308e1088d78900f0d944034bf997f2308c6c9820d1c69308e10d82151ad92fe66098c23041e2fe23b0c5551f9a1d843e540dd812206f406e4fcf834604e427d8f6d9eda323a7cfc30d1f3d3f3618681110c860b8a64dcc9b04d2098c6bc4c9b9936097463f4c919f9a324412e8c749f9b09a41318d6c9f9332b412d8d949f873704734825b19cd1d2e3a581bd09e2025c0a482410af200a27a5cf4b1f8609a412e8c989f87399412d8ce09f6f084c7314fb1823e13624c5c66f13153ebe0d3812e9f4f190432b4aad8222044c5564f9f82223e227cec43b0dfa3b4c21f8f1a9e2f3c5c67084291dd12896287851109ee28927c8c4070086020a7c4c6c70ff7069c3fd4f77801a005c0544f71834a0dac362831107393dae1c68143033939f6290855a9caf050c1a64e319afa3f22717cd6f1926093c6f84d8f84660d54339813b1ee20cec3b2876e96fb08fc04a8091019d2dee1bd8fae96f306a47b847e182861f825bbc6090c69140609c85010db5200629d8113100215525b9c05503c12dbe337868c8f8b1e5c3e24b6585360ce25abc11f09ad2d466478b13901e1a2a4c5c6c3131502de05b828a89d70ecc1d884ea8f2b3edc3ca4a9f8d561ab454f4807826e19c440381628f9b3d743e64a9f83c60a2c0cd82f494af3d743bd4a1380da0764116403f9efa00fa2abc1ad0aad23ce3628fa704f11d064078c8e84db12e40b1403f84da00fc3a081ab11e62d947c88a57153e0a3c58980b30e8e03440f1822304421c0473e82591b1d26fe0d48f6a8fcb03840824741807e1f944798b65153e0a3c3a08b1291e700fc72b48f183a2074c0078f828fcb284c01f826d16fa2a7c1bc85df1d711e063da87c0873f0e7c0b187130ee51d062f684ad8d9e17e211acfb10775060e3688f88807f23cc478848108fe11e45bd8b6f16e600fc5b286cb03522a7c14782931626295c1c880b30e8e07940f18b51046a284c0d58183014a029c2db8b771f3e08e63d487bf0aa9060e11a8a13035600fc5b28a9f051e2c4c05987470526295c0f18b5109022dec0d486cb0306032c4df87010aa604443f287c2846b00fc5b28a9f051e2c4c05987470526295c0f1848116f606a4365851106da3f0c2a9403f89022dec5b281a909022dec1368b650d9611e447988f1153e3f345098f7706de0d545be8b5702861f8433c87810ac208d411c80b30e8e12b452b803f014e1d045a8832701d20c0c2788e3108ba3e74717474183d60a8c014403f835605f4065803f01c2017c01444ad84da2d9411a80b30e8e11e454f848116f63f345098f7706de2df41aa8b5702861e042b086790fc21b2c0f180e909e22de427b870108b908d61368a9f09022dec7e68a131eee0dbc5be835516ae050c3c082310d9e1b2c23c8b731626179405682350e8212b420185529eef11fc5b784811eee2dea7e6c51106da3daa7b9c6d11ee5050609f8141062d3f2e09f81410051060e13684f309ee060a7e4c2ed05513f163da87929f5f050c3c044ad84da143c27b8b7d095a2de272dc5551e9204c272cc2331be137d62088bc78bca114a404c04b1ead060e404818296eb04dc1ab81628cf7144c36185528bef04dc338833a84df13c4074834a84db2f1c13781ab04da11a472d817b0bee09b4234826f03562f1c238846d1be909b613781ab1f8a2dd413685f78aae2dea136cb651f8a09bc1a88a9f0cf62df41bd86cf16ae0354589828f046617dc136467b953e2d940d486cb16ea3f1413781ab06a219fc7c5850f0bbe0dfc334866f1cb2154c0a18b79051e1f042778b130f1e103c33d809d088d2dd65b28fc504de06ac5e3835109e605ec33d80cd019e2c4c040807f015e02d44df81a516ea2dec7b5828f153d2dd65b98b6f0a4214ac5bc841916ea0f147d74fc5978e0d44240847f16f62dbc5b28f77153e0a3c58980b30e8e078c7e28b6509022dec7e3c1a90d9615527e2cb650d960d447e1c7cb0eea1c043bb4fc18d8a3efe1cf868d1f7b1f543b7478d8f1a1f127ddc6ab1db93ee6355870103c60bd40cd87469f6f1eb426747e580da1f927cec4dd16f11fee2aa8f49025d09be1378cbd16f509be1c1826f08d21b3c3fd426f9426068c54f8bc706a22d94365851104de154c14787cb16261dd405987471f3a1dda2f7c285051617bc1204fb5826e058c7d9c4b90f82153a7d8c7290efd3ebe1da84111d993eb63398fab8822138a7d4c39d1f4f1c240974fa5815a11527d1c67d09e137d65b78b73010237d27d0c4f109de123c29c4f9f879a191c08a84ce9f3b078c3804f9b80220aa27ccc56b05513e5e64485f89f2b0334067807f015e) (q (ReplayFast.packedGroup 6 0x1b3c061404d865e0902004c67709d100160248043009e01340158011001e00342cd83bf0782001400484a7189200340078011005600242538ce3001a003c008802b0012129c6de800d001e00440158009010a129c79b4085801a003c008802b0012129c79a82150b0a09a46bf871f03aa129c2b480850836112c07d901b0be902162178f188013350c5f6856b0ad216142b38c65010e00242b4858519ea0214698409f828a13c2042c41b042a09a46bf871f03aa112c07d8d290872115c69c40099a9633dc69a85ff042a021420e841b0e3e1c9c26d844b03aa1e6c37a80fb1a560f8422b84cb1a7612341fc800900e9021e2178d44810b085406c8ff51a2500162b585690b0a159c0158011001e00341d584831e5a0014043809f18d2314463581b10bfe021438f87251eca07543cd87d30f92317405580fd18c6172c38e85a718c20f8426580df18b2048c62a86f31ed20cbc15641238ad6004419e8f69055903f620e841b09b6112c24380fb09960f8463040ab84ba315a042c2150ad616140428ff51afe317462c82510156315204fc09f1a89037e10a85ff01b63fcc7fa40d99afe09941278d1d1a0e02ae19e82aa813f15ac2b485850ace027c67a8439042a09a46bf871f03aa02ac69e842f1a6e106c22b844b01f634b2055c21504d235fc3908f5d015610bc2e084831a4e0f847b482a8815717fc10a82691afe1c7c3cd81d5083a106c26d844b0916121c00484cb07c24064694409f8ad2161404f871f0156085480240ab887233cc676842f19e2107420d845709b6112c677900d0b4e0fc402b879d0f060f5204fc5691a221e6c806842f09b6107469840878ad615a41d58bef17be2fc45e585ff010e037c38f87251eca1e6c3e987c917d2027c5f2900d09b610742178bea813f0aac197833d046e2f8a043c1b10ad6161415f82cf05922f945f48be705520aac172832f067a2f845f185a90b9a202c11b40058ad216142b3802b0022003c0068c01010e2fec2ff80d9075606c4169809f17b602ac244848b0996136c1f0841d17a62f542d385cb09ba15945ec87d31ece187c7b7867f000902ae16981b10f463d843cd87290fd20cfc1d0861f0c3a16e42ed8564813f311c16985ff01b2037c38f87270e4a1e6c37687d309163dbc30f81c909b6054433f85371885021e2ff80d90ad615a42c281b301fa021c1698215039a1c7c39387250f361bb43e9848b1ede187c26d815102b619fc20e85371e5e10bc78a40878bfe03642b485850ace0eac6dd80ab036e0b0404386ed0f423dbc4738057013e1b9a055c4390ad23614055879d0f0610bc6c1841b08ae112c6c080fb8b4e0fc402b83d48157122c26d841d085e360a043c0870df61e6c60840878fda17fc30e86530caa36ec30f868102b203641d58f6f01f6055c0a98123180e3d846c38751036e0a7414f80870b7217642b24087865e1b0439780870b5201540ef856504e217341218d66810f1d2439b82e30eb61d7c3ac87650e7e1db419d839d0b9a095c0438565036a1b8c2d280ab052e09ea07ec5850ace03f437081f7043a08241d38d9516e6356a1d3c5ff01b215ac2b485850ace05647cc82ab041208741d3873882b30b447c281590fda1bb47b747398e721cdc3d084890916132c26d83e1083a1e7a39ccb6905ca2fe21d3c3f100ae10bc39c841d0836136c225848b0f0a0e9a39ccd8d05ca3552370c5670b0a03f42ff80d90ad615a437082d105960aa415587390f461f7c244848b0996136c1f0841d0f3e17062d383f10b811e7e6d5842f1b4d1ce619782d90e721cc43cf8b6905ca36546c58237067a357a5b4c32f1ab608dc6a9833d1a9908de2e68257046d239e24484cb07c236a2370c58501fa03642b483ab18221e8c3708f6f01f62da403788e7013e002a608c5ff01b2301e24584db083a36ec2178dac81fb03641d581b105a6085407e41b38bfe03641d58c11036631f410a81cd0e3e1c9c392879b0dda1f4c2458f6f0c3e136c0a8867f0a0e301a5b9c2e503e51e7e2d48b7283670b4c16882cb05520aac6408c7718ea0b64172833d18da31bc0d985a9041201542e6879e9823304416082d318e53046608821b042a31c2608c5ff19c231f46509017039a4034393872509b61bb43e98f6f0c3e07240a8867f180f14dc66e4c0199c6300479b40fd81fa0732600c56b0b0a00ac0088f251802301c6008269152d301e13482bd059a30746158c270556301c197833d03fe40546084c27858e0aa41728c269e4b10e46de8269085e3c9456b83f11e32406e8098f02a0330fc41d340fd8e4e1bb407d8b6900de03f2796cd431e6a03642c2802b0bfe3ccc6dc8cdf036209a416990170742122c393872509b61bb43e98f6f0c3e07240a8867f0a6e3cb280bc2d303621e8c3cd87290fd20e842ef861ea02b17346bf8195046d026604c809b06993ec63278fb0a02715a42b3845707be005c20d5011803e02a2807c1f7064940268048656873f06841cf500d81b6180c245500b86b22a42804c7750fed1c6e14f87530e353e1625385ff1f09401e251861ca00b09a46bf500380ea1f642e04d8f851e363a800c1750151184601983bb0c2201d2198c3310e2d3ffe186831f15493ff60bc81009ff7044c7d38ff98fb604aa7ebc03b1ff2073203bc05700ed084601b812504223f5a7fcc7211fef) (ReplayFast.packedGroup 6 0x126e07584c88233046424d4e4d87961d7a267c113099d38c60c5815e9c170cb45fc4df5832e0bda36ec1110eb505ce03a81730db937060d183611d9536ae1b38c2e9b4714446d14da78d96368e7af86389b2b1c2439244cf879a19042674761834e1d82551ca8d06a62a8a6c6ca8d06d227aa6c5c369185d0a1639982849b0f03bc0b24097812e06723ecc0570fb23dea6c2c6bb0d721adc17b8d83868a067232dc643061a196a6c0c5150d2134b63628d2c9aff1b2c3fd4487834a03bc1b484870259039e073819c9ad70c441828a8c9ad31d7c5654d6386d2309a6afc3510d35356e363812f0fb6195a6aac11f05e9073601d81cc9a9b3ba41f48f009993339c66183e91991352e30a865c830f389c60783f71c290616315865e82cf3934357416582ca06140b341318d8e202a096c131030e04b269ec18b02c134ee2898675097a059a18bc147062d34e63808002840308641008d589a6b3d640ef4caf8d9234b2640ccaf04c63a8a606c7331819315662a8c809a5b06947d44c699a3a1f4c1f48c6904c631e2695c0c51e95349e4c480ef13c5347663d82631b55344e11287f89a23121411c4d0789963d2a67bc14f069d2ff603581f097e72fcc1028bfc98bb019c62e4c6f9b76092c6b34c4998de31241258d6907e2358a640cd6b04923202637cbff17eb092c5fa4c5584c6092c6374c4d8d92069462a4c3d9b66092c6b24c1d8d6a1ab460e4c399e323cdc2138eea9863186407b8d46850b311461c8c30812f066404b828498671ea46194c35987a31341f48c3499e7069c32181110d8e15543e18cf18e0e1d743f8875b02560b0432b4cef81ee186416b4cdd8d5a1adc3324cb98d82185c32b4cb3801e005c0414ca19b7208146ab4c75835231d264dc1a518eb11bc6114c73867a0bda638c6c718db069c2aa4c6b88da310a634cdc11b560fa46d14c6382221fea630c00d18ad317617481f298b3116c03583de98af023c0b680a8989337046248bfe98ab3f347f1839c8f1b0c1c4c945ef8f1a155204bc341012e17ba628ca2f00e62b12624c3f11b55310e0d28c2298830c7c1908a2e987705e40814c379ea21552619c3cd099d30be0d48c22985b2a4418f89909857066c0654c27978610d431c4c238d961cec31c47d98fb201d260ec5290d31304654b8af10c2e2bba603c4111e353006548861b15912fc635686b70cbd090e121855497db2a4418c899497d703dc4fa4be9956a2f9e321865a97cb053c2784a5994b215525f1ca7706d62a2a5f0cb0906ea2caa22cc45915872f841b5835315852f8655b835f15a52f7e568803f0622268a5ecccb3084e32c25eac0b303560342418c429197100662b585690ace1ad441882e5055200640a381f505020d325e9c1910332032a5bac34d1cae052c05444599542402c54740998d6a116404c841a96e706ac0be4b6988b2024a5abc06107bd295e52b826104be320252bcc7704c636724c5ca6d06f22782490c1ab0195239e00b823e90631ad41a4834b050220be04b823e901b203413082471c39203675c824b1c15202e0d38e5a9003069c40047ed89f2262a163c58b1fad084616382108fc7019c71847d399363f0a3e6c1a31fa51abe27d86ae8b7316342dc45cb8b16172a042c38d01091f260568df48eef04ec7d645518a7615420f4c11b03d1014e01880528cf706b473e4675834619ea1d2c3a50ce918e6365877688cb02d423245458a8a18e23d0c92508d624823cfc259048a382a3cec79d051e0a44432479d90da0a34444479b837e06f43c4c37f0f0b0e0c0a1834e8f07004c00a8c888ef72fe4105821917f91d962f7823a8ebf193c5ab47498a4a1d223adc64305c10a26048808d05111d462a987c508a91d26247873f828a13b239cc07306123eba39bc6b70d6a1834644472f80d20f72393c5ad07bd151e35d86b70a8e047426b83f980ca06720f4c1e905e9087610b821d18450fd61fa8d11056e33d21fac2cd0572361a1f7c1ab016206721f6c3f907da0fd41f883ee87db0fe43938c2f07da30ca1fcc72f07ea0fe41f7472f8e4e30b21fcc3f507f23b121f7c3ef1db50fd61fa872e83bf16a40ef472f87ee0fac77d43ef87f20fbc76447278e4e31041f48c368e4f0fcc1f38c3a8e4b069409546fb905e20c42c146f78dee1bec5ae80ef13991bee07c80f113751bde4bd8a1101ee2862379c5f904561bb62f481f488bb1b2c22e46e181220902366c6ad0d6a1a6222bc6cd0cbd0ffe1ff83fb0b4e115a357c1390ca51a060d181608ca7068c0b1461f83422dd22ecc6c71f4d08e636381a704723f422e5c3e91dd917263638fce809b034c0db871d053e172402645c180320aa22dcc2150399169611187e2846b00ec11a44cb812208fa246c6f70f11122e18884898256121e384839c88af1f342df444b82f2038407f440794ae0eea13dc27b0ef50f8635786b90be5014e2c6805287ab190c3e743c18b9e1c721dfc1a90d96203413c43ab87d20eea1d3c6970c6d0e8602f8082867f1374806427b9eba16f2121ca590cb5072e08981a70d8607267a88c8e836b072c03b41b3880e3fc20adc5730551056630482aa82af1674372415385ee0ca2091cfbd0d1503f63bd8f5d1ef503ee361869081bf19f40a7834c81b31b143378fbe8187143c32b8a59191d02ae0dd81b90451021e3698664810b)))) (q (q (ReplayFast.packedGroup 6 0xa3c4c343158d861f043ea86910c363efc4d7430b88fe11a400c85ed0d6a0c2c3428a4105260a3459381a70d86177c039867f17c22c2407d87ed062a19d430d8b250f5e280459081130e922c8a520ca41149629361478a689483069c36185550f961dd4520828f14a6177c1ba80fb0c363efc5314a4194863dc45204795879a191c3ca4a4781421d02185c47f08d200642f585ed061629165228293051a2ca2522ca4d051e29aa185c6850bc60c2c2dd85df1e650c2e34286c1148e0c2c18f8a451485291e52380028dff1bfc18c831f14a51bfe37f828f14d2294c1ba8a658c2e2d42523c6850d820be419586ff051e29165308a69015a069c287875107960f343af8a648dff290c5238a4b06de326a342c68505260a3458e4685948a0a3c52f454788fe17ac2f685690ace151c342859f1a260a12342cf4b09960314277cc490963091412e8e20827f2b5c54980f71b2a3dc200cccbd003217d204cc36b184d00663f380190bd617b42f18469027e02644c78999132a268c4d08997015a1b140d4850f0aa61d444c887c30f960f2c1e6836b0f4a1dd44ce86391f7e0bec4cd8993076a186c258826f89063ec204cc6ad0d6e1a1433284690d6a178c17c83230dfe02645438ae3159e2a74558838b015a15040d28f7102221dc43b9876d0dd61e943cc81330f922f1c22a8afb081e0f3427884ef15ea120c24784f315da0ed430d84b0813311a433f85690d6a1b0c0d385550f7e1f2c3c88775180230bc7b8835106e22f8c22c8a9513d21f2404c814304de2a6a600c6c3034e15543df87910bc62b1c53e8a91015a11547de8fbf15911bfe56d900b15891a162348ad115fe3d7c01f413f8bda04fc341cff5132904fe2f6801902b21ab435b813f0cc919b67af8a2882b328f45688291151104fe2f687e7153211a42f5856705f20cb4192866d00e62d5c09f859f0b3a0744006804103e21c9c61a86ff0d061a146138fbf180104fe36182f900e611a43fd810b101617b42b386bb0d721ab435b865f0c562fac0d58c031f1e030417b819d1ed604fc0ac4c0397f6083c6224b57950e0a445674a999ff228c22a3cb5707b60f7c00680651532151a5f6c20f03f2300a54ccc5701951ebe36187fa8e37140c2878afa8cdb178c5138a330e3602b47df866c8d071a0c38d80730dfd1c6e2878a3a8cdb28ec5148a350d86069c7de8750803332f400c44e188d626620eec66d03ba1c6a00cc0190be90f46802847108d62b8a00cc01901872fb418f83131321006600185e30b0a17b42f584e103ee11a43f3900d0032030c328856706521ebc54c859b0b3e090c79a875f1e060fc41e84a998bd617b43f38469201a178c2c284e103ee006406187af0ca20ca42b38a990ebe31645ab90130456167461c4a9987b61ccc1e847af933226844c885cd86d631d21e8c7af1afe3d7c0898a98848731645ab822a81871b044ca8ac714fa221c4458297159e090c0568743034e155428782d90ea23d6406187bf0f820f441e786a50c7a139c3ea81e10e3a1a1c2e6827c8033185c00c8c2d000500663f385ed08d240342f580189b0b0dc44fc42438d8226545638a7d159e090c552401985f2185c328867f0ad21ad41948a911d92264454a8c9b06a20dc422c89e90032050c0d58e57069608fc04a82e71b094036562899715b6402e7af8a92a00b2b6c2368ad48f5f2b8c3d78af48487069c28780ad1f3e190c3a883f104853fe6562829114fd356630b8615152d138665e84e09a9703ac265817c89c317ac2f684e11fea34746a58a3b05222a1a68ecd59052234727fac97f0522263a6a5cc4118860dac628ca77052228a2270c5eb0d8228bc4ca8acf158e0c840d387e718a22b1402e85bb08de2b2c2aa8f9f1f12090c3e187bf154a062c352878b0fe21ecc1fe8d4b07962b247d88483091e2b3427c84e09fe72a542378a929fc728cc2378a3095d32aac3af8ae8841b08346dc4b518d82143c0d38b510d4a030a7ebc48f1f613f4e36080fa9ab328ec2368a3281f7143c0d380fa9a3b2a042368a868407086c101820d1ab11f4e2fa85ed0ad2159c036822b18b2312426587d307e234727b0c245181d360636086151b013d36050837901e23d8262acf4d18a93f0e28a83b5089130763168c1c8a93183c32f413181ee069c36383191e36186409887c30f7e1fc43c8854908a93efe35686b703093ef60d386c30aaa1f0c3d280f70a16186c40583eb096d3d7e36581a50a1e3d7c7b84fad8d5a1adc69d8a889f03149c7c04fa98f3210ac5e34f999ff2195a7c2c0a101de3d827b7cf9f07e22f9a7b3c0a10a2238c27b2cb1905362c6a7b0c5df0a363cde0b287150d213cb67d981648e8303bc3a04f258d8e0dd42ef86170a1e1a422a4c06d07d60fc432e854905f208ba78dc6c70aa93c067a8854e9c6303bc18c86c71c6230da340c11f05ed04c623781308ceb03bc1bb86750a261f0c3e08707097204a40c586809a77189c32f474186ee34ea07dc74101f52fae77d8beb13d13bee07780f1152d3bb608887070fe204bc10d8be699a333442a944bd897a323a76dccf5048a3412246c05707ae123403a4ecb8d121a9432b4ec9953a185c5804ec5865a000a3cac79508a93a8e0888d7e8f5f0f34267805d0f5e06243cb845480bb044c267805d025d39f62898371184d396e1da84111da1) (q (ReplayFast.packedGroup 6 0x2ae40a784f1090612d4259860f08521a6c1a88164852f17ac2c286b50d5a2b145638297159e1d0c0d385ff159218b434c84f30a462b9c2a745ff834e222c44386b50bc614241da854f0f861efc3d287910f923e945e38acd079e103c2098f810e3a27bc07884b30bfe12da533c5690d722a1c53f8a7d1502069c36585550f861eb47d684cf14ee0c7c5358a8519e60d4c1b48a7914f6279c08f8b7b035605667b58095812a08fa098ccbd0bd604c40ac828d051e29842f687e70d0a00142a3846f034e0a3414786b50d5a2c54531862d0d3213cc291854f04de299a58ac46f034e0a341478509076a153c3df87c10f2212e43c787c9178e299c2078f8113c203c4050844904c20592573c26f1599290e3c887c88feb2b3c5638acd034e168678d826f8f8a1f220acc0050d5a1adc69d85ed02b231047624131997a17b43f3800502621a142a381a70bd61ad435685e30d6e17d4234826f0c4e1a6c34c866106a213cc17c8c270a9e290c58f87c30f7e01cc38387911f5e04b40c68453081e10447df8b251f021bda137c5ed0fce001409885f508d2151c0d386b50d5a291478d87c1097209bc316869b0d320d44291852f14d62c9450083c581421aba137ca450d0a151c2b486f3161a0ed42cf8ee91dce09842dd8a6b148504c62f585ed14fe289c53e8073063632f454086b50d5a2a1c3e986cb1936202c1a8869b14ee18b407b8a82800b1f9c00c85eb0bda1ab435b8a4f0bea11a4240826f0fea0a3c5dc81a702622d9c7df8ba9000a142407b859d0cc20be41918f0102222e0a002cb99034e2ea428483b501ee153c3e187a5096e12cc30785a1000a0f12098c5ed0032293c2fa84810bd61f9c234826f0fea0a3c5dc81a7174202b45cc85e317763c6c3e187bf0f5a1e4426787c91f4a2ebc5da83cb16ce0c64679813117063f5c5d447f58bda17ac5958b35167e2d2c58a831106ce326a137c5e315162b7c5738ad31602069436585550f861efc3d287911f4a0f2c1e68af917563efc5508af1062203dc28483b50fea09bc2594bab95be2b9c2f18b01034a1b2c2aa87bf0f223e941e68af907961f0c3f88b0317560c7c1f8875f17d12eae5808adf15ce11ac5818f9f0ebe2ad25c6cb2b167e2d2c58a836718d5293e5c68a4f051e0a345364a4f96560a4c5274b8d951628fc1488ad296bf11c42368bbc961b341c2584a9b960211bc5734a4d9e463b641f48ef894972b8c5608afb14931ddc7e287c893672a543e48a9a930308cc14d84111c011fd65788b0115422ad43d8c5090f611a3e12e868e896312c463747d3950211bc543473982221ce23d8c0f7034e1e560888f00803332f400c4115822a1e5238ac68b0e2a05823d3cb290c2a2c82379cb2105262922348c61b007d1a3e70e82451b651a2659e846b166519ae335828f08da272a335c46d13591526236847113b102c606686f30162003400b81ab0151151e2a3828d1499151e59382931495006600c85f4891f11b42388b8e87ff123c5d6431588da1d4207dc37501f62ca459e8b330622326a068c36f063e199a058c0d101621bca0c2c7f10faa260207dc6171fa5006600c85ed08d203ec18586c3030a0c5414789bb0bbe143c1ba854d0f821f541ff8fbf13990c5636189a9134e0dbc0d485df0a1e0c542a9430b93660a3c4e9418581f611a400c86c3030a0a3c4ea850f0a9a1f043ea8f251375061607d8469003217b440789a681f70c2c23f8469003217b42a380fb030a0a3c5ca8b630bbe0dd433586a10d1214541da80f70c361524347466b96c619ac344cfbf174919ae28a83b501ee186c1ff8549896e1e9c40241858d5a1adc5938b110d8a0dbc2ef8f710ede1f541ff818516810ffe28a861b0d2103ee32881f70bd616142f186c3034e03ec14785df0a1e154c3e187bf0f821e2c3c8878f0a922d6c46d88df16b22f1c7d284131f7e2d741da8fc304be096c7c5866b07fe0fc477887d28a931b0c0d3850f0aa61f043ea85df0d5a1adc1ba85490d2103ee36185eb0bda1ab435b86890bbe1ec45848b0d06de326c07d82f90c1e19823d8c5df0d861ab435b83750a9203ea344cb1d1ebe2c2a2a3c0190bda2d7c2a38bb7051e2d222a3cb5f00322e341478b6308fe2d7c00c8b8d051e2e542ef85eb173a1b0423486b506ea0c6430b8f85143a06ac2a38689100620143d68799099e1f245d5874917611a2630b83190d82260434487f50cde1ec45d884cf0e922eaa2a3c0190cfe0c0400185471d812e363608b5f003217b4593836f034a0c7c2ef839d0ee21dbc3f887d513022c425afc47f08d200642f586b50bc61b0c0d385df0a1e154c3df87c10f221f54600828f16be2e5c5cf80ad178e1f243a8840f17660f345d6803f091f0dd43488fdf0c362e342478ba696bf11fc00c8c01051e11a436181a70a1e154c3e087d50f1e1efc3c887c30f5a17ac35a8f25185a0a3c2ef8b5b099e2f1c3e48b5f081e2d8461a825f06f23f0c508874916b930d66c08fdf16ba2d4c247c48f17c930b67928b58980311a436181a70a1e154c3e58775003217b46008b2918073dc401f4c0188d21b0c0d3850f0aa61f043ea85ed1e4a2c241b78a6b863e310a534c4110cde29065b78fd91009203e28786c3136a3c94407854c930f02846c349818c2e3b2a185c0190bda0c2c33ac67505260a344d446759302) (ReplayFast.packedGroup 6 0x22a42c1477b913622742c14743860e2f9a01ec03d01051cce312869c8e23069c0788f5113091c367268aca8473044c11c8fa7094e30da379c6070cbd1abe1e187328d43188c32f4287837a06ec143468f9942083c0fc8dea8cbb35147ee8c648cb3197435186588d171a5c180462d89223da22ffc77b042e2fe22a4c7a71655137e379828d051e298a259c291150512a665e8b57147511463478c3c87ff177c35a85e30f7e1f043c887d5178e3e943e4840f079a0ffc5d941558d8605521e2c3590ce2185434542a78a963fe43e9846f05222b1a137c68508de2982136c50f0233185c3638118848706a41b48da282cf32f45a441558a1e1532098c619182104662a680198f861f043f887d50cae1a943a240058bd617b435a86ad000a046400c8131183a18b434d869906a213cc291852f061619ac0aa828f139625ec4e887c9034609b20aac9a912f226c436581a90142059a098ccbd00321f9c08c80050bd617b42b585690d6a1ab435b8675061617d42348131051e272c4e489cd076a1d0c34d869906a20554330832313762704121852706f6105c4e8823d138a0a9c4c04243939a14244bd86f7034602847964155939a15a44ea8b0d0b3e3bac30c89ba826317b408c80050bea11a418580190d6a1ab44d489af0a121d0c2ff869b136a0d446178313134d006608c8005003217b44db828f13ad046600280190bd617b435a86ad134a263c4cc87e70232307431689a10a921a6427985230a5e267c4bb87c90822068c3c987910f6a1efc79e84a88233001400c89a50fce265c2f6898f0bd626640568541071615ac35a85e30d6e266c4ca85f508d212044d083b50a121b2c0d485550ea217fc3e187bf07960f344d187a50f222674268875f09ae2f1c08c84831326042c2078f8109660c1c375897702aa308a002c5eb0d6a1ab400285f508d21204121826f051e04c4316869b0d320d4427985230a5e0f145ce8bb1143a1f240cf826d814204e41368792878b13cc0d3854f0a5e148c27983510f7e1f043c884b908a21f241e28a1688a30d4450d898716c10a5e5c787c9172504c6121826f051e001409885f5090217ac2f685690d6a1ab435b829708a22e941da87430d361a641a884f309be19845b18c3b05f20c8c07b8b7f02221a842938a1d033e1c444c346a1973a105c2998bb106f6104411e8b8b0466340a26fcba50ad22edc586859f1dd618645b14451852e090c13780050bea11a42f585ed0d6a1ab40d387430d361a64279854f0f7e1f043c884b906a20a3c2b48b0d0b3e30ec22883b51dd2348c13186f702f632fa228c4f317362d743e489871746149c50c4297848609bc14780050bea120423487e70bd617b435a86ad17222e3c5ca8509034e153c3a187bf0f821a6c3c884b906a22f1c3e4840f17263e0450a80f101420592137c243000a17d424084690bd617b435a86ad0bc609bc357862d0d361a641a884f30a4614bc14b81a511162cec5a28a0b0822028409c81630e1a12e43c887b30ede114425484df07960f34350848316860e747df8fb10e01222e3658a6b0bfe28345a3888781423f3a14bcb27164a28040d382970a9d1abe1378243000a04c42fa84810bda1ad435686b70e861a6c34c86af06a213cc0d2888716820ed4445866116220be419180f71632044439287030e0a1c1c3ac84b90ee2261c1ce8a0b0d460dec7b282e091172d042b48b49161a167c77586191621221e00286b50d5a17b42fa82430e861a64279869b06a211a45358c2f0bfe1e56188803e8e8715a42ce8b0c8d5f17b409885f504de2c841da8481164e14240d3824308d21ab435b86af0cc22c2417c832301ee1e5458b46af964215a45948b0d0b3e3bac30c8b0884df090c00285f5090211a43f385ed0d6a1ab458e8b31034a1b2c137862d0d361a641a884f30a4614bc2a98b2f14060a5e3e080a109721aba137c7e7000a17d42f6848116622c7412184690ad21ad43568b2d0a1217fc5998b0d14d616746af4243800a04c42fa848108d207dc3f385eb0bda1ad43568a67052e090c316869b0d320d4427985230a5e09bc5718a6b0bfe2b92137c351034a09bc57d89f90f9204e43c98a9d097203bc0b0426f834a1b2c53585530bfe1efc5218afc848717ac2fa846904de069435a86ad04862b8c57086cb0a120ed42aa85ff0f862b943d28a6b06a21a6c54a860f01ee12da121c6ad0d6e34ec2fa84690bd609bc3a18aed076a159c57f831f0006221c4458a810b36167412183291d8e1d7c1e68af495032bb435a86ad0d32149c0818c311539222e2b486b50d5a105c57d8a4b08223c5476885330b360dec34d48878ad21ad4279851709fa1b344fc8afb0b363e047748b69088232fa3a1c1a50ad61ad435685e30d6e1b2c2aa87c30f7e1e943c88fa5178e0f2c1e6840f0f921d0c28483b50bfe221c7c0888b06a21a6c5f5860f096d222e5358c9b15ee0c143af8ab2910f046457945ff8d6a1ab435b85fe8e871ad435686b715d63e044fa85110e86189c3308a9705f2358a3a1c3cb034a1b2c2aa87c30fe22bbc574831f1edd17fe31386610d360be41a88c268233135c08c84d084df069435a86ad15b62b5436585ff15ae18b434c84f30a46154c1378ad88bff1b2c0d286b50d5a14242aa87c30f7e1f043d2879109721f245e38ad9081e3e044f88e0501e2))) (q (ReplayFast.packedGroup 6 0x30c09885eb0d8e069c2f680050d6a1ab4340835115d2369434e84f3191e1efc3c887ab14ee2a5423689b28f5729ec1a98abf05e62aea340c053021e030c0988c2709e61b3214ac5e90bce1b1c0d386bb0d6a1ae435b877b1362186407b8ffb052a32243d581bf0d02227a14ac3b3075e3ec445041318bda001453e8889111a2a442f58c89158e1f4456482950a8a04c23e8c6c7034e186407b8ffb15961d1456684f5191e1f0c3df87070fe21ecc095865703161a947d54745892e1512306ca7915522abc179c46d0f91001e2f080070082033214ac5eb158e1254098c46d0fe9043e36381a700a6001435a86ad018604c41948295021e13ec1a88d8d02220bcc312869d09e6323c3e187070eba3bb4095812f1f9a1d6c03681d9057208b451442f38bd2179c4d8874505e513ee53584690bd617b40028d1d07a2020444d822e85e717a42f389b11102322408884891079043e36385eb034e17b435a86ad17d6043c1a88d8d0222190c0958f990e0e183c3e1869d09e6323a14aca91154a17ac679846d158d04c606186c700a617b4002813105e613ec306829513d20d5c547460d86a217a42f386b516c226c4306874586d220fa27dc5e90bd6179c35a86ad184e13cc27d837d0d3a189438d44fb8c721dc43d68c270bd217ac2f384fb0e3731ac3d3460d8d761ad435c86b719121eac0de81bf150513ee35a86b70c4a0a943068483092a12447e88af309f627da179c5ed0d8e030c00281310bd217ac2f386b502062fac087835105e62d843bd8635136218646a342f3852a2a5c4f48e05151d0a561b4835313d9043e5f581a714d618e423487710ee61c1c3ab87f10e2604ac096818b021e01b4066809d02ba279c4f989f513d20a4464d861919de0a5432c41318d6a22244468a9113de179c64480ef02620b0e2888a4282630d441ae8b61156d014e2f680050262179c1618acf0d922c0454e805315162ac2029cb01159e2a747b8876f0faa1dc43f8836b1d920c7c36486b500a62bac7d386a515ea1d143a4871a80a70b645808acf153a3dc43b887f10eae1c1c1b58ec9114e22a464485fd034a0c7c57683010cb203dc6778b5705aa04ac096805306fe043438f832f01a60a82161c6b5159e1b2418f81a5160227e41b8839d0ee61c4c3b88757153a0e0c76480ef05aa0a64161882f15810b0e28d8cd88263030c3e882f3026217b419482c3149e2ad47be8760858717ac57c80050d6a2a341bf8459184e13cc27c8b2f116206e40df857f10f618c41614a8d8bd62be42f381ab0bda001435a8143151a29ac613846909e613e45be8e570f362cbc458c6b511623222546c35106d62f8c1a68a8d05222df451484690ec122c661388b109e61cfa57ccac715222a942368cf28fa30bcc36387d1156a2a8456989fd022212223e8c6c7034e1f4473e89eb13d22a2e3218aea91631c6c61342f38bda0bcc5698a8b168e17d2179c8b10bda00141798af908b22dfe7be8a6a95f3179c0d586b502862ba41a8879b14d6309c23484f309f22df4597834f054a3222179ca9105e62b0c53242f395d20d44532411b85e60bc408d81f0916304c400285e90bce1b1c5bf8aa115a627f44588489022618b457c4b7f8d8e069c3e88e7d107e20f44f48c8915d6190431689f696c30a94417c349105e0d2a3e8c6c715221f444f74b478bd611a423f8baa82632d1c4c08329060204c474f44b389662b225a3c5ed000a030c0988b4716c22a845a8835115d211625b0c6b50bce2d1c0d581310602030c2f48b5706a20dfc0a18b5115a622c453582a508d22df41a74b5795d22b0c7604b4782620c040818beb1a8d2d0e288846d0aa61efc3c887c9178e267c20783338a460cca540c6c301de2a02440c88110fe3222541ca8305ed2cbe1d983b109d22292458c8af1162160a575c31f1ee2185c804450d86d21432399c52f0e6529ee53d835314f92ba62f386b50286395c1a581bd047e0a94574412780da049a3b0c6c70ec12ba60118c888e2b146438a4ae78d82068c3e8417387161e440568fa5178e1bac02b808902e52b6609b835d0db52ace0528ef28393069c07b850b03912a0e0cb834e8d331ad4356852f0c4a1a62098cd5902622a82540c5131485299e08886430f51298e2e984ca8fa30ddc3e84a43833e323c3e187c10e0e12e450ccd3d02551f4628986170033006464747b58f6a1f42388c13309e10a56018829500a514360d38efb0e2214344c2818b1995131e30784c694271b0430a8656940713444d7858290633acc4188ea8939b005401180a8827f2b1456f8aa702222a4c188813e938b0ddc4f7473f892a1cfa4e0ce9d1efe3a1a244c1a5091126c643e887b0b051ea607b86191f311d0e17d8d8a8e5b1ab435b86a117d5191e6b58d8d185d13361d983af11423ec4440448981de0da424442e18c8e044435a86b70e061c1c3ac87a90ee20b842668f710532120c58086210c190cce24a84e883bf190c088831f034a0e143e187bf0f961c1c3ae87f10f9e1dd4095812f05c60b843a1839d01ee03b402a833303be1cb414f440d9f022bf205cc0b908191356444888d0b051346248811d89aa134408e83de935f0ecc1d784d093033ffc7f6489b8dca0332305c1bf0766182c2c147618ec2284c7cf488b902e20642c147d3915622b42c147a7912e22642c14793914e) (q (ReplayFast.packedGroup 6 0x14240d3861901ee3c0440584b7096a06341dc8483091a3ec43a883d9163d0ce62e9823c826b0db4078851702690b86089864106321ea2153c329045907a6634825b1991072630a8f4c82c3092c6b041598b861cd209fcc911f91046e292873e822b04443218cf0813313cc264405380a617a42f380050d5a1adc04c8cbd022a1a843c9411580a61ab435b8665000a014c08d80990fce17b435686b705f20c8c35085e90bd6179c35685e30d6e1e0c3d38161067222044d88f57085a0724501811d0cbe06fc44484bb07ea31d204cc0050bda014c08d86ad0d6e026433287e70bd217ac2f1832302b207a44c789991326265c056813f133a138408a41e98fce0be4191815903d20a9c65e8aad159e2a745588af5034a03dc170812a854f32f457641e98bd217ac09f41598bd2179c153413f8d5a1adc379811c813300142f6805302361ab435b80990cc903b635b81e91ec6047c393860b09b1026617c83230bd61f9c2f3843709121ad435680ed133226444cb899518ea02641a889a50c421a6a076c2f9064617ac3f385e7086e12242a585e90d5a1adc1ea80ed07b62ab432f8621027e1abc6bf8ff301322a6a076c54b0bd60f443658385034e15fc2be853b03ee17ac2f386bb0d72178c611855506a21f0c3df87070f2203b40ac87251afe03ac07b872d00da2a5453b81ab015a3e9437583cb02660fb40be80bf014e2aca0acc3510d6a1ae408581111546191c0d581591cad03b60d38ad514fe224c4478aa7022203b21eac1a70bd62b1c5528a91158a044407b846f07a912262f485eb0bce222c24488810f6226c221bc99b15c22b5c5648aab152e069c23786cb18461d0c088835106a60dac4fa8c37157a2bc40d58b7b0286352a1eac5091e01046e08d85ed09510a9e65e8792823717b43f3811b0d0617a42f380530bda001435686b7054e0f543118660854f1adc00285e70bd617a40d385ed0bc60be415383d51532134421b8113092201cc3fd8faf1afe1a8c3818c33158d12465178a2714661b2c07a44898f4e11bc19cc8951122160a08dc5ed0d06014c35686b70cca046c19241c99142227c644416190f221dc644411b80a617a42f385ed000a1ab435b81610cc2046c30483d482c3014c2f485e70bda001435686b705f205841ea865f0c0e18847b48a4f086e1b0c08981c906710f561ea84d482e716b462c40f588de0f34244855481db14ec2aa8c370ff61efc07680f502e512263e28fa4854f0a9c7f143ed819a1e1c1f64437959628dc1488a84885b02b42378114881b06841b4839c87ab0f542c1879d10ed0f5643c829110d10ce66288a908133142c04c433381de0da409a41dd8a821ddc33987b4826b067c09a839c80a732f40294161896628d209ac7710ee61c1c3898a18821f190c088838b0d82067c3ac86eb0f9e3f343ad813503b9042608886431f31014e2f680050d6a1ab42f18053131e205c40c89a3134226542f58c8903522664087810912ee058429786250d3a0d4423680c3185d0586363853b071626943f3899708de15543df87911f4a0f2c1e6899d09221d247d8899f132619bc1ea41098bd626644ca81a90d8e205c40c8c890d6a04245a189a4821f17ac4cc89a1132a06a44d1898f0d6a266c0878161134a142423685510f7e1e445e387c9081e3e044cf4161932a06a428585510f961dd40618fe71321043e4cd89a10d8e25dc4c287cb0eea2654061899106d218e2084c995018639f2029c5ed000a1ad43568053115622b457f8ad1191204244fd810f02c23df429786250d3a0d4414ac795185d0586568803f1606069c1b583111efa308a087c10913f617ac5728aff15a21b2c0d38a890d6a2bbc0878f7d0aaa1efc3c88bc70f92103c206410f95a21b2c0d38b030a16323c3e587751805042654485eb15ca2bfc56886cb034e22ac4568c890d6a0424581810f0a2211b464787bf0f222f1c3e4840f06662bf2087caff15de1b2c01f83110a19042657f8ad10f2a39f2029c5ed000a1ad43568053021e2b3c54388a7115217ac364831f034a3224571810913f2058429786250d3a0d441bd839d15821dcc3b6876b0ec604c457d84950a8904c6208813b0ce60ce409884e482c32b3c543810913f22bb445388a919122b3c0d2831f0d922a7430c80f71ff62bd43a281610c0e3da45338ab082c317ac5718afb08222bb427e85e7082e2a1c69b8f1d1d2605dc25f8c3b0652335476b8ae90866292a084c8a71152322418f86c902122a72098c48305321cda084c5eb15c606941b480ef073a1dcc3898799021204c4099813915f605762918492826305840ae8437085a2f1a084c1a506d20e743b9871301de2bb424484870a02062c089806d15f61b6c0ae8af5092e13cc04e8bd30211043e0878053000a030c09885e70bd20a54194860d09f61c6c3bd8625136233cc440460d8bd604c436381a70bda0014340871b185e3c6c3e187bf0fe21e443bd860f0c0e195c2a286430c191dee1a886b50d5a1a6a38dc5eb0bda001435684691a3a0f44040889b01611a062f485e70d8e069c3bd89b114ce220214ac053021e030c09885e90bd6179c00286b50d5a0a5429786810c4a1c6c1a8869e8d0314bc366429580a6043c06181310bd617b400282950d02181c2a28b7f06a22ba47be81a71e361efc3c887ab136629da340c053021e) (ReplayFast.packedGroup 6 0x40e2f3805301e20a3c2f6800502050f6e709824b1dd1040e58686f702063d5c1ed83e3801e08fa1edcd45049634121dccdb104b6091466b84cb1c350d363cf8d99048e359208eca1708da287208dcedb19ea132c12d8c64821f3d5c372807f019900662f5805301e20a3c00286b5021e006408e893d12762e845108c890fce03ec08d8bb9176a069c5af85a0852b179c2f68294823b0064002805301e20a3c087811d0356179c2f485ed0d6a0d343f383d903be0ee40ac43d98bce17b4029800507b50ee61bf8143069e0ee430583d902fe202462a43db8dca2c321ecc1750f0e13221dcc6050c610d3600c805301e20a34147810f023a03ec2f585ed0bea11fc1a686ff14bd0d362f380050bda014c1a681df02e3014c0b88158869b06ac35d86b9018a02fc0b786e5045e08ac0ce82e9065105c62f68053000a1ad40bd817106fe31541a78f57001a01fc3c182e19afa08b41528328852b2c3402941c9891e2d8a08ec5e70bd61ab408e8a1d14220dd418c8a64823b285c2408ce508fa147450a8a1b082e177c208846b1e15006602980f1051e001400c893d127632243f38cbd173217ac5d085e90bc61adc5dc86c7034e03d42378baf1e3604743df84970f221f245da4019997a043c2f3805301e20a3c2f680050d6a00641a8836306ea28445a981df1cad006602980f1051e179c2f6800503be07245d2850f0031077e11f800f1eae2c320e4c61507b500665d28b5d034e0c6400c413197162e1c5c28b89034e03d2087ccbd033e05442f385eb00a603c414780050d6a04c40878bb9126624d4360851b191202842ef88071716072424a814f09e215841c1834c83932e7429a8bb1082e301a087c05301e20a3c0cf85eb021e2e8423680a10a2238c45b3410f8d8e14ec00280530bda03c4147818d033e05442f385eb0d6a178c2448513191e1efc3e087d507b2077c14a8c890bfa072454088df0706236c5ad8b5316a202b45b08613021e2d3a0e4c6b503be0a5464485e70632072214ac3b3076224c45f2890a8263014c078828f052a2ee40988ba4852b054429c805301e20a3c0c6851107063af20efc1bd037e24bc67b890883930e0c3808b6116a506361b9837916cd059e360850f191d04d618f848282631b040e4412b863e39f207dc52b19c903c62f6805301e22ca40b380fb022b0d9c01f40fb8bd62cf4236829481e303c42f585ed00a6001435a86ad026a063436481a5063e03ec095839d022a1dcc3b683d50ed61d8c4658b3b119a282c644852f023618945a2869d02620dec58d412b86ce27fc7b98b10822b0c7c0d286c9073a1dc43b687570ec6077c7b98b4116221fc43ab870700a6001407b81150c3233bc0958b190cae09140c586a506762c6c1bd8ae883bf179c2f58053140a282c50381af090233945be851f082e282420889ff01ee33bc08182451a0503ee0c681350bce014c00281df05c20d441b3835507c603ec1dc81ab0a5e2dec265877c87c71ad4356873313fd0b8618f85eb0d6a309c63584f7118228144618b39023632220efc053031a0a4c09a85eb000a0b841b3835503be03ec1dc8b7b037a22d464443b9917222dc64441df8bd60b841a885e30bfa27fc1dc8b0f0a760694364850903be323a1dccb0515d22c1a170c31f184e31ac2848b36831b04d4500818d1ee62c9a0c6c005117a22ec644818d0d322c820c6c1a70bd62c7c2368f1b0f861fc43d287070d8e178c2848b09063203dc08a82e10c3204b458b8659096e086c1fb818d163904d60298005033e111c364831f06da0e743b98713091a04d41ea88cb119a0ee464443d58a5233921dcc36d0bce17ac35a83b909e614145a2849507c60f5209accbd063e1b2409a8b40891b0c7c029836d09071444613444780a6111c65e8b26888f02842f58b1f033e11b42888e31161103ee4208843191103c62f385eb0bda014c00280f1148a2d34594836f088e28340d587e70d12177c07d8b49090233947ca817b1d7103ee2ef85eb01f600fa223cb4d1652069405081670bd62cf4236848281e3179c2f585ed00a600140788447149e2cfc50787e703562cd4235848d169612046728b7d1f2a05ec406448d96560c7c2f5854b1719111e2f3800501e217ac2f680530d5a1b04223848d034a0dbc068876f0faa124465e86b51416232c46685df1912046c5a2850316dd1246029836f0bda32f45a085df1b01123658f8b27140206bc2408ce50bbe19ec5be8417164a104470c824704923acc0bd8cd2888f03c42f68053091a12440d385eb00a6001435a88bb117a2c7c5008c8908da143c2ef811b1e362c943e084110fda1e3c12f8446891b1234248c31f06de143c613448d8a92177c5f08fd281e317b40788cbd033e014c5938b4b06da03443b987130a360ee64c38b1081e317b42f5805301e22cfc595831f06da31aa078c6c7033e17ac02980050d6a0de42898c8f0f821f2c3c787d50eea0f640688b25117622f458f8c8908da177c050844701e20ee420784950e21122628985f709121d9c13187131b8112261bc85f70c663f7a241c741007d03c65958549164203c428c8f3685870c64363837301de0b0a21bc7831ead0fb608582f687b7014c00283011c4609141248dbd0dca338a00cc6170d8e00621ecc5130d8e17241318b6e87ab106c27443b98a2612f43e6418d9646))))) (q (q (q (ReplayFast.packedGroup 6 0x1ae03581ce8b6b3d0c0fa45a1997e331c1f48cde839f16d41ef4195832a073a25dc68f097512b6256895f12ea186447b44ad895a257430b88e8895b185434844878cf20d3a200c31f08011076010841c80f717ac23c84ac80f3188422b400180f6000403c44338622121a109cc171cc60fdc72441ff83fe081e2198213040e353a2adc5b10d7915260fc820b1bb912462488e488a832a4c562836b15bd0dd61ba8b5906de2dc21bac36706ea2e6229ac891112a00a20ffce3503fe35b228ec36b0d8a048c7b8450d8d6a1aa42f943db83520f6a280c6d30bf113ee02b85870436169c1f8900289cb03943f144e18352363a26fc4f50e7911463688450852b1b1c14a44d9861a1b7226bc5e51f49135601885b889a319dc7c044bf8c9e355224cc5b517f9116e2e88b6888730dec3f044339ba607ec6bc44319f6e35da211c45b0e4d07fe0ff8dc88843126421184310872108465d4423897e108c2198ed4897f330c20f8cd28037004c00d8082897b018439344bb9aee398c0ff8dd0896f04bc3848398892f017c24a44479c8235bc0ff8dca849f111c12741ef8b5e07ba241c497090512d6562845d15b512ce517897f063e28f2223c4471ace095c63e424f9c4233841278dba8953069c780449784062fb45f944958b5e07c2249cdf704a23992248ce67095e342a247cc1904262fda246c0112021122660d8bf704a23022241cc1703fb37440fe8d7688ef393c72483eb182d11ae7278c1707e2398a10acd77042a398a228c5290ab5111e1288f4e85030a04066444180ae01546e7443d8b22198a205ce4f1c920fa4731424d849a102a21dcd791bf20944734443798aa014a129cd7304a237ca126cd5d1bf609346bd411d84a63cfc6fd411b823a046a205cdf11c8609446b743ff930226520b8c9810f1a268a08dc17102350ff6009802101510f6e39d840087b338cc73186551ccd0ee61d783ad0815039e35a814701ce0d3a1a6c3b3002a0eb4013833981fe131218bc6c714b21762185c43b1f3a1bf4220843d1da90a563648294860313f40ee42e1845e0ba411542c38352155214bc7d50d0d063635d86b9031a3b7c0fa427d815a09f214ac6c117710a0e7468e9b07d23a1a137c0c50be9090e23487fa81cf1aec35c80e501cd052e0a5831683bf06bc05a8477019d07262f783fc833f0b941154193816a11820c6c0670dd905c60d481a3034e25ea0b4c1931855054e0a9822c82cb1b240d28ffa82bb05747a3803f063e207a0aec8e112720c64413413191c224e430b893c823b06940d081a912f9046e4e9819f143903860708fd50afa0aa2087c6090ddd0236047808d0339025e35d86b905020a0c04b41038d761ae419c80951f1903c667182491c45019603283de81db3d845ff40cd8ba608fa05cc25d1c1d02c60b480a88033014c2f680190cea1f9c2f6801900a602e40588cbd061603342f385eb000a040c14a8f57001a003c03f8783009e1c9c11f86990d5e30341258c46819b014c2f5866b0d8e00140668827104a26a44e589bb12f632241b981a3014214442a987bf0f821e4425c87c90ca605944e8813302ba1bda066c6c7051e269c4bc8313048502c62f685e7000a1f9c05881ab07b20a547ab8809001e01fc11f8bd302e205fa058c5ed00a617ac00c80050bce02c4185866b017217a42f180cd05f21c0407680f1134e203c4db40b1835e12047c38b7d020602c4087828f08d6272a087c46b1359040e4d5828f139103c6363828f139625ec4e489cf034603d2066c0cd051e26b44d389ab06ce31d2066c9bb13ae2b9c4bd40b9936a0a3c4ea40b1821e114200cc0b10032014c078828f000a02e449c893719121a6400c85e700a603c414785ed000a2e9c3f383c3172e0ed40ef83da8173006401f80b10bd6014c078828f0fce2e7c5dd8b97019a03ec05c8bb70d86143c1ff8154819b006401f805301e20a3c5dd837506022e9c30d80f7197a2edc2858ec11a8e30ec79840b18032014c2f68a45020617b400280b1003200fc081805301e20a3c06683d50bd6287c05c8bb7033e0dcc2888fb3130d033600c803f0bce17ac02980f1051e17b40028a1f07062eec0c6819f017203342408a47176d0336087834d1b32132c12d8cb481732e7c2358b968033006405c80cd000a0a5434c8436819b1f9c02980f1003202e47b985eb0bda1ad4066828f051a137c5308547162a297a066c5eb003202e47b9805301e20a3c08e8005078606ac2f385ed0d6a178c35b83d9052a077c7ab880916f60034007807f0e4e106c5e980cb1f0205f40bf819b0d16135c06686c7034e3c6c09887bf04661e446068296819b2e946188b628173046c00c810307aa014c078828f051a17b400280b113c2151c1618a52816311fc2f586ad0102043c066822b016227340dd8c890c5a02e208dc11b08d2006408183d500a603c4147828d0bda07244f0854714a6067c7b341c98bce17b400286b50d5a0a547ab86e5001a003c03f878317a608fc312869b06fa0b841a7411b8032040c1ea85eb00a603c4147828d0bda046c4f08547033e09bc05085111c62294a08dc005021e046a08ec48f173a11ac5ca411b8032040c02980f1051e17b402985e70bd60ee43d083d5023a00140e480ef0236111c07f807f008a0332223c02701c6038464486250e6d105e49a846d124d) (q (ReplayFast.packedGroup 6 0xec40c9892708de0bb445e80ad0bca14ec030893d071615f4013801d075a15d41d981a30a22153c3df879108aa1f241e68931125a1764004852302623ec4156892b026607d447c83b50dd6379c16e8e74882f248c20b8451875e0ec42398192882f06bc49a8061127a0ec41d9841708a224c42ec85450012148c485885109e624ac0d184530a9d11460d78417124e10441b2c47f07623c1a0d7c061127a1b442288061127a147c49881af075e0ec41f2848106c9114623e892286cb064c22889271256104436d413187620ecc278406180c2177c446406180c204c423481ad082d04c61b2885105da22f41d78131028a24c42a987bf0f2211ee3e4845f88ca249a0d6c3af0762064a098c67f00c211ec26d8531126a143c361845f0aa61f0426387d501d61a34343882711c206b4098455380c2055449a44c780c224d428786c308be0eb41d987c10faa131c343447b9262018449a850f0d86117c2a687c10faa1a341d983b10bb21a7448541ad858a072c2f8406186ca21442908931035a0184295892b089a249c208847b0db501861b2806110a1117e1d883b30ce21a621b2c3af197a119449a81a30d86146c17688bd07620ecc49384170aa61efc3e0879109721f543e48bc712621764485862b085e0d92226c3af076217ac23a845e85db238431182ed127a214405d89270afa15b41d783b106ee138c49a861b08de248c2c781310c620e0c75a844d1d5d186e176862310a20ecc1d886f70bb224c409c893d0cde138c49a86c306ee068c30d892b0a0e334458980eb0c1e312a37bc0230af21b72379c0ff18951b761208bcc88a71f0425c845311c11b6e1d683b112460ed4768451f8a3e00222c0c92b15b22382176c0bb124e02cc011857907620ecc446858105da24f42f68bcd0c5a16e41208e95126a105c2ec85df0dba143c361893106a229a2176c0b3076213444988581111a02ec49381ab0722008c2bc84110bda343c5e6862d048221bc74a843911c20bb40e18bbe8b03223405d8927004615e41d683af07620ecc36d8d0f179a160412085d912621044379893d0bbe1f9c36e8ef71daa248c11083eb187d1bce0118579179a09042be8027055210e236ec88d004615e41d883b30dee1b746ce8eb3048a1bcc70746dd87620ecc12c83631b5e1b7448546f7911a008c2bc83b10766093472a86f384821b762ec841112611b6e1a8888d0176249c011857907620ecc5e682410bb20dec498893d0cde17b42dc8935082e177c28184110d86290235dc8330bb2208a35cc3b1076624342ec89448d5f240c7d889628d430ec44aa896d1e1225c228cc57d0ada0eb41d986310985144e4248fb110b100261d883b30011142e28585190a26256a285c8570a16216a34ec35f11c1186e07c861b0e29148629081448be3192c496436586ca3f7a05dc5f101751a66485866f0bb224c205dc3af076202ec23340878c9a021a344c3ad07661a22325c64b135d18ce319857d0ada0eb41d9862f0d133c9c77284a31e6119d61d683b31e4e3b942528d408c6705142cfc50909fa259a0a2c14509d5151e28a84fd12d912661d783b10bd6119a202c8ff1f62255a0c0c027002a04140c042d18ace15cc2cf401b880a006c01e806a8037343c00d42b985720b3c31942b9857233e415d8cec85730ae41688d8880c31b5c602403d88f217d200dc01b080a01840418041196600f434483cb00321a6433a81a70bea17cc23484790d7e0f7c2aa85710f7e08fc3c88c55144e135c519401b880a01840418041093212ec2028061007a006c0ef85468037151c202806107be15cc2b3801b075e120436b8f968d331014030808300821a2424c832d0a911a463fc84ba8d1f0d647ef468b816a11e406745498a920804102468980c2101434484231fc10fee1da83fa8d13101436985f9097b17ac25e468380c200f2340c1a7062919d633a897e8cf704441868fae862b02b42f283148a8f151c51d42ed85da360a33cca3b145e277c73e8a3e880b10142fa46279b4236d42528cf48b07188431385828cd7336c2518ce28ccf075c05e4665897607dc3fc4663816a02bc20d42058a9235441028d928a93083c2a446599d6e107c75842358b3208d22e1c0b30515118e05a85eb08c5163e23f85c2823b0d4439a858f023919561a8865504b2295a32ac7bd1af6099464e465380a617ca327ce6b193e095c6fe464780820e82319c633057a0b3473946339a3e0adc68a462d83c60a2a315c13706ca058a312c0811305138e2f685b888a7145c56c439f81420e7a0c4c4110ce604ec3bb84e30f7206243cb84528c4717b4309c6cf0be506060d5818087130e24088870a8c231b1409c8507073d183619682f489c7154c3c084e28c170fdc308460983de17e214ec0db05390ffe673865519d505c60b883fe8b2316442c585951e7517f67438e97094a345a2fbc6d3064619920becfcb02f9167e64485f288c711e4231404f809e167a0c2c6c50626199c3b881850edd13fe27f872a8bdf10e40a1877d030201143f245e38c56188c2c1414d83463db20a4c14d029105fe0d5817e8b37200c3f88a128787166c1e14149829200a220ec41d0b0513c633b84f08bb3053c7d1459f8b3e0f1a14ec603053900b601680748ba3013c7ad45c98352369a2e1c5ed0a0116e636b84810bf1073e23c80b30e8e) (ReplayFast.packedGroup 6 0x6dc02b80230af20e8c2ba83af07620ecc3ff8f191e563c0c06d829d053e0b6419785a5048237b4711800b80b2022c00540398386080410a83ad076636447438e971d3e166401d8603094618743ff87ef0e52142c0fb83e4806f080401b8039020e082c73f4107842a36440e082591c6500e601b83b3075a08042fe83ad04023a1c10a8d9103860ebc1418e9b1ef208d201bc1c3004e005401c847d038a00dc0e34039875a00e42c685991dcd00e610a8107057500de10a83ad007200dc6d041c7838607141d683af0766071c34b8473020e101c77e8ee11cba3ca410782c6880f070c0e083ad080e097412d8ee907cf13041f383ba8983085402b85750ef21dfc0698729053a142c16c85a50975101e0e1821500ae0eb42ba83af1c92393c73182c70b9612ec3bc85a501a60b6414e41c7842a071c15dcd77042a366c0e0827b84c236ea0e3c1c1038e09641338e64838f070471f825d1d7d07161d78d29075a348c10a8cf51a860b1c1078d0a838707041d683af0576071415b81c3038e0af415f83f5098209ec10586971a4634a42398d4307d2101c2ae427b804e005413d8d4689830aec15e84c1093d13c61d683b11d0e3a442128e98893f0eb41d883b31a4613146988d3f1a82137424f847689830eb41d882bb056e0af415f83f5002a009c07f817506150fd601383ad002a0ec47538ec11d62346c08284c10583109475e42bb8532085401383ad002a0ec46d08dad0582366c15d83f5084a36f46db847d89820412160c215004e005415a81071b7a0b0467a827b82f203fa083c215020e0ebc6d483ad1b42082c67a8db908fa162c2d3827b0b950ad610a83b11b5a0eb42188da0840308541d683b1056a080415782b30562366c67a8da11b5a36f41058431884a36da105c4c1044d080610a84f10862081c1058200886313c40fb82150382397c17682930861142e2cc81cc89e3142c2788215075e35dc72782c71cc5142e278850b09e214d410a83af076636d46d4829d0e9a3d742ae8db88a6b0b6416d85490a6a0bb22a4c2150382008c2bc8d97047e355c1228dc48a6b13c4182821500ae0ebc285847d0c4a238a285c1c1004615e41d98599048a073438f872101a63d7429a8f291c3e036c301850a8a6b008c2bc83af076615742df8efd1c2e158c06d850b84820cbc14f44f1842a070401183a3075a0ebc1d98ec71dc2368406d8603074e392477382450b4e163470985bf009a1f5a1d3c3ad042a0e9c6d044eb8b2a180414e87530fde401a274c64d05e10ad615a860f05f202f401f44c782860d1a0e0c21503810f9e02b83ad075e168406283e687cb015c00a83e5003a020a1f3ca4d07ce0fcc77f447d9b520fa46dc447b8762394a0f0c0590b56078416c82db1b3e39da23bc3b10766256400484eb028a13a44af81910d52156428543a7841639220e0c057075a0ec41dc82d303820e9c7728f15083e031479043a7828a15f42b685790aea229465e84f70f250b367b988ee838321f416983b902ee07041d683b1074e0b346918d31084e35121d3c2d3077205ec02b80c5074d11ce2be856d093a18dc22a444b875a0ec4217c47b1dd50b2616488e888130eb41d8842087730eb41d889cd03950e9e1d683b10cb23a9a169c3ad0762072e78b81cb1da210bc65f42cf88fe1022164c10508a90aae1d683b30a56130a083c027075a00541d9849d178a189c08381791b6d089e01380151ff907061d88dad075a368402b8429083e31f40628db080af0eb41d782850046009c00e8015077214d41d683b100ae3b442bc845f127e104435c832f0482384c5e68233117d015e0308227042a070402b83b9004e00740118579002a0ec429a828f117e118c5e6893f04820cbc35c84111b5a0964758422783820ee4155822713990aae1dc81c1042a3d2c44a4227875a0ecc0ba817b098a25042398674842b15b400a8f568423109c75f41cb884e10fc66741c1875a0ebc14241b58c9a17da0cfc4f90395059621c810680af15b400a80571eae35da02bc3b9182e0eb41d78477042a07dc72480331c9e015c1d98e5d038216640b28e33044e0844685819f1f62250c0da8e670592128c11a41b58762394c1d98e5d0afa009c47182b11c560aac19786b909ba121473084c11281067e00e857511f607d4176830505f606d20b2c1c10772305c1d683af08ee08541d88e53076639742be856d11c60b3c307819f1c560adc15e8e3f1a16059447d829b0d72137473084c1074d059617c83af07663ec41918943129201840b28828833f15f4013819f05510b3e47183b31cba0eb472480151cce128c15f82cf05a625047158e3f1a16112c261421590e23a5410a447b99c610a478c447387620ecc212849f1e1911561d683b31bb63bac6a384a51e550ab64838fb112c907fe23688e4835f15240ff4061875e06bc49a845510a2068c15684690a22153c3df879105da22f4030847b126101860d7893508aa21440d182ad08d214442a787c10972018449e83b10766176400485230b02242a22fc3af08c911561d7845f00c224f41768455082e242a22ac2ed117a0ec4030893d09a224c41568469035e24d4229c4f71491105e0118579047e2dea156c417035e24d4030893d075a0ebc1d88193124e11bc156885109a224c42088f091d9a14bc1da892a855b06bc49a8417075e))) (q (ReplayFast.packedGroup 6 0x34e65e896f006e25741d783b101a614cc4b4846512a6026604c8f0908fe2522069c3b10766176448d80d3197a25bc42e81a3006e257428483af08ca254c2368b811f69034e42e80a1038102661d683b109fa10441da8ed2806f00dc097896f021a026446782ed01a6057461740d3806e04bc4b78099119e0bb42be856d0af215d406987d2813300dc04c80fb12d20ebc08680610d960b0c3df879108ca1f244a9410d806e0ebc1d88469032611b44a940d3822a00de01b85f501321b3c09780d301f620cc23486c70762118c41584f70a9a1efc3c887c91dba207201bc03700ae0ebc1d984d3021626bc31d806d025e034c0d3810d0c1e05746ad4129834e30da01bc12f01a600dc04c80fb12c20ec402b8175035a2534236812882eb070410a8d2a825f02642948027075a00541d98f730671034e01b8099075e0ecc4b18fb11206034c41a412d8102015a069c0d3034a0182069c3b108c62544186811101f6259c29e80d3025a1d647e681d91a1e233405686eb027204ec42d8417123104b638181b7025d04a62088f0681b70ebc1d880da821b069c1d683b300ae312c261806d01d613cc0948f490aa103ee2918008806f0ee401b8099103e057407d8469030623bc1d783b1032607fa07dc0990a5e0b3408983ad07661b1c0d38317186e183c24d403782ba00dc07d8835021a01846d581c0821b11c4236882908a220aa07dc0fb1ee6026207dc34d006e026429785290a46204c41a88330d8e07041b98886806f026401380150632044c0e080370a5e14a407f89cd189603ec34b80ef06e6346a07dc05700da216c20486c7048500de02b806d03820c641d683b309861314307803701d604b4382875505aa0d9c030409981320702068c3af076619040ba409981a223dc4ba883b0632067c2be856d0c620eb41d980610d9202640d2836710c20e74245877301d6100c26484f30a562f0c4b840d18afa15b43188027002a01840ae81c301f600fc40f81a501a21dcc201810d11de0aac379410d978613e473e88ed0416211a07dc06103861b140ae82110ada00547ab857d0c6203ec41b8f710ee6100c04c885d021a082c4b7896909f22f0a04cc027075a00541d98151066603fc04c410d8556217207dc6c5021a062c65c87f70eea103431c80fb1069062e2be856d0af215d41d783b30c82190c37d8fb11041043630b86c507460eb41d98f71034a2bac3b8876d030a1a9431e863f0c861c1c3ab87630bb610f428e84f3099203ac39282d705aa062c08681b104a2159419d874f0541070e362857d0ada15e42ba887d10321f4c0e18aea82cf069c0b3421180c20dac1b7887c81eb179407a420b8a4a0512100c5df038107861d783b30c82190c35741cd8a7e14f44b040fb81f6204a0e3c3b107661aea0e2c3af076623f47d8894c8387190432184cc836f01b402b419f875e0ecc0898111055905d632182ac82130ebc1d986410c86144a083c9611f622402082c2970f81036e05a846681a70e141c582ed1199022e1ac8060809b008c00a804d01520b4a026c04d0116034c1d683b102ee072a069c037053208546258455057223a2045c3ad07623ac41088ea6809b08540e083b902f63d2a01cc4b1092635da01bc00b0ca20a642be856d006e0ee431882150382008c2bc869708720904258824c806f002c01b804d007219442be856d011614643174039804e005407f804d00720eb41d980d2811700e41d683b31ee6022c069c4c511d1022e17c860f075e0ecc07588ef103e1b1c0d381091ff623547d888ea809b183c0058651053208540e0857d004e15b40118579075a00541d986310c6a131407580ff0872090415a82b707ea05d41274037801608540e080230af20054278803706260abc15982b105da366c67a823f2002093a01bc4f1001619442be856d006e01341d683b11da23b941d98ee109ba0e9c1d78ec7001600742ba833f08ee1e8c26287310ea6078414e8de905b20c1c17681f4806f08541d88037086236b201bc00b0ca215f42b68037009b127431a403783820eb41d988e9098a0134045803704b2109423d408b80460eb400a83b120020c2a026c1c11e5e0974730403787620b04758400b8402070c005803700720eb41d9803f11d2192c262862911d603ac47b834d103e051436a88ed033e23ba01cc027002a127408283ad0766127c33a84a109563b8201bc00b0386009c1d680150766130c164400b838606dc10a805700460e8c1d68575075e0ec41d980370072041c0058da11b5a36d46d48dbd01b6165427584a30c3a0b643f485a51aae16ac38e804d0b9e359a005c03703820ecc005826504b600d406985990116127422a8c3b1d76128c760408b875a0ebc20583b3020e022a069c3ad1c91002e1d98037020e00e40e181b700ae008c2bc83a3075a15d41d783b1038a002c7638ed11dc23bac06d85970c3a1fa4069829d053e0b6419785a5048237a470985ab0781002e01c81c3075e0ecc2cc803b001607dc0e683e70e423bf47fb8f28838b009c1d680150766127422a810102ee19ac65f400b8766041c01c81c3036e015c011857907460eb42ba83af076207147638ed11dc23bac06d861d0fd21fbc069829d053e0b6419785a5048237a40058e12838b0ecc08383e501170eec3bc877f01a6022a083c6030c023caa045c0390386) (q (ReplayFast.packedGroup 6 0x10fc7884105875a0ec425184a51a6e03e421740fb875a0ec41d98ed31e1e128c78e40f982ee273206dc0a10762120478340a1997a0282068c4f319c902860458037014202ee279859f00120272050c08b009a02641d883b30176176448c86c701a21514098884d02660284214815f01f22362050c3b3076217640268545109a068c09881330cee0264363854d0f821e3c25c83b307621764426801d075a0054442874b139a0284646844904aa058a068c099009a0ecc1d880bb0bb2022c01b857d0ada18bc48f861501a102ee026845f017620ac20881c68177026422f80d30d8e15343e187f1011602ec06d84111a22071206dc09901160ebc1d989011f62258408a806081a7259c2088950817702640db8f9e813f0ec41d98f13083e3c7a04ec15d0a2a036c430408b81320184364803707660ec402689130bb2256444e808b10ae04e4282836d014202740a680190b72256a045c037113a0184045895f07660ec402689130bb225640868099004615e40a1837b16f610e40c0823f053213cc29680bb0bda256c4a58bc308221f0c3ae809f052621cc2e181d903c623fc18382de813f00dc1d88e3d06ce23a204ec1390a0a0db41cf408b997a00dc02689130cfe0ecc1d885d90a6215f42b680370cfe18bc1d983b1009a244c2ec89590a0612b407d404d809a0804026809f006e034c42b808b0a422564281810d01321b04338809d095a23a434388030fe2195c18c882c8117027c01b80d301320134360857d0ada027431784ad12b6143c42b80fb020a0eb41d8842f02f6022c75541058a1e19c41d881050212270c0bd808b1d690426343880508062f0c03041058a1e107c213810502a903ee1d683b11e3a3bbc2138f3881a303ec344409f813e013428a80990c2a034c2be856d006e0274317810901a21a22084c5150d8204244248061060e166c1e2409f809a14542be856d006e02743178689013e013404c86150afa15b401b809d0c5e008c00a813b0a4202a4225413b809a026430a857d0ada00dc04e862f01f714e4068c0d10895027e1d783b31f620b640268515013218542be856d006e0274317809f0c8218f431f80fb102204ec29883b11e32104422681c482770e8c1d683af07623c747778f05082210541db83b506620f4a04fc04d0a2a15f42b68037013a18bc34483af07663ec402680990afa15b401b809d0c5e14c40e685150d8219c41c3844d013e253c09d87cf0bca138c464413b8d821ff41e28060813f145430a86c1070e027c4a6877703ba17943d988c50ffa0f14176409f8a2a19c41d683b10766121427f8ee31e261ecc21387fd0d0d013604e83af076601347d8896501a6218404c803712be036c04f896d0e5612143db87ad1fa220ea068c17708a9027e04e803712be034c43080db075e0ecc0268fb112ca14fc0ba809901a20e1c290809f12e22554363846d0a9a1f0c3df87f10f9e179446982ed107604560d486c7063e08e206dc4f3028a151a026c0d3013a218401b895f01b625c42908547013a034c43080db12e214844b68099120e11344aa87770f6e1d7441d84d9009a339206dc09d01a6218401b895f0a96036c298863281b70264363853b01b60274069886102ea03441c38145013e13cc4aa846d0a9a1efc3e785e511a60bb41aa81c081b7027448380d310c205d404c80d1070e0454290814512e213cc29d86c7013e2554236854d0f7e1f2c3e787750bca062c469409f813a034c43083b10766027c35a80da822b02740698861013206244b8896d022a138c469813b0bca11344aa413b827614f40ba80d1070e1a9c3b4833b046607020c4c09d12da241c04c803712be13d40c487bf0ec62d9447b418b85da0c1c31c41898aa2069c41d417587620ecc3348673013e25b20aec51b0a2e257a069ccbd02a2027401b8023075a00541d8853901520c2a04ec15d01a6002427981310266147c04c82d3013a018436481a106ae187c0a684b90ede0e7418988ee82bb034c00484f3026206640c881330766151428f8387013200dc1d683b110b6215c36381750a9a1f0c3e5878b0312126423f885510a60ed40c580cb00da204c1fd81a702ba113c768418b818a015a0c4c1990322008c00a80a9019d05d61d783b108d211b4230885482bb14ec1d783b310020e24289412f875a0ec41d98ed31e1e129469941158d920182086c099006e0ebc1d9810c81a7034c24083ad0762060c4e6842081a700dc069895912ce0704284832f004615e412083af08ca2f344a78061119211b41aa828f137d034e069806109ee0ec45e187bf0f661ddc2318099006e252c26f81c5060e309c1aa889881a700dc1d683af0762256c03080d308ca11fc4a88e5b128d034e04c86c9065e008c2bc81ad12a2034c2f286dd1199043632086430809041e236845281f70ebc1d986410c86041a069c0d309ee11b40c440d3870e026401b81e10602256a04cc0d3197a25bc01b895d0a120ebc1d883b308ca254c236809912d217642a2891b12ea1b0c0aa87c10faa03ec347806081f7034c1d9809912d215144ba857d0ada15e42ba85df0fa5026665e896f075e11944a9846d01a600dc4ae8509075a0ec426d8411013214c40308bc30f7e1f043d9878f0eee246c1bd88ad06ca25241da8443088a09ac7524099875e11944a98cbd12de00dc4ae83b10131) (ReplayFast.packedGroup 6 0x9c0df81bd0016150c41e88a700a622243ce80590afe15bc2bd8577102e04d43e980b90a0221fc2348305185d005600a81bf037a002c2a181b9111201646ff8d61004a004c43d82bd01fe02ea00ac1bf037a002c2a180150046242200ac1bd037200541b08d6100ae0ff40434057837a00541b08df0802b06fc0de800b0a86009c00a884e804706fc0de800b0a86009c00ac28f00b237c2005c027002a008c119800b037a015c70740238046005401381b9037a2424147824c80af06f40dc80150016009c1198d6104ba0932011c023037e06f41a3814307f9008e00580610029002e0058015037e06f41b7837900ae131c427400b802a06fc0de893b00160d541b6891d098e217a005c015004e24ec14781bd001621d401181db120a027c72c891c80470054013893b051e008a005c015004e15fc0df81b90ade06f447a800b123a08cc6ff8d6105360afc4828e11017218c2005c015004e24ec14781bd1be2022c17c893b002a009c14781bf037a0d1c0a1885f03420e643b9800b12d614f404f8905026624ec42f81a111ea009c1c580250376004c41c80ff022203bc0c7827519f9022e00a802712760a3c0df81bd015608cc48e800b068e027c0a1896b0266241442f853d034223d417d808b0ee60e62055c93b037e06ec0de8dc31bfe380c16d8905017225cc18f88388117009c1c581bf037606f417d8e6d1bb2380c16e8275031d00560df81bd111222bc00a808b06e20d1c0a1883c802b005444488af015603642bf856f10f618c406980b481b30be40dc81bb064621fc43d881702220dac7b881a5014203443b882bd0e0e049c11540ab81560052068c027037206ec0de80d11add02d601381bb037a02d2069c0a1004e06fc0dc81bb037a39c415f80d19ac209cc6a940bb804e06ec0de8d091a0209cc67e40b9837e06ec19184e8816b39146f282731c21028601381bf037606f46ff8e2904e6375200ac015014224ec48480b506be237205ac86d037206ec05a80b91aa6083c6f040b9804e06e40de827303f2358205ac1b9016a21b2050c02710ca0a4400a857f037215bc2bd81bb0aee22bc441808b0d8a372c5e08d6f03f60e6c3b9876d0142069444540b58376111a045c08b11110286013838b037e06ec0de8dcb1be238a40ed827704ea0cd443f8fe5031e00d631d83ec802b005443a809f120a06fc0de83470286217c01381db12760a440dd8dcb06d223d200ac1bf037a0d1c0a18015006a213c1b58844806b00541b88888802b009c01a801503b6219201ac09f10fd00560dd81b91aa606fc6ea81bd1b860d1c0a183490cd2002c19780270f3a222443288a3107a0c0c28381a10c22005406c8035057e165c0ca8236813f06fc0dd81bd06920d1c3598df4813b0d9c46b4099813202744418373109502761ad835d1079026643d88d706c22112045c3591105016602c883d06ae220a02cc35506da212a02bc88912760d8c4844027850e026402b808b00b222ec1fe817b19ca232c04e80270b91027604583fd02f6339446580210af6143c27b88d1118e01ec20d84d080af0024045805910ee22ec2bf81b90ade15ec2bb81bd08d202641fe817b0aae232c0d4846d1182118c03d841d11a2002c2ef850f1c4a36fc45b824500ad026643b81b9037a093a045c05910ee06e40de824d0116091405c408b837206f40b08d9c80c306e40de8061010e31dc1248d60810f091412d8c8a80c306e40de8e2e80b321dc45d83671165015e3388fc0804f22cc45d83111035008e0dd8dca8017053c005401d816a3fba00ac6c502460e6a005c1bf037a19f41a74009802a07dc00e8023001219442be8027075a0ebc02b81c100160aa47378e771cf639e4111855d00c238ac6eb87d7051e016469a40378bca10b200ec009006e0c8c00ac01d075a00541d78057059e020a026c6cb07b500de04380088047008c01b83ad075e102a011c0610046022c026881505222072026c4e30116117c1cb8395006e008c2be856d0af215d41d783b3102a20ac41a8219042e0c0c23781c910420f34026408b80462064147881d1a1e078c41082fb103d01367d886fa806f01340968036809b008c414403780c2008c40a830f103d008e0118061060a0c4446a402380c20c4418d8009036a21aa004c04d013200dc2be80270ada0eb400a83af07620ecc04580a108d206b4004862f004602742ec8521123e244430a87c7083e027c25281011a6d027605080370012008c67286d708d217ec29b4023806e022c004809d0afa15b431780a108d206b40268099075a0ec41d980bb0bb214c435080fb0c2a107c7774009814211a40d6804d006e008c2bc83b107661b3c0048cbd017617642998b7b01aa08fa05dc91908da2442004cce501420eb41d8870f017611a40d6804d006e0024236891101a2107c66089cd06f606ac2f740d1814211a40d6800908da013448880bb011600dc013856d002a0342004c0a108d206b400480bb0116013401b80270ada005448c80d301a304bc07d8b7702c902ee04584f30a1213f4068800912cd0286045803701b602ec050808b013200dc2be80270ada0eb41d883b30c6a03ec07c8ecf1dae129c30c8d211e82089c65d8ea5020a21f207cc08b014215b42be80370c6a03e407d4105875a0ec412f8e4681f30ec41d981051e2612bc69780f9199a)))) (q (q (ReplayFast.packedGroup 6 0xbda07ec1990342320401782630b2a03f20e4cfe10651071e11581e3045e070619481b18bda3f820d6c1c104c606b20cac6051f36075a0c3c187032a098c0e38f3a832b3314674819517b903f67478e8b184a03f475041ad835a06c45f781951a49071e6f78ef5032a313a0e0c1ad18ce2f2c0ca8c5e834306646408ca5095e06820dfc71917ad00be60f8e851d163a2401784fa8363319c1318d48835b314c1318cfe82631a5409841a39952098c74e41a1994a32ac5e78ca70b2203f20cccc5b04c634620c3cdef04c6321a0a3c34102da0e02080c10107bd03f607e83a48173002422b40938e0204fa03bc07701261fe43f380b9012601dc34281470dbe06b20a3c0b900ee024c36f87e702b2051c3424159899615a42f040b99a1e02e403b80930dbe061c0ac803d0ac206820c3c077012617d40058121818e019a05ccd0f012601dc3fc8edd0d9e02e404987e700ee002c0cc80b3124206ac03340b980ee024c36f86e9030d024e05c809302b2026c03b85d1024201041128f570346167400281a11fc206c2090c121012601dc2e881ad830e07c40e3418784c2097c6618bdb07ee339a090c0b90126056404d80770ba204841128186824302e40498159013601dc2e88121043e061e0d087e700160782090c09300ee17440df40b981263b7436980b91f72068a05cc077043e343a049c12100ee1b942b480b9099617440fb87e70016051c01e826f020a024c1168375035a01ac0ee81c9039a00cc7564147828e07740e481df07e603144064147848e09847138e1507e60fdc40680c5181d048603b86e50ad202e426585d1043e089409081dd039207040ef8195039904861238261030e073a05cc0770dca001414483910ad2011c00585c31eea02cc0f181e50dc200a40a385f50be6123406380b91d06048409741e1820a0dd20efc1cd039207841fb81de83f32e441478b2c815702ac39740338066162c3ec41f183c2098c65b83f71961078676183f71d51077e1258e0c838b33747f041c397a62dca0dfc1c3038e06fc0e282631d86065475441dd9c1a092c76141cf848e09846e38e27181e065470a41cd9852092c60541c99c0e092c75441c79852098c5e841c5996e065465841c384c2097c5ed8ce7190a065466141c19b86092c6f141bf9906098c6f141b78ac2072a082c6cf0be6001400c80bb0c4204120d8c25f04c206c467582c5007d06c6130825f07fd068e0d1826104be32b20d6c24b1c0e109c70441a39946098c74041a19062098c5ec419f8d6204bc05a814880cf011c05986b10bc2159c2b4800505123dd40548241033a019c0a0419d83e6037405a812e833306740cc8a14833b0dbc1b68a22808b031c022407780ee09ec6cd40d187e21f62047c98b06da0dbc4f24045808a0344047806280ef097412c8ebe807700ec2c68f7b0fba1f7c37a86f10e5201dc1d280f709a906661bc8b98832b01542d4821b0066162c801419385ce0aa20c7cb1d13560c7c599418d8da633742fc418b827207d20c4c141015103be07789ee82430394090418384a639420c0c13f192238da0bec2051c6505de5498a55051a2c2a0bac085070505965498b5916d62c2c5aa84e116d9058e3c2834882c331c421a840082bf06ac0a04069826201a4211406380ce018c097415d8b1212bc1d54155868a04ba0a7c6c70cb61f6c33d414d883610642ea84ec81a3031c068414b85fa294401f830714a501a61f0806882030f84080408d87c202320a4c3e10b6905161f083ee810b0f84042414187c23daa068c3e101a104ee1f083bc82730f844dc413187c21af2097c3e1033904b617c821d0bfe123a093c3e100d20f7a091c00d03e10456287845c821b143c2e441098222027a034c06907f1026e04d85d7047d02c62f2827c811f023c05841058d6e1ab433041038b8e157c2e241018b5a156a004c0090b0503fe00482d0816f002405b40fb8012178a07cc00902910386004817c81bb00247e540db8012052a06cc0090281034e0048fd481a3002406e40bb8012322205cc0090b6d02d60048f52815700247aa4029801200a2050c1b9037612ea04fc1a5096d027623f81ce812f025c02c40998f36002a045c5ed0c5901e63248078810f1e74013406186123bb202cc5d30205015e0df80e0806b1b14575402586ee2a02011c31f195d008610181fc802b16bc0c64013860a3132005c027037a00540128035046637c40138025006a004c00580210af60a3c011893300f6106c49284d1020e24ba01ac00b00f6002c009857b0042106c2688015004e06ec0de8897114610447048ddf04e638f2012c1bf037a002c2a180150026009c010857b1ee601ec48b841b004a220c48484d1051e245427b89be804b245c236890e802b0054012835506a621ea012c01511120d6c46e402380161b3c0098027004215ec0c1847508d2106c49284d1125e292427e83a9125100560df81bd0016150c484809d1105004e00a800b0ade00842bd801307fa077c20d83d509020f242104015802a06fc0de800b0a86009c0dd8023004a220c41e88a7026e068c02b80a11b960cdc13b827500b221fc01a888880b30a6c43d4057837e06f40058543013100d629d8027071606fc0dd86cb16f21dcc3b6818f006a1f3a012c1bf037a002c2a1809907fa0182011c0150046091c12280d08047) (q (ReplayFast.packedGroup 6 0x3f6c05c402f83721b4c7f08edd01fe02f42f3859d001200ba04ac055003601fc04a405580363d2c369826f0bea143476e822f0456031c191805480ef17a402dc00917e10156358818b18c2038a00dc5f5014a006c03b804718ae1ac409a80550a1a016c19481170041016e05280af08fe013c23c81f7000a08b403582851cc6305c72480331c9d015603b80a5008e006c0578c570d6204d423f804f02ae07dc00286cf0be61b94366858502f6016c05b821f092237447318c1700aa392205bcbcd045a0df42728486815f09bc03b40a5803600e204dc58b0b0e392a03cc0050fe501de00d8063800a37dc7328257193101462d185a90b4e0f7c6e7401f800a193a00dc01b003e02cc0458328803f006c00f826f012202cc045822f008e0734054401f8036343c00f821f1e95007e00d80b3011617b4687870103022974490815a8037006c2fa86b1003e132c7f5826f018e02fc2b48341025e1b941708328804f04ec1bf401f9fb6006c1948f4b044a087c0a3816918e5006e0de85f5003602442658feb04de031c05f8571068208bc1168047033d006e04d87e71e96013c0e540158136072a002c01504de00543f380051966009c00f8c55047e15a400d86851fe2018a00fc0150ff2001600a826f000a00643098f4b0fce013c00a807f03ae089400280270346014400f818f03960a3c04d813901e1014600a85f500fe00f40288f56803f16841318d4d1e65001600a826f002a01fc04a801f00f231547f081bd000a02ea00fc027002a01f403b807f012a06d43f3838303561a2c62a8fe1037a1adc00285e917e2016406680bb003e181c7c94095844a199a046c08d015100be05d85e70d6a074c7ab822d001a003c376823f01f900861bf86e502c615ac0c94015804e00840d5801d0bea11fc00a8921014a174401781d30ace0194076402f814a06e400a8bd30d6200840b48145004e01dc04a80f7020a08b41bf802f0d6a001405d8d7d069d00be03b80a5037203dc082837f0bea00545e98021035600742e8892108fe02dc14280af012a07dc2f98fe10d520d3c087802f0cba03c41658125137903de00a8bd3004201dc2fa81ab003a02942e8892108fe009c05b8285015e05fc240821f035a04c41bd852f0a4e05940fc80f7138e27744ec89ab020e276a098c0a5002a02540dc8bd300ee0dfc09886b70d5a001400c80bb0c0a197a098c07706fe029410f82f9002a2f4c01081ab003a174449080b7050a02bc0bf84f3012a17cc7f086a90292043c1a740b7814a174400a8bd30d6200840b48145124217d4240847f08d206ac00e802700ee0d441e5806b016e108c1ef822d02fe17cc7f085710ae616c417c84f302621afc3778663029a054c217816b051e2d2430b8b1082d72d8c30b8bb682a72ee41478b4a829b17240a6842f02a6185c5cf8b290d0227520a9cb5b16121a044dd414d9656275c3408ba0829302942e880150bea120423f8469004e01dc1a8818702720a3c2e48b3082732e645ac8617172d0256052801517a61ac40108169028a24840d5802700ee051c04a8059067a15c42f98fe10d561c8c0a940a59e96005635885f5004206ac0138077014a029c0b68135002a06e437286e9016a159c00281491fc20a9a00ac027004206ac05280a700ee05b42fa86b1026a005423f801d010e1a140a680ab02710056115822f05c200540e4414d804e021c34280ab050900860138077029a17d40ad847f000a179c0e98021086e08fc0078017078e108c076c2850d09008603b815b000a074c2fa802714c63ddc076849508460084277817700b6349c76d405580aa182a0a6c07702d6056c002801907060df40a681b900f202ea0a6c07702b6179c0138c5511ce05320b5c0771eee056c00286e5029a0df20adc5f30d9e0e0a0a6c02700ee08ac117814d05d60c8c1c18019010905360fa86ed0b6605d20a3c23b047a003c2b48f56816f20240b580b6820304fc1a18100824b06fc0928263188d00460a38f57001a00440ad83de828f159c2b585c107bd04fe00680171f063d5a09cc4ef099601242b483c681c704e40a440af837202bc025817901a6038c0a6830a80af012c02b40ed81da09745fa41318d2604c209ac0c7017e04ba013c027179903f61bf82a502c502de2b38126812700340804067814e0672031c1e904c6097405b402780c6009c76e86d30d5617b404980fd00ce024c03185f5004e11fc3238f4a81fb0cac3dd813f14ba343a033c28b03361832031c0271dba1b3c03b80b312420e0a013c0771dba1b3c0a380910bea031403180930bea031476e86cf0dae1b4c1388027072201dc1a880b31a1e11fc04e80c700ce04bc17480b50bfe029c02480fd050a297c4c48a7114de04ac4f140639dba01dc367814701263b7436987bb06561b5c2fa846904e2009c1c8807706a2343c23f809d018e019c03181f30bfe159c3c3828514be30bc537405b891a016a07ec9e514da263453a813514e502de0cc8c7881272f3431180fd0bda09c40138077012601041108225036202dc3a3819b06fe0bbc0208f57044a34e20cccc7b07d231fa049c0fd0bda02cc687808b03ce16947f0826f012503f631181b1034100be0cc80fd190212bc01741a1838e01dc76e838306fe0cf40d0822d153e09fc0e6c7011242000c37241a1843e0ca43a3819b1f76) (ReplayFast.packedGroup 6 0xdfa00cc285012e2b12009c5f509021f9c00386d30002032406081b10ca61b4c0fb8013092e17ca009c1f7196611a436985f30a1a03343fc81af040e004c223806515a62a441bb8ac31cae27ba009c38306fe1e2417381408013028400440078026001c000801f00321f9c2dc81f7132a2a945628ad1159e009c2dd814e803f07dc00987bb011d004e05c848108fe11a400381f7000226545528ac5159e0c2408880270e721fec38186a30eb20b8c0ec81db1a1e29f2003c0070bea11fc240846903ee0cac0098001016a007c0268e3515fe16ec56d4007a01e004c0fb8007003f021c0824007a01e001c240847f08f211a40098001016a07dc04a804d15622b6c0888073013e304c6598079015601245bd4013800202d404880b700ce17d4234847908fe120408d8013003e155461787c300b202a403089eb02562ad2009c0b70122000403a8012803f02d404a80a501360134039801e800f07dc05e900f000202d400340bd8da603543044091997a000405b806703ee0cac05a87e7017e11a40488291017a343c74d821b041e308452e8d90817f07dc0d587e7017602dc0008067016a0f440488291017a02cc5ea826f019d001e0fb8003000e05f205bccbd0da602dc00080b50bea11a423f809107260a4476e80bd950e29e44c78a7f00e6318a048c0b50122013404b81a515622c04039811111e502ee34584650d06007205bccbd016e000405a80131efa30ba05bccbd000202d405c846908fe30bc05b802e817307dc192818c816f26845588b0100e6044469640b586360c0c4c9408f83ee0cac71940138002268457f8ab1002607640ed8d0f150d020e041808f0b9102be3cc83cb09ad02ae54e8353158102a64fd8371160502960288adb13e2144425a409b80ea016418d804c80af015c4d0409780a22b6c08a8ade812b26844cb899908de0132048c9a101060efa047c46d1331020e28789a480f32a741b489f880cb01340324077834e03d203acd85160101960328b0080cf1b243628b0280cb0dac54e406386b22ae202cc9a506e225da02bc1a90d9626744c7899701ea266202ac36b06d227f2028cac50636265a022cad115ca31d457f403b95222a8473e89e88073265c56f8adb004a27c2019c0eb01c100c60188ad10636268a018c31d06422652017cac5185e2b6a015cc2715a22a445698ac708de0462013c99500e628ba010c0fb0785007e0848ab080370194093816d0195005e0968e0a800300042fa40158016002434d400f83a607442b38122800b15845e64001802a001400086e9007100060028027000219343698015049e074c2ce865e800b009c369800f000a024476e80cd0be5003e01380150da63b744784005804e1b4c23f80151dba17cc066800f002e020c0104001804e1b4c328848108fe11e42348015000a006c06280c70dd21ac476e85f30bd2298c22d81ef005e10ec1268483003e060c22083f114aa296c53781030fae1f740ea86f507ae000403a811305fe00c407984a91af610ac6ba401f88463184093401b804e194423f8479002a00147a586df0066006c0e981d10ace16142ce800d0056012c0f983df1a1e23c400f80790fd6110402885bd0fba1bd43788075041237346e7815d19f5006e7a58033002a1b7c00d4033804e1b4c00a8fe917e217ca010c1bd004e1b4c01081691dba17cc2f38059035601dc1c14029871e047c0aa8f62804f005401386e9005100b67208c1507ee38e2014c0630d62009c0dc80150052178402380c7017e02440ac85670ad209040548edd1a1e050c7a2819c805311e42b08015004e1b7c0e5402780723d2c0148015000a00b401d832d1fb600b404881bd0d6202fc0638015000a00cc096802700ae0114024808f014e02d40a040499fb61b3c0428edd0199011604881bd002a3fac370876503da07ac09d8067011d009e04881bd0d623f6c0138341067a04d417880b50502029c0ad4027804e1b8201dc327006604b40a540339ada38dc6098e2d1c6a2fe42c98054805f0014244402d812206f405f80c708fe11e404e8045047e00342b883de805300543fc8d2a802b00542fa401b800a084a00ac015005211fc027802d00360014017803b0a1a084c019404581223fac0558188807711fc23c809d005a00a408e813f07be159c2b883e31ead00be00a802908fe013c016801b005e1434142803382ae0dd4367869a805f00a423f8479005a013c017811d0ac200ca017c005005d00ce0028033193a109c64b4033800a09ac2148e54802b00a41108d0f018a11fc027802d002a0472017cc9504d6392a016c01b000a38fa014c02d04561ac4017801b001607dc00287e70bea00f412680bf018e01ac0488045050217cc02b80330f0e01242b480a909961b840f281411d0603940144033800a0a1401d8d7917ee35cc0198d708077001414282671c96306c7348e510076343202bcd6f1c82305471d858d00ab00c4068402d805a17d2017c01b004100b600d80c50043001432a8d6f192609a4721401b8bea015400d8095005e087c687832308fe013c23c81b90da619440fb86b10a1a3f8407f80a506fe0e0c0a181ab024e00b405f8a63026a039c010402d800a0a141c181ab06fe050c0b48921012e01e43f581630882026c081819501d2015c3ee8bc90dea182c0168c94814b179c36981b901fe))) (q (q (ReplayFast.packedGroup 6 0x120423482f900021b4c007865308d5003e0078ada802700e400c4011800200142fa8481147611e451982f9145e00c40298613000a000400681d90bea11a423c8a33090228ec517897f05f211fc5188c9b1f8e1efc27387910022289c05981bb147e39f41ac89df145a06ac0a082e918ba0cac36980fe80230d440588bc705e608c42078a3901be28b41ac8357147e13444ef400f95be2b142a0810c801b343c17c8001001e00341c780110d9e004c191822b0bea1744234847908fe120400a811b0ca6006c5438aff159e2b8c56d86c904f20a1405787728037013453e8ac515a227bc56382850d8e144401140158bea120423f847908d2174436780010a1a3f6c2f985e900360a1400a8ada803706ac00d80690d3e05bc5e940158002265c56e8ac50ca60582009c005000217d42348481147628a417c8a2f065a30bc026864d06a6014c0428a2c8023003468782f90002004400e83230bea11a423c847f090200840238013003200ac01c8014803b004417c8005000225fc51f89df145217d4240802514750046006800f1a1e0be400081ab003a0044191822b0bea11a423f84810086011c14a802b034e00242a0802714fa2b4c563850f062a03d4386402786a214342fa8469037206ac1c782f900020134329802d0286395c741813f05ce0a8c09a80270386012c069402d95862a841ac8a8e80130054004402b950e2c045718a9d159e185c0d28059006a3dc435287731f52147200acc2f009200aa008c005000225fc51f8a290bea11a42408a3b1ebe28ba006c329001e343c0168033064a08ac0dc86cf002a17d423f804f090211e423486cf05f200041a8837d071a3f8401782850e4e0044080800d007e121a019c02d0d9e003c192822b03720ca401980158d6214347ed80ff02760052019c5f508fe013c23481b900f63dcc0d586cf05f200041a8802f0d6203fc01b402d8bea11fc0078001000a0be4687846908f2120400f822b006600b4194403f8322065c0468bd2805b11fc027848105f2000436983830ca6004c00c802d007301544e28ad2806717d424080010066003c23c847f000a0be46878469003e08ac194800116022b6c0d5804f03721b4c5678a9d06d61ac407f8653005a00de00d82848067343c00785f508d211e423f84810002001417c801f04560ca400082f9009e1b4c01d81a70ca6013453e8ac515a62b1c142850f0d86008e1e58314803f289c431886712fe28ac51f8a3b146628c41c581110d8614ec0d38c6d015a179401b850f0f5e04a43df87c1146e0c5403780710f221bac3c783eb079e0bcc5e3813301ae28e4207808908261b9c36c86e30df2007c0a881371f4219f4516401f827a028c7f284490c8a177438b400f801e03242fa400f80da343c17c8001001e0e3c2fa846908f211fc24080c50182007c0118323007200cc4538acf15fe2b6c5718a9d034a1b2402e843315ea27e408f80d9025d00ce03f807d071e01b400080330d8e3e24405810b025e00fc4448a9101b203ba01fc6cf0002194c026403391562b74568803f008a1b2c2198351101600cc4fd40398d9e265432980948047120423c8005000228cc51d861300a600c4517401f871e01b417c80050002016c1918043008e0a5400588a7159e2a74580843306d627e401180d9021604ba005c047052a010c03f807d00da3e24405810b01d604bc00f800b01c2036c07c801900722b0c512802a80b70be4513897f147e28cc51d86c3015a17943d781a70a1e044c3a88e4d146d01661b58184808f2b74568803f16060dac0224043932e26644ca8991134a17344d0403b932a26444d289a106d6020a018c46d0099003e0078328801300245494021932a268402c8082802f265c56e8f8915b5003e2fa848108d201b417c80011fc2179c2f4800f0062016a007c5e90bce1ad4007808108d2120404c80210002020425e805305f201b42058016806321fc40b88a71d46222200cc03b1539005e4cb8aa715b63a8c562401393e22b7c56d8e7d1589003e03682f9000a00044bf8a2b022217d42348481147635fc517400995ba2b6c1368ade800f2b6c0268ac4800b07dc0048043000a17b4030800f002d00163098cbd000a004c2fa8469008e00243f3800100a607dc018800702e6006436f8074800f07dc3748482800b011c0b480130bea11a43f385eb0d6e002400381f7000a1832023c1f7002617b424b8690802700240fb80010b72010c3f38061037617d4234847900d61434018800500c601d436f85e1008e00642b4812109962dd4142801280c70004004803108f211a4039400580c607dc36f81cb000a003a031cbd300020024018850d00d6001c5fc82e500f20d2c009846b00ca086c1078bfa80272b7c5628063002501e60048001006201ca03ac1f71c1501ce1a8802f008a16ec032c1f7050a11ac62286df041901860048043000e07dc2418fdb0c1a1ba40b440498a1e2b4a021c1f70bea11e423f80c5196619941d0804300923e3c028c5710836072a024c5f50cca07dc23f83a1008611e406281b71799004e028802e8013001c32686d3071e004c09d85f30bd200245f84027819604bc05380dc80271f9c00386d3071e00042fa846908f2120400985f30ca614342f385e90132009c241806b003200860108bf0804f07dc36f81d10126006200fc38302be) (ReplayFast.packedGroup 4 0x2e00080110bea11a423c847f090200340358013002e1ac413780c90182006c00c800b002d006e02f8f8f19663e440284013802217d423f800d08f201ac2408469000e00140008171003e004c117804f003608bc0278021050a2b6a010c22f009e0a1400ecadd0ec22a9a00dc285132d004e00085f50022001c006826f00be07d42b381b30025006600c8acf158a2b4c53e8ac7034e1b0c07a8d688033019c0d2831f0ebe006a00bc9950ebe015a00ac31f0f2900360088007000217d401e87e71fb611a4240800d045208b4020804f00da01f400a84bf05ea0f7408581d70032194c35f8017003a26545678ac514fa2b1c03b8aca803b015c1ca831f0035005e141801680372b745448aff15ca03d457b401988160f6456e40158bea001c234803d0fce0034116826f0452013c00880010025002e023800b0055004e0b889c08023001c0e2400d800a00045198007145e28fc362897f034a289c5188481147603d451b84bf14560c1400f40098cda28ea003c5f508fe0024367800d0022088c23c806b090211a417c80010ca611ac003400980220024059808b038100260068011044617d423c847f00d6120423482f90002005400c82e50076011c007802b00120d44235865300263a0c22c4019865200560068011044617d423c847f00d6)) (q (ReplayFast.packedGroup 3 0x30c5ef400380061b3c00380010ca638ca001c0091a1e0014000800b000605c40f184b28007002c0048d0f0166138c5e68007000a00043f3800303c628bc4bf8a3f147a28c451d867908e2059c08681ab0f860d6405d87ad145a28cc2678029146d000e00587e70012138c0038005000217d4234809d000628c44cb801d15b5000e74d8e8d00060a0c1f881b31841002e0d880098022001c0028001001a17d4234847908fe12040358013002e002c004822f009e003c00a82851589003e2fa847f0016000423c848100260034035801708fe001c000800508d211e42408009045e013c0358283001d00265178009147d) (ReplayFast.packedGroup 0 0x880010006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24618 : (runProg 6 (evenMask 217) (s24618,get4 s24618 0) p24618).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.H1 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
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
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1261 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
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
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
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
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1938 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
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
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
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
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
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
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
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
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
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
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3950 := (m.poolC true [42] [16, 32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4189 := (m.poolC true [19, 21] [16] 0 0 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4191 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4269 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4271 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4273 := (m.poolC true [21, 35] [16] 0 0 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4275 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4377 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4393 := (m.poolC true [25, 41] [16] 0 0 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [22, 35, 44] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6359 := (m.poolC false [23, 29] [46] 0 0 (by decide))
  have Z6473 := (m.poolC false [27, 43] [30] 0 0 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6475 := (m.poolC false [27, 43] [46] 0 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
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
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 24, 43] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [18, 24, 43] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [18, 29, 36] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [23, 24, 43] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [23, 40, 43] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [24, 34, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 40, 43] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h38 h44 h72 h76 h86 h88 h90 h96 h102 h108 h116 h118 h120
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u15 := Z724
  have u79 := Z725
  have u49 := Z2507
  have u113 := Z2508
  have u56 := (R u120 Z2859 120)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s24618 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3875,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z975,(R Z5091 u96 96),Z975,Z975⟩,⟨Z1845,Z6763,Z1845,Z1845⟩,⟨(R u49 Z2921 49),Z7415,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u72 Z186 72),(R Z4264 u86 86),(R u72 Z186 72),(R u72 Z186 72)⟩,⟨Z1168,(R Z5319 u86 86),Z1168,Z1168⟩,⟨(R u120 (R u72 Z2076 72) 120),(R Z6915 u118 118),(R u120 (R u72 Z2076 72) 120),(R u120 (R u72 Z2076 72) 120)⟩,⟨Z3182,(R Z7641 u118 118),Z3182,Z3182⟩⟩,⟨⟨(R Z507 u76 76),Z4452,(R Z507 u76 76),(R Z507 u76 76)⟩,⟨Z1398,(R Z5414 u86 86),Z1398,Z1398⟩,⟨Z2355,Z7071,Z2355,Z2355⟩,⟨Z3420,(R (R (R Z7789 u44 44) u108 108) u118 118),Z3420,Z3420⟩⟩,⟨⟨Z720,(R Z4922 u76 76),Z720,Z720⟩,⟨(R (R Z1550 u86 86) u96 96),(R Z5606 u96 96),(R (R Z1550 u86 86) u96 96),(R (R Z1550 u86 86) u96 96)⟩,⟨(R u113 Z2539 113),Z7218,(R u113 Z2539 113),(R u113 Z2539 113)⟩,Z3642⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4072 u76 76),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z999,(R Z5147 u96 96),Z999,Z999⟩,⟨(R u38 Z1927 38),(R (R Z6824 u44 44) u108 108),(R u38 Z1927 38),(R u38 Z1927 38)⟩,⟨Z2992,(R (R (R Z7481 u44 44) u108 108) u118 118),Z2992,Z2992⟩⟩,⟨⟨(R u38 Z267 38),(R Z4292 u86 86),(R u38 Z267 38),(R u38 Z267 38)⟩,⟨Z1261,(R (R Z5339 u86 86) u90 90),Z1261,Z1261⟩,⟨Z2143,(R (R Z6966 u44 44) u108 108),Z2143,Z2143⟩,⟨(R u63 Z3232 63),(R (R Z7685 u116 116) u118 118),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R Z562 u76 76),(R Z4514 u96 96),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1414,(R Z5457 u96 96),Z1414,Z1414⟩,⟨Z2378,Z7129,Z2378,Z2378⟩,⟨Z3489,(R (R Z7823 u44 44) u108 108),Z3489,Z3489⟩⟩,⟨⟨(R u15 Z761 15),(R (R Z4948 u76 76) u86 86),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1631,(R Z5731 u96 96),Z1631,Z1631⟩,⟨(R (R Z2593 u116 116) u118 118),(R (R Z7252 u44 44) u108 108),(R (R Z2593 u116 116) u118 118),(R (R Z2593 u116 116) u118 118)⟩,Z3704⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4130,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z1074 u86 86),(R Z5208 u90 90),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨(R u38 Z1944 38),(R Z6866 u116 116),(R u38 Z1944 38),(R u38 Z1944 38)⟩,⟨(R u63 Z3024 63),(R (R Z7519 u88 88) u116 116),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u72 Z386 72),Z4338,(R u72 Z386 72),(R u72 Z386 72)⟩,⟨Z1298,(R Z5359 u86 86),Z1298,Z1298⟩,⟨Z2181,Z6997,Z2181,Z2181⟩,⟨(R u63 Z3265 63),(R (R Z7726 u44 44) u108 108),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u79 Z646 79),Z4564,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1481,Z5490,Z1481,Z1481⟩,⟨(R u63 (R u15 Z2421 15) 63),(R (R Z7163 u44 44) u108 108),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,Z3542⟩,⟨⟨Z864,(R (R Z4980 u76 76) u96 96),Z864,Z864⟩,⟨Z1758,(R Z6359 u88 88),Z1758,Z1758⟩,⟨(R Z2670 u56 56),(R (R Z7290 u116 116) u118 118),(R Z2670 u56 56),(R Z2670 u56 56)⟩,Z3759⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4188,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1091,(R Z5260 u96 96),Z1091,Z1091⟩,⟨Z2025,Z6892,Z2025,Z2025⟩,⟨(R Z3119 u116 116),(R (R (R Z7557 u44 44) u88 88) u108 108),(R Z3119 u116 116),(R Z3119 u116 116)⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4380 u90 90) u96 96),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1364,(R Z5390 u86 86),Z1364,Z1364⟩,⟨Z2318,(R (R (R Z7029 u44 44) u108 108) u118 118),Z2318,Z2318⟩,⟨Z3322,(R (R Z7754 u44 44) u108 108),Z3322,Z3322⟩⟩,⟨⟨Z694,Z4676,Z694,Z694⟩,⟨Z1508,(R (R Z5537 u90 90) u96 96),Z1508,Z1508⟩,⟨(R u49 Z2514 49),Z7191,(R u49 Z2514 49),(R u49 Z2514 49)⟩,Z3579⟩,⟨⟨Z941,(R Z5062 u96 96),Z941,Z941⟩,⟨Z1815,Z6732,Z1815,Z1815⟩,⟨(R Z2775 u56 56),(R Z7350 u116 116),(R Z2775 u56 56),(R Z2775 u56 56)⟩,Z3811⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3880,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z980,Z5097,Z980,Z980⟩,⟨(R (R Z1865 u108 108) u116 116),(R Z6779 u88 88),(R (R Z1865 u108 108) u116 116),(R (R Z1865 u108 108) u116 116)⟩,⟨(R u113 Z2947 113),Z7436,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u1 Z212 1),(R (R Z4270 u86 86) u96 96),(R u1 Z212 1),(R u1 Z212 1)⟩,⟨(R Z1179 u88 88),(R Z5325 u86 86),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2107,(R Z6932 u88 88),Z2107,Z2107⟩,⟨Z3199,(R Z7649 u116 116),Z3199,Z3199⟩⟩,⟨⟨(R (R Z511 u76 76) u90 90),(R Z4470 u96 96),(R (R Z511 u76 76) u90 90),(R (R Z511 u76 76) u90 90)⟩,⟨Z1402,(R (R Z5420 u90 90) u96 96),Z1402,Z1402⟩,⟨(R u38 Z2359 38),(R Z7084 u88 88),(R u38 Z2359 38),(R u38 Z2359 38)⟩,⟨Z3437,Z7799,Z3437,Z3437⟩⟩,⟨⟨(R u15 Z728 15),(R Z4927 u76 76),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5657 u96 96),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2543 49),Z7226,(R u49 Z2543 49),(R u49 Z2543 49)⟩,Z3651⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4084 u76 76),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R (R Z1018 u88 88) u116 116),(R (R Z5194 u86 86) u90 90),(R (R Z1018 u88 88) u116 116),(R (R Z1018 u88 88) u116 116)⟩,⟨(R u38 Z1931 38),(R Z6837 u118 118),(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨Z3003,(R Z7490 u88 88),Z3003,Z3003⟩⟩,⟨⟨(R (R Z298 u86 86) u102 102),(R Z4300 u86 86),(R (R Z298 u86 86) u102 102),(R (R Z298 u86 86) u102 102)⟩,⟨(R Z1285 u90 90),(R Z5344 u86 86),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2153,(R (R Z6977 u44 44) u108 108),Z2153,Z2153⟩,⟨(R u127 Z3248 127),(R Z7695 u118 118),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R Z587 u44 44),(R Z4526 u96 96),(R Z587 u44 44),(R Z587 u44 44)⟩,⟨(R (R (R Z1443 u76 76) u90 90) u96 96),(R Z5462 u96 96),(R (R (R Z1443 u76 76) u90 90) u96 96),(R (R (R Z1443 u76 76) u90 90) u96 96)⟩,⟨Z2386,(R (R Z7140 u44 44) u108 108),Z2386,Z2386⟩,⟨Z3496,(R (R (R Z7834 u44 44) u108 108) u116 116),Z3496,Z3496⟩⟩,⟨⟨(R u15 Z768 15),(R (R Z4955 u76 76) u96 96),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5737 u96 96),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2598 49),(R (R Z7260 u44 44) u108 108),(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3716⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4140,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1079,Z5215,Z1079,Z1079⟩,⟨(R u38 Z1950 38),(R (R Z6877 u44 44) u108 108),(R u38 Z1950 38),(R u38 Z1950 38)⟩,⟨(R u127 Z3045 127),(R (R (R Z7526 u44 44) u88 88) u108 108),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u72 Z397 72),Z4352,(R u72 Z397 72),(R u72 Z397 72)⟩,⟨Z1303,(R (R Z5366 u86 86) u96 96),Z1303,Z1303⟩,⟨Z2187,(R Z7007 u118 118),Z2187,Z2187⟩,⟨(R u63 Z3271 63),(R Z7738 u116 116),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u79 Z657 79),Z4584,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1495,Z5504,Z1495,Z1495⟩,⟨(R u127 (R u79 Z2447 79) 127),(R (R Z7170 u116 116) u118 118),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,Z3550⟩,⟨⟨Z886,(R (R Z5002 u76 76) u96 96),Z886,Z886⟩,⟨(R Z1763 u102 102),(R (R Z6476 u44 44) u108 108),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨Z2700,(R Z7308 u88 88),Z2700,Z2700⟩,Z3763⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4192 u86 86),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1095,(R Z5264 u96 96),Z1095,Z1095⟩,⟨Z2030,(R Z6899 u118 118),Z2030,Z2030⟩,⟨Z3124,(R (R (R Z7564 u88 88) u116 116) u118 118),Z3124,Z3124⟩⟩,⟨⟨(R u65 Z452 65),(R Z4396 u90 90),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1375,(R Z5397 u86 86),Z1375,Z1375⟩,⟨Z2342,(R Z7035 u116 116),Z2342,Z2342⟩,⟨Z3326,(R (R (R Z7761 u44 44) u108 108) u118 118),Z3326,Z3326⟩⟩,⟨⟨Z702,Z4704,Z702,Z702⟩,⟨Z1512,(R Z5544 u90 90),Z1512,Z1512⟩,⟨(R u113 Z2526 113),(R Z7199 u116 116),(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3596⟩,⟨⟨Z951,(R (R Z5074 u86 86) u90 90),Z951,Z951⟩,⟨Z1821,Z6737,Z1821,Z1821⟩,⟨(R u127 (R u120 Z2837 120) 127),(R (R Z7357 u44 44) u108 108),(R u127 (R u120 Z2837 120) 127),(R u127 (R u120 Z2837 120) 127)⟩,Z3842⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3950,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z984,(R (R Z5104 u90 90) u96 96),Z984,Z984⟩,⟨(R u38 Z1873 38),Z6792,(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨Z2966,Z7443,Z2966,Z2966⟩⟩,⟨⟨(R u65 Z226 65),(R Z4274 u86 86),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1187,(R (R (R Z5329 u86 86) u90 90) u96 96),Z1187,Z1187⟩,⟨Z2112,(R Z6947 u88 88),Z2112,Z2112⟩,⟨Z3203,(R (R Z7662 u44 44) u108 108),Z3203,Z3203⟩⟩,⟨⟨(R u15 Z518 15),Z4484,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1406,(R Z5427 u90 90),Z1406,Z1406⟩,⟨(R u38 Z2363 38),(R (R Z7102 u44 44) u108 108),(R u38 Z2363 38),(R u38 Z2363 38)⟩,⟨Z3454,(R Z7806 u118 118),Z3454,Z3454⟩⟩,⟨⟨(R u79 Z742 79),(R (R (R Z4938 u76 76) u86 86) u90 90),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5710 u96 96),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2547 49),(R (R Z7233 u44 44) u108 108),(R u49 Z2547 49),(R u49 Z2547 49)⟩,Z3680⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4100 u76 76),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1023,(R Z5198 u86 86),Z1023,Z1023⟩,⟨(R u38 Z1936 38),(R (R Z6843 u44 44) u108 108),(R u38 Z1936 38),(R u38 Z1936 38)⟩,⟨(R Z3013 u90 90),(R Z7506 u88 88),(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨(R u79 (R u72 Z331 72) 79),(R Z4312 u86 86),(R u79 (R u72 Z331 72) 79),(R u79 (R u72 Z331 72) 79)⟩,⟨Z1290,(R Z5348 u86 86),Z1290,Z1290⟩,⟨(R Z2157 u44 44),Z6982,(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨(R u127 Z3252 127),(R (R Z7707 u44 44) u108 108),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R Z591 u44 44),(R Z4536 u96 96),(R Z591 u44 44),(R Z591 u44 44)⟩,⟨Z1452,Z5469,Z1452,Z1452⟩,⟨(R Z2395 u102 102),(R (R Z7147 u44 44) u108 108),(R Z2395 u102 102),(R Z2395 u102 102)⟩,⟨Z3506,(R (R Z7845 u44 44) u108 108),Z3506,Z3506⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R Z4961 u76 76),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5743 u96 96),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2634 113),(R (R Z7273 u44 44) u108 108),(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3722⟩⟩,⟨⟨⟨Z88,(R Z4148 u96 96),Z88,Z88⟩,⟨Z1083,(R Z5222 u90 90),Z1083,Z1083⟩,⟨Z1998,Z6884,Z1998,Z1998⟩,⟨Z3071,(R (R Z7537 u88 88) u118 118),Z3071,Z3071⟩⟩,⟨⟨(R (R u72 Z404 72) u88 88),Z4366,(R (R u72 Z404 72) u88 88),(R (R u72 Z404 72) u88 88)⟩,⟨Z1307,(R (R Z5371 u86 86) u96 96),Z1307,Z1307⟩,⟨(R Z2236 u108 108),Z7012,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u127 Z3293 127),(R (R Z7743 u44 44) u108 108),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨Z671,Z4636,Z671,Z671⟩,⟨Z1500,(R Z5519 u90 90),Z1500,Z1500⟩,⟨(R Z2477 u44 44),Z7176,(R Z2477 u44 44),(R Z2477 u44 44)⟩,Z3560⟩,⟨⟨(R (R Z911 u86 86) u90 90),(R (R Z5007 u76 76) u96 96),(R (R Z911 u86 86) u90 90),(R (R Z911 u86 86) u90 90)⟩,⟨Z1772,Z6720,Z1772,Z1772⟩,⟨(R u113 Z2738 113),(R (R (R Z7315 u44 44) u88 88) u108 108),(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3771⟩⟩,⟨⟨⟨Z156,Z4216,Z156,Z156⟩,⟨Z1129,Z5275,Z1129,Z1129⟩,⟨(R u38 Z2041 38),(R Z6903 u88 88),(R u38 Z2041 38),(R u38 Z2041 38)⟩,⟨(R u63 Z3128 63),Z7577,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z472,(R Z4414 u90 90),Z472,Z472⟩,⟨Z1389,(R Z5402 u86 86),Z1389,Z1389⟩,⟨Z2347,Z7045,Z2347,Z2347⟩,⟨Z3341,(R (R Z7766 u116 116) u118 118),Z3341,Z3341⟩⟩,⟨⟨Z707,Z4720,Z707,Z707⟩,⟨Z1516,(R Z5550 u90 90),Z1516,Z1516⟩,⟨(R u113 Z2530 113),(R Z7205 u88 88),(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3616⟩,⟨⟨Z966,(R Z5078 u86 86),Z966,Z966⟩,⟨Z1828,Z6747,Z1828,Z1828⟩,⟨(R u127 Z2852 127),(R Z7400 u88 88),(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z3860⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4060 u76 76) u86 86),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z988,(R Z5141 u96 96),Z988,Z988⟩,⟨(R Z1919 u102 102),(R (R Z6803 u88 88) u116 116),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨Z2981,(R Z7466 u118 118),Z2981,Z2981⟩⟩,⟨⟨(R u65 Z238 65),(R Z4284 u86 86),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1235,(R (R Z5334 u86 86) u90 90),Z1235,Z1235⟩,⟨Z2133,(R (R (R Z6954 u44 44) u88 88) u108 108),Z2133,Z2133⟩,⟨(R Z3224 u118 118),(R (R Z7678 u44 44) u108 108),(R Z3224 u118 118),(R Z3224 u118 118)⟩⟩,⟨⟨(R u79 Z551 79),Z4500,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1410,Z5439,Z1410,Z1410⟩,⟨Z2367,(R Z7116 u118 118),Z2367,Z2367⟩,⟨Z3462,(R (R Z7811 u44 44) u108 108),Z3462,Z3462⟩⟩,⟨⟨(R u79 Z748 79),(R (R Z4944 u76 76) u86 86),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1627,(R Z5716 u96 96),Z1627,Z1627⟩,⟨(R u49 Z2551 49),Z7241,(R u49 Z2551 49),(R u49 Z2551 49)⟩,Z3686⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4118 u76 76),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1063,(R Z5203 u86 86),Z1063,Z1063⟩,⟨(R u38 Z1940 38),(R (R Z6851 u44 44) u108 108),(R u38 Z1940 38),(R u38 Z1940 38)⟩,⟨(R Z3017 u90 90),(R Z7512 u88 88),(R Z3017 u90 90),(R Z3017 u90 90)⟩⟩,⟨⟨(R u79 Z343 79),Z4324,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1294,(R Z5353 u86 86),Z1294,Z1294⟩,⟨Z2167,(R Z6990 u118 118),Z2167,Z2167⟩,⟨(R u127 Z3260 127),(R Z7716 u118 118),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u15 Z622 15),(R Z4548 u96 96),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1470,Z5483,Z1470,Z1470⟩,⟨(R Z2400 u102 102),(R (R Z7153 u44 44) u108 108),(R Z2400 u102 102),(R Z2400 u102 102)⟩,⟨Z3525,(R Z7851 u118 118),Z3525,Z3525⟩⟩,⟨⟨(R u113 (R u65 Z847 65) 113),(R (R Z4966 u76 76) u90 90),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨(R u38 Z1730 38),(R Z5749 u96 96),(R u38 Z1730 38),(R u38 Z1730 38)⟩,⟨Z2656,(R (R (R Z7284 u44 44) u108 108) u116 116),Z2656,Z2656⟩,Z3738⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4168,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1087,(R Z5236 u96 96),Z1087,Z1087⟩,⟨Z2006,Z6888,Z2006,Z2006⟩,⟨(R Z3095 u44 44),(R Z7548 u88 88),(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨(R u1 Z415 1),(R Z4376 u90 90),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1341,(R Z5377 u86 86),Z1341,Z1341⟩,⟨Z2241,(R Z7020 u118 118),Z2241,Z2241⟩,⟨Z3317,(R (R Z7749 u44 44) u108 108),Z3317,Z3317⟩⟩,⟨⟨Z688,Z4656,Z688,Z688⟩,⟨Z1504,(R (R Z5532 u90 90) u96 96),Z1504,Z1504⟩,⟨(R Z2503 u108 108),(R Z7185 u116 116),(R Z2503 u108 108),(R Z2503 u108 108)⟩,Z3572⟩,⟨⟨Z917,(R Z5013 u76 76),Z917,Z917⟩,⟨Z1796,Z6727,Z1796,Z1796⟩,⟨(R u38 Z2761 38),Z7332,(R u38 Z2761 38),(R u38 Z2761 38)⟩,Z3794⟩⟩,⟨⟨⟨(R Z166 u8 8),(R Z4256 u86 86),(R Z166 u8 8),(R Z166 u8 8)⟩,⟨Z1153,(R Z5314 u86 86),Z1153,Z1153⟩,⟨(R u120 (R u72 Z2066 72) 120),Z6907,(R u120 (R u72 Z2066 72) 120),(R u120 (R u72 Z2066 72) 120)⟩,⟨(R u127 Z3154 127),(R (R Z7600 u44 44) u108 108),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z478,(R Z4428 u96 96),Z478,Z478⟩,⟨Z1394,(R Z5407 u86 86),Z1394,Z1394⟩,⟨Z2351,Z7052,Z2351,Z2351⟩,⟨Z3372,(R (R Z7777 u44 44) u108 108),Z3372,Z3372⟩⟩,⟨⟨Z716,(R Z4906 u76 76),Z716,Z716⟩,⟨Z1520,(R Z5579 u90 90),Z1520,Z1520⟩,⟨(R u113 Z2535 113),(R (R Z7212 u88 88) u116 116),(R u113 Z2535 113),(R u113 Z2535 113)⟩,Z3632⟩,⟨⟨Z971,(R Z5084 u86 86),Z971,Z971⟩,⟨Z1837,Z6752,Z1837,Z1837⟩,⟨(R u120 (R (R Z2910 u88 88) u116 116) 120),(R (R Z7408 u88 88) u116 116),(R u120 (R (R Z2910 u88 88) u116 116) 120),(R u120 (R (R Z2910 u88 88) u116 116) 120)⟩,Z3866⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3876,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z976,Z5092,Z976,Z976⟩,⟨Z1848,(R Z6776 u116 116),Z1848,Z1848⟩,⟨(R u49 Z2932 49),Z7423,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R Z191 u76 76),(R Z4266 u86 86),(R Z191 u76 76),(R Z191 u76 76)⟩,⟨Z1171,(R Z5320 u86 86),Z1171,Z1171⟩,⟨Z2083,Z6921,Z2083,Z2083⟩,⟨Z3194,Z7642,Z3194,Z3194⟩⟩,⟨⟨(R (R Z508 u76 76) u90 90),Z4456,(R (R Z508 u76 76) u90 90),(R (R Z508 u76 76) u90 90)⟩,⟨Z1399,(R Z5417 u86 86),Z1399,Z1399⟩,⟨(R u38 Z2356 38),Z7074,(R u38 Z2356 38),(R u38 Z2356 38)⟩,⟨Z3432,(R (R Z7790 u44 44) u108 108),Z3432,Z3432⟩⟩,⟨⟨Z721,(R (R Z4923 u76 76) u90 90),Z721,Z721⟩,⟨(R (R (R Z1552 u86 86) u90 90) u96 96),(R Z5607 u96 96),(R (R (R Z1552 u86 86) u90 90) u96 96),(R (R (R Z1552 u86 86) u90 90) u96 96)⟩,⟨(R u113 Z2540 113),Z7219,(R u113 Z2540 113),(R u113 Z2540 113)⟩,Z3644⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4076 u76 76),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1004,Z5156,Z1004,Z1004⟩,⟨(R u38 Z1928 38),(R Z6826 u116 116),(R u38 Z1928 38),(R u38 Z1928 38)⟩,⟨Z2994,(R (R Z7482 u44 44) u108 108),Z2994,Z2994⟩⟩,⟨⟨(R Z268 u8 8),(R Z4294 u86 86),(R Z268 u8 8),(R Z268 u8 8)⟩,⟨Z1273,(R Z5340 u86 86),Z1273,Z1273⟩,⟨Z2144,Z6971,Z2144,Z2144⟩,⟨(R u63 Z3233 63),(R Z7687 u118 118),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨Z567,(R Z4516 u96 96),Z567,Z567⟩,⟨Z1429,(R Z5458 u96 96),Z1429,Z1429⟩,⟨Z2380,(R (R Z7132 u44 44) u108 108),Z2380,Z2380⟩,⟨Z3491,(R (R (R Z7824 u44 44) u108 108) u116 116),Z3491,Z3491⟩⟩,⟨⟨(R u15 Z762 15),(R (R Z4950 u76 76) u86 86),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1659,(R Z5733 u96 96),Z1659,Z1659⟩,⟨Z2594,(R Z7255 u118 118),Z2594,Z2594⟩,Z3706⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4132,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1075,(R Z5211 u96 96),Z1075,Z1075⟩,⟨(R u38 Z1945 38),(R (R Z6874 u44 44) u108 108),(R u38 Z1945 38),(R u38 Z1945 38)⟩,⟨(R u63 Z3025 63),(R (R Z7520 u88 88) u118 118),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u72 Z390 72),Z4340,(R u72 Z390 72),(R u72 Z390 72)⟩,⟨Z1299,(R Z5362 u86 86),Z1299,Z1299⟩,⟨(R Z2183 u108 108),(R Z6999 u118 118),(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R u63 Z3267 63),(R (R Z7730 u116 116) u118 118),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u79 Z647 79),Z4568,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1482,Z5495,Z1482,Z1482⟩,⟨(R u127 (R u79 Z2437 79) 127),(R (R (R Z7164 u44 44) u108 108) u116 116),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,Z3545⟩,⟨⟨Z875,(R Z4989 u76 76),Z875,Z875⟩,⟨(R Z1759 u102 102),(R (R Z6473 u44 44) u108 108),(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨Z2671,Z7296,Z2671,Z2671⟩,Z3760⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4189 u86 86),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1092,(R Z5261 u96 96),Z1092,Z1092⟩,⟨Z2027,Z6893,Z2027,Z2027⟩,⟨(R (R Z3121 u108 108) u116 116),(R (R (R (R Z7558 u44 44) u88 88) u108 108) u116 116),(R (R Z3121 u108 108) u116 116),(R (R Z3121 u108 108) u116 116)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4384 u90 90),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1366,(R Z5393 u86 86),Z1366,Z1366⟩,⟨Z2319,(R (R Z7030 u44 44) u108 108),Z2319,Z2319⟩,⟨Z3323,Z7758,Z3323,Z3323⟩⟩,⟨⟨Z695,Z4680,Z695,Z695⟩,⟨Z1509,(R (R Z5538 u90 90) u96 96),Z1509,Z1509⟩,⟨(R u49 Z2515 49),Z7193,(R u49 Z2515 49),(R u49 Z2515 49)⟩,Z3589⟩,⟨⟨Z948,Z5063,Z948,Z948⟩,⟨Z1817,Z6733,Z1817,Z1817⟩,⟨Z2806,(R Z7351 u118 118),Z2806,Z2806⟩,Z3813⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3881,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z981,Z5098,Z981,Z981⟩,⟨(R (R Z1868 u108 108) u116 116),Z6782,(R (R Z1868 u108 108) u116 116),(R (R Z1868 u108 108) u116 116)⟩,⟨(R u113 Z2958 113),Z7437,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u1 Z213 1),(R (R Z4271 u86 86) u96 96),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R Z1180 u88 88),(R Z5326 u86 86),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2108,Z6935,Z2108,Z2108⟩,⟨Z3200,(R Z7650 u118 118),Z3200,Z3200⟩⟩,⟨⟨Z512,(R Z4472 u96 96),Z512,Z512⟩,⟨Z1403,(R Z5421 u90 90),Z1403,Z1403⟩,⟨Z2360,(R (R (R Z7090 u44 44) u88 88) u108 108),Z2360,Z2360⟩,⟨Z3446,(R Z7801 u118 118),Z3446,Z3446⟩⟩,⟨⟨(R u15 Z731 15),(R Z4935 u76 76),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5659 u96 96),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2544 49),Z7227,(R u49 Z2544 49),(R u49 Z2544 49)⟩,Z3654⟩⟩,⟨⟨⟨Z35,(R Z4092 u76 76),Z35,Z35⟩,⟨(R (R Z1019 u88 88) u116 116),(R Z5195 u86 86),(R (R Z1019 u88 88) u116 116),(R (R Z1019 u88 88) u116 116)⟩,⟨(R u38 Z1932 38),Z6838,(R u38 Z1932 38),(R u38 Z1932 38)⟩,⟨Z3005,(R (R (R Z7496 u44 44) u88 88) u108 108),Z3005,Z3005⟩⟩,⟨⟨(R u15 Z317 15),(R Z4306 u86 86),(R u15 Z317 15),(R u15 Z317 15)⟩,⟨(R Z1286 u90 90),(R Z5345 u86 86),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2154,(R Z6979 u116 116),Z2154,Z2154⟩,⟨(R u127 Z3249 127),Z7696,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R Z588 u44 44),(R Z4528 u96 96),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R (R Z1445 u76 76) u96 96),(R Z5463 u96 96),(R (R Z1445 u76 76) u96 96),(R (R Z1445 u76 76) u96 96)⟩,⟨Z2387,(R Z7143 u118 118),Z2387,Z2387⟩,⟨Z3498,(R (R Z7836 u44 44) u108 108),Z3498,Z3498⟩⟩,⟨⟨(R u79 (R u72 Z786 72) 79),(R Z4956 u76 76),(R u79 (R u72 Z786 72) 79),(R u79 (R u72 Z786 72) 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5739 u96 96),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2610 49),(R Z7263 u118 118),(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3718⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4142,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1080,Z5218,Z1080,Z1080⟩,⟨Z1977,(R (R Z6881 u116 116) u118 118),Z1977,Z1977⟩,⟨(R u127 Z3050 127),(R (R Z7529 u88 88) u118 118),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R (R u72 Z400 72) u88 88),Z4354,(R (R u72 Z400 72) u88 88),(R (R u72 Z400 72) u88 88)⟩,⟨Z1304,(R (R Z5367 u86 86) u96 96),Z1304,Z1304⟩,⟨Z2189,Z7009,Z2189,Z2189⟩,⟨(R u63 Z3274 63),Z7740,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u79 Z658 79),Z4624,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1496,Z5505,Z1496,Z1496⟩,⟨Z2454,(R Z7172 u118 118),Z2454,Z2454⟩,Z3553⟩,⟨⟨Z887,(R (R Z5004 u76 76) u96 96),Z887,Z887⟩,⟨Z1765,Z6713,Z1765,Z1765⟩,⟨(R u49 Z2706 49),(R Z7309 u88 88),(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3764⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4200 u90 90),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1096,(R Z5266 u96 96),Z1096,Z1096⟩,⟨(R u38 Z2031 38),Z6900,(R u38 Z2031 38),(R u38 Z2031 38)⟩,⟨(R u63 Z3125 63),(R (R Z7566 u88 88) u118 118),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨Z459,(R Z4400 u90 90),Z459,Z459⟩,⟨Z1376,(R Z5398 u86 86),Z1376,Z1376⟩,⟨Z2343,(R Z7036 u118 118),Z2343,Z2343⟩,⟨Z3327,(R (R Z7762 u44 44) u108 108),Z3327,Z3327⟩⟩,⟨⟨Z703,Z4706,Z703,Z703⟩,⟨Z1513,(R Z5546 u90 90),Z1513,Z1513⟩,⟨(R u113 Z2527 113),(R Z7200 u118 118),(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3613⟩,⟨⟨Z960,(R Z5075 u86 86),Z960,Z960⟩,⟨Z1822,Z6740,Z1822,Z1822⟩,⟨(R u127 (R u120 Z2840 120) 127),(R (R (R Z7389 u44 44) u108 108) u116 116),(R u127 (R u120 Z2840 120) 127),(R u127 (R u120 Z2840 120) 127)⟩,Z3847⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4052 u76 76),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z985,(R Z5113 u90 90),Z985,Z985⟩,⟨(R u38 Z1874 38),(R Z6794 u88 88),(R u38 Z1874 38),(R u38 Z1874 38)⟩,⟨Z2976,(R (R Z7448 u44 44) u108 108),Z2976,Z2976⟩⟩,⟨⟨(R u65 Z227 65),(R Z4275 u86 86),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1193,(R (R Z5330 u86 86) u90 90),Z1193,Z1193⟩,⟨Z2113,(R Z6948 u88 88),Z2113,Z2113⟩,⟨Z3213,Z7666,Z3213,Z3213⟩⟩,⟨⟨(R u15 Z519 15),Z4488,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1407,(R Z5429 u90 90),Z1407,Z1407⟩,⟨Z2364,(R Z7105 u118 118),Z2364,Z2364⟩,⟨Z3456,Z7807,Z3456,Z3456⟩⟩,⟨⟨(R u79 Z743 79),(R (R Z4939 u76 76) u86 86),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1621,(R Z5712 u96 96),Z1621,Z1621⟩,⟨(R u49 Z2548 49),(R Z7235 u116 116),(R u49 Z2548 49),(R u49 Z2548 49)⟩,Z3682⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4104 u76 76),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1025,(R Z5200 u86 86),Z1025,Z1025⟩,⟨(R u38 Z1937 38),(R Z6845 u116 116),(R u38 Z1937 38),(R u38 Z1937 38)⟩,⟨(R Z3014 u90 90),(R (R (R Z7507 u44 44) u88 88) u108 108),(R Z3014 u90 90),(R Z3014 u90 90)⟩⟩,⟨⟨(R u79 (R u72 Z334 72) 79),(R Z4314 u90 90),(R u79 (R u72 Z334 72) 79),(R u79 (R u72 Z334 72) 79)⟩,⟨Z1291,(R Z5350 u86 86),Z1291,Z1291⟩,⟨(R Z2158 u44 44),Z6984,(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨(R u127 Z3253 127),(R Z7710 u118 118),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z618,(R Z4538 u96 96),Z618,Z618⟩,⟨Z1454,Z5471,Z1454,Z1454⟩,⟨(R Z2396 u102 102),Z7148,(R Z2396 u102 102),(R Z2396 u102 102)⟩,⟨Z3517,(R (R (R (R Z7846 u44 44) u108 108) u116 116) u118 118),Z3517,Z3517⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z4962 u76 76),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5745 u96 96),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2635 113),(R Z7276 u118 118),(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3733⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4152,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1084,(R (R Z5224 u90 90) u96 96),Z1084,Z1084⟩,⟨Z2001,Z6885,Z2001,Z2001⟩,⟨Z3073,(R (R (R Z7541 u44 44) u88 88) u108 108),Z3073,Z3073⟩⟩,⟨⟨(R (R u72 Z405 72) u88 88),Z4368,(R (R u72 Z405 72) u88 88),(R (R u72 Z405 72) u88 88)⟩,⟨Z1308,(R (R Z5372 u86 86) u96 96),Z1308,Z1308⟩,⟨(R Z2237 u108 108),(R Z7014 u118 118),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u127 (R u120 Z3295 120) 127),Z7744,(R u127 (R u120 Z3295 120) 127),(R u127 (R u120 Z3295 120) 127)⟩⟩,⟨⟨Z676,Z4644,Z676,Z676⟩,⟨Z1501,(R (R Z5521 u90 90) u96 96),Z1501,Z1501⟩,⟨Z2478,Z7177,Z2478,Z2478⟩,Z3561⟩,⟨⟨(R (R Z912 u86 86) u90 90),(R (R Z5008 u76 76) u96 96),(R (R Z912 u86 86) u90 90),(R (R Z912 u86 86) u90 90)⟩,⟨Z1786,Z6722,Z1786,Z1786⟩,⟨(R u113 Z2739 113),(R (R Z7317 u88 88) u116 116),(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3773⟩⟩,⟨⟨⟨Z161,Z4228,Z161,Z161⟩,⟨Z1130,Z5309,Z1130,Z1130⟩,⟨(R u72 Z2063 72),Z6904,(R u72 Z2063 72),(R u72 Z2063 72)⟩,⟨(R u63 Z3140 63),Z7587,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z473,(R Z4416 u90 90),Z473,Z473⟩,⟨Z1390,(R Z5403 u86 86),Z1390,Z1390⟩,⟨Z2348,Z7046,Z2348,Z2348⟩,⟨Z3352,(R Z7767 u116 116),Z3352,Z3352⟩⟩,⟨⟨Z709,Z4730,Z709,Z709⟩,⟨Z1517,(R Z5564 u90 90),Z1517,Z1517⟩,⟨(R u113 Z2531 113),(R Z7206 u88 88),(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3618⟩,⟨⟨Z967,(R Z5080 u86 86),Z967,Z967⟩,⟨Z1830,Z6748,Z1830,Z1830⟩,⟨(R u120 (R (R (R Z2907 u88 88) u116 116) u118 118) 120),(R Z7402 u88 88),(R u120 (R (R (R Z2907 u88 88) u116 116) u118 118) 120),(R u120 (R (R (R Z2907 u88 88) u116 116) u118 118) 120)⟩,Z3861⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4062 u76 76),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z989,(R Z5143 u96 96),Z989,Z989⟩,⟨(R Z1920 u102 102),(R (R Z6804 u88 88) u118 118),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨Z2984,(R (R Z7469 u44 44) u108 108),Z2984,Z2984⟩⟩,⟨⟨(R u65 Z239 65),(R Z4286 u86 86),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1236,(R (R Z5335 u86 86) u90 90),Z1236,Z1236⟩,⟨Z2134,(R (R Z6956 u88 88) u116 116),Z2134,Z2134⟩,⟨(R Z3225 u118 118),(R (R (R Z7679 u44 44) u108 108) u116 116),(R Z3225 u118 118),(R Z3225 u118 118)⟩⟩,⟨⟨(R u79 Z555 79),Z4508,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1411,Z5450,Z1411,Z1411⟩,⟨(R u38 Z2368 38),(R (R Z7123 u44 44) u108 108),(R u38 Z2368 38),(R u38 Z2368 38)⟩,⟨Z3465,(R Z7813 u118 118),Z3465,Z3465⟩⟩,⟨⟨(R u79 Z751 79),(R (R Z4945 u76 76) u86 86),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1628,(R Z5725 u96 96),Z1628,Z1628⟩,⟨(R u113 Z2575 113),(R (R Z7243 u44 44) u108 108),(R u113 Z2575 113),(R u113 Z2575 113)⟩,Z3697⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4120 u76 76),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1070 u86 86),(R Z5204 u86 86),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R u38 Z1941 38),(R Z6853 u116 116),(R u38 Z1941 38),(R u38 Z1941 38)⟩,⟨Z3018,(R Z7513 u88 88),Z3018,Z3018⟩⟩,⟨⟨(R u79 Z346 79),(R Z4326 u96 96),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1295,(R Z5355 u86 86),Z1295,Z1295⟩,⟨Z2172,Z6993,Z2172,Z2172⟩,⟨(R u127 Z3261 127),(R (R Z7718 u44 44) u108 108),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u15 Z634 15),(R Z4550 u96 96),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1471,Z5484,Z1471,Z1471⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z7156 u118 118),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3528,(R (R Z7852 u116 116) u118 118),Z3528,Z3528⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R (R (R Z4968 u76 76) u90 90) u96 96),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1736,(R Z5752 u96 96),Z1736,Z1736⟩,⟨Z2667,(R (R (R Z7285 u44 44) u108 108) u118 118),Z2667,Z2667⟩,Z3739⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4176,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1088,Z5237,Z1088,Z1088⟩,⟨Z2009,Z6889,Z2009,Z2009⟩,⟨(R Z3096 u44 44),(R (R Z7550 u88 88) u118 118),(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨(R u1 Z426 1),(R (R Z4377 u90 90) u96 96),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1343,(R Z5378 u86 86),Z1343,Z1343⟩,⟨Z2295,(R (R Z7022 u44 44) u108 108),Z2295,Z2295⟩,⟨Z3318,(R Z7751 u116 116),Z3318,Z3318⟩⟩,⟨⟨Z689,Z4660,Z689,Z689⟩,⟨Z1505,(R (R Z5534 u90 90) u96 96),Z1505,Z1505⟩,⟨Z2504,(R Z7186 u118 118),Z2504,Z2504⟩,Z3574⟩,⟨⟨Z922,(R Z5016 u76 76),Z922,Z922⟩,⟨Z1812,(R Z6729 u118 118),Z1812,Z1812⟩,⟨Z2762,(R (R Z7338 u44 44) u108 108),Z2762,Z2762⟩,Z3795⟩⟩,⟨⟨⟨(R Z167 u8 8),(R (R Z4258 u86 86) u90 90),(R Z167 u8 8),(R Z167 u8 8)⟩,⟨Z1154,(R Z5315 u86 86),Z1154,Z1154⟩,⟨(R u120 Z2073 120),Z6908,(R u120 Z2073 120),(R u120 Z2073 120)⟩,⟨(R u127 Z3162 127),(R (R (R Z7624 u44 44) u108 108) u116 116),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z483,Z4432,Z483,Z483⟩,⟨Z1395,(R Z5408 u86 86),Z1395,Z1395⟩,⟨Z2352,(R Z7054 u88 88),Z2352,Z2352⟩,⟨Z3412,(R Z7779 u116 116),Z3412,Z3412⟩⟩,⟨⟨Z717,(R (R Z4910 u76 76) u96 96),Z717,Z717⟩,⟨Z1536,(R Z5582 u90 90),Z1536,Z1536⟩,⟨(R u113 Z2536 113),(R (R Z7213 u88 88) u118 118),(R u113 Z2536 113),(R u113 Z2536 113)⟩,Z3633⟩,⟨⟨Z972,(R Z5086 u86 86),Z972,Z972⟩,⟨(R Z1840 u44 44),(R (R Z6759 u44 44) u108 108),(R Z1840 u44 44),(R Z1840 u44 44)⟩,⟨(R u120 (R (R (R Z2911 u88 88) u116 116) u118 118) 120),(R (R Z7409 u88 88) u118 118),(R u120 (R (R (R Z2911 u88 88) u116 116) u118 118) 120),(R u120 (R (R (R Z2911 u88 88) u116 116) u118 118) 120)⟩,Z3868⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3878,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z977,Z5094,Z977,Z977⟩,⟨Z1851,(R Z6777 u118 118),Z1851,Z1851⟩,⟨(R u113 Z2943 113),(R (R Z7429 u44 44) u108 108),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨Z194,(R Z4268 u86 86),Z194,Z194⟩,⟨(R Z1176 u88 88),(R Z5321 u86 86),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2084,(R Z6930 u118 118),Z2084,Z2084⟩,⟨Z3195,Z7643,Z3195,Z3195⟩⟩,⟨⟨(R (R Z509 u76 76) u90 90),Z4466,(R (R Z509 u76 76) u90 90),(R (R Z509 u76 76) u90 90)⟩,⟨Z1400,(R Z5418 u90 90),Z1400,Z1400⟩,⟨(R u38 Z2357 38),(R (R Z7077 u44 44) u108 108),(R u38 Z2357 38),(R u38 Z2357 38)⟩,⟨Z3433,Z7793,Z3433,Z3433⟩⟩,⟨⟨(R u15 Z726 15),(R Z4924 u76 76),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5653 u96 96),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨Z2541,Z7220,Z2541,Z2541⟩,Z3647⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4078 u76 76) u96 96),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1010,Z5186,Z1010,Z1010⟩,⟨(R u38 Z1929 38),(R Z6827 u118 118),(R u38 Z1929 38),(R u38 Z1929 38)⟩,⟨Z2997,(R Z7484 u118 118),Z2997,Z2997⟩⟩,⟨⟨(R u72 Z275 72),(R Z4296 u86 86),(R u72 Z275 72),(R u72 Z275 72)⟩,⟨Z1274,(R (R Z5341 u86 86) u96 96),Z1274,Z1274⟩,⟨Z2145,Z6972,Z2145,Z2145⟩,⟨(R u63 Z3237 63),Z7689,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z579,(R Z4522 u96 96),Z579,Z579⟩,⟨(R (R (R Z1441 u76 76) u90 90) u96 96),(R Z5459 u96 96),(R (R (R Z1441 u76 76) u90 90) u96 96),(R (R (R Z1441 u76 76) u90 90) u96 96)⟩,⟨Z2381,(R Z7135 u118 118),Z2381,Z2381⟩,⟨Z3493,(R (R Z7826 u44 44) u108 108),Z3493,Z3493⟩⟩,⟨⟨(R u15 Z764 15),(R (R Z4951 u76 76) u86 86),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5734 u96 96),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2595 49),Z7256,(R u49 Z2595 49),(R u49 Z2595 49)⟩,Z3710⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4134 u90 90),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1077,Z5212,Z1077,Z1077⟩,⟨(R u38 Z1946 38),(R (R (R Z6875 u44 44) u108 108) u116 116),(R u38 Z1946 38),(R u38 Z1946 38)⟩,⟨(R u63 Z3031 63),(R Z7521 u88 88),(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R u72 Z392 72),Z4348,(R u72 Z392 72),(R u72 Z392 72)⟩,⟨Z1301,(R (R Z5363 u86 86) u96 96),Z1301,Z1301⟩,⟨(R Z2184 u108 108),Z7000,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R u63 Z3268 63),Z7734,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u79 Z648 79),Z4572,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1490,Z5499,Z1490,Z1490⟩,⟨(R u127 (R u79 Z2443 79) 127),(R (R (R Z7165 u44 44) u108 108) u118 118),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,Z3546⟩,⟨⟨Z881,(R (R Z4991 u76 76) u96 96),Z881,Z881⟩,⟨(R Z1760 u102 102),(R (R Z6474 u44 44) u108 108),(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨(R Z2672 u56 56),(R (R Z7302 u44 44) u108 108),(R Z2672 u56 56),(R Z2672 u56 56)⟩,Z3761⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4190 u86 86),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1093,(R Z5262 u96 96),Z1093,Z1093⟩,⟨Z2028,(R (R Z6896 u44 44) u108 108),Z2028,Z2028⟩,⟨(R (R Z3122 u108 108) u116 116),(R (R (R (R Z7559 u44 44) u88 88) u108 108) u118 118),(R (R Z3122 u108 108) u116 116),(R (R Z3122 u108 108) u116 116)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4392 u90 90),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1369,(R Z5395 u86 86),Z1369,Z1369⟩,⟨Z2321,(R Z7032 u118 118),Z2321,Z2321⟩,⟨Z3324,(R (R Z7759 u44 44) u108 108),Z3324,Z3324⟩⟩,⟨⟨Z696,Z4692,Z696,Z696⟩,⟨Z1510,(R (R Z5540 u90 90) u96 96),Z1510,Z1510⟩,⟨(R u49 Z2524 49),Z7195,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3591⟩,⟨⟨Z949,Z5072,Z949,Z949⟩,⟨Z1818,Z6735,Z1818,Z1818⟩,⟨(R u63 Z2826 63),Z7352,(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3882,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z982,Z5100,Z982,Z982⟩,⟨(R (R Z1869 u108 108) u116 116),(R (R Z6788 u44 44) u108 108),(R (R Z1869 u108 108) u116 116),(R (R Z1869 u108 108) u116 116)⟩,⟨Z2961,(R Z7441 u116 116),Z2961,Z2961⟩⟩,⟨⟨(R u65 Z221 65),(R (R Z4272 u86 86) u96 96),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1183,(R (R Z5327 u86 86) u90 90),Z1183,Z1183⟩,⟨Z2109,Z6936,Z2109,Z2109⟩,⟨Z3201,(R (R Z7655 u44 44) u108 108),Z3201,Z3201⟩⟩,⟨⟨(R u15 Z513 15),Z4476,(R u15 Z513 15),(R u15 Z513 15)⟩,⟨Z1404,(R Z5423 u90 90),Z1404,Z1404⟩,⟨Z2361,(R (R Z7093 u88 88) u118 118),Z2361,Z2361⟩,⟨Z3451,(R (R Z7803 u44 44) u108 108),Z3451,Z3451⟩⟩,⟨⟨(R u15 Z735 15),(R Z4936 u76 76),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5661 u96 96),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2545 49),Z7230,(R u49 Z2545 49),(R u49 Z2545 49)⟩,Z3656⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4096 u76 76),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R Z1021 u88 88) u116 116),(R Z5196 u86 86),(R (R Z1021 u88 88) u116 116),(R (R Z1021 u88 88) u116 116)⟩,⟨(R u38 Z1933 38),Z6839,(R u38 Z1933 38),(R u38 Z1933 38)⟩,⟨Z3008,(R Z7503 u88 88),Z3008,Z3008⟩⟩,⟨⟨(R u15 Z320 15),(R Z4308 u86 86),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1287,(R Z5346 u86 86),Z1287,Z1287⟩,⟨Z2155,(R Z6980 u118 118),Z2155,Z2155⟩,⟨(R u127 Z3250 127),(R Z7703 u118 118),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R Z589 u44 44),(R Z4532 u96 96),(R Z589 u44 44),(R Z589 u44 44)⟩,⟨(R (R (R Z1446 u76 76) u90 90) u96 96),Z5466,(R (R (R Z1446 u76 76) u90 90) u96 96),(R (R (R Z1446 u76 76) u90 90) u96 96)⟩,⟨Z2390,Z7144,Z2390,Z2390⟩,⟨Z3500,(R (R (R Z7843 u44 44) u108 108) u116 116),Z3500,Z3500⟩⟩,⟨⟨(R u79 Z788 79),(R Z4958 u76 76),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5741 u96 96),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2632 113),(R (R Z7267 u44 44) u108 108),(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3719⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4144,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1081,Z5220,Z1081,Z1081⟩,⟨Z1978,(R Z6882 u116 116),Z1978,Z1978⟩,⟨(R u127 Z3051 127),(R Z7530 u88 88),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R (R u72 Z402 72) u88 88),Z4356,(R (R u72 Z402 72) u88 88),(R (R u72 Z402 72) u88 88)⟩,⟨Z1305,(R (R Z5368 u86 86) u96 96),Z1305,Z1305⟩,⟨(R Z2212 u44 44),Z7010,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u127 Z3291 127),Z7741,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u79 Z659 79),Z4628,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1497,Z5508,Z1497,Z1497⟩,⟨(R Z2475 u44 44),Z7173,(R Z2475 u44 44),(R Z2475 u44 44)⟩,Z3555⟩,⟨⟨Z888,(R (R Z5005 u76 76) u96 96),Z888,Z888⟩,⟨Z1770,(R Z6717 u88 88),Z1770,Z1770⟩,⟨(R u49 Z2707 49),(R Z7310 u88 88),(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3765⟩⟩,⟨⟨⟨Z141,(R Z4210 u96 96),Z141,Z141⟩,⟨Z1097,(R Z5267 u96 96),Z1097,Z1097⟩,⟨(R u38 Z2032 38),Z6901,(R u38 Z2032 38),(R u38 Z2032 38)⟩,⟨(R u63 Z3126 63),Z7567,(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨Z463,(R Z4404 u90 90),Z463,Z463⟩,⟨Z1381,(R Z5399 u86 86),Z1381,Z1381⟩,⟨Z2344,Z7040,Z2344,Z2344⟩,⟨Z3328,(R Z7764 u118 118),Z3328,Z3328⟩⟩,⟨⟨Z705,Z4708,Z705,Z705⟩,⟨Z1514,(R Z5547 u90 90),Z1514,Z1514⟩,⟨(R u113 Z2528 113),(R Z7203 u88 88),(R u113 Z2528 113),(R u113 Z2528 113)⟩,Z3614⟩,⟨⟨Z961,(R Z5076 u86 86),Z961,Z961⟩,⟨Z1824,(R (R Z6743 u44 44) u108 108),Z1824,Z1824⟩,⟨(R u127 (R u120 Z2841 120) 127),(R (R Z7391 u44 44) u108 108),(R u127 (R u120 Z2841 120) 127),(R u127 (R u120 Z2841 120) 127)⟩,Z3848⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4056 u76 76),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z986,(R Z5138 u96 96),Z986,Z986⟩,⟨(R u38 Z1879 38),(R Z6795 u88 88),(R u38 Z1879 38),(R u38 Z1879 38)⟩,⟨Z2977,(R Z7451 u118 118),Z2977,Z2977⟩⟩,⟨⟨(R u65 Z232 65),(R Z4276 u86 86),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R (R Z1205 u8 8) u56 56),(R (R Z5332 u86 86) u90 90),(R (R Z1205 u8 8) u56 56),(R (R Z1205 u8 8) u56 56)⟩,⟨Z2115,(R Z6949 u88 88),Z2115,Z2115⟩,⟨Z3219,(R (R Z7668 u44 44) u108 108),Z3219,Z3219⟩⟩,⟨⟨(R u15 Z531 15),Z4494,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1408,(R Z5430 u90 90),Z1408,Z1408⟩,⟨(R u38 Z2365 38),Z7106,(R u38 Z2365 38),(R u38 Z2365 38)⟩,⟨Z3458,(R (R Z7808 u44 44) u108 108),Z3458,Z3458⟩⟩,⟨⟨(R u79 Z744 79),(R (R (R Z4941 u76 76) u86 86) u96 96),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1623,(R Z5713 u96 96),Z1623,Z1623⟩,⟨(R u49 Z2549 49),(R Z7236 u118 118),(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3683⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4108 u76 76),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1046,(R Z5201 u86 86),Z1046,Z1046⟩,⟨(R u38 Z1938 38),Z6847,(R u38 Z1938 38),(R u38 Z1938 38)⟩,⟨(R Z3015 u90 90),(R (R Z7509 u88 88) u116 116),(R Z3015 u90 90),(R Z3015 u90 90)⟩⟩,⟨⟨(R u79 (R u72 Z335 72) 79),(R Z4316 u90 90),(R u79 (R u72 Z335 72) 79),(R u79 (R u72 Z335 72) 79)⟩,⟨Z1292,(R Z5351 u86 86),Z1292,Z1292⟩,⟨(R Z2159 u44 44),Z6985,(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R u127 Z3254 127),Z7711,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u15 Z619 15),(R Z4540 u96 96),(R u15 Z619 15),(R u15 Z619 15)⟩,⟨Z1464,Z5472,Z1464,Z1464⟩,⟨(R Z2398 u102 102),(R Z7150 u118 118),(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨Z3519,(R (R (R Z7847 u44 44) u108 108) u116 116),Z3519,Z3519⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z4964 u76 76),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u38 Z1723 38),(R Z5746 u96 96),(R u38 Z1723 38),(R u38 Z1723 38)⟩,⟨(R u113 Z2636 113),(R (R Z7278 u44 44) u108 108),(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3735⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4160,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1085,(R Z5225 u90 90),Z1085,Z1085⟩,⟨Z2002,Z6886,Z2002,Z2002⟩,⟨Z3086,(R (R Z7544 u88 88) u118 118),Z3086,Z3086⟩⟩,⟨⟨Z406,(R Z4372 u90 90),Z406,Z406⟩,⟨Z1311,(R Z5374 u86 86),Z1311,Z1311⟩,⟨(R Z2238 u108 108),Z7015,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u127 Z3296 127),(R Z7746 u118 118),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨Z677,Z4648,Z677,Z677⟩,⟨Z1502,(R Z5522 u90 90),Z1502,Z1502⟩,⟨(R Z2479 u44 44),Z7180,(R Z2479 u44 44),(R Z2479 u44 44)⟩,Z3564⟩,⟨⟨(R Z914 u90 90),(R (R Z5010 u76 76) u96 96),(R Z914 u90 90),(R Z914 u90 90)⟩,⟨Z1788,Z6723,Z1788,Z1788⟩,⟨(R u113 Z2743 113),Z7321,(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3774⟩⟩,⟨⟨⟨(R Z164 u8 8),Z4250,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨Z1141,Z5312,Z1141,Z1141⟩,⟨(R u120 Z2064 120),Z6905,(R u120 Z2064 120),(R u120 Z2064 120)⟩,⟨(R u127 Z3152 127),Z7590,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z474,(R Z4418 u90 90),Z474,Z474⟩,⟨Z1392,(R Z5404 u86 86),Z1392,Z1392⟩,⟨Z2349,(R (R Z7048 u44 44) u108 108),Z2349,Z2349⟩,⟨Z3357,(R Z7768 u118 118),Z3357,Z3357⟩⟩,⟨⟨Z714,Z4732,Z714,Z714⟩,⟨Z1518,(R Z5570 u90 90),Z1518,Z1518⟩,⟨(R u113 Z2532 113),(R Z7207 u88 88),(R u113 Z2532 113),(R u113 Z2532 113)⟩,Z3619⟩,⟨⟨Z969,(R Z5081 u86 86),Z969,Z969⟩,⟨Z1831,Z6749,Z1831,Z1831⟩,⟨(R u120 (R (R (R Z2908 u88 88) u116 116) u118 118) 120),(R Z7404 u88 88),(R u120 (R (R (R Z2908 u88 88) u116 116) u118 118) 120),(R u120 (R (R (R Z2908 u88 88) u116 116) u118 118) 120)⟩,Z3863⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4064 u76 76),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z990,(R Z5144 u96 96),Z990,Z990⟩,⟨(R Z1922 u102 102),Z6817,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨Z2989,(R Z7472 u118 118),Z2989,Z2989⟩⟩,⟨⟨Z247,(R Z4288 u86 86),Z247,Z247⟩,⟨Z1259,(R (R Z5336 u86 86) u90 90),Z1259,Z1259⟩,⟨Z2136,(R (R Z6957 u88 88) u118 118),Z2136,Z2136⟩,⟨Z3226,(R (R (R Z7680 u44 44) u108 108) u118 118),Z3226,Z3226⟩⟩,⟨⟨(R u79 Z556 79),Z4510,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1412,(R Z5454 u96 96),Z1412,Z1412⟩,⟨Z2375,(R Z7126 u118 118),Z2375,Z2375⟩,⟨Z3467,Z7814,Z3467,Z3467⟩⟩,⟨⟨(R u79 Z757 79),(R (R Z4946 u76 76) u86 86),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1629,(R Z5728 u96 96),Z1629,Z1629⟩,⟨(R u113 Z2576 113),(R Z7246 u118 118),(R u113 Z2576 113),(R u113 Z2576 113)⟩,Z3699⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4126 u86 86),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1071 u86 86),(R Z5206 u86 86),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨(R u38 Z1942 38),Z6855,(R u38 Z1942 38),(R u38 Z1942 38)⟩,⟨(R u63 Z3019 63),(R Z7514 u88 88),(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R u72 Z380 72),(R Z4328 u96 96),(R u72 Z380 72),(R u72 Z380 72)⟩,⟨Z1296,(R Z5356 u86 86),Z1296,Z1296⟩,⟨Z2179,Z6994,Z2179,Z2179⟩,⟨(R u127 Z3263 127),(R (R Z7723 u44 44) u108 108),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨Z643,(R Z4552 u96 96),Z643,Z643⟩,⟨Z1478,Z5486,Z1478,Z1478⟩,⟨(R u63 (R u15 Z2417 15) 63),Z7157,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,Z3536⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R (R Z4969 u76 76) u90 90),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1752,Z5767,Z1752,Z1752⟩,⟨(R Z2668 u56 56),(R (R Z7286 u44 44) u108 108),(R Z2668 u56 56),(R Z2668 u56 56)⟩,Z3756⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4184,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1089,Z5245,Z1089,Z1089⟩,⟨Z2010,Z6890,Z2010,Z2010⟩,⟨(R Z3097 u44 44),(R (R (R Z7552 u44 44) u88 88) u108 108),(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4378 u90 90) u96 96),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1355,(R Z5380 u86 86),Z1355,Z1355⟩,⟨Z2300,(R (R Z7027 u44 44) u108 108),Z2300,Z2300⟩,⟨Z3319,(R Z7752 u118 118),Z3319,Z3319⟩⟩,⟨⟨Z692,Z4668,Z692,Z692⟩,⟨Z1506,(R (R Z5535 u90 90) u96 96),Z1506,Z1506⟩,⟨(R Z2505 u108 108),(R Z7188 u88 88),(R Z2505 u108 108),(R Z2505 u108 108)⟩,Z3575⟩,⟨⟨Z935,(R Z5017 u76 76),Z935,Z935⟩,⟨Z1813,Z6730,Z1813,Z1813⟩,⟨(R u38 Z2770 38),(R Z7340 u116 116),(R u38 Z2770 38),(R u38 Z2770 38)⟩,Z3799⟩⟩,⟨⟨⟨(R u72 Z173 72),(R (R Z4260 u86 86) u90 90),(R u72 Z173 72),(R u72 Z173 72)⟩,⟨Z1155,(R (R Z5316 u86 86) u96 96),Z1155,Z1155⟩,⟨(R u72 Z2074 72),(R (R Z6912 u44 44) u108 108),(R u72 Z2074 72),(R u72 Z2074 72)⟩,⟨(R u127 Z3166 127),Z7636,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z484,Z4440,Z484,Z484⟩,⟨Z1396,(R Z5410 u86 86),Z1396,Z1396⟩,⟨(R u38 Z2353 38),Z7057,(R u38 Z2353 38),(R u38 Z2353 38)⟩,⟨Z3417,(R (R Z7782 u44 44) u108 108),Z3417,Z3417⟩⟩,⟨⟨Z718,(R Z4917 u76 76),Z718,Z718⟩,⟨(R (R (R Z1547 u86 86) u90 90) u96 96),(R Z5586 u90 90),(R (R (R Z1547 u86 86) u90 90) u96 96),(R (R (R Z1547 u86 86) u90 90) u96 96)⟩,⟨(R u113 Z2537 113),Z7215,(R u113 Z2537 113),(R u113 Z2537 113)⟩,Z3639⟩,⟨⟨Z973,(R Z5087 u86 86),Z973,Z973⟩,⟨(R Z1843 u44 44),(R Z6761 u116 116),(R Z1843 u44 44),(R Z1843 u44 44)⟩,⟨Z2912,(R Z7410 u88 88),Z2912,Z2912⟩,Z3873⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3879,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z979,Z5095,Z979,Z979⟩,⟨Z1857,Z6778,Z1857,Z1857⟩,⟨(R u113 Z2946 113),Z7434,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u1 Z200 1),(R (R Z4269 u86 86) u96 96),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R Z1177 u88 88),(R Z5323 u86 86),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2104,Z6931,Z2104,Z2104⟩,⟨Z3198,(R (R Z7647 u44 44) u108 108),Z3198,Z3198⟩⟩,⟨⟨(R Z510 u90 90),Z4468,(R Z510 u90 90),(R Z510 u90 90)⟩,⟨Z1401,(R Z5419 u90 90),Z1401,Z1401⟩,⟨Z2358,(R Z7080 u118 118),Z2358,Z2358⟩,⟨Z3434,(R (R Z7798 u44 44) u108 108),Z3434,Z3434⟩⟩,⟨⟨(R u15 Z727 15),(R (R Z4926 u76 76) u96 96),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5655 u96 96),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2542 49),(R (R Z7222 u44 44) u108 108),(R u49 Z2542 49),(R u49 Z2542 49)⟩,Z3649⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4080 u76 76) u96 96),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1017 u88 88),(R Z5193 u86 86),(R Z1017 u88 88),(R Z1017 u88 88)⟩,⟨(R u38 Z1930 38),Z6828,(R u38 Z1930 38),(R u38 Z1930 38)⟩,⟨Z3002,(R (R Z7486 u116 116) u118 118),Z3002,Z3002⟩⟩,⟨⟨(R u72 Z284 72),(R Z4298 u86 86),(R u72 Z284 72),(R u72 Z284 72)⟩,⟨(R Z1283 u90 90),(R Z5342 u86 86),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2146,Z6973,Z2146,Z2146⟩,⟨(R u63 Z3247 63),(R (R Z7692 u44 44) u108 108),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z586,(R Z4524 u96 96),Z586,Z586⟩,⟨(R (R Z1442 u90 90) u96 96),(R Z5460 u96 96),(R (R Z1442 u90 90) u96 96),(R (R Z1442 u90 90) u96 96)⟩,⟨Z2384,Z7137,Z2384,Z2384⟩,⟨Z3495,(R (R Z7833 u44 44) u108 108),Z3495,Z3495⟩⟩,⟨⟨(R u15 Z765 15),(R (R Z4952 u76 76) u90 90),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5736 u96 96),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2597 49),Z7257,(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3713⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4136 u90 90),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1078,Z5214,Z1078,Z1078⟩,⟨(R u38 Z1948 38),(R (R (R Z6876 u44 44) u108 108) u118 118),(R u38 Z1948 38),(R u38 Z1948 38)⟩,⟨(R u63 Z3037 63),(R Z7523 u88 88),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u72 Z394 72),Z4350,(R u72 Z394 72),(R u72 Z394 72)⟩,⟨Z1302,(R (R Z5365 u86 86) u96 96),Z1302,Z1302⟩,⟨(R Z2186 u108 108),(R (R Z7004 u44 44) u108 108),(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R u63 Z3270 63),(R (R Z7736 u44 44) u108 108),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u79 Z656 79),Z4576,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1494,Z5501,Z1494,Z1494⟩,⟨(R u127 (R u79 Z2446 79) 127),(R (R Z7166 u44 44) u108 108),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,Z3547⟩,⟨⟨Z882,(R Z4992 u76 76),Z882,Z882⟩,⟨(R Z1761 u102 102),(R (R Z6475 u44 44) u108 108),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R Z2673 u56 56),(R Z7305 u118 118),(R Z2673 u56 56),(R Z2673 u56 56)⟩,Z3762⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4191 u86 86),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1094,(R Z5263 u96 96),Z1094,Z1094⟩,⟨Z2029,(R Z6898 u116 116),Z2029,Z2029⟩,⟨(R (R Z3123 u108 108) u116 116),(R (R (R Z7560 u44 44) u88 88) u108 108),(R (R Z3123 u108 108) u116 116),(R (R Z3123 u108 108) u116 116)⟩⟩,⟨⟨(R u65 Z449 65),(R Z4393 u90 90),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1370,(R Z5396 u86 86),Z1370,Z1370⟩,⟨Z2326,(R (R Z7034 u116 116) u118 118),Z2326,Z2326⟩,⟨Z3325,(R (R (R Z7760 u44 44) u108 108) u116 116),Z3325,Z3325⟩⟩,⟨⟨Z697,Z4696,Z697,Z697⟩,⟨Z1511,(R (R Z5541 u90 90) u96 96),Z1511,Z1511⟩,⟨(R u113 Z2525 113),(R (R Z7197 u44 44) u108 108),(R u113 Z2525 113),(R u113 Z2525 113)⟩,Z3595⟩,⟨⟨Z950,(R Z5073 u86 86),Z950,Z950⟩,⟨Z1819,Z6736,Z1819,Z1819⟩,⟨(R u127 (R u120 Z2834 120) 127),Z7355,(R u127 (R u120 Z2834 120) 127),(R u127 (R u120 Z2834 120) 127)⟩,Z3830⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3886,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z983,Z5101,Z983,Z983⟩,⟨Z1871,(R Z6791 u118 118),Z1871,Z1871⟩,⟨Z2965,(R Z7442 u118 118),Z2965,Z2965⟩⟩,⟨⟨(R u65 Z225 65),(R Z4273 u86 86),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1184,(R (R Z5328 u86 86) u90 90),Z1184,Z1184⟩,⟨Z2110,(R Z6944 u118 118),Z2110,Z2110⟩,⟨Z3202,(R Z7658 u118 118),Z3202,Z3202⟩⟩,⟨⟨(R u15 Z517 15),Z4482,(R u15 Z517 15),(R u15 Z517 15)⟩,⟨Z1405,(R Z5424 u90 90),Z1405,Z1405⟩,⟨(R u38 Z2362 38),(R Z7094 u88 88),(R u38 Z2362 38),(R u38 Z2362 38)⟩,⟨Z3452,Z7804,Z3452,Z3452⟩⟩,⟨⟨(R u15 Z741 15),(R (R Z4937 u76 76) u86 86),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5709 u96 96),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2546 49),Z7231,(R u49 Z2546 49),(R u49 Z2546 49)⟩,Z3672⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4098 u76 76),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R Z1022 u88 88) u116 116),(R (R Z5197 u86 86) u96 96),(R (R Z1022 u88 88) u116 116),(R (R Z1022 u88 88) u116 116)⟩,⟨(R u38 Z1934 38),Z6841,(R u38 Z1934 38),(R u38 Z1934 38)⟩,⟨Z3012,(R Z7504 u88 88),Z3012,Z3012⟩⟩,⟨⟨(R u79 (R u72 Z328 72) 79),(R Z4310 u86 86),(R u79 (R u72 Z328 72) 79),(R u79 (R u72 Z328 72) 79)⟩,⟨Z1289,(R Z5347 u86 86),Z1289,Z1289⟩,⟨Z2156,Z6981,Z2156,Z2156⟩,⟨(R u127 Z3251 127),Z7704,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R Z590 u44 44),(R Z4534 u96 96),(R Z590 u44 44),(R Z590 u44 44)⟩,⟨Z1447,Z5468,Z1447,Z1447⟩,⟨Z2393,Z7146,Z2393,Z2393⟩,⟨Z3505,(R (R (R Z7844 u44 44) u108 108) u118 118),Z3505,Z3505⟩⟩,⟨⟨(R u79 (R u72 Z793 72) 79),(R Z4959 u76 76),(R u79 (R u72 Z793 72) 79),(R u79 (R u72 Z793 72) 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5742 u96 96),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2633 113),(R Z7270 u118 118),(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3721⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4146 u96 96),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1082,Z5221,Z1082,Z1082⟩,⟨Z1990,(R Z6883 u118 118),Z1990,Z1990⟩,⟨(R u127 Z3063 127),(R (R (R Z7534 u44 44) u88 88) u108 108),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R (R u72 Z403 72) u88 88),Z4364,(R (R u72 Z403 72) u88 88),(R (R u72 Z403 72) u88 88)⟩,⟨Z1306,(R (R Z5369 u86 86) u96 96),Z1306,Z1306⟩,⟨(R Z2214 u44 44),(R (R Z7011 u44 44) u108 108),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u127 (R u120 Z3292 120) 127),Z7742,(R u127 (R u120 Z3292 120) 127),(R u127 (R u120 Z3292 120) 127)⟩⟩,⟨⟨(R u79 Z660 79),Z4632,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1499,(R (R Z5510 u90 90) u96 96),Z1499,Z1499⟩,⟨(R Z2476 u44 44),(R Z7174 u88 88),(R Z2476 u44 44),(R Z2476 u44 44)⟩,Z3559⟩,⟨⟨Z889,(R (R Z5006 u76 76) u96 96),Z889,Z889⟩,⟨Z1771,Z6719,Z1771,Z1771⟩,⟨(R u49 Z2719 49),(R Z7311 u88 88),(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3767⟩⟩,⟨⟨⟨Z150,(R Z4212 u96 96),Z150,Z150⟩,⟨Z1098,Z5273,Z1098,Z1098⟩,⟨Z2035,Z6902,Z2035,Z2035⟩,⟨(R u63 Z3127 63),(R (R Z7573 u44 44) u108 108),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z471,(R Z4408 u90 90),Z471,Z471⟩,⟨Z1388,(R Z5401 u86 86),Z1388,Z1388⟩,⟨Z2345,Z7044,Z2345,Z2345⟩,⟨Z3331,Z7765,Z3331,Z3331⟩⟩,⟨⟨Z706,Z4716,Z706,Z706⟩,⟨Z1515,(R Z5549 u90 90),Z1515,Z1515⟩,⟨(R u113 Z2529 113),(R Z7204 u88 88),(R u113 Z2529 113),(R u113 Z2529 113)⟩,Z3615⟩,⟨⟨Z965,(R (R Z5077 u86 86) u96 96),Z965,Z965⟩,⟨Z1825,(R Z6746 u118 118),Z1825,Z1825⟩,⟨(R u127 Z2847 127),(R Z7397 u118 118),(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3849⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4058 u76 76) u86 86),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z987,(R Z5140 u96 96),Z987,Z987⟩,⟨(R Z1918 u102 102),(R (R (R Z6801 u44 44) u88 88) u108 108),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨Z2978,(R (R Z7456 u44 44) u108 108),Z2978,Z2978⟩⟩,⟨⟨(R u65 Z237 65),(R Z4282 u86 86),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R (R Z1208 u8 8) u56 56),(R (R Z5333 u86 86) u90 90),(R (R Z1208 u8 8) u56 56),(R (R Z1208 u8 8) u56 56)⟩,⟨Z2121,(R Z6951 u88 88),Z2121,Z2121⟩,⟨Z3222,(R (R Z7673 u44 44) u108 108),Z3222,Z3222⟩⟩,⟨⟨(R u79 Z550 79),Z4498,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1409,(R Z5432 u96 96),Z1409,Z1409⟩,⟨(R u38 Z2366 38),(R (R Z7113 u44 44) u108 108),(R u38 Z2366 38),(R u38 Z2366 38)⟩,⟨Z3460,(R (R (R Z7810 u44 44) u108 108) u118 118),Z3460,Z3460⟩⟩,⟨⟨(R u79 Z747 79),(R (R Z4942 u76 76) u86 86),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1624,(R Z5715 u96 96),Z1624,Z1624⟩,⟨(R u49 Z2550 49),Z7237,(R u49 Z2550 49),(R u49 Z2550 49)⟩,Z3684⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4116 u76 76),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1048,(R Z5202 u86 86),Z1048,Z1048⟩,⟨(R u38 Z1939 38),Z6849,(R u38 Z1939 38),(R u38 Z1939 38)⟩,⟨(R Z3016 u90 90),(R (R Z7510 u88 88) u118 118),(R Z3016 u90 90),(R Z3016 u90 90)⟩⟩,⟨⟨(R u79 Z340 79),Z4322,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1293,(R (R Z5352 u86 86) u96 96),Z1293,Z1293⟩,⟨(R Z2162 u44 44),(R Z6989 u116 116),(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨(R u127 Z3257 127),(R (R Z7713 u44 44) u108 108),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u15 Z621 15),(R Z4546 u96 96),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1465,Z5481,Z1465,Z1465⟩,⟨(R Z2399 u102 102),Z7151,(R Z2399 u102 102),(R Z2399 u102 102)⟩,⟨Z3524,(R (R (R Z7848 u44 44) u108 108) u118 118),Z3524,Z3524⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z4965 u76 76),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u38 Z1729 38),(R Z5748 u96 96),(R u38 Z1729 38),(R u38 Z1729 38)⟩,⟨Z2655,(R (R Z7283 u44 44) u108 108),Z2655,Z2655⟩,Z3737⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4164,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1086,(R Z5233 u90 90),Z1086,Z1086⟩,⟨Z2004,(R Z6887 u88 88),Z2004,Z2004⟩,⟨(R Z3094 u44 44),(R (R (R Z7547 u44 44) u88 88) u108 108),(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨(R u1 Z411 1),(R Z4374 u90 90),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1314,(R Z5375 u86 86),Z1314,Z1314⟩,⟨(R Z2240 u108 108),(R (R Z7017 u44 44) u108 108),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u127 (R u120 Z3298 120) 127),Z7747,(R u127 (R u120 Z3298 120) 127),(R u127 (R u120 Z3298 120) 127)⟩⟩,⟨⟨Z682,Z4652,Z682,Z682⟩,⟨Z1503,(R Z5530 u90 90),Z1503,Z1503⟩,⟨(R Z2502 u108 108),(R (R Z7183 u44 44) u108 108),(R Z2502 u108 108),(R Z2502 u108 108)⟩,Z3566⟩,⟨⟨(R (R Z915 u86 86) u90 90),(R (R Z5011 u76 76) u96 96),(R (R Z915 u86 86) u90 90),(R (R Z915 u86 86) u90 90)⟩,⟨Z1789,(R (R Z6726 u44 44) u108 108),Z1789,Z1789⟩,⟨(R u113 Z2745 113),(R (R Z7327 u44 44) u108 108),(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3793⟩⟩,⟨⟨⟨Z165,(R Z4254 u86 86),Z165,Z165⟩,⟨Z1142,(R (R Z5313 u86 86) u90 90),Z1142,Z1142⟩,⟨(R u72 Z2065 72),Z6906,(R u72 Z2065 72),(R u72 Z2065 72)⟩,⟨(R u127 Z3153 127),(R (R Z7592 u44 44) u108 108),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z475,(R Z4420 u90 90),Z475,Z475⟩,⟨Z1393,(R Z5406 u86 86),Z1393,Z1393⟩,⟨(R u38 Z2350 38),(R Z7051 u118 118),(R u38 Z2350 38),(R u38 Z2350 38)⟩,⟨Z3359,(R Z7774 u118 118),Z3359,Z3359⟩⟩,⟨⟨Z715,(R (R Z4905 u76 76) u86 86),Z715,Z715⟩,⟨Z1519,(R Z5575 u90 90),Z1519,Z1519⟩,⟨(R u113 Z2533 113),(R (R (R Z7210 u44 44) u88 88) u108 108),(R u113 Z2533 113),(R u113 Z2533 113)⟩,Z3620⟩,⟨⟨Z970,(R Z5082 u86 86),Z970,Z970⟩,⟨Z1834,(R Z6750 u88 88),Z1834,Z1834⟩,⟨(R u120 (R (R Z2909 u88 88) u118 118) 120),(R (R (R Z7406 u44 44) u88 88) u108 108),(R u120 (R (R Z2909 u88 88) u118 118) 120),(R u120 (R (R Z2909 u88 88) u118 118) 120)⟩,Z3864⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4068 u76 76) u90 90),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z998,(R Z5146 u96 96),Z998,Z998⟩,⟨(R u38 Z1925 38),Z6819,(R u38 Z1925 38),(R u38 Z1925 38)⟩,⟨Z2990,(R (R (R Z7480 u44 44) u108 108) u116 116),Z2990,Z2990⟩⟩,⟨⟨(R u38 Z256 38),(R Z4290 u86 86),(R u38 Z256 38),(R u38 Z256 38)⟩,⟨Z1260,(R (R Z5338 u86 86) u90 90),Z1260,Z1260⟩,⟨Z2141,(R Z6958 u88 88),Z2141,Z2141⟩,⟨(R Z3227 u118 118),(R (R Z7681 u44 44) u108 108),(R Z3227 u118 118),(R Z3227 u118 118)⟩⟩,⟨⟨(R u79 Z557 79),Z4512,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1413,(R Z5456 u96 96),Z1413,Z1413⟩,⟨Z2377,Z7127,Z2377,Z2377⟩,⟨Z3488,Z7822,Z3488,Z3488⟩⟩,⟨⟨(R u15 Z759 15),(R (R Z4947 u76 76) u86 86),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1630,(R Z5730 u96 96),Z1630,Z1630⟩,⟨(R u113 Z2577 113),Z7247,(R u113 Z2577 113),(R u113 Z2577 113)⟩,Z3703⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4128 u86 86),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1072 u86 86),(R Z5207 u86 86),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R u38 Z1943 38),(R Z6861 u118 118),(R u38 Z1943 38),(R u38 Z1943 38)⟩,⟨(R u63 Z3023 63),(R (R (R Z7517 u44 44) u88 88) u108 108),(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R u72 Z383 72),Z4332,(R u72 Z383 72),(R u72 Z383 72)⟩,⟨Z1297,(R Z5358 u86 86),Z1297,Z1297⟩,⟨Z2180,(R (R Z6996 u44 44) u108 108),Z2180,Z2180⟩,⟨Z3264,(R (R (R Z7725 u44 44) u108 108) u118 118),Z3264,Z3264⟩⟩,⟨⟨(R u79 Z645 79),Z4560,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1479,Z5487,Z1479,Z1479⟩,⟨(R u63 (R u15 Z2420 15) 63),(R (R Z7158 u44 44) u108 108),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,Z3540⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R (R Z4977 u76 76) u90 90),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1754,Z6204,Z1754,Z1754⟩,⟨(R Z2669 u56 56),(R Z7288 u118 118),(R Z2669 u56 56),(R Z2669 u56 56)⟩,Z3758⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4186,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1090,(R Z5258 u96 96),Z1090,Z1090⟩,⟨Z2024,Z6891,Z2024,Z2024⟩,⟨(R (R Z3118 u108 108) u116 116),(R Z7556 u88 88),(R (R Z3118 u108 108) u116 116),(R (R Z3118 u108 108) u116 116)⟩⟩,⟨⟨(R u65 Z437 65),(R (R Z4379 u90 90) u96 96),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1363,(R Z5381 u86 86),Z1363,Z1363⟩,⟨Z2317,(R (R (R Z7028 u44 44) u108 108) u116 116),Z2317,Z2317⟩,⟨Z3320,Z7753,Z3320,Z3320⟩⟩,⟨⟨Z693,Z4672,Z693,Z693⟩,⟨Z1507,(R (R Z5536 u90 90) u96 96),Z1507,Z1507⟩,⟨(R u49 Z2509 49),Z7190,(R u49 Z2509 49),(R u49 Z2509 49)⟩,Z3577⟩,⟨⟨Z940,(R Z5057 u86 86),Z940,Z940⟩,⟨Z1814,Z6731,Z1814,Z1814⟩,⟨(R u38 Z2773 38),Z7345,(R u38 Z2773 38),(R u38 Z2773 38)⟩,Z3800⟩⟩,⟨⟨⟨(R u72 Z179 72),(R Z4262 u86 86),(R u72 Z179 72),(R u72 Z179 72)⟩,⟨Z1167,(R Z5317 u86 86),Z1167,Z1167⟩,⟨(R u120 (R u72 Z2075 72) 120),(R Z6914 u116 116),(R u120 (R u72 Z2075 72) 120),(R u120 (R u72 Z2075 72) 120)⟩,⟨Z3177,(R (R Z7638 u44 44) u108 108),Z3177,Z3177⟩⟩,⟨⟨(R (R Z506 u76 76) u90 90),Z4444,(R (R Z506 u76 76) u90 90),(R (R Z506 u76 76) u90 90)⟩,⟨Z1397,(R Z5413 u86 86),Z1397,Z1397⟩,⟨Z2354,(R Z7066 u118 118),Z2354,Z2354⟩,⟨Z3418,(R (R (R Z7788 u44 44) u108 108) u116 116),Z3418,Z3418⟩⟩,⟨⟨Z719,(R (R Z4921 u76 76) u86 86),Z719,Z719⟩,⟨(R (R (R Z1548 u86 86) u90 90) u96 96),(R Z5604 u96 96),(R (R (R Z1548 u86 86) u90 90) u96 96),(R (R (R Z1548 u86 86) u90 90) u96 96)⟩,⟨(R u113 Z2538 113),Z7216,(R u113 Z2538 113),(R u113 Z2538 113)⟩,Z3641⟩,⟨⟨Z974,(R Z5088 u90 90),Z974,Z974⟩,⟨(R Z1844 u44 44),(R Z6762 u118 118),(R Z1844 u44 44),(R Z1844 u44 44)⟩,⟨(R u49 Z2920 49),Z7412,(R u49 Z2920 49),(R u49 Z2920 49)⟩,Z3874⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24618 ok24618)
