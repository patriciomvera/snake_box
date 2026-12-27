import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H2_R1_H1_R1_H4_R1_H4_R1_H1_R1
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
private def s27913 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 1135014318145765392) (lf 155653) (lf 155653)) (node (lf 57727112241189) (lf 1008889885857742872) (lf 57727112241189) (lf 57727112241189)) (node (lf 1810581) (lf 122608700391436) (lf 1810581) (lf 1810581)) (node (lf 16577781943) (lf 1099005860212703244) (lf 16577781943) (lf 16577781943))) (node (node (lf 2885787659) (lf 138551552344104) (lf 2885787659) (lf 2885787659)) (node (lf 3557072917) (lf 837765192095219752) (lf 3557072917) (lf 3557072917)) (node (lf 139103322218653) (lf 1004423675128807474) (lf 139103322218653) (lf 139103322218653)) (node (lf 2023615) (lf 8560181053094384680996) (lf 2023615) (lf 2023615))) (node (node (lf 99516339658901) (lf 131954482479176) (lf 99516339658901) (lf 99516339658901)) (node (lf 16980123835) (lf 1135030259721961512) (lf 16980123835) (lf 16980123835)) (node (lf 7047274535) (lf 1098953083653816328) (lf 7047274535) (lf 7047274535)) (node (lf 3457325) (lf 8707854102468317904964) (lf 3457325) (lf 3457325))) (node (node (lf 86441664369572614215221262) (lf 8265006115321614434320) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 99740291233317385788735498) (lf 7600923351756606799930) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16175194347) (lf 882786895388639244) (lf 16175194347) (lf 16175194347)) (lf 3473761))) (node (node (node (lf 1597587) (lf 1008895936929988632) (lf 1597587) (lf 1597587)) (node (lf 2885984269) (lf 9298275989428408090648) (lf 2885984269) (lf 2885984269)) (node (lf 1843415) (lf 765693306889125908) (lf 1843415) (lf 1843415)) (node (lf 8255332443) (lf 7231925398996240449556) (lf 8255332443) (lf 8255332443))) (node (node (lf 3154255887) (lf 1116988376039227438) (lf 3154255887) (lf 3154255887)) (node (lf 3691405351) (lf 1080962874132037672) (lf 3691405351) (lf 3691405351)) (node (lf 1585337444088922144) (lf 1062972120760156228) (lf 1585337444088922144) (lf 1585337444088922144)) (node (lf 17249050849) (lf 9003074047650059616292) (lf 17249050849) (lf 17249050849))) (node (node (lf 12282159251) (lf 1117012567442522202) (lf 12282159251) (lf 12282159251)) (node (lf 516151) (lf 9298239972726016966702) (lf 516151) (lf 516151)) (node (lf 66528037642281) (lf 7748371176069194350600) (lf 66528037642281) (lf 66528037642281)) (node (lf 3375425) (lf 8117513259410799607882) (lf 3375425) (lf 3375425))) (node (node (lf 4362346525) (lf 8264843990133075312664) (lf 4362346525) (lf 4362346525)) (node (lf 7315431437) (lf 9150548936441364922432) (lf 7315431437) (lf 7315431437)) (node (lf 16175194349) (lf 1098968476816801804) (lf 16175194349) (lf 16175194349)) (lf 3457393))) (node (node (node (lf 11074183301) (lf 107212853280796) (lf 11074183301) (lf 11074183301)) (node (lf 96218744414351) (lf 9297942725255005323292) (lf 96218744414351) (lf 96218744414351)) (node (lf 121510733439179) (lf 909817291058266148) (lf 121510733439179) (lf 121510733439179)) (node (lf 14020102025499227619420) (lf 8707773011286746021908) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 10035172900632860393480) (lf 878307492667850806) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 8120705079) (lf 1080966172666970152) (lf 8120705079) (lf 8120705079)) (node (lf 1990887) (lf 1062972121162809418) (lf 1990887) (lf 1990887)) (node (lf 3211529) (lf 7305793452179133595690) (lf 3211529) (lf 3211529))) (node (node (lf 3959660571) (lf 684626313029550096) (lf 3959660571) (lf 3959660571)) (node (lf 1630403) (lf 9150449850652492824628) (lf 1630403) (lf 1630403)) (node (lf 1925227) (lf 7231925392399170682888) (lf 1925227) (lf 1925227)) (lf 3375433)) (node (node (lf 8265006124671490523280) (lf 7600842268271616311320) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 13893165199) (lf 9298167937122211463254) (lf 13893165199) (lf 13893165199)) (node (lf 16577880243) (lf 1098971775351734284) (lf 16577880243) (lf 16577880243)) (lf 3416479))) (node (node (node (lf 13356032135) (lf 105564055535656) (lf 13356032135) (lf 13356032135)) (node (lf 92487031319405306755432466) (lf 9150449837458353291292) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 53332555816989) (lf 1004423674323501094) (lf 53332555816989) (lf 53332555816989)) (node (lf 1056887) (lf 8117333094534983532580) (lf 1056887) (lf 1056887))) (node (node (lf 14161207443) (lf 1116999922454822970) (lf 14161207443) (lf 14161207443)) (node (lf 11584834533905444192282) (lf 981897974504865832) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 7852564549) (lf 1099005860212703327) (lf 7852564549) (lf 7852564549)) (node (lf 3391773) (lf 9002893911361545863218) (lf 3391773) (lf 3391773))) (node (node (lf 85837127537679366701088780) (lf 79169669365776) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 98531217821735768159698950) (lf 9150666023434607001652) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 8389533805) (lf 7748542312855034740744) (lf 8389533805) (lf 8389533805)) (lf 3195219)) (node (node (lf 1026919682161262724) (lf 8855256894083166552088) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 12470404365078690807826) (lf 909832137216704520) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 16712114357) (lf 990900775847247884) (lf 16712114357) (lf 16712114357)) (lf 783715955024183312)))) (node (node (node (node (lf 1138821) (lf 783715955561054232) (lf 1138821) (lf 1138821)) (node (lf 2751766537) (lf 8855364980474223640600) (lf 2751766537) (lf 2751766537)) (node (lf 16443285653) (lf 115455096930316) (lf 16443285653) (lf 16443285653)) (node (lf 8121131113) (lf 7231862348601457147924) (lf 8121131113) (lf 8121131113))) (node (node (lf 13624270987) (lf 878301994572759086) (lf 13624270987) (lf 13624270987)) (node (lf 12148170917) (lf 1008901980485435432) (lf 12148170917) (lf 12148170917)) (node (lf 778331) (lf 891820484734795844) (lf 778331) (lf 778331)) (node (lf 8658067577) (lf 8117477209723059650596) (lf 8658067577) (lf 8658067577))) (node (node (lf 12147957909) (lf 981897981551394894) (lf 12147957909) (lf 12147957909)) (node (lf 12953493661) (lf 6715425586424339398702) (lf 12953493661) (lf 12953493661)) (node (lf 15638257863) (lf 7231790284410349322248) (lf 15638257863) (lf 15638257863)) (node (lf 3506479) (lf 7748542346939895201862) (lf 3506479) (lf 3506479))) (node (node (lf 1564833) (lf 1116971880478736400) (lf 1564833) (lf 1564833)) (node (lf 981897982089117834) (lf 1008908577555415098) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 16040943823) (lf 1062930883167813644) (lf 16040943823) (lf 16040943823)) (lf 3162467))) (node (node (node (lf 1409359877) (lf 1135014318682636312) (lf 1409359877) (lf 1409359877)) (node (lf 164929563033612) (lf 837755296490520604) (lf 164929563033612) (lf 164929563033612)) (node (lf 15101255833) (lf 909808494965243924) (lf 15101255833) (lf 15101255833)) (node (lf 16980599027) (lf 7305793440084505690132) (lf 16980599027) (lf 16980599027))) (node (node (lf 5301723143) (lf 819754099167117364) (lf 5301723143) (lf 5301723143)) (node (lf 135801968320663) (lf 864791188308672552) (lf 135801968320663) (lf 135801968320663)) (node (lf 2105569) (lf 945864779774967878) (lf 2105569) (lf 2105569)) (node (lf 17249018049) (lf 7231925408891845099558) (lf 17249018049) (lf 17249018049))) (node (node (lf 14429905047) (lf 1117015865977405536) (lf 14429905047) (lf 14429905047)) (node (lf 1564855) (lf 8264961099116549947444) (lf 1564855) (lf 1564855)) (node (lf 108807751488355205487820840) (lf 9002749773083725561864) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3506497) (lf 8707854105766852788298) (lf 3506497) (lf 3506497))) (node (node (lf 6509830169) (lf 783709901133512728) (lf 6509830169) (lf 6509830169)) (node (lf 1495254454881517580) (lf 9150666030031676768320) (lf 1495254454881517580) (lf 1495254454881517580)) (node (lf 16175177961) (lf 945847186716147724) (lf 16175177961) (lf 16175177961)) (lf 3178869))) (node (node (node (lf 1105927) (lf 1008913529384468508) (lf 1105927) (lf 1105927)) (node (lf 16174817455) (lf 7896017197248293535772) (lf 16174817455) (lf 16174817455)) (node (lf 138003407855819) (lf 1004423674189283364) (lf 138003407855819) (lf 138003407855819)) (node (lf 16980599029) (lf 8707908119275567382548) (lf 16980599029) (lf 16980599029))) (node (node (lf 1224996691971768328) (lf 981884785264377910) (lf 1224996691971768328) (lf 1224996691971768328)) (node (lf 4362510377) (lf 963875879145439272) (lf 4362510377) (lf 4362510377)) (node (lf 1925315) (lf 1062964968028889170) (lf 1925315) (lf 1925315)) (node (lf 3408145) (lf 8707755008982864412714) (lf 3408145) (lf 3408145))) (node (node (lf 10537361547) (lf 9150269686876188377104) (lf 10537361547) (lf 10537361547)) (node (lf 6778593349) (lf 1080962874132201524) (lf 6778593349) (lf 6778593349)) (node (lf 16846266603) (lf 9002812823478508863496) (lf 16846266603) (lf 16846266603)) (lf 3260747)) (node (node (lf 417827) (lf 9150368770466037219352) (lf 417827) (lf 417827)) (node (lf 15101190289) (lf 9298239996915272777818) (lf 15101190289) (lf 15101190289)) (node (lf 2007157) (lf 990889780730806284) (lf 2007157) (lf 2007157)) (lf 3359103))) (node (node (node (lf 40133852274697) (lf 13086818344) (lf 40133852274697) (lf 40133852274697)) (node (lf 6863008549520194945170) (lf 1116978477548503068) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 8389402717) (lf 1098983323579875366) (lf 8389402717) (lf 8389402717)) (node (lf 974959) (lf 7305712384087305895972) (lf 974959) (lf 974959))) (node (node (lf 1220629) (lf 963877535526600768) (lf 1220629) (lf 1220629)) (node (lf 12550824091) (lf 1135020364117164072) (lf 12550824091) (lf 12550824091)) (node (lf 16443580645) (lf 666607512983797768) (lf 16443580645) (lf 16443580645)) (node (lf 3359007) (lf 9003056040948131495986) (lf 3359007) (lf 3359007))) (node (node (lf 10478164982626875768844) (lf 1116971880478474256) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 1035945575395639430) (lf 8264979114614571089974) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 139104396091627) (lf 9002920909869565952008) (lf 139104396091627) (lf 139104396091627)) (lf 3359063)) (node (node (lf 88859811120685952419553314) (lf 837753098406936600) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 16309248211) (lf 990866691188293640) (lf 16309248211) (lf 16309248211)) (node (lf 9298276040563618513076) (lf 945866977925742604) (lf 9298276040563618513076) (lf 9298276040563618513076)) (lf 878301992559493136)))) (node (node (node (node (lf 1138823) (lf 878304192119652376) (lf 1138823) (lf 1138823)) (node (lf 1400875) (lf 9150548914451132366872) (lf 1400875) (lf 1400875)) (node (lf 12618104422856248573974) (lf 127550328922124) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 16712130793) (lf 8117306064141126238228) (lf 16712130793) (lf 16712130793))) (node (node (lf 909820593553129611) (lf 878307492130979886) (lf 909820593553129611) (lf 909820593553129611)) (node (lf 134702322573477) (lf 819754091852234792) (lf 134702322573477) (lf 134702322573477)) (node (lf 1827035) (lf 945863680263340100) (lf 1827035) (lf 1827035)) (node (lf 8658034801) (lf 8117513238520078680100) (lf 8658034801) (lf 8658034801))) (node (node (lf 1237015) (lf 1135020368882270286) (lf 1237015) (lf 1237015)) (node (lf 105565599989916) (lf 7896071250339426730030) (lf 105565599989916) (lf 105565599989916)) (node (lf 16577781959) (lf 8707529810309797806088) (lf 16577781959) (lf 16577781959)) (node (lf 3309875) (lf 8117513257211776352326) (lf 3309875) (lf 3309875))) (node (node (lf 1564827) (lf 702645107438092312) (lf 1564827) (lf 1564827)) (node (lf 6241738821) (lf 963875879145504832) (lf 6241738821) (lf 6241738821)) (node (lf 8855513644349823500462) (lf 801730896981164044) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3178857))) (node (node (node (lf 2483134469) (lf 878297595318222876) (lf 2483134469) (lf 2483134469)) (node (lf 1433647) (lf 981870486713860124) (lf 1433647) (lf 1433647)) (node (lf 2039961) (lf 1062972117538930708) (lf 2039961) (lf 2039961)) (node (lf 16846315739) (lf 9002893894868871446548) (lf 16846315739) (lf 16846315739))) (node (node (lf 11745239183) (lf 107214463893556) (lf 11745239183) (lf 11745239183)) (node (lf 1107989974220062870) (lf 1080963973643681832) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 942183) (lf 1062958370959122502) (lf 942183) (lf 942183)) (node (lf 9482761497348356702400) (lf 8707854085975643488294) (lf 9482761497348356702400) (lf 9482761497348356702400))) (node (node (lf 10330320810210796666888) (lf 1135039060579942512) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 1581217) (lf 8264979113515059462196) (lf 1581217) (lf 1581217)) (node (lf 108807751488355205353373736) (lf 8707610875103090622472) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (node (lf 3195205) (lf 8560280157574954451026) (lf 3195205) (lf 3195205))) (node (node (lf 10805813401) (lf 83567715876888) (lf 10805813401) (lf 10805813401)) (node (lf 12322920488879339946054) (lf 1080987063388209224) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 2105585) (lf 1098969576328445964) (lf 2105585) (lf 2105585)) (lf 3424633))) (node (node (node (lf 9597689991) (lf 95668450738216) (lf 9597689991) (lf 9597689991)) (node (lf 16107700398) (lf 7084369465202851627036) (lf 16107700398) (lf 16107700398)) (node (lf 9224371956933029675210) (lf 1062939679261450276) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 17249050869) (lf 7231871364596804927524) (lf 17249050869) (lf 17249050869))) (node (node (lf 1204243) (lf 1080971125167358006) (lf 1204243) (lf 1204243)) (node (lf 8120606761) (lf 1116998268757737512) (lf 8120606761) (lf 8120606761)) (node (lf 1876069) (lf 1044957723861254236) (lf 1876069) (lf 1876069)) (node (lf 3522833) (lf 8707908131370195288106) (lf 3522833) (lf 3522833))) (node (node (lf 14698111123) (lf 7084252365015470014480) (lf 14698111123) (lf 14698111123)) (node (lf 1630279) (lf 9150512901047276126260) (lf 1630279) (lf 1630279)) (node (lf 16040943787) (lf 8707745983091911983112) (lf 16040943787) (lf 16040943787)) (lf 3490125)) (node (node (lf 1466531) (lf 810731500642664472) (lf 1466531) (lf 1466531)) (node (lf 15034073232) (lf 74773166129160) (lf 15034073232) (lf 15034073232)) (node (lf 139104933028083) (lf 891820483057057804) (lf 139104933028083) (lf 139104933028083)) (lf 107212584542232))) (node (node (node (lf 79791760605864921497911300) (lf 119859854393384) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 8929061901273685835922) (lf 9298140883638609985564) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 15101305051) (lf 1004410480452206634) (lf 15101305051) (lf 15101305051)) (node (lf 2105583) (lf 9002812838871671652388) (lf 2105583) (lf 2105583))) (node (node (lf 10182836929063844724740) (lf 1080969474624847936) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 16845856923) (lf 1117010363385823272) (lf 16845856923) (lf 16845856923)) (node (lf 15906676933) (lf 801715503818178568) (lf 15906676933) (lf 15906676933)) (node (lf 3195173) (lf 8707755023276515573828) (lf 3195173) (lf 3195173))) (node (node (lf 10805813397) (lf 810727102596153360) (lf 10805813397) (lf 10805813397)) (node (lf 57729259986953) (lf 8855301946572114755638) (lf 57729259986953) (lf 57729259986953)) (node (lf 131957302051044) (lf 8560280116893024223240) (lf 131957302051044) (lf 131957302051044)) (lf 3359067)) (node (node (lf 127005875364007) (lf 9297996766251510611992) (lf 127005875364007) (lf 127005875364007)) (node (lf 1728709) (lf 1098953083654496264) (lf 1728709) (lf 1728709)) (node (lf 7986667575) (lf 1098989367538040844) (lf 7986667575) (lf 7986667575)) (lf 878307490117713936)))) (node (node (node (node (lf 1204363) (lf 927848735823216664) (lf 1204363) (lf 1204363)) (node (lf 1053944579064422562) (lf 9150593950447406153752) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 14430036119) (lf 134153237331980) (lf 14430036119) (lf 14430036119)) (node (lf 1153058410315284712) (lf 6567806583544469602324) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 139277) (lf 981891932828155950) (lf 139277) (lf 139277)) (node (lf 16443154581) (lf 927840484519739432) (lf 16443154581) (lf 16443154581)) (node (lf 1585337444088922204) (lf 1044942872669577284) (lf 1585337444088922204) (lf 1585337444088922204)) (node (lf 8657969217) (lf 8707854084876131860516) (lf 8657969217) (lf 8657969217))) (node (node (lf 10268893331) (lf 1117010368419266646) (lf 10268893331) (lf 10268893331)) (node (lf 138550948823196) (lf 1116988373153153070) (lf 138550948823196) (lf 138550948823196)) (node (lf 66528037642343) (lf 6567779555349635563528) (lf 66528037642343) (lf 66528037642343)) (node (lf 3391803) (lf 9003002008747719229510) (lf 3391803) (lf 3391803))) (node (node (lf 1826967) (lf 7084252369413516525592) (lf 1826967) (lf 1826967)) (node (lf 6241738765) (lf 1116998268757803072) (lf 6241738765) (lf 6241738765)) (node (lf 1657386792662171752) (lf 945846087204503564) (lf 1657386792662171752) (lf 1657386792662171752)) (lf 3285391))) (node (node (node (lf 4630814725) (lf 878301993364799516) (lf 4630814725) (lf 4630814725)) (node (lf 11745452175) (lf 1134992876326158364) (lf 11745452175) (lf 11745452175)) (node (lf 51133398278219) (lf 882810541331480612) (lf 51133398278219) (lf 51133398278219)) (node (lf 9298289549712696230074) (lf 8560181044298291658772) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 13892968591) (lf 1008913530995081268) (lf 13892968591) (lf 13892968591)) (node (lf 3691421721) (lf 102259413696552) (lf 3691421721) (lf 3691421721)) (node (lf 1990885) (lf 990902975072010314) (lf 1990885) (lf 1990885)) (node (lf 3260675) (lf 8117369126630537445418) (lf 3260675) (lf 3260675))) (node (node (lf 10268876937) (lf 6641512492847125954576) (lf 10268876937) (lf 10268876937)) (node (lf 581699) (lf 7600923348458071916596) (lf 581699) (lf 581699)) (node (lf 131957033582820) (lf 8117333079141820743688) (lf 131957033582820) (lf 131957033582820)) (node (lf 3162439) (lf 9003056064037875679324) (lf 3162439) (lf 3162439))) (node (node (lf 12953329817) (lf 1080947480969150488) (lf 12953329817) (lf 12953329817)) (node (lf 13893198023) (lf 1135039055815114824) (lf 13893198023) (lf 13893198023)) (node (lf 16577896691) (lf 909820588183601164) (lf 16577896691) (lf 16577896691)) (lf 3187075))) (node (node (node (lf 11208351879) (lf 100066497314856) (lf 11208351879) (lf 11208351879)) (node (lf 16107700368) (lf 9150422815860589019164) (lf 16107700368) (lf 16107700368)) (node (lf 9224371956382669815962) (lf 860280998456541222) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 16980549853) (lf 6567806592340562624548) (lf 16980549853) (lf 16980549853))) (node (node (lf 10134659219) (lf 878307492936286266) (lf 10134659219) (lf 10134659219)) (node (lf 8120705049) (lf 123151745351720) (lf 8120705049) (lf 8120705049)) (node (lf 7047258149) (lf 1099000919389798492) (lf 7047258149) (lf 7047258149)) (node (lf 3293461) (lf 7453367409167124955186) (lf 3293461) (lf 3293461))) (node (node (lf 8043618171440365453450) (lf 810727101253877776) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 56630687948871) (lf 8855419039062914973748) (lf 56630687948871) (lf 56630687948871)) (node (lf 9224444023324234301610) (lf 8117459179931387346952) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3457359)) (node (node (lf 125906229436549) (lf 9297969744653746339864) (lf 125906229436549) (lf 125906229436549)) (node (lf 1728595) (lf 882810539452432392) (lf 1728595) (lf 1728595)) (node (lf 16980582645) (lf 1062957271447273484) (lf 16980582645) (lf 16980582645)) (lf 878285499884830736))) (node (node (node (lf 79174032212100) (lf 131954482479144) (lf 79174032212100) (lf 79174032212100)) (node (lf 7852171315) (lf 9298239962830412316700) (lf 7852171315) (lf 7852171315)) (node (lf 14832853149) (lf 1062972119015325738) (lf 14832853149) (lf 14832853149)) (node (lf 2056431) (lf 8560172045895129923620) (lf 2056431) (lf 2056431))) (node (node (lf 99516071190675) (lf 113262784528456) (lf 99516071190675) (lf 99516071190675)) (node (lf 138001260044443) (lf 1117012562409111592) (lf 138001260044443) (lf 138001260044443)) (node (lf 15369543845) (lf 945830694041518088) (lf 15369543845) (lf 15369543845)) (node (lf 3162407) (lf 8560199085085080240196) (lf 3162407) (lf 3162407))) (node (node (lf 270363) (lf 7084369458605781860368) (lf 270363) (lf 270363)) (node (lf 1663051) (lf 1116992771199664182) (lf 1663051) (lf 1663051)) (node (lf 1957999) (lf 9003056017858387312648) (lf 1957999) (lf 1957999)) (lf 3318163)) (node (node (lf 1035927981061849222) (lf 8855301930079440338968) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 16443400389) (lf 91265840758796) (lf 16443400389) (lf 16443400389)) (node (lf 16712130743) (lf 1044956066809085964) (lf 16712130743) (lf 16712130743)) (lf 963877532305375248))))) (node (node (node (node (node (lf 155655) (lf 878287699444989976) (lf 155655) (lf 155655)) (node (lf 2751782921) (lf 1080947480969412632) (lf 2751782921) (lf 2751782921)) (node (lf 2007237) (lf 108858027065356) (lf 2007237) (lf 2007237)) (node (lf 16577650871) (lf 1099008059235991564) (lf 16577650871) (lf 16577650871))) (node (node (lf 5033271307) (lf 810743601377476654) (lf 5033271307) (lf 5033271307)) (node (lf 7852171301) (lf 95662343831592) (lf 7852171301) (lf 7852171301)) (node (lf 16980353181) (lf 1062954527366152242) (lf 16980353181) (lf 16980353181)) (node (lf 1958111) (lf 8707755005684329529380) (lf 1958111) (lf 1958111))) (node (node (lf 10537345173) (lf 136352529055816) (lf 10537345173) (lf 10537345173)) (node (lf 12550840477) (lf 1117024657037197352) (lf 12550840477) (lf 12550840477)) (node (lf 6912794663) (lf 6051198663690790535176) (lf 6912794663) (lf 6912794663)) (node (lf 3522861) (lf 8707908145663846449220) (lf 3522861) (lf 3522861))) (node (node (lf 1319067) (lf 9150449830861283524624) (lf 1319067) (lf 1319067)) (node (lf 129207314800843) (lf 7896071256936496496698) (lf 129207314800843) (lf 129207314800843)) (node (lf 16175194343) (lf 909808493555515404) (lf 16175194343) (lf 16175194343)) (lf 3490145))) (node (node (node (lf 7158066364012550996100) (lf 1008913529116033048) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 7315218469) (lf 783712100156768284) (lf 7315218469) (lf 7315218469)) (node (lf 2040023) (lf 1004396185324437524) (lf 2040023) (lf 2040023)) (node (lf 8255332411) (lf 7305712375291212873748) (lf 8255332411) (lf 8255332411))) (node (node (lf 5301739535) (lf 1116999921649516590) (lf 5301739535) (lf 5301739535)) (node (lf 100617327796375) (lf 1116991671687872552) (lf 100617327796375) (lf 100617327796375)) (node (lf 1843421) (lf 1098986074036666436) (lf 1843421) (lf 1843421)) (node (lf 17249050817) (lf 8560054953404329705510) (lf 17249050817) (lf 17249050817))) (node (node (lf 14429642899) (lf 1135026965952036954) (lf 14429642899) (lf 14429642899)) (node (lf 516143) (lf 6863008549512073887796) (lf 516143) (lf 516143)) (node (lf 62129453998121) (lf 8117306057544056471560) (lf 62129453998121) (lf 62129453998121)) (node (lf 3408193) (lf 8560235117180634153034) (lf 3408193) (lf 3408193))) (node (node (lf 6509830173) (lf 8855139800492854706200) (lf 6509830173) (lf 6509830173)) (node (lf 7315628045) (lf 8855419045659984740416) (lf 7315628045) (lf 7315628045)) (node (lf 16175194349) (lf 765703198936973324) (lf 16175194349) (lf 16175194349)) (lf 3482023))) (node (node (node (lf 13221666949) (lf 927848736091652124) (lf 13221666949) (lf 13221666949)) (node (lf 131403384938639) (lf 6862999529118679597084) (lf 131403384938639) (lf 131403384938639)) (node (lf 138003542139083) (lf 945860936114782244) (lf 138003542139083) (lf 138003542139083)) (node (lf 14020102025499227553884) (lf 8560280123490093989908) (lf 14020102025499227553884) (lf 14020102025499227553884))) (node (node (lf 1224988445433233416) (lf 107214598111286) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 3691323417) (lf 1116994970222805032) (lf 3691323417) (lf 3691323417)) (node (lf 1892547) (lf 1098989367538212938) (lf 1892547) (lf 1892547)) (node (lf 3293449) (lf 8560172049193664806954) (lf 3293449) (lf 3293449))) (node (node (lf 6107144219) (lf 8043465042451602014224) (lf 6107144219) (lf 6107144219)) (node (lf 1663171) (lf 9298023803242437673012) (lf 1663171) (lf 1663171)) (node (lf 7315742763) (lf 8117369107938839773192) (lf 7315742763) (lf 7315742763)) (lf 3424585)) (node (node (lf 303139) (lf 7895990173451506008088) (lf 303139) (lf 303139)) (node (lf 16040714383) (lf 9150666042126304673878) (lf 16040714383) (lf 16040714383)) (node (lf 16846315731) (lf 882803388063301644) (lf 16846315731) (lf 16846315731)) (lf 3473789))) (node (node (node (lf 7305658333200028598407) (lf 105557613084712) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 102816619602099) (lf 9298023790048298139676) (lf 102816619602099) (lf 102816619602099)) (node (lf 8389369947) (lf 1044940128051331110) (lf 8389369947) (lf 8389369947)) (node (lf 1056879) (lf 8560054952304818077732) (lf 1056879) (lf 1056879))) (node (node (lf 12013756563) (lf 107215269199936) (lf 12013756563) (lf 12013756563)) (node (lf 11585104751532957909018) (lf 1008919572671741992) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 7852564517) (lf 1099008064269221996) (lf 7852564517) (lf 7852564517)) (node (lf 3473693) (lf 9002902918560800620594) (lf 3473693) (lf 3473693))) (node (node (lf 10478164982626875818004) (lf 981863889644093456) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 1035945575865442498) (lf 9298239976024551850036) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 925805) (lf 8117477194329896861704) (lf 925805) (lf 925805)) (lf 3277139)) (node (node (lf 1026919682161262724) (lf 9150404799263056248856) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 12470512451469747699730) (lf 909801897895477256) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 16980549861) (lf 1044943972181000204) (lf 16980549861) (lf 16980549861)) (lf 810737552788455440)))) (node (node (node (node (lf 1204357) (lf 878297595049787416) (lf 1204357) (lf 1204357)) (node (lf 7046766629) (lf 9150512885654113337368) (lf 7046766629) (lf 7046766629)) (node (lf 1098999269451923604) (lf 120952655151116) (lf 1098999269451923604) (lf 1098999269451923604)) (node (lf 8658034793) (lf 7305649324896429572116) (lf 8658034793) (lf 8658034793))) (node (node (lf 11476885643) (lf 837765199141748782) (lf 11476885643) (lf 11476885643)) (node (lf 12148170901) (lf 1080959575597105192) (lf 12148170901) (lf 12148170901)) (node (lf 778327) (lf 909834889686761540) (lf 778327) (lf 778327)) (node (lf 8658067569) (lf 8560199067492894195748) (lf 8658067569) (lf 8658067569))) (node (node (lf 10537312389) (lf 1008919577168183374) (lf 10537312389) (lf 10537312389)) (node (lf 16980123829) (lf 8264952088618760306734) (lf 16980123829) (lf 16980123829)) (node (lf 15638257831) (lf 7305577260705321746440) (lf 15638257831) (lf 15638257831)) (node (lf 3522863) (lf 8117477228414757322822) (lf 3522863) (lf 3522863))) (node (node (lf 1826977) (lf 8265105194513416765456) (lf 1826977) (lf 1826977)) (node (lf 1053955576127045770) (lf 1080966172667084858) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 16040943791) (lf 1098959680723648524) (lf 16040943791) (lf 16040943791)) (lf 3195235))) (node (node (node (lf 2483101701) (lf 89620666974236) (lf 2483101701) (lf 2483101701)) (node (lf 164933992267812) (lf 864776894657396764) (lf 164933992267812) (lf 164933992267812)) (node (lf 16711868569) (lf 1004413777510744084) (lf 16711868569) (lf 16711868569)) (node (lf 16980599019) (lf 7453367392674450538516) (lf 16980599019) (lf 16980599019))) (node (node (lf 5301985295) (lf 878301994975412276) (lf 5301985295) (lf 5301985295)) (node (lf 855784546461073558) (lf 100060390408232) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 1843361) (lf 990900776048754758) (lf 1843361) (lf 1843361)) (node (lf 17248952545) (lf 8560172046994641551398) (lf 17248952545) (lf 17248952545))) (node (node (lf 7896026202252887867526) (lf 1135030264486920288) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 1564847) (lf 8855256909476329340980) (lf 1564847) (lf 1564847)) (node (lf 108807456308923179341512744) (lf 6272640657369000624136) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3522881) (lf 8707908148962381332554) (lf 3522881) (lf 3522881))) (node (node (lf 4362346513) (lf 810731499300388888) (lf 4362346513) (lf 4362346513)) (node (lf 1495254456089526284) (lf 9298239982621621616704) (lf 1495254456089526284) (lf 1495254456089526284)) (node (lf 17248952557) (lf 990883183660941324) (lf 17248952557) (lf 17248952557)) (lf 3277173))) (node (node (node (lf 2617319431) (lf 1080971123422527516) (lf 2617319431) (lf 2617319431)) (node (lf 16174669969) (lf 8264952078723155656732) (lf 16174669969) (lf 16174669969)) (node (lf 120410684874907) (lf 1044940127917113380) (lf 120410684874907) (lf 120410684874907)) (node (lf 16980599021) (lf 9003056024455457079316) (lf 16980599021) (lf 16980599021))) (node (node (lf 1187983) (lf 981891933365026870) (lf 1187983) (lf 1187983)) (node (lf 4362510361) (lf 981890277923356712) (lf 4362510361) (lf 4362510361)) (node (lf 1925283) (lf 1062972121699680338) (lf 1925283) (lf 1925283)) (node (lf 3440913) (lf 8707773023381373927466) (lf 3440913) (lf 3440913))) (node (node (lf 12550643867) (lf 9297843639466133225488) (lf 12550643867) (lf 12550643867)) (node (lf 11953940559313576148996) (lf 1116991671688036404) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 15906726091) (lf 7305793433487435923464) (lf 15906726091) (lf 15906726091)) (lf 3375437)) (node (node (lf 1351843) (lf 9297942723055982067736) (lf 1351843) (lf 1351843)) (node (lf 16174932113) (lf 9150666047623862812768) (lf 16174932113) (lf 16174932113)) (node (lf 68727597867061) (lf 1044932977064558604) (lf 68727597867061) (lf 68727597867061)) (lf 3383707))) (node (node (node (lf 40134926016521) (lf 113262784528424) (lf 40134926016521) (lf 40134926016521)) (node (lf 8929061901273753084066) (lf 1134992876326420508) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 6510321693) (lf 860285396771553322) (lf 6510321693) (lf 6510321693)) (node (lf 115457138689183988937637950) (lf 8117369123332002562084) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 29139004497941) (lf 981891934036115520) (lf 29139004497941) (lf 29139004497941)) (node (lf 16845856947) (lf 981902372551442472) (lf 16845856947) (lf 16845856947)) (node (lf 15638241477) (lf 738665108095467528) (lf 15638241477) (lf 15638241477)) (node (lf 3408159) (lf 9003074055346641010738) (lf 3408159) (lf 3408159))) (node (node (lf 10537361557) (lf 1134986279256391696) (lf 10537361557) (lf 10537361557)) (node (lf 8486466157489704943750) (lf 864791188845625398) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 139104396091621) (lf 8117513223126915891208) (lf 139104396091621) (lf 139104396091621)) (lf 3424599)) (node (node (lf 88859811084653856798556166) (lf 7600896311467144855576) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 14698569875) (lf 1004423672310235144) (lf 14698569875) (lf 14698569875)) (node (lf 2023543) (lf 990902974870536204) (lf 2023543) (lf 2023543)) (lf 837759150552727568)))) (node (node (node (node (lf 1204359) (lf 878307490654584856) (lf 1204359) (lf 1204359)) (node (lf 3959808043) (lf 8855419023669752184856) (lf 3959808043) (lf 3959808043)) (node (lf 14430134471) (lf 127558314950668) (lf 14430134471) (lf 14430134471)) (node (lf 17249018101) (lf 8560027921910960783380) (lf 17249018101) (lf 17249018101))) (node (node (lf 106507) (lf 95668450951214) (lf 106507) (lf 106507)) (node (lf 134702322573461) (lf 837768490630152232) (lf 134702322573461) (lf 134702322573461)) (node (lf 1827031) (lf 990899676537126980) (lf 1827031) (lf 1827031)) (node (lf 8658034785) (lf 8560235096289913225252) (lf 8658034785) (lf 8658034785))) (node (node (lf 3691192343) (lf 981902379597906006) (lf 3691192343) (lf 3691192343)) (node (lf 138551351525556) (lf 9150449847353957941294) (lf 138551351525556) (lf 138551351525556)) (node (lf 16577781927) (lf 9002677715489687502856) (lf 16577781927) (lf 16577781927)) (node (lf 3326259) (lf 9002956972751445442630) (lf 3326259) (lf 3326259))) (node (node (lf 1826971) (lf 6420169582758764707864) (lf 1826971) (lf 1826971)) (node (lf 7315480645) (lf 981890277923422272) (lf 7315480645) (lf 7315480645)) (node (lf 1974385) (lf 882795691481792524) (lf 1974385) (lf 1974385)) (lf 3211625))) (node (node (node (lf 4630618117) (lf 810737553593761820) (lf 4630618117) (lf 4630618117)) (node (lf 11142328850567594852366) (lf 1008892084880736284) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 16711950489) (lf 860278799299035172) (lf 16711950489) (lf 16711950489)) (node (lf 16846250203) (lf 7453376399873705295892) (lf 16846250203) (lf 16846250203))) (node (node (lf 13892722831) (lf 927848737702264884) (lf 13892722831) (lf 13892722831)) (node (lf 9076653868811560468630) (lf 1116992771199516712) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 106994141370981130044981282) (lf 1062972120894373958) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3162371) (lf 8707908129171172032550) (lf 3162371) (lf 3162371))) (node (node (lf 10268893333) (lf 1135043458626453624) (lf 10268893333) (lf 10268893333)) (node (lf 2105537) (lf 8855274923874838855732) (lf 2105537) (lf 2105537)) (node (lf 136905372803303) (lf 7231889363602151653384) (lf 136905372803303) (lf 136905372803303)) (node (lf 3260741) (lf 8707854110164899299410) (lf 3260741) (lf 3260741))) (node (node (lf 10805813393) (lf 927825091356852248) (lf 10805813393) (lf 10805813393)) (node (lf 12322848423038629232654) (lf 1117015860944044104) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 7852679251) (lf 801734195516096524) (lf 7852679251) (lf 7852679251)) (lf 3449251))) (node (node (node (lf 10134560903) (lf 107214061027368) (lf 10134560903) (lf 10134560903)) (node (lf 16107552912) (lf 9150404801462079504412) (lf 16107552912) (lf 16107552912)) (node (lf 8191345281055680184474) (lf 1062972118612672548) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 17249050861) (lf 8117315080136474017828) (lf 17249050861) (lf 17249050861))) (node (node (lf 3422724115) (lf 1116999922186387510) (lf 3422724115) (lf 3422724115)) (node (lf 8120606745) (lf 1135012667535654952) (lf 8120606745) (lf 8120606745)) (node (lf 7315726437) (lf 1062970465587028060) (lf 7315726437) (lf 7315726437)) (node (lf 3178773) (lf 9003056036550084984874) (lf 3178773) (lf 3178773))) (node (node (lf 12550627467) (lf 702640711539064848) (lf 12550627467) (lf 12550627467)) (node (lf 47834058006599) (lf 8855401024664405458996) (lf 47834058006599) (lf 47834058006599)) (node (lf 16846250187) (lf 9002893888271801679880) (lf 16846250187) (lf 16846250187)) (lf 3359055)) (node (node (lf 1351717) (lf 8264952076524132401176) (lf 1351717) (lf 1351717)) (node (lf 16107815056) (lf 860277697908342792) (lf 16107815056) (lf 16107815056)) (node (lf 16712114419) (lf 909834881834975244) (lf 16712114419) (lf 16712114419)) (lf 13086818339))) (node (node (node (lf 79791760605869319544422404) (lf 123156241842216) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 1482805) (lf 8855446047466539712540) (lf 1482805) (lf 1482805)) (node (lf 139103322218715) (lf 891817740988891178) (lf 139103322218715) (lf 139103322218715)) (node (lf 2105567) (lf 7305793448880598712356) (lf 2105567) (lf 2105567))) (node (node (lf 10182836931262867980292) (lf 1080971125838446656) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 102816351084699) (lf 1135024762163740712) (lf 102816351084699) (lf 102816351084699)) (node (lf 15906676901) (lf 882780298318807048) (lf 15906676901) (lf 15906676901)) (node (lf 3260709) (lf 9002902928456405270596) (lf 3260709) (lf 3260709))) (node (node (lf 14832378013) (lf 8264952072126085890064) (lf 14832378013) (lf 14832378013)) (node (lf 57729259970569) (lf 9150449851752004452406) (lf 57729259970569) (lf 57729259970569)) (node (lf 138554573168874) (lf 8707854069482969071624) (lf 138554573168874) (lf 138554573168874)) (lf 3391835)) (node (node (lf 819750800901554310) (lf 864774696171208728) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 2007251) (lf 81370235961356) (lf 2007251) (lf 2007251)) (node (lf 16712130803) (lf 990907372917112844) (lf 16712130803) (lf 16712130803)) (lf 89619861930000)))) (node (node (node (node (lf 1335435) (lf 963859940656201752) (lf 1335435) (lf 1335435)) (node (lf 1053937981793255562) (lf 9298167903037351002136) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 16577650839) (lf 134148203995148) (lf 16577650839) (lf 16577650839)) (node (lf 2056315) (lf 8560054943508725055508) (lf 2056315) (lf 2056315))) (node (node (lf 106501) (lf 1008901984982138926) (lf 106501) (lf 106501)) (node (lf 134702322458773) (lf 963869282075574312) (lf 134702322458773) (lf 134702322458773)) (node (lf 1585320401457348640) (lf 1044957722250641476) (lf 1585320401457348640) (lf 1585320401457348640)) (node (lf 8657838145) (lf 9003001990056021557284) (lf 8657838145) (lf 8657838145))) (node (node (lf 10268893319) (lf 1135024766928781398) (lf 10268893319) (lf 10268893319)) (node (lf 138551351476380) (lf 1135002771931070510) (lf 138551351476380) (lf 138551351476380)) (node (lf 66527500755017) (lf 7231862342004387381256) (lf 66527500755017) (lf 66527500755017)) (node (lf 3506491) (lf 8707908146763358076998) (lf 3506491) (lf 3506491))) (node (node (lf 8191210140627507527822) (lf 702645109585575960) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 7315480589) (lf 1135012667535720512) (lf 7315480589) (lf 7315480589)) (node (lf 1657395039200723052) (lf 990882084149297164) (lf 1657395039200723052) (lf 1657395039200723052)) (lf 3375473))) (node (node (node (lf 10000343173) (lf 837759151358033948) (lf 10000343173) (lf 10000343173)) (node (lf 16040452267) (lf 783712101901647900) (lf 16040452267) (lf 16040452267)) (node (lf 51133398278171) (lf 882795693293994020) (lf 51133398278171) (lf 51133398278171)) (node (lf 2072701) (lf 9002902902068126203924) (lf 2072701) (lf 2072701))) (node (node (lf 7600842263877932630150) (lf 1080971125033140276) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 8120623157) (lf 927843783054671912) (lf 8120623157) (lf 8120623157)) (node (lf 1876163) (lf 1004423676739420234) (lf 1876163) (lf 1876163)) (node (lf 3285391) (lf 8560090984400371990570) (lf 3285391) (lf 3285391))) (node (node (lf 10805780617) (lf 6715299469142098378768) (lf 10805780617) (lf 10805780617)) (node (lf 614467) (lf 7896071253637961613364) (lf 614467) (lf 614467)) (node (lf 136355080093924) (lf 8560054936911655288840) (lf 136355080093924) (lf 136355080093924)) (node (lf 3211591) (lf 9003074078436385194076) (lf 3211591) (lf 3211591))) (node (node (lf 12953329809) (lf 1116976278524985368) (lf 12953329809) (lf 12953329809)) (node (lf 16040714443) (lf 1135043453861691464) (lf 16040714443) (lf 16040714443)) (node (lf 16846332147) (lf 990885382684229644) (lf 16846332147) (lf 16846332147)) (lf 3219847))) (node (node (node (lf 13355835527) (lf 107214597963816) (lf 13355835527) (lf 13355835527)) (node (lf 1466419) (lf 864776895194464284) (lf 1466419) (lf 1466419)) (node (lf 1810525) (lf 860285396503117862) (lf 1810525) (lf 1810525)) (node (lf 16980484317) (lf 7231889378995314442276) (lf 16980484317) (lf 16980484317))) (node (node (lf 10403094675) (lf 107214866546746) (lf 10403094675) (lf 10403094675)) (node (lf 8120508441) (lf 131948912115752) (lf 8120508441) (lf 8120508441)) (node (lf 7852630117) (lf 1062977068226936936) (lf 7852630117) (lf 7852630117)) (node (lf 3326229) (lf 7748515314347014651954) (lf 3326229) (lf 3326229))) (node (node (lf 1286173) (lf 819734300642836496) (lf 1286173) (lf 1286173)) (node (lf 98531217821735768226848834) (lf 9150566944242804670516) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 1941613) (lf 8560181037701221892104) (lf 1941613) (lf 1941613)) (lf 3490127)) (node (node (lf 98967120789636) (lf 7084369463003828371480) (lf 98967120789636) (lf 98967120789636)) (node (lf 63228026216531) (lf 882780300131205128) (lf 63228026216531) (lf 63228026216531)) (node (lf 139104933028021) (lf 1098986069003108364) (lf 139104933028021) (lf 139104933028021)) (lf 878287698908119056))) (node (node (node (lf 83572078723204) (lf 136350381572136) (lf 83572078723204) (lf 83572078723204)) (node (lf 29140480991253) (lf 9298275991627431346204) (lf 29140480991253) (lf 29140480991253)) (node (lf 139103053766813) (lf 1098971775352168490) (lf 139103053766813) (lf 139103053766813)) (node (lf 2056383) (lf 8707745998485074772004) (lf 2056383) (lf 2056383))) (node (node (lf 10268876947) (lf 117660831105096) (lf 10268876947) (lf 10268876947)) (node (lf 9224227823600260169882) (lf 1135026961187029032) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 9003074085041038983332) (lf 990866690986311688) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3211559) (lf 8707773037675025088580) (lf 3211559) (lf 3211559))) (node (node (lf 270351) (lf 9150404794865009737744) (lf 270351) (lf 270351)) (node (lf 6107553867) (lf 9150593966940080570422) (lf 6107553867) (lf 6107553867)) (node (lf 7584211023) (lf 9003074032256896827400) (lf 7584211023) (lf 7584211023)) (lf 3375457)) (node (node (lf 8486322024707295297670) (lf 9150449835259330035736) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 14161584277) (lf 93464864047116) (lf 14161584277) (lf 14161584277)) (node (lf 16577880279) (lf 1062970465587003404) (lf 16577880279) (lf 16577880279)) (lf 981891930814890000))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 89620398538776) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 7046766631) (lf 1116976278525247512) (lf 7046766631) (lf 7046766631)) (node (lf 1613973) (lf 111057050353676) (lf 1613973) (lf 1613973)) (node (lf 9150697582724241866934) (lf 6272631656766815633428) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 5033517067) (lf 878300895061114926) (lf 5033517067) (lf 5033517067)) (node (lf 7852171285) (lf 927837185984806952) (lf 7852171285) (lf 7852171285)) (node (lf 1135030266232520860) (lf 1062972119552196658) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 1958079) (lf 9002902910864219226148) (lf 1958079) (lf 1958079))) (node (node (lf 99516071190661) (lf 138551552344136) (lf 99516071190661) (lf 99516071190661)) (node (lf 16980074677) (lf 1135039055815114792) (lf 16980074677) (lf 16980074677)) (node (lf 16040927463) (lf 6272559592575707807752) (lf 16040927463) (lf 16040927463)) (node (lf 3359023) (lf 9003056050843736145988) (lf 3359023) (lf 3359023))) (node (node (lf 1319063) (lf 1008885487811231760) (lf 1319063) (lf 1319063)) (node (lf 120410416439435) (lf 8265006138411358617658) (lf 120410416439435) (lf 120410416439435)) (node (lf 16175194319) (lf 990873288056143884) (lf 16175194319) (lf 16175194319)) (lf 3514795))) (node (node (node (lf 1089541) (lf 1080971123154092056) (lf 1089541) (lf 1089541)) (node (lf 7315218445) (lf 810733698323644444) (lf 7315218445) (lf 7315218445)) (node (lf 1761433) (lf 882786897200971796) (lf 1761433) (lf 1761433)) (node (lf 8255266907) (lf 8560090972305744085012) (lf 8255266907) (lf 8255266907))) (node (node (lf 5301723147) (lf 1135002774548742190) (lf 5301723147) (lf 5301723147)) (node (lf 135801968418983) (lf 1135006070465789992) (lf 135801968418983) (lf 135801968418983)) (node (lf 15101304993) (lf 1098986069003329604) (lf 15101304993) (lf 15101304993)) (node (lf 17249018097) (lf 8707628905994274553894) (lf 17249018097) (lf 17249018097))) (node (node (lf 12282159239) (lf 1080987066810892384) (lf 12282159239) (lf 12282159239)) (node (lf 1581247) (lf 7084369478396991160372) (lf 1581247) (lf 1581247)) (node (lf 66527500509225) (lf 8560027915313891016712) (lf 66527500509225) (lf 66527500509225)) (node (lf 3440961) (lf 8707809069770579001418) (lf 3440961) (lf 3440961))) (node (node (lf 2214797329) (lf 9150287705672744402968) (lf 2214797329) (lf 2214797329)) (node (lf 1495254456089526340) (lf 8855446067257749012544) (lf 1495254456089526340) (lf 1495254456089526340)) (node (lf 1974511) (lf 882796790993436684) (lf 1974511) (lf 1974511)) (lf 3506545))) (node (node (node (lf 13221798021) (lf 963877533110681628) (lf 13221798021) (lf 13221798021)) (node (lf 8781505959233624260750) (lf 7084360458003596869660) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 121510733373595) (lf 990896932388569124) (lf 121510733373595) (lf 121510733373595)) (node (lf 14020102025498824900700) (lf 8707854076080038838292) (lf 14020102025498824900700) (lf 14020102025498824900700))) (node (node (lf 1224996691971784716) (lf 927848737836482614) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 8120623145) (lf 105557948629032) (lf 8120623145) (lf 8120623145)) (node (lf 1892515) (lf 990907373118521426) (lf 1892515) (lf 1892515)) (node (lf 3326217) (lf 8707746001783609655338) (lf 3326217) (lf 3326217))) (node (node (lf 6107389979) (lf 8264825971336519286800) (lf 6107389979) (lf 6107389979)) (node (lf 1728707) (lf 981883680853655604) (lf 1728707) (lf 1728707)) (node (lf 7181262891) (lf 8560090965708674318344) (lf 7181262891) (lf 7181262891)) (lf 3457353)) (node (node (lf 319523) (lf 8264925054926368129048) (lf 319523) (lf 319523)) (node (lf 8781650092016033906830) (lf 9298167939321234718810) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16846315699) (lf 909824986230177804) (lf 16846315699) (lf 16846315699)) (lf 3506557))) (node (node (node (lf 1122313) (lf 107215269134376) (lf 1122313) (lf 1122313)) (node (lf 100617462112403) (lf 1008892084880998428) (lf 100617462112403) (lf 100617462112403)) (node (lf 6241869853) (lf 1062954526560845862) (lf 6241869853) (lf 6241869853)) (node (lf 1007735) (lf 9002776810074652622884) (lf 1007735) (lf 1007735))) (node (node (lf 14161240211) (lf 927847087293972544) (lf 14161240211) (lf 14161240211)) (node (lf 11585104751532957843482) (lf 1080977167783411752) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 6778560549) (lf 1099008059235991647) (lf 6778560549) (lf 6778560549)) (node (lf 3490077) (lf 9003001997752602951730) (lf 3490077) (lf 3490077))) (node (node (lf 10478164982626875817996) (lf 1008885487810969616) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 963883583311200390) (lf 9298276004821570879540) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 893029) (lf 8560199052099731406856) (lf 893029) (lf 893029)) (lf 3293523)) (node (node (lf 1368103) (lf 9297978751853001097240) (lf 1368103) (lf 1368103)) (node (lf 12470512453668770955282) (lf 945860934235734024) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 16980549813) (lf 1062958370958917644) (lf 16980549813) (lf 16980549813)) (lf 878300893047848976)))) (node (node (node (node (lf 1335429) (lf 878300893584719896) (lf 1335429) (lf 1335429)) (node (lf 57727112224777) (lf 9298086838244058185752) (lf 57727112224777) (lf 57727112224777)) (node (lf 1761367) (lf 122610311200780) (lf 1761367) (lf 1761367)) (node (lf 13872528070710259515496) (lf 7453223277486374420500) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 13624369291) (lf 878304193596047406) (lf 13624369291) (lf 13624369291)) (node (lf 16443154611) (lf 1116988373152940072) (lf 16443154611) (lf 16443154611)) (node (lf 778319) (lf 909834883244310596) (lf 778319) (lf 778319)) (node (lf 8658067553) (lf 8707773020082839044132) (lf 8658067553) (lf 8658067553))) (node (node (lf 12147990677) (lf 1008919579315667022) (lf 12147990677) (lf 12147990677)) (node (lf 16980123805) (lf 9150395804158429397038) (lf 16980123805) (lf 16980123805)) (node (lf 16040911047) (lf 8117233999950018412552) (lf 16040911047) (lf 16040911047)) (node (lf 3162419) (lf 8560199086184591867974) (lf 3162419) (lf 3162419))) (node (node (lf 1269911) (lf 9150666003643397701648) (lf 1269911) (lf 1269911)) (node (lf 1053962173196812426) (lf 9298239979323086733370) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 16040911055) (lf 747687700647411724) (lf 16040911055) (lf 16040911055)) (lf 3309923))) (node (node (node (lf 4630585349) (lf 107212853018652) (lf 4630585349) (lf 4630585349)) (node (lf 164933992267788) (lf 85766739132444) (lf 164933992267788) (lf 164933992267788)) (node (lf 2040033) (lf 1004423673115541524) (lf 2040033) (lf 2040033)) (node (lf 16980599003) (lf 8560172037099036901396) (lf 16980599003) (lf 16980599003))) (node (node (lf 9731956875) (lf 837768497676632116) (lf 9731956875) (lf 9731956875)) (node (lf 1107989974220161190) (lf 927841584031383592) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 843877) (lf 1004423676470984774) (lf 843877) (lf 843877)) (node (lf 17248952513) (lf 8707773021182350671910) (lf 17248952513) (lf 17248952513))) (node (node (lf 1253401) (lf 1117024659922944112) (lf 1253401) (lf 1253401)) (node (lf 1581121) (lf 9150404814656219037748) (lf 1581121) (lf 1581121)) (node (lf 108807751456828358694338600) (lf 8117315064743311228936) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3547567) (lf 9003056054142271029322) (lf 3547567) (lf 3547567))) (node (node (lf 6509830161) (lf 819738698689347608) (lf 6509830161) (lf 6509830161)) (node (lf 1495254456089477132) (lf 1008926169741606984) (lf 1495254456089477132) (lf 1495254456089477132)) (node (lf 1974509) (lf 1044926379994693644) (lf 1974509) (lf 1974509)) (lf 3309941))) (node (node (node (lf 4764803079) (lf 1116999920441557020) (lf 4764803079) (lf 4764803079)) (node (lf 16174817425) (lf 8855247889082935050268) (lf 16174817425) (lf 16174817425)) (node (lf 138003407855771) (lf 1044925280483532836) (lf 138003407855771) (lf 138003407855771)) (node (lf 16980599005) (lf 9003074038853966594068) (lf 16980599005) (lf 16980599005))) (node (node (lf 1187977) (lf 1008906383028650038) (lf 1187977) (lf 1187977)) (node (lf 8120705077) (lf 1008911876090232872) (lf 8120705077) (lf 8120705077)) (node (lf 1990851) (lf 1098993765584724050) (lf 1990851) (lf 1990851)) (node (lf 3457297) (lf 8707854088174666743850) (lf 3457297) (lf 3457297))) (node (node (lf 14698127515) (lf 702640709391581200) (lf 14698127515) (lf 14698127515)) (node (lf 15369543813) (lf 1135006070465953844) (lf 15369543813) (lf 15369543813)) (node (lf 15906726059) (lf 7453367386077380771848) (lf 15906726059) (lf 15906726059)) (lf 3391821)) (node (node (lf 1368227) (lf 6715425574329711493144) (lf 1368227) (lf 1368227)) (node (lf 16175079569) (lf 9298240000213807661152) (lf 16175079569) (lf 16175079569)) (node (lf 13724918087124272316468) (lf 1062947375842476044) (lf 13724918087124272316468) (lf 13724918087124272316468)) (lf 3408255))) (node (node (node (lf 40134926082057) (lf 117660831105064) (lf 40134926082057) (lf 40134926082057)) (node (lf 8929043885775664726162) (lf 8265105201110486532124) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 68725987057693) (lf 882810541734133802) (lf 68725987057693) (lf 68725987057693)) (node (lf 2105595) (lf 8560090981101837107236) (lf 2105595) (lf 2105595))) (node (node (lf 83417800140907063963435012) (lf 1008911880586788928) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 12550758555) (lf 1008923970718318632) (lf 12550758555) (lf 12550758555)) (node (lf 15638241445) (lf 747672307484426248) (lf 15638241445) (lf 15638241445)) (node (lf 3490079) (lf 7453376426261984362564) (lf 3490079) (lf 3490079))) (node (node (lf 121506572230805) (lf 6862999522521609830416) (lf 121506572230805) (lf 121506572230805)) (node (lf 57729259987013) (lf 8043645207327418089526) (lf 57729259987013) (lf 57729259987013)) (node (lf 1135039063399416036) (lf 8560235080896750436360) (lf 1135039063399416036) (lf 1135039063399416036)) (lf 3473751)) (node (node (lf 88859811120682653817520134) (lf 8264979098121896673304) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 8929206034056095482002) (lf 1062954524547579912) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 8121147479) (lf 1044946171204288524) (lf 8121147479) (lf 8121147479)) (lf 878304191582781456)))) (node (node (node (node (lf 1335431) (lf 89620398800920) (lf 1335431) (lf 1335431)) (node (lf 102816082649227) (lf 9150566928849641881624) (lf 102816082649227) (lf 102816082649227)) (node (lf 16577650899) (lf 129749620613132) (lf 16577650899) (lf 16577650899)) (node (lf 16712114409) (lf 8707601874500905631764) (lf 16712114409) (lf 16712114409))) (node (node (lf 1946296333) (lf 963877534318641198) (lf 1946296333) (lf 1946296333)) (node (lf 12148056213) (lf 864790088797028392) (lf 12148056213) (lf 12148056213)) (node (lf 1827023) (lf 1004423676336767044) (lf 1827023) (lf 1827023)) (node (lf 8658034753) (lf 8707809048879858073636) (lf 8658034753) (lf 8658034753))) (node (node (lf 5838675991) (lf 1008923977362178134) (lf 5838675991) (lf 5838675991)) (node (lf 1135012671697354908) (lf 1008901980485648430) (lf 1135012671697354908) (lf 1135012671697354908)) (node (lf 15503777959) (lf 6125057697579801018376) (lf 15503777959) (lf 15503777959)) (node (lf 3277113) (lf 8560280150977884684358) (lf 3277113) (lf 3277113))) (node (node (lf 1237135) (lf 6641530511643681980440) (lf 1237135) (lf 1237135)) (node (lf 5033730061) (lf 1008911876090298432) (lf 5033730061) (lf 5033730061)) (node (lf 13577380161132323242088) (lf 891802890870751244) (lf 13577380161132323242088) (lf 13577380161132323242088)) (lf 3260777))) (node (node (node (lf 2483200005) (lf 878300893853155356) (lf 2483200005) (lf 2483200005)) (node (lf 11142328850567594819598) (lf 1080949679992406044) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 136354475983000) (lf 860280998322323492) (lf 136354475983000) (lf 136354475983000)) (node (lf 16846250171) (lf 7748524305053594992660) (lf 16846250171) (lf 16846250171))) (node (node (lf 11745222795) (lf 963877534721294388) (lf 11745222795) (lf 11745222795)) (node (lf 4362526773) (lf 1135007169977434152) (lf 4362526773) (lf 4362526773)) (node (lf 1892581) (lf 1098987168514957382) (lf 1892581) (lf 1892581)) (node (lf 3187075) (lf 9003074048749571244070) (lf 3187075) (lf 3187075))) (node (node (lf 10268893321) (lf 5756068777307456864272) (lf 10268893321) (lf 10268893321)) (node (lf 1597507) (lf 9150422829054728552500) (lf 1597507) (lf 1597507)) (node (lf 136905372803301) (lf 7305676339897124077576) (lf 136905372803301) (lf 136905372803301)) (node (lf 3293509) (lf 9003074072938827055186) (lf 3293509) (lf 3293509))) (node (node (lf 12953329821) (lf 981868287690604568) (lf 12953329821) (lf 12953329821)) (node (lf 12322920488879339945998) (lf 1135030259721961544) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 7852679219) (lf 882798990016725004) (lf 7852679219) (lf 7852679219)) (lf 3473785))) (node (node (node (lf 11208302727) (lf 98966985670696) (lf 11208302727) (lf 11208302727)) (node (lf 131954281660560) (lf 837755297430192156) (lf 131954281660560) (lf 131954281660560)) (node (lf 9224371956933029675162) (lf 1098983323445657636) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 17249050845) (lf 8560036937906308562980) (lf 17249050845) (lf 17249050845))) (node (node (lf 5570207763) (lf 1135007172595253302) (lf 5570207763) (lf 5570207763)) (node (lf 4362412057) (lf 113254932742184) (lf 4362412057) (lf 4362412057)) (node (lf 7852597349) (lf 1062972122370768988) (lf 7852597349) (lf 7852597349)) (node (lf 3195157) (lf 9003074050948594499626) (lf 3195157) (lf 3195157))) (node (node (lf 14698111115) (lf 8264843985735028801552) (lf 14698111115) (lf 14698111115)) (node (lf 56630687899719) (lf 9150548929844295155764) (lf 56630687899719) (lf 56630687899719)) (node (lf 16846250155) (lf 7453376393276635529224) (lf 16846250155) (lf 16846250155)) (lf 3408207)) (node (node (lf 3557105701) (lf 8855247886883911794712) (lf 3557105701) (lf 3557105701)) (node (lf 131956429406352) (lf 860278797419986952) (lf 131956429406352) (lf 131956429406352)) (node (lf 136905641320629) (lf 990899676335603724) (lf 136905641320629) (lf 136905641320629)) (lf 113262784528419))) (node (node (node (lf 684626317392527492) (lf 123158389325864) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 3557187621) (lf 9298167905236374257692) (lf 3557187621) (lf 3557187621)) (node (lf 123709890977949) (lf 1004423674591936554) (lf 123709890977949) (lf 123709890977949)) (node (lf 2105535) (lf 7453367401470543560740) (lf 2105535) (lf 2105535))) (node (node (lf 10182836931263069331460) (lf 1116999922857476160) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 138001260109995) (lf 1008926169741606952) (lf 138001260109995) (lf 138001260109995)) (node (lf 16443547845) (lf 891787497707765768) (lf 16443547845) (lf 16443547845)) (node (lf 3309861) (lf 7748542345840383574084) (lf 3309861) (lf 3309861))) (node (node (lf 14832345237) (lf 8855247882485865283600) (lf 14832345237) (lf 14832345237)) (node (lf 1477237857281687560) (lf 9298023804341949300790) (lf 1477237857281687560) (lf 1477237857281687560)) (node (lf 138554371817700) (lf 9003001974662858768392) (lf 138554371817700) (lf 138554371817700)) (lf 3473755)) (node (node (lf 1035927981531652258) (lf 8043645190834743672856) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 1728661) (lf 90166329114636) (lf 1728661) (lf 1728661)) (node (lf 16712130791) (lf 1044950569250865164) (lf 16712130791) (lf 16712130791)) (lf 107212047974416)))) (node (node (node (node (lf 1597579) (lf 963877532842246168) (lf 1597579) (lf 1597579)) (node (lf 1053944578863022218) (lf 9150666008041444212760) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 135804116066455) (lf 738671709124853780) (lf 135804116066455) (lf 135804116066455)) (node (lf 8389615707) (lf 8707628896098669903892) (lf 8389615707) (lf 8389615707))) (node (node (lf 237581) (lf 1008913530592428078) (lf 237581) (lf 237581)) (node (lf 1098977826827436180) (lf 981883680853491752) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 12987084341976450695200) (lf 1062957277017636932) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 17249050873) (lf 8707908128071660404772) (lf 17249050873) (lf 17249050873))) (node (node (lf 12282175639) (lf 1008926176385433690) (lf 12282175639) (lf 12282175639)) (node (lf 532543) (lf 9150512897748741242926) (lf 532543) (lf 532543)) (node (lf 66528037642341) (lf 7305649318299359805448) (lf 66528037642341) (lf 66528037642341)) (node (lf 3522875) (lf 9003056051943247773766) (lf 3522875) (lf 3522875))) (node (node (lf 2214830105) (lf 7600761203478323494936) (lf 2214830105) (lf 2214830105)) (node (lf 7315628101) (lf 8043708263219759530048) (lf 7315628101) (lf 7315628101)) (node (lf 1657395039200723048) (lf 1044925280483049484) (lf 1657395039200723048) (lf 1657395039200723048)) (lf 3408241))) (node (node (node (lf 11074084997) (lf 878304192388087836) (lf 11074084997) (lf 11074084997)) (node (lf 11745419407) (lf 8855220867485170778140) (lf 11745419407) (lf 11745419407)) (node (lf 104575551798932480008470554) (lf 891817740586237988) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 68727329366109) (lf 8117477200926966628372) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 1187857) (lf 1135014320561684532) (lf 1187857) (lf 1187857)) (node (lf 4362526761) (lf 981886979388424232) (lf 4362526761) (lf 4362526761)) (node (lf 1876131) (lf 1044957722653294666) (lf 1876131) (lf 1876131)) (node (lf 3293443) (lf 8707664936990316838954) (lf 3293443) (lf 3293443))) (node (node (lf 720660063086346376) (lf 6862873421732043227152) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 680003) (lf 8265006135112823734324) (lf 680003) (lf 680003)) (node (lf 136355549880550) (lf 8707628889501600137224) (lf 136355549880550) (lf 136355549880550)) (node (lf 3293511) (lf 9003074085033454960744) (lf 3293511) (lf 3293511))) (node (node (lf 15100813457) (lf 1134990677302902808) (lf 15100813457) (lf 15100813457)) (node (lf 13893197967) (lf 9150666037728258162766) (lf 13893197967) (lf 13893197967)) (node (lf 16443662515) (lf 1044928579017981964) (lf 16443662515) (lf 16443662515)) (lf 3375485))) (node (node (node (lf 11208417415) (lf 102265520603176) (lf 11208417415) (lf 11208417415)) (node (lf 92484965266054652776169490) (lf 8265006121918684200988) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 6510321755) (lf 882810541465698342) (lf 6510321755) (lf 6510321755)) (node (lf 9445872513900345131228) (lf 7305676355290286866468) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 12013707411) (lf 981891933633462330) (lf 12013707411) (lf 12013707411)) (node (lf 11511056562061215858712) (lf 136347495497768) (lf 11511056562061215858712) (lf 11511056562061215858712)) (node (lf 7315693637) (lf 1062977062656868447) (lf 7315693637) (lf 7315693637)) (node (lf 3424537) (lf 8117450195821876772914) (lf 3424537) (lf 3424537))) (node (node (lf 51129237020685) (lf 837748699420753936) (lf 51129237020685) (lf 51129237020685)) (node (lf 98531217785703672605851654) (lf 8855446060660679245876) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 893035) (lf 8707754990291166740488) (lf 893035) (lf 893035)) (lf 3539279)) (node (node (lf 125356406513826) (lf 819738699897421848) (lf 125356406513826) (lf 125356406513826)) (node (lf 50033618214931) (lf 891817738707189768) (lf 50033618214931) (lf 50033618214931)) (node (lf 16712114405) (lf 909835981346619404) (lf 16712114405) (lf 16712114405)) (lf 89619861667856))) (node (node (node (lf 83572548509830) (lf 136352529055784) (lf 83572548509830) (lf 83572548509830)) (node (lf 64324987412517) (lf 810743593928343592) (lf 64324987412517) (lf 64324987412517)) (node (lf 16980386013) (lf 882810542271004722) (lf 16980386013) (lf 16980386013)) (node (lf 2023663) (lf 9002893903664964468772) (lf 2023663) (lf 2023663))) (node (node (lf 10537312403) (lf 119859854393416) (lf 10537312403) (lf 10537312403)) (node (lf 12953542837) (lf 1080987063388209192) (lf 12953542837) (lf 12953542837)) (node (lf 1892455) (lf 1044909887320064008) (lf 1892455) (lf 1892455)) (node (lf 3309863) (lf 9002920942854914785348) (lf 3309863) (lf 3309863))) (node (node (lf 221199) (lf 837748700360425488) (lf 221199) (lf 221199)) (node (lf 7181393995) (lf 9150666024534118629430) (lf 7181393995) (lf 7181393995)) (node (lf 7584210991) (lf 738671705165299724) (lf 7584210991) (lf 7584210991)) (lf 3408225)) (node (node (lf 2751782949) (lf 9298023787849274884120) (lf 2751782949) (lf 2751782949)) (node (lf 1810629) (lf 107764957872140) (lf 1810629) (lf 1810629)) (node (lf 16577880247) (lf 1098999263142838284) (lf 16577880247) (lf 16577880247)) (lf 1008913528579162128))))) (node (node (node (node (node (lf 1106053) (lf 107212584583192) (lf 1106053) (lf 1106053)) (node (lf 57727112241161) (lf 1134990677303164952) (lf 57727112241161) (lf 57727112241161)) (node (lf 2007189) (lf 122609103093772) (lf 2007189) (lf 2007189)) (node (lf 2039929) (lf 6567779561946705330196) (lf 2039929) (lf 2039929))) (node (node (lf 11476787339) (lf 819750800632234030) (lf 11476787339) (lf 11476787339)) (node (lf 64324987297813) (lf 963865983540641832) (lf 64324987297813) (lf 64324987297813)) (node (lf 794719) (lf 891820491177246788) (lf 794719) (lf 794719)) (node (lf 9445859000902036996286) (lf 7748542328248197529636) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 10268876933) (lf 963883583041880142) (lf 10268876933) (lf 10268876933)) (node (lf 16980074653) (lf 1135043453861691432) (lf 16980074653) (lf 16980074653)) (node (lf 16577798375) (lf 6567707497755597504520) (lf 16577798375) (lf 16577798375)) (node (lf 3408175) (lf 9003074065242245660740) (lf 3408175) (lf 3408175))) (node (node (lf 1319055) (lf 1080943082922901520) (lf 1319055) (lf 1319055)) (node (lf 1053962173398212802) (lf 9150449853951027707962) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 16175194287) (lf 1044916484389896204) (lf 16175194287) (lf 16175194287)) (lf 3539297))) (node (node (node (lf 872488965) (lf 1116999920173121560) (lf 872488965) (lf 872488965)) (node (lf 7315169293) (lf 819740897712603164) (lf 7315169293) (lf 7315169293)) (node (lf 16711950551) (lf 1004410478975811604) (lf 16711950551) (lf 16711950551)) (node (lf 8255135803) (lf 8707664924895688933396) (lf 8255135803) (lf 8255135803))) (node (node (lf 3154239495) (lf 1135014320159031342) (lf 3154239495) (lf 3154239495)) (node (lf 135801968418967) (lf 837769590141796392) (lf 135801968418967) (lf 135801968418967)) (node (lf 15101304993) (lf 909835989198389318) (lf 15101304993) (lf 15101304993)) (node (lf 17249018081) (lf 9002776811174164250662) (lf 17249018081) (lf 17249018081))) (node (node (lf 14429642887) (lf 1080987068958376032) (lf 14429642887) (lf 14429642887)) (node (lf 1564859) (lf 819754093060210740) (lf 1564859) (lf 1564859)) (node (lf 108807751488355205487820872) (lf 8707601867903835865096) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 3473729) (lf 8560280153176907939914) (lf 3473729) (lf 3473729))) (node (node (lf 4362346521) (lf 9297861658262689251352) (lf 4362346521) (lf 4362346521)) (node (lf 1495245658788495372) (lf 9150593972437638709312) (lf 1495245658788495372) (lf 1495245658788495372)) (node (lf 16175177961) (lf 891803990382395404) (lf 16175177961) (lf 16175177961)) (lf 3539313))) (node (node (node (lf 882795696851320965) (lf 981891931620196380) (lf 882795696851320965) (lf 882795696851320965)) (node (lf 12953444497) (lf 810733699665920028) (lf 12953444497) (lf 12953444497)) (node (lf 138003542139035) (lf 990882084351082532) (lf 138003542139035) (lf 138003542139035)) (node (lf 139105067245805) (lf 9003001981259928535060) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 1224996691971784712) (lf 963877534855512118) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 8120623129) (lf 927847081589604392) (lf 8120623129) (lf 8120623129)) (node (lf 1990891) (lf 1004423677276291154) (lf 1990891) (lf 1990891)) (node (lf 3375377) (lf 8560181056392919564330) (lf 3375377) (lf 3375377))) (node (node (lf 10537361555) (lf 8855121781696298680336) (lf 10537361555) (lf 10537361555)) (node (lf 1613893) (lf 1008905279020531764) (lf 1613893) (lf 1613893)) (node (lf 16040960235) (lf 8707664918298619166728) (lf 16040960235) (lf 16040960235)) (lf 3162443)) (node (node (lf 352291) (lf 8855220865286147522584) (lf 352291) (lf 352291)) (node (lf 16175079631) (lf 9150666044325327929434) (lf 16175079631) (lf 16175079631)) (node (lf 16309182643) (lf 945853783786012684) (lf 16309182643) (lf 16309182643)) (lf 3539325))) (node (node (node (lf 22541666230281) (lf 10939334696) (lf 22541666230281) (lf 22541666230281)) (node (lf 133602945179827) (lf 1080949679992668188) (lf 133602945179827) (lf 133602945179827)) (node (lf 68725718605853) (lf 1062972118746890278) (lf 68725718605853) (lf 68725718605853)) (node (lf 1007727) (lf 7231925407792333471780) (lf 1007727) (lf 1007727))) (node (node (lf 14161436819) (lf 927848738507571264) (lf 14161436819) (lf 14161436819)) (node (lf 12550824107) (lf 1117005965339246632) (lf 12550824107) (lf 12550824107)) (node (lf 15906709733) (lf 1099008066416705644) (lf 15906709733) (lf 15906709733)) (node (lf 3522845) (lf 8707908135768241799218) (lf 3522845) (lf 3522845))) (node (node (lf 10478164980977407000588) (lf 1080943082922639376) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 1035941177349128326) (lf 837769591081353270) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1024109) (lf 8707773004689676255240) (lf 1024109) (lf 1024109)) (lf 3342675)) (node (node (lf 30239724216359) (lf 7084387477402337886232) (lf 30239724216359) (lf 30239724216359)) (node (lf 14698602707) (lf 990896930509520904) (lf 14698602707) (lf 14698602707)) (node (lf 16443547829) (lf 1098987168514752524) (lf 16443547829) (lf 16443547829)) (lf 819744752043212816)))) (node (node (node (node (lf 1597573) (lf 878301993096364056) (lf 1597573) (lf 1597573)) (node (lf 7046766601) (lf 8855401009271242670104) (lf 7046766601) (lf 7046766601)) (node (lf 12618104422856248672278) (lf 127556167467020) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 16712130805) (lf 7748371182666264117268) (lf 16712130805) (lf 16712130805))) (node (node (lf 13624500363) (lf 864786796906020910) (lf 13624500363) (lf 13624500363)) (node (lf 99517816152213) (lf 1135002771930857512) (lf 99517816152213) (lf 99517816152213)) (node (lf 1843423) (lf 1004413780731969604) (lf 1843423) (lf 1843423)) (node (lf 8658067521) (lf 9002920925262728740900) (lf 8658067521) (lf 8658067521))) (node (node (lf 6641530511650192507012) (lf 1117005970372755534) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 16980025501) (lf 7600923345159537033262) (lf 16980025501) (lf 16980025501)) (node (lf 16040911015) (lf 8559955857719852957704) (lf 16040911015) (lf 16040911015)) (node (lf 3195187) (lf 9002920943954426413126) (lf 3195187) (lf 3195187))) (node (node (lf 1269903) (lf 9298275985030361579536) (lf 1269903) (lf 1269903)) (node (lf 8634058124478159274122) (lf 927847081589669952) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16040714415) (lf 765702099425329164) (lf 16040714415) (lf 16040714415)) (lf 3342691))) (node (node (node (lf 1409392645) (lf 783715955829489692) (lf 1409392645) (lf 1409392645)) (node (lf 164933992218636) (lf 927827290380107804) (lf 164933992218636) (lf 164933992218636)) (node (lf 1843353) (lf 1062930883168428052) (lf 1843353) (lf 1843353)) (node (lf 16980598971) (lf 8707745989688981749780) (lf 16980598971) (lf 16980598971))) (node (node (lf 9731956871) (lf 878307492533633076) (lf 9731956871) (lf 9731956871)) (node (lf 1107989974220161174) (lf 1008906378532012072) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 942181) (lf 1062958376529264710) (lf 942181) (lf 942181)) (node (lf 17248821441) (lf 8560280133385698639910) (lf 17248821441) (lf 17248821441))) (node (node (lf 1677893641) (lf 1117024662070427760) (lf 1677893641) (lf 1677893641)) (node (lf 1441222253865320480) (lf 837768491569725492) (lf 1441222253865320480) (lf 1441222253865320480)) (node (lf 108807751488355205487591464) (lf 8560036922513145774088) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (node (lf 3178821) (lf 9003074068540780544074) (lf 3178821) (lf 3178821))) (node (node (lf 6510092321) (lf 864774695634141208) (lf 6510092321) (lf 6510092321)) (node (lf 1695823) (lf 1080983764853276744) (lf 1695823) (lf 1695823)) (node (lf 1974505) (lf 1062940778772611084) (lf 1974505) (lf 1974505)) (lf 3408249))) (node (node (node (lf 4765048839) (lf 1135014318951071772) (lf 4765048839) (lf 4765048839)) (node (lf 12886327440) (lf 9150395794262824747036) (lf 12886327440) (lf 12886327440)) (node (lf 138003407790235) (lf 1062954526426628132) (lf 138003407790235) (lf 138003407790235)) (node (lf 141304224719085) (lf 6272640672762163413028) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 1319057) (lf 1008913531129298998) (lf 1319057) (lf 1319057)) (node (lf 3557105689) (lf 1080969471201902632) (lf 3557105689) (lf 3557105689)) (node (lf 8929278100447367282850) (lf 1044956066809110620) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3490065) (lf 9003001993354556440618) (lf 3490065) (lf 3490065))) (node (node (lf 12550627475) (lf 6641530507245635469328) (lf 12550627475) (lf 12550627475)) (node (lf 125357547602052) (lf 8265069185507607035956) (lf 125357547602052) (lf 125357547602052)) (node (lf 16040943819) (lf 8117450172732132589576) (lf 16040943819) (lf 16040943819)) (lf 3457357)) (node (node (lf 1400995) (lf 7084360455804573614104) (lf 1400995) (lf 1400995)) (node (lf 16107962574) (lf 9298276037806919712880) (lf 16107962574) (lf 16107962574)) (node (lf 13724936101522781798452) (lf 1098976173398310924) (lf 13724936101522781798452) (lf 13724936101522781798452)) (lf 3506559))) (node (node (node (lf 79790579942186610048679940) (lf 119857706909736) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 8929061900174174208146) (lf 8265123215508996046876) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 8389369885) (lf 882798991828877354) (lf 8389369885) (lf 8389369885)) (node (lf 2105591) (lf 8707664933691781955620) (lf 2105591) (lf 2105591))) (node (node (lf 10182836931263069331474) (lf 1008913531800387648) (lf 10182836931263069331474) (lf 10182836931263069331474)) (node (lf 16845856939) (lf 1080981565829988392) (lf 16845856939) (lf 16845856939)) (node (lf 16443613413) (lf 765686706262343688) (lf 16443613413) (lf 16443613413)) (node (lf 3178789) (lf 8117459212916736180292) (lf 3178789) (lf 3178789))) (node (node (lf 14832345243) (lf 7084360451406527102992) (lf 14832345243) (lf 14832345243)) (node (lf 40136939708425) (lf 8265006136212335362102) (lf 40136939708425) (lf 40136939708425)) (node (lf 1135039063399416036) (lf 8707809033486695284744) (lf 1135039063399416036) (lf 1135039063399416036)) (lf 3490135)) (node (node (lf 100617059360903) (lf 8855274908481676066840) (lf 100617059360903) (lf 100617059360903)) (node (lf 1810643) (lf 1062924286098661384) (lf 1810643) (lf 1810643)) (node (lf 8121147447) (lf 1062960569982205964) (lf 8121147447) (lf 8121147447)) (lf 864780748316999696)))) (node (node (node (node (lf 1597575) (lf 107212584845336) (lf 1597575) (lf 1597575)) (node (lf 837765199679471754) (lf 8855446045267516456984) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 16577650887) (lf 129757338238988) (lf 16577650887) (lf 16577650887)) (node (lf 17249018089) (lf 9002749779680795328532) (lf 17249018089) (lf 17249018089))) (node (node (lf 1946296333) (lf 981880387217866798) (lf 1946296333) (lf 1946296333)) (node (lf 16443154597) (lf 98960878764072) (lf 16443154597) (lf 16443154597)) (node (lf 1843297) (lf 1044942878508122180) (lf 1843297) (lf 1843297)) (node (lf 8657969249) (lf 8560280132286187012132) (lf 8657969249) (lf 8657969249))) (node (node (lf 5838921751) (lf 1080981571400237142) (lf 5838921751) (lf 5838921751)) (node (lf 138551351525532) (lf 1080959575597318190) (lf 138551351525532) (lf 138551351525532)) (node (lf 1908841) (lf 6272631650169745866760) (lf 1908841) (lf 1908841)) (node (lf 3359035) (lf 8707854103567829532742) (lf 3359035) (lf 3359035))) (node (node (lf 1564823) (lf 6862891440528599253016) (lf 1564823) (lf 1564823)) (node (lf 7315628107) (lf 1080969471201968192) (lf 7315628107) (lf 7315628107)) (node (lf 13577380161132323242088) (lf 909817289648668684) (lf 13577380161132323242088) (lf 13577380161132323242088)) (lf 3309929))) (node (node (node (lf 4630683653) (lf 819744752848519196) (lf 4630683653) (lf 4630683653)) (node (lf 11745452199) (lf 1116978477548240924) (lf 11745452199) (lf 11745452199)) (node (lf 1794139) (lf 860285396368900132) (lf 1794139) (lf 1794139)) (node (lf 16846119099) (lf 8117459186528457113620) (lf 16846119099) (lf 16846119099))) (node (node (lf 11745222791) (lf 981891933230809140) (lf 11745222791) (lf 11745222791)) (node (lf 3691421737) (lf 864793387331960872) (lf 3691421737) (lf 3691421737)) (node (lf 1925349) (lf 945866978798223434) (lf 1925349) (lf 1925349)) (node (lf 3219847) (lf 7231925411090868355114) (lf 3219847) (lf 3219847))) (node (node (lf 10805780629) (lf 684626310882066448) (lf 10805780629) (lf 10805780629)) (node (lf 565315) (lf 864790089333997620) (lf 565315) (lf 565315)) (node (lf 1117024664621465828) (lf 7453250292487068925960) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3342661) (lf 8707908158857985982556) (lf 3342661) (lf 3342661))) (node (node (lf 10805780625) (lf 1008889885857480728) (lf 10805780625) (lf 10805780625)) (node (lf 12322920488879339913230) (lf 1117024657037197384) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 7718199347) (lf 891806189405683724) (lf 7718199347) (lf 7718199347)) (lf 3506553))) (node (node (node (lf 13355786375) (lf 107214463729704) (lf 13355786375) (lf 13355786375)) (node (lf 131954281660560) (lf 8855274910680699322396) (lf 131954281660560) (lf 131954281660560)) (node (lf 9224371956933029609626) (lf 1098968476817285156) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 16980549869) (lf 8707610890496253411364) (lf 16980549869) (lf 16980549869))) (node (node (lf 5570453523) (lf 1135014320695902262) (lf 5570453523) (lf 5570453523)) (node (lf 8120705065) (lf 119852807815208) (lf 8120705065) (lf 8120705065)) (node (lf 7047258181) (lf 1098999263142862940) (lf 7047258181) (lf 7047258181)) (node (lf 3277077) (lf 7305793456577180106802) (lf 3277077) (lf 3277077))) (node (node (lf 14698373275) (lf 9150287701274697891856) (lf 14698373275) (lf 14698373275)) (node (lf 47833655336967) (lf 8265123228703135580212) (lf 47833655336967) (lf 47833655336967)) (node (lf 15772246187) (lf 7748524298456525225992) (lf 15772246187) (lf 15772246187)) (lf 3440975)) (node (node (lf 88255274414891845003001860) (lf 9150395792063801491480) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 16107962512) (lf 860280996443275272) (lf 16107962512) (lf 16107962512)) (node (lf 139104933028069) (lf 1044942872669356044) (lf 139104933028069) (lf 139104933028069)) (lf 734170311808974864))) (node (node (node (lf 684626317392527492) (lf 131952334995496) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 3557187605) (lf 9150666010240467468316) (lf 3557187605) (lf 3557187605)) (node (lf 16980353243) (lf 1044928579018416170) (lf 16980353243) (lf 16980353243)) (node (lf 2056439) (lf 8117450188125295378468) (lf 2056439) (lf 2056439))) (node (node (lf 86321931657363) (lf 1135014321366990912) (lf 86321931657363) (lf 86321931657363)) (node (lf 138001260109979) (lf 1080983764853276712) (lf 138001260109979) (lf 138001260109979)) (node (lf 16443547813) (lf 909801896485683208) (lf 16443547813) (lf 16443547813)) (node (lf 3326245) (lf 8117477227315245695044) (lf 3326245) (lf 3326245))) (node (node (lf 990879889489084564) (lf 9150395787665754980368) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 1477237857281671176) (lf 1008906378532159542) (lf 1477237857281671176) (lf 1477237857281671176)) (node (lf 138554573168868) (lf 8707908112678497615880) (lf 138554573168868) (lf 138554573168868)) (lf 3490139)) (node (node (lf 1035923583015338118) (lf 8265006119719660945432) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 16443482323) (lf 105014500835340) (lf 16443482323) (lf 16443482323)) (node (lf 16712130775) (lf 1062964968028782604) (lf 16712130775) (lf 16712130775)) (lf 927848735286345744)))) (node (node (node (node (lf 1335443) (lf 981891931351760920) (lf 1335443) (lf 1335443)) (node (lf 8633913991695749628042) (lf 9298239960631389061144) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 9076798001593970114710) (lf 860278798225293332) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 8389615675) (lf 9002776801278559600660) (lf 8389615675) (lf 8389615675))) (node (node (lf 1171471) (lf 1080959579020197934) (lf 1171471) (lf 1171471)) (node (lf 1499191) (lf 1008905279020367912) (lf 1499191) (lf 1499191)) (node (lf 12987084341976450695200) (lf 1062957271447494724) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 17249050865) (lf 9003056033251550101540) (lf 17249050865) (lf 17249050865))) (node (node (lf 14429659287) (lf 1080983770423492698) (lf 14429659287) (lf 14429659287)) (node (lf 516155) (lf 9150666020136072118318) (lf 516155) (lf 516155)) (node (lf 66528037642313) (lf 7453223270889304653832) (lf 66528037642313) (lf 66528037642313)) (node (lf 3350935) (lf 9003074066341757288518) (lf 3350935) (lf 3350935))) (node (node (lf 2214830097) (lf 8043483061248158040088) (lf 2214830097) (lf 2214830097)) (node (lf 6241689613) (lf 9150512907644345892928) (lf 6241689613) (lf 6241689613)) (node (lf 1657395039200706664) (lf 1062939679260966924) (lf 1657395039200706664) (lf 1657395039200706664)) (lf 3441009))) (node (node (node (lf 13221568645) (lf 878307490923020316) (lf 13221568645) (lf 13221568645)) (node (lf 16040452263) (lf 9150368772665060474908) (lf 16040452263) (lf 16040452263)) (node (lf 104576584825608357357895706) (lf 909832139095752740) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 14020102025499227619436) (lf 8560199058696801173524) (lf 14020102025499227619436) (lf 14020102025499227619436))) (node (node (lf 10035172900632860393480) (lf 837769597188259894) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 4362526745) (lf 1008908577555300392) (lf 4362526745) (lf 4362526745)) (node (lf 1925351) (lf 1062960569982378058) (lf 1925351) (lf 1925351)) (node (lf 3178761) (lf 9002812842170206535722) (lf 3178761) (lf 3178761))) (node (node (lf 1269787) (lf 7084234350616960499728) (lf 1269787) (lf 1269787)) (node (lf 1614019) (lf 8855301945472603127860) (lf 1614019) (lf 1614019)) (node (lf 136355549880548) (lf 9002776794681489833992) (lf 136355549880548) (lf 136355549880548)) (lf 3342663)) (node (node (lf 15101075617) (lf 783709902878392344) (lf 15101075617) (lf 15101075617)) (node (lf 16040714439) (lf 8855446079352376918102) (lf 16040714439) (lf 16040714439)) (node (lf 16577880275) (lf 1062942977795899404) (lf 16577880275) (lf 16577880275)) (lf 3391869))) (node (node (node (lf 13355901063) (lf 107214866432040) (lf 13355901063) (lf 13355901063)) (node (lf 92487031301390908245950482) (lf 8855301932278463594524) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 68725987057755) (lf 882796792805621798) (lf 68725987057755) (lf 68725987057755)) (node (lf 1056891) (lf 7748398213060121411620) (lf 1056891) (lf 1056891))) (node (node (lf 12013723795) (lf 1008913531397734458) (lf 12013723795) (lf 12013723795)) (node (lf 1531963) (lf 138546787188776) (lf 1531963) (lf 1531963)) (node (lf 7315693605) (lf 1062977070374420584) (lf 7315693605) (lf 7315693605)) (node (lf 3375389) (lf 8560172053591711318066) (lf 3375389) (lf 3375389))) (node (node (lf 10477894764999764770828) (lf 864770297587630096) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 98531217821732469624815622) (lf 9150593965840568942644) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 8389533805) (lf 9002902895471056437256) (lf 8389533805) (lf 8389533805)) (lf 3162451)) (node (node (lf 125355399856260) (lf 8264961083723387158552) (lf 125355399856260) (lf 125355399856260)) (node (lf 12470512453668972421186) (lf 891787499385962504) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 136905641205941) (lf 945864778902454284) (lf 136905641205941) (lf 136905641205941)) (lf 107212047712272))) (node (node (node (lf 83572548509828) (lf 138549404860456) (lf 83572548509828) (lf 83572548509828)) (node (lf 64324987412501) (lf 819750793317302312) (lf 64324987412501) (lf 64324987412501)) (node (lf 15101304989) (lf 1004410480989077554) (lf 15101304989) (lf 15101304989)) (node (lf 2023647) (lf 7748524313849688014884) (lf 2023647) (lf 2023647))) (node (node (lf 86321931657349) (lf 123158389325896) (lf 86321931657349) (lf 86321931657349)) (node (lf 12953542813) (lf 1117015860944044072) (lf 12953542813) (lf 12953542813)) (node (lf 7047274567) (lf 1062924286097981448) (lf 7047274567) (lf 7047274567)) (node (lf 3391789) (lf 8560280149878373056580) (lf 3391789) (lf 3391789))) (node (node (lf 188431) (lf 864770298124697616) (lf 188431) (lf 188431)) (node (lf 6107521035) (lf 864793387868880954) (lf 6107521035) (lf 6107521035)) (node (lf 7449731119) (lf 765693303332175884) (lf 7449731119) (lf 7449731119)) (lf 3440993)) (node (node (lf 22542605918217) (lf 981868287690866712) (lf 22542605918217) (lf 22542605918217)) (node (lf 2007261) (lf 107758515421196) (lf 2007261) (lf 2007261)) (node (lf 16577781975) (lf 1062977062656868364) (lf 16577781975) (lf 16577781975)) (lf 1116999919636250640))))))
set_option maxRecDepth 524288 in
private def p27913 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1ba40c040058d7a001235cc6b900091ace359800485c30c7c17042e3863e0b8a172c31f05c9103e245840e8823122c20843b3891a0eca1d8c48d07610ede24683b687cb0cf41f2449d890e127224cc4870931126e243849aa073073c81c436b89220daa816c1af20593dde2488f769ffb07347fe5045835a127a7d9c3431f653ede2e38fb69efb07447be4f9d863e3e727bac1cb1ee90d3e19f834e9f4312447d04f5788f63d5a122c32b048907760e581dc878b12541e24217839e085a10dc1cf043508660e7821888a31244228438f86860e3a1c4c34307110e1e1a18386855b0ca415642b186520ac2159c32905650bee19382fa83f307340fc41f5839a07d20fdc1cd03f508760e7821c8483021c120426983a209a2136c1d104d90fb61a283ec83e707340f9436986820da220fc493083d0aae19482aa855f0ca4157427183a209c2135c1d104d509be0e8826e843f073c10f436786820d9a1b1c34106c50d961a0836487170d0c1c5438d86860e3222cc49108b11156248845488a7124422944578922115a7a2c3431e8902de1a080b69fcf073c7f3429b89ee0a6a0f0c1cb03c13e6e0e88f9a9f030ca47c046dd8f661b72821c46916bd07de28a81f68dd71bac0c05041806e0d2a81fcfd106951dbe3c2876ea07b17341a587350f5940ee0699002a07308e4043821aa06f1b643d650358a26142c30c50338ad215ac267436b82aa3dda121c6870486066a05bc0610a2a0daa05ac0b7016a008a1a5c337069540c600784bb03bd40be26180171f5540b6243869b09393fde8168ff713620afc5554ff785aa3fda816c9f316d60b0c562502b896a077a814c1cb0a161c3c00381f8a04f05040b1502589ce14ea811c1a30f0e058c373c72d0dcd40860d79006a03f06dc09e44a1890e128280ec50b0a75406e2c18581099d4066194811d0555405e3bf87b18f661ec280ad015202e26bc16089aca02f0b641638aa8a02b0b6c16282d713b5404e809880705b22192809c2db05ae204a808c2370431403e1c983a11be13f3e27c8fcea01b19bc33b865ca0070cdc01b80f11fa20d2a5b9cb732005402e50280671311402643e88f505aa209a803c4870d3612747cf8f4ca00b060c0c6813c96e72dcc16a82bf15652dce56882c316e5400e4f189bb057a27ea800cffb1ff93ffe00980749ffb01540fc4ffb8a26143c343425f8392097a7fcc1b102793fde4ee82bd13e53fd627981de9fe713fc026852d00e63fc63cb86c38ef21b0a7f7c86b10320b544734fed868214241b34feb839a142c0fa4fe9814208d27f3c557011e08727f2c9a5012a25227f1cb6116b63f145b24deb9bd63f7c6ea83931bf53f7e6f58fdf072237627f0c37309ae0d2a7efc3971bd737bc6f5839d1ba53f767a48fdd1fbe2c9416c8b2c9fbf0afc1638b409fbb3d244eb89cd0582273a7edc041021d3f661cc83951e011cd63bc873483c313e402281e09faf13dc2f446d98ef21b627eac2db0b993f4e27786570bd13f4639b86db8e3e1b6a7e7c04503bd3f361ce839f19fd3f2e25f84c10c713f2625b84b90c713d3e28a8f4e9f8f139c28586289f8b1a2c30e855f08c6190c7e1c59b1f831efc3e0879c865f1a3418e81af065d3eee2be85610b35127e2438697093d0a6e0e5829b1f753efe38686d29f7b091404480b907151c363dc870c9f7701040f04fb99f72138c26f8f069f7339ec26d8e7c9f6f039c1f64fb58d821cc20fbc1cd00c208fc0fb4fb3829a05241c44fb1892615dc011814703353ebe39087058f961c127d6c77d0dc31f0437046298c5618a42674fab839a07da7a7c1cd1e9d3ea60be80c49f4f050c21f4fa58afa16727d1c57d03ce08d27d0c63107d211527cfc7290f071e143c14f9d8c4e05141714635864e18d42c08686869f010c1a74f9b8b8e039c1364f9984fe034c0794f9789b2075a3ddc6f10d831eec3604f958e5e0d2a7c9c62f0d0d3e4634f865c9f1f18b432e4f8d8b5a3e2e32d85729f1318f42e74f8785da066a7c2c4bd096e086a7c1c1b103720c427c0c60302520aba7bfc0cd00f13df62e2863704dd3dee06a80f29ef30cf42d980d507c91b5e37987990dad3dde31684549eeb13b40ee407f8396073c68b407d80fe001c03e4f6f8c22185c34340db8686155c047838a81b3036c06c819a8df33dbc37c4f73892a163c1e24f4783a20a4c7a34f71823a04f237ec6fd0e7b1de439e47478f721d1a39cc4f703c51ad635a87389edf1ee43c8474f8f461d3a3b1c11f03351aee35d87629edb13fc1ae47938a5a1ade35b87929ed713ac7b3473b8d6e1cea387c4ed03bd1bee37d87bb0e1d3da627684f909e63c0a7b3c33f069d076e0e581da9ecb1c043d186e283bf072c0ef4f638f721be20f1c1cb03c53d8627684f91bad3d7e0648f5d8f021b363d186cc8aef048c09380228ae715dc25b85729eb7049409080229eb3046c08c80229eaf18b40a684549eab02840634f538ace3d4604c83aa9e9f01840fc4f4d863a0cba7a5cf4b059a0ad41648ab29e973d2c5b982b715a13d2e15d82d115513d267a48f4b05a60aec4ed4f4b9e922dcc15c89fa9e930b3415a82cb13c509060e68241042d3d1e06e85bd04d93d160a4814d07193d0e16582cd104d3d0602c805d03353cfe79f8f41004e00ac6be4f419e7e340c0188ce89e7f00a4017803519d5) (q (ReplayFast.packedGroup 6 0x416405f509389e60772846c14d08ad422e2bd83b4a0cf14541b450638c3a10fa7f1c71f0f893d960d18f6496c306c408181768e83187c3e7857d04261e6c382871720c608ca2cfc1570c6e115a197cb6115462d2c291832f0b3e293c1868b412106158c5af85990f4e1cac3a09089035625da2cfcaa316c22d2c291859f1682423c39387a10ac616622cfcaa316c22d2c2918563013a16643d286cf0b3e25dc0cf90668b3f0c0459a8aa316c2158c5a585230b321e7437f822d042642322ccc59f0cc61662197caa316c22d2c2918b650d16157c2cf87a50f3a1e0c3a887991fc6293c1978b5f08d2127432181af0c3e2d0417f8b34865f2d2c5518b610a462d942af868b0b3e1e943c187510f3a1e647f18a4f0d9e1e7c3a1832f0c86187c59a82ff21150cbe21789d700da0cbc1bb8977073e06940644fe396c22d942af868b08de190c30d86670c3e3f8c59a8157013a0eac1bc845708e22d7c848c1a30939423e0d09088a11b091c586508b96821d0412c50898d323d32843c57d042608ca83fcf4d018e08ae367872884532a8c1158229061a2d0483f8b5f210b2d04841c1af21031a6c7a687290f06128283fd07f16c20f341e38b4b12ee2d4403581ab0132028c06486c70d9a1d4c39382d51e9a275c3318429076e0d4c5aa507f8ac61a643a0897703560264838cf4d045e1c0439347418d320f245a58b5120e215ec3d287a70eb61cac7a6817b034e0edc4eb835308522d52114ca4f0e822d7c2358228a0fb1a6c7a64229949e1d045af81a3045641f44bb900716820c041148b3516c202540a08f65a08a3eb40b242298602092459a8b0d012a050410981651eca08a283eca4f0e822d7c0d18aa31696401c5a0824d048e2d8458685230d2e41b47d2507b81460ed283cc6cd018d41de0a08164a0eb0594839cfad09391d062178740a0d315ec1a983b6a0cf01ac06450438736059281ec72b0f4d1d06527822b1546275c821874112ee019c0ce903d0d921bfc16a8b4106022cd404a8229045e084c58682490ac62d823a0c3cd07922d2c5b08b5100da148c2bd842116aa0d4c1ba87410e861d4c3cf83b1072e1662821c9d7149e08ac5518b4b00da410c4bb807d08fa025c67d5043954601b4115847d019a027467d4703813a158c117422b96ca08ac3819042a09b41ac250470396962d942178aa313ae01b41978977034a0264834432f879a0f245b08b510d16148c2bd855f0b2a10843cf8b550e86419a115cb6504562d04347870316be06bc826832ea0df04d40cd506786a60dd2115d06716962d9455182ff166a187c3818b5f0d1a08ac4bb806b035a12743bd877d0f021c5c3cc86cd0c86031c064822520c705f41724f55a02601e2381c42f13ae2a8c8318b650e062d7c34689d703522d2c24e87810d9a1df43cc8aa300da419c17f8b350c3e190c2b08b6120de09244bb8f5516191c0e55189d70e06418e16a8b408e072d2c55189d700da419c5b282ff166a08ac4bb807d0e0607840ee8f7503b612d40039062a0cf419c18d5071879a0f245b08b510a4615ec2ce506f8d1a09341238b61161a1f3c836c49d20d71e0c3d2506795462d945278b4b20ce25dc0358095033e41a606486c90dfe159c1175067849a091c5b08b0d0d16148c2b0857d0b2e1e7437f809d045d41963a986c6a0c7128c6a78d7106da35642108368a0c3033403e505f8afe08d282ec0c71fd2167282dc1650192416636686e28e671aec3995057822a2d5282ac76b081d414e24e90518c86413e3cc877ca09b1ca43c1849ca0971cd437450498d7a1dea823c067207b02540644f5f835a02647af849ca0270144029819a800b00143744703813233aa115c24d04561a2c5b0422b8c3e091c1268b0d16c2084c2b0822b0c861c0c3e35011812a40267d48164a00309245864ff3818a166c7f4c6d10f4d3f8600880749fbf138481e4fd98c3a1e8a7e3c0a3018d3ef601e81da9f771a34236849c9f4f0b9438ec71d0f0d3e6607385c704dd3e562708f9484870cac1214f9786e23fca7c4c1cd20013db61a18fbc96e7116c7ef47cf8d163eea3e6c4db1f111f2e1cd8fd88f9300b47f047c1a02640223dfc1cd20211ee61918fe88f6740545b947ab839a3f1a3d1c4891f4d1e1619c8f6c8ef3070c7cb4777806e3e6212ec1c904b908ce191823287030cec1c0472d83563d521adc33906b50d7e19c835e83db07140f641e9838a07a20f5c1c503d508d6191823483af070c0eb4261839209821f1c33d07c50d7619c835c86c30ce41b043df867a0f7a1f0c33d07c110f6244843c887f122421f43b5891a0ed2395c72d0e551c76396871c8e171cb438547038e5a1c0a368c72d0da106063c281808dcb1e1437247518f0a1d423adc7850eb51c7e3c287768d9f1e1436746f78e3e1bda362c71f0d891c4e38f8712800b1de400247658ef21d923d0c7a30f411d663d187588e8b1e8c3a247018f461c023b5c7b30ed51d0e3d987428f331f043df47738f821dca3a6c7c10e991c663e087188dff1f0437f478b8f961e2a35ec7cb0d791dc63e587708ed31f2c3b447538f961d4a38bc7cb0e2d1e3e3cc87aa8e2b1e6438a47898f721e22359c7b90d651d7e3dc875e8cd71f34335478d8f9e19aa3c5c7c90cd512ce3c584b28f131e2425946ed8f1e12ca374c78d0965060637681808d7b) (ReplayFast.packedGroup 6 0xd6e27f835a89a3015c1b440d181a230cc2688c5904422fda62dc0cd00ed13460688c33227a1342073c0e70b8e09c25eac03f1ecd2e1e27b81de81a3034419386750d020cac192829718d244c45ea8c630c3218245c38b130426316460fc219042e12dc00481de97ab44c45fb80d1052a307c017829718d20a2462d8273032e06241928fcf0e1e317401e84e117aa04f47ea812f135d44c65fb80d1052a307c017829718d20a2462d82732262034414b8c6909c23f3c62e513d864e0cac85051318b6a034c89f82c1057e44ba7eac5b501a644c412f87110e1a1b643d48fd501e144c616182c5225f03c481b85cca21316f413550e381e21b5c3bc435f86e213fc026835e98cb00d407886d703ad2c8e01c91089613173414dc78f0de503460688c3322620ca4195829b16120c9c59180d11866084c62c82190a9a1346632822717ed0346867913d18b6078462e84d105360ca41928c6921c6307c0688037225e2c942da913f84be1c4438686d90f5203c416c85cca27b0c9c194913384d609a425c800b03c544be897827f18b5438e63483270652438c899827918b513462688c6909c6138489e44d189a244fc61944d189a2077289fc4e5080631727b5c03f1ed544f661981e118b944de2da85cc81a30c9c19480d101a609a462d4257817a164c12b429b85360c9489c8431226d44ee7ae9112a27344e415e82c3139d44e64d582bf152944de14d832504520b041628a94a26731a402081e309da318c89991358c1208a2899c6750d021862898d12f04ea316a14dd12f18b60a6c13a8c32853744bc62d829b04f231a214dd12f18b60a6c13b8c1e8e7300f439c512f864e0ca4135826921c612e42de800b183e078c6348287186544b6194832b225701540f950b78afa166a115c1ab045517162e290b6a253187c321512789460f42892c097033e0592891c5ed0c1942e605590b8a24305f406350df88be18747ddc68d0346437c7dd511f81461db43b487590ef60edc33191128f7701cc3dd81d6a23b055c31b8454a1c31a34870511b815a02bc011511982820b8e30f82e2a22f180415951158d36444a864c1ad2191444e0d684a0a223084c851510f88da0592886c1150bda103a885c46f0dcd4426272834a84cb3d6c0118265055d441e2bd859aa20b068c0a1846120e9440e2b185671799440628f8b068c8b158432250ff8252107a87ec61d20a53bde6f587cb1dee0e8479440e181ca03840cd4a7188d211ac22e8a70a1f7158c50f50f988d211ac4d3414b864e052c0cd50f7851e42ca87ac17101b1430e2a6821a9f5f3ebc119507d835e41f229fc78b218514f629e84b50a7d40260cf86cf0dca4022879cfbb21e33d7406250ef86d20f1282bc1ad20ae031a824c487022a412425050ed8aaa0872875c0eb033a058a874c1a31f75439e30e86429efb09bc7be85c708a943963ac8780a1c7037413450e1893a437e8278640a1bb0fb420550538d1a414a86dc3450686114a86cc013021d426e84d8756a0cb419406350d7865e0592373c1410c3e1b9c0b250d58cce190a869d04f093943462888368a19f13dc0ee4f8583b607740048f84a19b3d7485450cb9e9a05943728728a193028c062507fa0fe0d2a863c59b0f4a1e0c24c4147828e05240114fe98a4601ac2cc8fe9019143160cd82a304891dce3b98754a1871e6c2cd505d8a4601ac82e509f8d1e427a860c42f00f942fe3a983b4a17b17ec34350bb86f642e62bf83b4a16f170434350b58afe08ca859c04103c542c629690af8d6e1bc2856cf45078942ae3a18374a153028406250a78cfa0912852c68d0939428e0a0861f05c942862a682188ec7124c3b147238d1e3d3432187990e45427e0d5809904551d163a28780a13b084c172509b8ed6104284cd04d0b35411634b9051208942162be89d78d32275a83fc6f70e6d416603480c920af3d742505011832a04f2803c62706f610fa800c0ab076d3d962368b4096cb0684236900696bf18dc22c4b41834602548228f650f0205f436680c4966b0d4c586c5f1022e1042527c11d055d08ae7a6822b0189275e847903d0b3525de2af868b08de050c30e837b0c863f8c21f46e78c860cbe37387c68453275c1148b5f065e0c34842432f93ae08a45af832f149e068c235900716820c041268249166a25dc586809d02822d6e050816516ab416406249d784522d7c5b289d716822d460d78469200d2d2e08e82b0965b01547d549d784522d7c5b2907f12ee06b44eb8a4f05fe2cd430f8aa38d1a11a42b3905293af08a45af87b9835a1a34236849d0efa1e0437086cd202108a61978aa3045240044eb8b410d56123c1e683c712ee2d2c5a8806b0356028c06386c70d9a1c143a987271e9a0af40fe8663165a1ee41da83b706522c341bd83530b0e2d6c5aa862d0c061a1a4ebd001061a293c1808b3502820c7c1978aa3079a0f1c4bb8b4b16a202740cf806b091a028c06486c70d7a10bc210905713ad40068008b64a0ff09341975001865e2a8c1e683c712ee2d2c5a8806b014640045a0868f035641fa84ac22b1e994006551832f079a25dc5a583c716a2028c84a8a4f00d60bfc59a85670132030c36486ff045a084c800509580d611bc0cf809701821b24370874d02ca04fc0a1814116b62cd431b9094a12f1a3c7a650959ea60de42388456817f))) (q (q (ReplayFast.packedGroup 6 0x3eba69fc7ad18260e8466f4d39a0d6167269bc36506c6341e00384b51ecd34161a28fb69a0700f47fa4cdb850e075a3e6c4f321651eb624884950ecb152c1c346db80ae0d921f2c06120cd0d3634f8f9281e700fc02280431a7e1d940798d03050a011401f80431a0600941a686d91ef605746b4434d808a00fc1a68d270b661eb43e68d68869b011401f80431a0603542d9834d004a002466d8d1f071a10dc1f287670db63dec0ae8d2308ee15d266dc045007e44ca079c22119b600946828d3f1a0e1d941a6803f001203cc871914099b700946828d3f09c6341c14387650b660d3401f8009044e088469b80f3844e0a1c27185b302ba336c07985750db218ec3d685ce9a6f34dc8a0821d05be098438687a90b9e18ec2ba8d389a87013c0f54d3787fa350a683c765069a00fc02182271f7e3442682c765007e010c00480d701aa341c11090e31a091d9601f804500861d9468182271a2208842a68d048ecb1d9401f80452286089c0128d3f007e00241108d3719b634e61fe8d729a6f1d9401f854d1a6e0e647c68d38a28f16b42b95145846e3eaa8a1cd1f22670e646b447658eca00fc2a58557226545061fe8d38a267089c6bac2211a791d96022803f0aae152c3b24d6987fa348a68ccd1904fa09fc6814d199a0e0a1c68c47658eca349a69fc03f008a34a469f82271af534fe01f8d751ad2011469480090a960e3421b91330ebe31a469f5133801200fc0228d290086344c06a802522821b4c89980f29aeb00fc1cc8d74a28309ec69fcd3f1a9144e61138d28a26705746bac3fd1ae934fe11382211af634fc2a690e2a1ff1d7c3694765844a345a388c7650e21438e173821ca19718b422850af8a9a15d283fc305043940ae2a685709fe708dc8614fbf8b5a15c27dac54b0715338e10d84bf1f55336e14385b301aa05747bd86d30ebe0f9421b84390442359c69e8caf8aae0e32653c4a3079d328e27f8371009a0d72296c4ff06e214b2643c7670db603c2641c60321fd313e25b84b507720d9c37dc011071512be018802b19e507a662786ef03ae12bc256825f0df607a2627cf630e1a313a639c1a1219531ae32b8c6298d3035c2db83e4830306043c64c6389de152c2ba471384c21c4c3764c5988720f9262ac0d3006e03c47df825e989f07a4258825e988b16a42b84c43864e0ca4144913280df012c097806e987f12e42638574987b18242e64c3786560c9412a4c3597fa088463640d189fe14aa024c0d118c6012260cc6150a6d2fb614181d697cb00b41a58fb500e101260688be500912f9e397834a97cb0ca419581f3000e0ca4195902b03e92f8625f857497bb001c0ef4bd78432316410b46e98d861ba2024d0e300922f5c26c84d718712f5e64b84e51895012687180d100920cac19285ad04a11d663ac876c97a7164c2b847bb896a12fc2b846758cea1a043c2c5e10c311cf689c8a908e6f034c07846e9809a01ca1fbc035025e08243dd4257898e17a2024c3f7009209cc5f2825704f230da12bc27317ca0ca4195827d17cd0126634832b064a01246438c97187213fc8968bd9009a0dc4106802b03ae1bd437886c304ad150e857852880930fdc6348bed188a2f840248c4f0f0a00e41b6820d0e6e0d2a024cbe106da13fc2da81c9066e0c9c194832b009244b45e9804d03e607d400884bf043e30d42a183930dd230fc39e8bdd071501262da832706520cac61e820d03e607d48968049002212fc2a1821f17ad2fb660c8bec981f00e46074c19864e0ca41958c1903e530f601c836d181f41fc0eb43f7864e0ca419583f717da303c60cc01304e213040fa4c0f86520cac0f94bed86520cac61b8be7990607cc5f384bf064e0cac008821f044631aa5f3c329065607d25f2c32706520cac13582690982004c0fd43f787ee2f866258cdb044e303a5eec3af06b912ce25183d687ef0fdc60c84b3225a2f62259c4b30f0b44b45f644b398861e1465184b30a8630f2259cc430f0a01242db84b28f0b44b45f044b386520cac0f981f5225a004425f8be5071a11041ce8be68093310c19b8c55039212cc39d8c6906520cac0f981f5225a012400884bf17ba2f841c5836d075e1e12621c379188531566348329065613f427f81fb00aa2f72621c67b064e1a14194832b188612fc2ac81fb0022085a621c3270656088c10c8c3da25a2f5a60cc3f7225a2f4a1fbc1c918d20c9c194832b183208340f981f5187230f462a8c4f0092004425f84fd066e0dcc10f8c350a860e4c61f838b075e1e1439d83f7096530666348c191886321c622cc3d195e31141c98ca6988b31a4651822318e5310e6718c39189e0e4c61f84ff067207246518c350a863fcc37483f78b6e310c1ce83f718893fce01683710e6a0d2a671cce3193a089c5fe4737805613fc1b8804d06560c9439b87310d8a095e35b807104ae14aa671c02b09fe0dc402683390f921cbc39b87310d6a1b1435b878500e601c4295852d034a028c04c86910ac615ec7f94ca3864e0cac2ab808f043d30666518ce307423062871c0d121c60cac19484b503e944fe857852aa26312fc1c550e381a2438c7b350b189b242c43bc4181891a02ac0c050e386520cac00381f298d30ca4195851500c207ea631c32906563faa62ec035050204bc8714c59897e00440fd4c338b5e0f3a5fbc3b901b5) (ReplayFast.packedGroup 6 0xd6400251eb81d205823c4c1c90f1147a62a3856e9abf17946af51e7839a074415651e5827e11628a7c5470ae116362c6914ea3c70fa48b151e182ae0c5a8efc11722fd099e1338a4e9d033a041b78e789e1b355478683731dd9476634691d8a3bb100409e51db834625428ecc46909313f4e0d18fd29a5334a424d5105813a44127e9c49b0efa02743708fd2a3af021c10d51d5a00e1dcc85d509b8156045c84d432f865e058a869d0d3225146ce04e91b2a1370d4c2f8909aa3a3474421a51d387e2107a8e8c3e71905473e27c84f71e0d423604e80eb08d6059a23dc47b211947362518dfaa33b03ac8ce51cb8d2612828e4c019002602ea8e3c3ef08b138ee71d8e0b06e2344a7d6cfad2379408e08b840e8c8b172c3224e6da0461272725c693160538ee7258e3b1cda3a7a694cfad1f251b16026835f0d8a01c2689cd131a51471617e8271053939b613f82871cd9470e180830b04dd426e84d83b68cc319848bf51c18366454a8dfc115237546f60d19076a3770d4c2f68410a3731a5c25051b78d2e126271dce4b1c25382e71d8e0aa35b147c8d651b582fe0eda739c37306e239ca8d9c0eb02cd46c627f90b0a35f036409551ad8d2e45c425051ab9aee35941cd8cfc86c3140c1b051a987fa10141f88e4301aa3cc28d3c129056146966ff8dd906da37928d1cdff19fe0dc46f24f1b9aee3c0c1b78f1aa3433d740604d438a06350a8cfcf2b1bfe0e547815189894637ac3e58f2b1df20e747934d4981c6462268cc14321ae439a689c1d31a32344c13d8d4882d30b9c14e416782ce05e40b4504f84fa3732322c46d21d2413c322519d88da43a47d68168a33710d41f7841ea3332b3c1608ab098ab0a842da8c54a32f27e41698ba8a32b0b6c4fc4e8580ba07e2507ca0f06a62822734c27f1c09382e7428e0b04fe39a28c9c03f00ed464673d8d9f072a3a328c7ca97136203ac516517982ae0bea8bad1751d1a39ec1c88e989af301847d54d299a3234a26afc6790ce245e26a9cd5f1af20db46a9518d82ae053418c518b80be10641b4518985d209ba8c3c693230b06a42504fe180123f82855d0ab0ead2f960268be4a3070fc464147458e8a12828c0c2ed043945fe1a98410a2fb0364087517b86e20dcc778517988fa19728bbc0e107d945d68ba8e77072e39d28bac393073a3a2280bd017094145ce3d8879ea2e31e043d08594a2df45bc73a839b1b2545be1d083931b2d45b67838f2f072a380a611c02d06e6012c0f58c2300e145ae2b38b04a25b16d47ef4ce781a6339a7cac01104350cde19b8f948f130cf43c44fd5850a3f52824c1a9209141660d29058a08f067c8234c3d89aa30f2037c20300dd43f622f90fc87ef0a041fb46458d161912887c1a3221d3e268968f889edb0cac7b6515b8a0a456a8abc0e322ad20760d1881c9fa711847e946d589b21b5263cc03518f1332e26b8cca869b0c9c1a65169837204f285dc0ab2175401e0a290069f470c8c7d144af807212ba3e4c3370f91459e01e870e9eaf12447ab45078a0a141c34351458a1645128b2c47907ce458e0a68454a2c3130c25d8536a2bf017c1b2515d831a06140bb515b8a8e139c2674ee98a1a0d9a771c05b033538ee771827d04f638ea771ce23050e3b8a725ce4b1dd20a1c7124e4b84fa09ec725515983fa01228abc193032245562e2826ea2a71254059819a903b118424e481b903620742675151834206ac0d38934a29f1624267514d8ac21a2c2cd514b814615ec1db50f7811a11141c650678ce219e432e4fd382863e4a7dbc1a302c53e4e0d1816499cf16d412f4ccb86da410262cc0d518b1323e3af83e2990b13dc14b81dc986313bc2a68c3098f30a040eb4c7189de3f4c32b84c70add319e349910498bb17845a34003841a13641408c5d00060fda629c0cd1f251ce614b87389863195c2b74c27807a077a36ac20d03ad0a6e14d81d68d831b0436a4c239ec61afa5f3c2e704311cfe2d682528d8b1b1439f478981ae16dc38940b7984e1eb43c48c27071e308c11280b68f1302dc6138405071e08941d08c70816f304c61880b709ae13546738ca0816f304c6138c3118ce314c1fa8ccb071e31e464780b7092212541c38541096e3edc650803317ce0cf40e387890b6e43dc6424fb7852a0782673c40919cd32ce2d985cc816f124c24a850109fe02da647d06719660db42028ca098cf309c633838f044e088463c4c678f5a309a293c5270e6107ae280804b040e07aa05bccb3016e319a616c041052a076a613cc2d0802309a615c54d0439309e6168c2b07fa0e546134c2d985a10147db839f191d452609c9060a287002410e51338146415a647c399191d42be02a807a9fff03741374fb79976101469fc3951929337e02081da995b2fac8998cac99a3195c8574c2d98560e6461645278d6e149a149c5bd01ba0a4c1374cbd80163ffa1aec04f0a060d7264dc5b31f6e3dea609ccd1193634fc65e8395182533466098cdf197a0e646684cdf8f5a337c1d18cd187fa334235cc6bb0d71450625b821ca267124c24a86da97c312d45f0438f892212540478557071d438e2de826ea16b198c24e50b385ce0c4a682c49309223412833c493092212541b18365097e00441c7503785ce0c42078c0f11f6f40dc2e74faf815642d27c9c48f092a0f426b4c0ab0afe)) (q (ReplayFast.packedGroup 6 0x1ac49c50ed85de43b295ace0904fe399a959c4bf096e14ea958c5c504d538be51680671335170e7228e2f072239022dfc5c30b7e1a1a957c4f11ecd16ee28581f88b7316ec2dc8686a55b03f408580b4a0bf02ac82f52ab8bea17cc267504da09a3e92954c69722254a9e34e865ca54b1a44889877f0f021ec43d0860d0cd21672951cd7d04fe3642734ce691cb14a860ea822ea53f0d8c902929d8a221a1a94dc51f15414a660e68244a52f3f9c12250a7a14e0aca94ac05b06c945ce0d58f4c9183147c2be917322451c2634888c0846b15fc85c870904694a4e2bd86910a3e16743cf87a50ed64a4a36bc03503ae1b5c07652938eb610428f8c4c523e1425684a80c8a2e745cc2ce529180ae01e2947c19f012a3462946c553070d4a2e2a4856ea437176430c45358d22486a299c5350a6618a2384c75b0e1135a66b4907c81eb1394077c0d518c9000607a800101dd10fe1bd857b0d16157c231861d0b2a1e9438f875b087e3b6e0be83b4983303540698eda8a0b141460c52898776036a943c2d5057a277a934c6970d1a2eaa930c5230b3101be014806e8b431684934522b89ca4982900c55b2401478e0d2922aa39f13cc8e750018afe400236ac02b0da9099e2fe8266a34f18c48f1447b8c5a11ea6bcc603234d1c4e28a8d788393072438950c586564312942c58f0b0a0942923d24716d74a1416282d716d54a165bc82bd17313ba61df8ee8a5071a4c24e4e53840a082c7294e5b8a0a13ac29c4db59b6a089c1128e5a9b6b36d41118d92a50308941138e62a4873a749218dfea4ff015c774525d80aa49726afc0cd1abd49f6046844b02b1357e2d28d5ea4f70b5c50c52779a2e44b2932c14302822af25bdd27b057a0b5c5bd50c78d2e431a691cd2324ca08340ff8eae8a1f143c0fa525b96de0b0c4fb525196e20b0c4fc506d8d2e41b42cd5247958a2b741608aaaa4732b1456e82d9136145c634b91710939405628284ed0a71357e18590151abe496a68bccef2472345c923524d9a760814695524b99fa08146764d31a49635dc1028d30a497083c1018eb2a48b492c9228d26a49749140fe8d30a48b08241018e56a473089c91c4d17844a081a677cd1719dd48e60ff92449a2f08941138d16a25b44b47598e9d03fe35da896d12d1a4e0804698512d841a44b22c8c50d077e164280ad25124720c2c925855b0af219f4187927d0792453c25a84f31a2a493493b901513ae34b451b81a7058226445a58a26a02b2b445158ac70a3e49fc2179014a4ff0ac48d3918b159202741a98de29a5b34b4844527d8616496a93dcba7058a2dba93ccacd155e0b0457f5275835e49d293bcb03159e466416c8b4b137149d60d18a2aa4b7496c1e751fda3fa453a939c1a324e306a44c8526f99e649b667a836d19f93c761b9836f1e3940f62928523143934b681e92349a4734b469182011ae149ae6ce81ff1b5949a6278914ea4cf33b41008cfc840f36741038d8ca4cb3a5c1038e52a0071384801526389c23a7a896ce57040e3a7272ac02d225934be26c8f3c9a2b39546978d25040a3452697c20b03fa34ba72ac20f0406082472a526189ba135c74e525f89b2137c2728f02a4bb143c7d5525b8b1e094292cc50f047e3eaa92bc02d1fbd308e1038c22a4a716cc2e7524da49a494a92ac46b1a53068c6945253958a2b6c4eb8a2ca4a31414927c4e70a7146668cc8b02a49b158c56d524b847e49261858250a48f491c103820d1c9d491e73181ff1d4533be677822319d549161118da2a48708847684d7599fe35d46935241806e3f7a900c4dd1f71428e8519200a43b068c90e5209828231ca8e9d1d30869426634b9098a403482490050998ac6426291fc2131f5d486e8dc851f1a71230628f859c878723041e14fb7828611847db48c1a4360b6446051b7a36e41ae8358598a47b0dbc6f1523b8d2e4262912c1a3013a489291cc6710cfa48de2ed8618a46b1a642cd50a3a412069c0d089a0865f0cbc32148f5834e06844d2471da1d21c7485143c391ea209a05dc3c3017548ce0c6819501223d6277dc54f07760e1a6f5c4770cb91f2e6f58ef70f960e8c1cf8efa9fc71a3c8038fe3225141260a19048a4633e64641522f809e07b2916c55f225148ae0d3819d12a148a616c89c0a44f06bc250522588d6487290fd21f13e5488e239865ca4434884911898305a624fa911c2cb059a2522910c22912de0b6449c410182023fe21b0c04f06c1487e1698b36a43b0504694521b91820b0440748f591ea0afc46952198722485e1cf8deca1a711b486947458e8a0dd290ac3951c5d484e70a827f1cdd48462de826ca41f09f471340af815e018a906cb9724172edc16c8a02a41306bc0d181a91331481e00c826ea32f465c59f52058a1a0d8a8fec4b523f9480e79583911e053d0e9018f4304520b644065203915e23d41698812a40327dc0ce8a5ca3ff0b6416689d0a3fb12dc2c851d78a9e0e2a7c3c51f1ae21a1678a836f1dfd1a0e342868323ea475c7c351fb800e002405d51b581c60ba413444118bda0d4c8da8410a3f3022c0cd51f780220d9a839c46d20e6443a8fac5510431014e029812a85c3068c0a091b90e3a0b828f1c47923c547ce23b81589183204c16388c0a1cb0d4c25090e5200147c600a8366a3df0b2c11451ed855e0ab40928faa86b3) (ReplayFast.packedGroup 6 0x1fc2368d1af06860d1436888eb0c5a114423983d48da31fc436891cb80d6238a368c8f3235e239c05191cb11de0dec845875d0da2031c0d2842f102547ee21c8d6ca3f3005c0078078a39706b406386cd0f024aa28d7c58f235d447e46c861d0e6623aa59ac353223e2cd28d7c341068602e41e2511586820d0c2c283c49def0cfc1a18ef69f3f44547cf9172a323053486d518d9dfe353c777c3711ddd3dce05c8f72a2df438c7cc80e31eed04962fc8329055e0ab40cc812524b21a1a7cec5f9055a40d48f641638282068c349881d0ef61df438b86e11f3a09dc0b1506d8abe41b28a5c1b1029542ae8b79190a1370b6c16b89fca0eb002c004816f02b141be0d481af13f141361dc8fb4a07f46341788fca9fdb0f048fd4edf8a22180c2684edda156400276bc14108d6027483a4ec18346118473647458a4a1d1275bc46d0346414a754c69d243539ee224840a981f161493f45579d82155a595c2cb05722aa22a3c5470a921a1a26ec2d31529095e25b8256887b10f426e82bf05722cfa312c2810151175e92f922b1cf6134c73c45d18ba2175c267462196060b4c55044dd93aa0ad44fc443d965627841658b7086b3257c160895a8153139460740a586f6050c3d1809d087a199c3108625074e05841d583dd076a0ec426e8037014a02a41ac4e678ac611ac8364d41858a2c9263fc5230d2e4132624c1ad2395306608e8e848d7f40fc0004557989239f2253c1b91ee10e3e1dc915e809f0e8484d839b1db20e8c76e804f0d7e3aa4253838f18fe155c06d8bf721ee0ebc1de8ed700de08c47338d41019a306403e4e6799461bf40f54c19827641ba35fc39b0742426c76c86bf044a01bc75b46bfa1360e8411b84a7844a3ada027c3a121363b7c0278ea90a1616bc29c84ed044e399a130c55308860e32040c3b900c1013e84d83a107363b6402783bd235e032c1e9404fa1360e8476f83a31dba0e6c76c8fed0776013c75b8515088616bc1c78c7f1ede14f2037c08f0aae086a027c3a121363b7c2d783a121360e8c76e914b1c4200bc2538ed71fda02041cd8ed90776079410882451832013c19c81c50d661afc1308d4109460f5c05e806e98330fbc60c4feda1360e841d18edd09463fb28d7d09b074216bc76f4feda1360e846198ede894f426c1d08edf071e31fc1d18edd07363b641dc8fed0022017c1c484450336129c619519581120ef41c451678b5e14f28a5c3a121360e8c2008edca263313c1dc8f67225f001c004913106cd42f62d783d6a1370ff47e783a3044e39aa374c6e90de9425635a8ca2a0cb06ac04a90949a33119c68c4ff3a4623e026dac493217934fe23490529a0b17141384cd98d921b840af4cd58b6603548974cd1944211bc4d24cc7847a3eaa064c2e904e1030e061817b019132ee347814308ce31ca656c1ab014641948a547078dfe1c1a64ec68b2459097e10b82190032097a64bc1f503e612fc7ca4c95842e021c8fc4c8b8d2e34e4954425f897e131c13791ec81af035c12f4c819bfe18247014c7d8cfa49741584c758c12379a636c54b0719318e8d7819a98c3132c25e85749893074c7608ee104f638c2621c4dd09ae138479e4c3989ae498a61ac2d72329304e50e82d5175130362b18567179d2ff626484bb0ad914de25f84b70a6d2fae0e7929897b317e41574a7f89d6142429d47ad9b6a3b1473d82211bb113d625187ca871f2ff41c78c39044e30d489e8c9c871f310c63e804905421eb4193832909ea2a9c1098c6d227a0e3c64e47ad80920ca41958c4318fa0a8453f84f58092080c1028bd922ce325a1c7c3271fce322c1cd8bfc867715fc84d41c7838e020435940b7816e32ec1c78c75181a1eb41128cd4816f02dc19d8c948403042421a40b7816e3f3c62440b78402325405b8cbb06770e5460640b7816e0e3c63a82232596318c66a4261819a094a100c0b709ea3034113822119aa334463a40b7816e31d41108c0c816f33641c78cbb016e3034113808319aa34fc2a68287006a331c68284e30386066433f82610dde075c1008c610f7e08dc7f982e700220abc0f94201840207fc6098f6b17d509861c78cbb06761c3435982610f7e3184027804b1959098616f82e704c2320205bc0b718264b3c273854d18890a6e271829b24a54b3e66a8227181902de28b80b718194b3627385a90add4b2e111865719a9331e06a80d3198d34162da85b3198f32046828cc6a59309241e952c7937228d40758aa09f7711b47dd52c58bba174c26746e788de159c3735075834641d2960c15525811f1e3e3863ea1af435c32052c389de15b23e3c7c70e563d32960c15100452d7e0c784588e67055c5af46318c6218cc267454589c21cca1c0c5a30d0d02162468489010a15141c04c3d850a30f25f6c20b17d90cde1ad86b5066d4afe14386d4a57308c4129473386961ccc1ef50ffa1fe3dea1efc5b30912122c1ef435b891a122c1ad45b7841631e21f0c489091603541f0425f8b6e097a11ac0ab04694ad601e805500f132be19485f90d0d14560478cae80c3018428a51938bee18627a0cf4103f53b0695a828704fa3882740cec11d860dc46994dd59bf237841b8836d19f6464c6ea4dc99b3609f46e44e73a57239cc74052bd92b201a44d552bb93a2019c4b845158a2a0d9a95ccd251a360db468e52b780da)))) (q (q (q (ReplayFast.packedGroup 6 0x234c931890f022644541e2892f0af241b2089c341068a320c46981130642027c86d5263a176228c15f81fea4bf125c8c8c40d0869436e35e8145060623827e1c341068a436c6418fc2a1b70b6c163885a9f87125c21a4895905224cc24b8341068a0b1c46b8c8308691d561a08345022a044c3aa4181830224cc41482db110106068c883ff030122261a083451112320c44a474f86820d144368c8310b506062e48fc30d1a125c243834106860d14236874f1006213439990db08a206a441e813f031a063c33b861b0cf20c7c1e2841f1086211408a85ed030220c492cc2d903fd06062bf81809f873f0c1d28343068a496430d861f0c3a114417e88dc9f870d0c1a281af205a43843be861b0c3a1e642288fc3103d46462e483ff08d21a3424c91910d1a1df43cc925f24ba3f0e16c8fc31241497e8c8881f0c3a190292ec309074949667dd90e10352200a929c341068648c61e783d7245f02cc1e2522d863a0c8c0ff889ca4570d4c80051f98af615f48eac90d235e22728d0c47f108545c623f884ca23f11fc420507f8796025c3fe4fd986f63f627e2c32d03fe40bc80c4fc38c3a1a3c3204ecb863a0c8c0ff888498e702546394ead849601e20c9c1930d0d1f0680c89770f8134e62d6825892ef17e415648f7802e003c7bf46d781aa1b5a479c92b08c62472477c1ad2342126a475c68d20e5239e436835310d5238e2be857b121e23668d788a28f47116c234845d12661e8c49048918d2e4aa42bd8d38907f140c91747f1865a09623aac8d71906246a368c88110a61f3c43c43b590ae216c15d887c874b0ed447b86d103fe22443f888e7074a23bc3aa883f0346118424d877b0ea642ea3f8c3a511de1d5441f81a30fe207fc44883cb11e621962be90988eab0e9447787f1076a23dc0ff8891068611ec475875511ce0f2c479857d08ba158c8634755876a23dc3aa830711b11d560ff889106860ed447b847b11d60e94477845d23a91b46475865f88ee1e8a1d2c8e3076a23dc6f788eb0fe207fc448834106860f341e488f311ce15f4055837b21761d543a9874d0f3625dc41f846510ca1b442ad865f074a16541b6847d1e1525de1da88f709761324240857120fd1fc60ff8255076a23dc0ff88910fe20284915845b12ee23bc0d6849b0f021b34241883f012e03124bbd22b076a11f447b43b58ace0ed21d5d0bb06f61d543a683aa876b25dc1da91d911dd25de1da88ef08d21a344bb90508eeb15f486343b5876a20fc23f83b5107e18ec3ba8bfd20fd1dd63ba83c711cd25de1a183450c3e447a1dac63b076a16b45fe43b5876a3ab47658977079623ca765c8ef03461a3423781ff11220d0c1a288e7093a1dec3be87530dc21e6485d90b911d61ccc46c9077073644a2756c3b511de068c346846f02b618ec19f8343068a1fc43e5849d090a1df439986e10e9623624bbc3b511de068c346846f02b618ec0ff8891067e0d041a183450afa157c24f91710efa1e64471912911b21ccc242843f9e2e0db478043b5867e0d0c27a41ffa35e0ed40ff843f048e239c41f88f71d5a23cc2bd868b12ee2364237855f1f8632724bbc43f076a07fc12388f71d5a23cc1a283430e6623ac41f91af12ee239a756c24b07692d563a78b55109d2f4e16782d310f910fe1da8247076a10fc12588f2887f10fc25d84c917a510fe432843e9bdf11cc3d1486588fa41fa21fd1af076a092c1e741ff876a092c1da824703fe23dc47991af11ce12ec264856f06860d1443290311bde1ccc475856106860dec21f820b1d1937be47b88f30d1615ec46c914d1f8a1e7447587992322116c91641ff876a091c1a1847b11d646bc473824b11e621948188ead03fe08dc2b1837b1d1a3b2c1108dee9d5b12ec264857083ff0d0c23d88eb019a158c1bd8ead1d1a07fc6b350b588f2464283fc33f06861f2a7a8c24907a9236e1a1834511b61ccc47e4207840e083493548d185862342760c697028603ac7604e6b86820d1408981151ba7233c64189149b9340c419f8341045221f4481877383aa39ca1dac77307692d564958461124523a674d82791cd5204e6e48dfc8f470d0c1a290ca8ee746bc964474f8e9e119c236891c8e9f212422f88468da3422c3b987a2876b46bc47386d1076a23bc3a788d909460d141a1873311d60dec3f88099115e238a3a7c3b511de1fc48d788e70da21d3c4718813107e441c475837b013222be19f834106861f2c6ee8dd30b4e0db46f6481391c61fc400b833f001e0d041a180970f96169c217881300ee01a4937477586820d0c88388eb11c60dec2318f0b06a61084474474f876a23bc3f8847d11ee1d3c0cf847f107d1d3e22d91af11ce028c3a7883f012e2d543a5474f88b646bc473910711d60dec80387750e9e3d4a3a5c09720ed0ed61da88eb24621d2c346847711ed1d2e3f891af11ce48c422d81ad0e9647e424e474b81321fc21dad23108b61fc40d691af11ce028c1bd88af0ab63d443a5874f0ea61e0485a83b4915f46bc473837b0fe20074264833f068621948188099215637bc0ea82230ace22bc6dc907f11ed48c6368922b867e0d0c2d687caa43706b424d91f98f021b3486451cb821a102a883c47523211b4643291af11ce1fc48fc86d1239623cc47b868b067e0d0c5fe855f1aa2359c88383950f4a1b3c06151cba396) (ReplayFast.packedGroup 6 0x3c0f18103093223dc1bec3a503fe1334010801709860d0425381fb04da34541be44998976130c29d437d90ae38ec434431590e2437c4164113865a00142178343068a044c39990b50629044e26684bb000a17a419f83450226116c5aa81030815044e8108929059a22e2002c005085e044a171c68d1f3d05e6109871c822705e4482817912660014212891b02261a4c440810905c6213c0d182d7058a07fc1d288d7114e06e408e84a706fa170c488845f8afe4392171c2e311010df64408017001e01e47b882c511ad05e60898005084a04243468179036242d41be886d10fa21c42f6861d08be1274434886d0bda06c428e85190ef6126228cc86910da17b42438017001e1d4c3b4851910b604742e1886b11ce1044800857b10a63ab443c45c3a35e0f2c63e92528a331da41a083430642146228ec48706820d0c7b8885b09320c843bf877b0ed614663c591df0af248bc435449d90d21a342438017001e0d041a180790fbe3dc4889885b0ef61e1c1908b350f161cac435857922e60f141d2819522d10df685a8005084a042417189191242117c481868d06120e94816877b0f021d4c3d0837d125e06c400b800f057a234c7b880790796243c1a990011d5a228a1bec52311c61672171c2d724b905e6089800506fa2104416884d084a2114346810909760cfc26183450a4a14ec16b81ff074a1274817879f0f4a1e6c3d887830e2e448c2e482c5081620e422d901905fa4a0c12d883d02f20b8a24ec82d002e003c0ff83a5106240bc7d2884b049a01e421fd0311a290df619f800502120d1421281131f8611b434681a3093a1dfc3d88343068a17241ff90e10c36187c30e845111b6244c49088710a4a448a089c113000a109448a892b021223fc42489290d1212ec26188750a760df4493843f0ffa03340db8f71058a233a21fd1f9033e1d2c82e437d91fe21d4292884906820df421f87fd00d6356c1a9890d20fe33f221fc1b707963dc448688cf0676092c44e437d90ea005c007807905ae09341d2411392520014084833f068a42d4089840b0b9223fc1be852510e90df6495868906fa18343d787991256247430e88f30c81044e49590b5123a0df4344845b087e044c493443fa4ba116c85a891d125610fc2b383cb121a3f8c18188de887f1ff43a5909f12550df61a083450bda17bc6e941138c3a12242af91f9245a1e2c3c6879b022624348d790b71139044e3ad871f06f63b6c831400582260014494882306820d1416384351906233a002c6e70ede00148b0842106fa2134420884b0a3e128c425833f06862ff42af92031e6d0df68b084c9066a0cfc1a08343068a441c086847f08164b0c21f87d512061f4c47d88fd08c6157c2e18f371e2e3c047998f290a32147466583db06fa412a3eac55f067e1f547818f010a3e118c49047d586821f541a184630722248428f8f2a8fab3cdc1b68f16887f441c19f83411202247c2318567087e3cda3dbc7ff121e028446c40c18d8e03023dac48b0912244a1bfc341068a356421c8d5686af133425d84c9067e130c1a08345103624643fc8917122601a428f91fb1f0d0d5619f834106863c32002c34106860f1c00283cd0fb61fd43fb910708fe10843fd83550ff100161e384cd09761324261834106860014401881710321084883847f1036207c1aac35306f6118c7854005817a0f1c00b8335067e003c1a08343068a01dc21087b52342210c48387d511f2441c08680691212118c6b18d6b1ab234346a7837f06fa0f741ed835506ae00dc1a480048f6b0d0c3da8841223e441c08688fd06f6118c71e812f1ac51ed619f8341068601a43da83530eda352c6aa9171072235623dac42106862114883847f12260dec2318d628edb01a405181a5022a46ec83c876c8edf1b9c00b833f001e0d041a18345105224cc4279107021a11fc491840b0b921084482891b0ede24c41e383cd1222200403b835300d20dec6aa476f8bda1a4428f860d0f6e1ed43b787a1237e24448d78fa5114d1b9e08986e7030224aa3a5c0a301424752373c113030224a43448823033a056c0c08345068611bc3a584850e66237c04e86e68e9712ec26485751ded060625d84c9067e0d0c2ba84f482270cfc1a18345092e060444a811302b61d2c64e8733090a102c074880b1022248264ec89502260604236868d034612743be86e11fb203a44059027193a23727ecc15b092e0cfc1a28fc38816121464ec1a30d1a0d0c1a28aa3013a186c8f2907290230b6c438480b88da1a340d1849d0efa1b847db474b912a044c0c0882708da1a340d1849d0efa1b840ad8497067e0d0c1a2880b0fb21d2c04b88110e66207c242814323d6102a405c1a3193a20648d783cb1016205c412857d0abe46b264ec46d0d1a068c24e877d0f321b843bd87710ea60d0c1a28fd9103e1ccc4089077225232741cd88252172092c4054113912a1a340c0833f068a044c401810d0816116c23c881f0c3a3f0c40c837b09321dec3a987712176418c405817d2116209486d824b0fb1436e34684990efa1d347a94fc3a35e202c1918827092e121c1a08343068a10d46418499101e1dec3c085ef0d9a1e2c2bc83c5013e02cc3ec81ad01320312089c8950d1a0604243833f06820d0c1a281a91f862134086840b08b611e424e89210ef61d4c92f89191906)) (q (ReplayFast.packedGroup 6 0x45406386c70d7a050c186884c863b02940b187ff03f607fc45180a101e2209c3d1890300d2026447741fb814a03c441381630ffe069418e890f235e228c0fd8929078e24bc481908900d21ca4367872c83f7058c052831d0f6e07ea18ec0a502c61ffc051831d03f624a218ec0a502c61ffc0788827000a197c4908017001e0d041a1847d08422464481807700d20d4c1bf8d5483f70c7419680a501e2209c002865f12420d041a2869b07863d0c641851d123241244264163814a07ec4948163114607fc34d92270f0e1cac078882703523d320fdc0a5000a197c490833f06820d0c23e83c90842240c487891906f60d4c7768f0b073e37720b1c0a501e2209c0d4816321020e920b1c0a5120602940788827035209344978c7f10f905160758fb681e30294002865f124210bc49480f103fe0e94451830d0602213447081a30286118431382131f4e126a078c0a5085e420c49440a5828a02940788425000a21b416b84cd00420e941858fc5060209ba0a2c0a501e2109446382c510d903c60a280f1014a001432f8341068a058c64181fb063e461c3bd875306920df41e582c706ad0df61a0834519060b1c46180690fd10d2600280a5028a03c41a0834502c6320c0fd831f0d260b1c1a487e907a2445404f90568693197c16388cb230e1dec3a983cb06910d5e4658349918a42ec92c8888863f0d041a281631906203c162880683f70c7c0ff81fb04a50c7e1a0834502c6320c19683c283f70d041a2816319060f0c007801718b645841a0834502c6320c2618247206207ec68a885b058e201a0b1c435028b0294002865f099a005c25d84c9067e130c0078343085e11f4210891311f6206c0a283cd078e1fe403b890700d20dec6b18d4d073e22ba0a2c4c909860294002842f0976133423e8421103623ec32f8913122e458428f8145002e0cfc007834300ee0f24483837b1e4e485c77c4145800a10bc23e842111f6458432f8913067e0d0c0a283c9120e0dec1aa8d6506de3be20a2c3430ff20d5c0348d6481e302941a08345122a320c21288cf058e208a052c005014a03c40b1842f0ffa197c48e814508b6120c4249127013a050c0cf91af16b622720a2c005014a10bc0b188ff01e2005c25d833f001e0d040a288b903c6126403c877310e9058e349816322261e1c39587810d9a001432f837d06920c3418f437d835a0254854837d20fa07fa1bed10511310d2600280a506920514349816322261e0436681ad076a20d21a4c69302c6444c3c086cd035a001432f845b09060d241be83b3076b0b3404c81ff215220c21d9c1ad012a0b3485481ff18ce22621bec8b71fa620d21a4c69322261e1c395830b063f41f41d241638d2603c4002865f0ff6058c24191050fb5058e07880050cbe1fec05281450fca0c7c3ed8163059a1fb419ac30107490c7e0788005014a051420887e4828b0cfc1a285e50212102a078c0a5085e051447f8145000a197c052842f123a04b431d833f06820d0c1a2831f059a22e42f281091abe0cd4486835306f63c247878e331dda0f6c1ee8037069203c218fc145014a00141d2830b085e22e41688874828b029400283b5093a051432f831f059a22da18fc693244e0b3418f8885235e22cc1bd83b2863f06bc349837d08be22cc1e5853511750516002865f03fe0e94180830d063e1a4c2f6848b0a32211c41e8831028a189c10982e50e3219ac2bc857f066a210a28cc6931dae14620b1c46102c5146688288dc893b1a4c32f88fd093a4414420449d876a22c4208c2cd061a0e921d9c77b0ea61dfc3b583b2876b1a4c32f833f068a179428e830b0212357c1d2840b035e489c22d877f0ef61dac3a98335076a3f4c421884106f60ece8dd835302fe0eca1dac3350d2606dc2f688fd12120d4c8ef88cb1ee201943a28870866b0d041a1922e814b001432f83410686127428c83b5101a207c40185c30ea61dc4208882308c2068c320877d0dc21d343738d5f014a48bc40c40a58fa20cd405246e790061f6404a865f103e319c4014411876a127440685191006170c3b48753000a197c40f8017067e130c1a0834308fa205c23284110fb2025c27a90251ba9104640b83cd0792209440c857b0821170e002865f103e050c2f2833f068a1dec36f8641104611f420580e908ca1b9c0d085c28dcf02740b046418d2620722f7c849245a1ff40a1874b0d7917a637586e122490ed600285e90769170e2e180048bd30b642e1c30b07490c7e18f832311190ed624e8519001e008408788352322001419f8343068a37bc23e88b70816172445883b50fca0f3445d91610792147c23288b306f63c9a1dac76d116646bc1e38885076a22ea28cc0050a321476241833f068a17948e54519861a3d0a24ec49d067e0d0c3e584bb09923efa24ec2d3000a120c23e84771006208c40f869322090ed634888c084fb381470c827d1c3d044e75c827d1d9d00160028113117a24cc168888086fb15f42bf88bb079622ca197c561065d044e0898005076a0df45e98856876b209c40682d1100d0df618a882705a2203218ac2cf05b608a2089c8f7093a044c0ff8005099a12ec2f4842f001e078c24c837d08020ed425d800f03c60d0c1a2902f1b922d2c68a867710ae21d422885cb06290ed600b84c303f634541da449d8226001426684bb0bd2) (ReplayFast.packedGroup 6 0x2543f543d58d1a12821dbcc6107b5007e3f980671029006e00d83b7087e23b400f824906fa091c1ea443f88f6006c1db81cd003e10fc12588730b5e00540e581cf001a01e468b447b80360edc0e6801f087e092c43985af0b5a00540e5800d00f244b221fc01b076e07440e689250fe20334439843f034e208415e9019119910fe34c801b003e0df41db890b0af6072c0e681cf211234b43938d170f4210fa1dbd083093a007c23d8247019a092c47884bd099615c42b183b6893b007c23d80b117d615e4123824b10ee21840d7801c88f712743ee81ad08f64204430449d88f6127428b85af2106007c1be87ef11ca224447844c3900a406442c449d8396073424e8d14897714842ce449d802a003403c44998396073468a447b803e0df400d8f5088bf385413b8e6e887f145c2ce4411821a05da1eecdbd044636721edc1cb039e0c7a1d9c06b00da1f5a00dc01f06fa0ecc265801b071612f40068f670b5a13d2103c20724ce33aa1d9c3b306fa0f4a1e1c0a3213d0ece265837d00360e2c12583b2876f072c0e692448767132c25e8571001a0eda1bec0b90b1e2faa00fc01f06fa09541d9889b099612f42b8801b001a0f241c583b79ece13d21d9c01f2106223a1bec01f111e0df43f081ab0766420444d43b38b5a0df43f08099039612f400d84cb039e00342d783c711263d9c8f8838b0f5a42ac8d28393044636e21bec37d079a226a1bec01f111e006c265902108d611a422e882f114a225c1e5838b08f50d5e25e84cb1f7d043e2359020803f214400f8809021e0b0c443410f83a207344bb88a1003e202416d8850803f07440e6801f2032221a00fc01f06ae222c0e6810f06fa220c1858309114a20bc1d99119076e1f8404a82a10bc236c21dbc35711160df4441830b114a0c2441783b3223212f426581cd098a0934428889f0ade158444985390542148c75943b386ae222c087837d11060c2441781410616229430f801f0e361c5c37287bd07661f84126889f076b1a2c2b0863e8767025488784331135043e42882c51141007e0878883003e22942e588a103a207344bb888706fb0adc428401f803e0c34417410f803e0c24417401f86fa229400f830b1105007e0878809003e0b4c450410f803e22841be88a503a20734185888320320aec443401f8b920df4452830b02b6007c00684311012043c1da437d83a207341be83b3101225dc44382c310a10ed60e881cb039a25dc14e88870572220a1d9c63b0b920d5c0ad8319074b07440e5837e86fb17240e881cb1142172c441837d10120dfe084829c86fb214416d88a086af0bf444182ff0602229441781d1039631842b3809d1b9a09d46cf41ff82ae07fa1aac3530ea61da41db866922fd0d2601b84e11fa90d1611b82508687183c309868686830f9419fcedf16950cd601f8078865f068c0d0819f130107fe0e881cf0c6e0bea0c0c0b90166093a03dc1290c06466a03bc4e70ad90086270834a803b158c69640178bae3192007c6a50b5e1862002c077003a0014007842d1045003e841802103fe007400b84bb0986003c817853900ee01ec21f880680ef10c40024021800a10c40ff83a5205e003c126801700f200744039031068500761978181000a133401084c3003a09bc1a485f906aa07fc8f6401d868a164c00e8341035246e43c087a1066a005c25d84c300ee07e429c81ff074a0c2c8188d150da1007600e833f074a0d560d382d5210221d21a2c01d068a0cfc1d2835505aa21d219fc4bb09860cb41268539067d0d560d48345053e007409683a505aa1a6c43c874f10d20f2c7f7845f0496214a1a2c34500ee0e921a2c01d049a234443c4341919e0b0c43a433f800a17e426181ff074a1aa430c828d23d90cd6066801c843f1a7491b4077857e0b5442d401d803a06042648335043e005c007812d00ee0cfc1a08253068a217c3ef886910a601a41098d351a660db42d78d3a868b0cd41299031205e005c007812d00ee0d0e2d78d14866b005c007812d00ee06048d781ff065a0afc16a8fef0e9e1f7c434835300d232b443c801d09920d0410e90311a6a347411185ad1ab90cbe2168004863f33bc6ba42e386e63b1a0c0c181057e0b5442d818105960b5442b812d03020b54171800504c625dc1a0834519060cb41a1873305be0c7c43887df066a46bc25d84c3001e092c85788690a720cba171c00503020b2c16a8857060a2204171842d10e90cd68d7886a865f239c1bd835483c717e41584181874a0bfc17e8181106a0b3c4164181868a0d0c399834103fe0e9419a82ff05fa0d2464187b5033a078c16780eb065e21c40a181810eaa229c40083230142025435e86df02bd06060ce814308ce43ac36f86e10efa42941ab81811cd50d5e002842d0bdd0cbe126888110e221e4233861d02861a2c19741e3833a0d141a187330682320c3da84bb001e0e9417e81e3066a07fc26488bd116e221476588b508ce050c08a83570fca09348178857117615bc2b080cd24890d5e05085e886930d2445582cf10b50d2616182b910ad0c7e817885f04c61f0218eceff1bae0e6477c41fba2da403c77e839b1bb5058e0d68c4901324332078d0f1093502966a78d5906da35c2002c0050cbe0294490848901e2209c0b187ff034a07ec0ff83a511460c8c050831d12521084481891900d2))) (q (q (ReplayFast.packedGroup 6 0x367c2698d9c909f136426f8dfe909b18c422846d3991e1b4a425c15903352126271803519b5211e2d98b0888f711ec70148458b8a09b2421c37f0b8a0b9c13848418626104418b4837906e21046f282211d91210611182271b6d11362268192907b0be410e483b8c5a056241cc0cd066920de6ca8e83044a397241ace611b36089474c4833883a4342418c08d071920be0c39010820b0ca408e819a81f303e408280b4905b06dc058819a90570e0c3198b5f078920a624780b71dd1209e05a8244904b08dc037482380ba01640cd481f809a083c1b8881e89f313e45ea4821805e05747bd481f825e00a4039481d89c2410240dc27f19cd1dde3bb8fd100412066045819a902f17e430c48158c3e3eea408c5630ace2ee2407c38b0712154c22a480d89ce1b7c94547af9e962a4411482c1152902de05b87ae8a1b02dc2864381816e0e021a1c0b70685202e05b92b0901302dc8be4547816e151a403c0b72295201605b8c62900702dc7b74801816e32523ffc0b71a091ff605b91548b7f02dc2df45b9816e16e23fdc0b7253d1fe605b8f408fef02dc7aa4687816e32ba283c0b70a0d0d3605b834c8b8b02dc2e2467f816e43d20a5c0b70295038605b80e08ce702dc8624635816e404a121c0b70485125605b8ffa892702dc7c44491816e18d206cc0b701b1123e05b8686833702dc0cd4367816e16fc8bb4199816e1ebc1b340b798a602da0c5c4c1097214e205bc491016e0ffc24880b708020664339848f0926062c33f8495027a10d461986188feb00ac85847f3817a09623f4c4e10fd11fc61448f748fdf2cec1a98b388fdb001c86c47eb800e3eaa3f4c27f20751f9e015820905351f962d3853c8fc70ae45b747e18fc20b3c16489f28fc326c41658ac48fbf0c3412c47dd8a1614e235fc0370d7d1f6e28f8523146d1f6625c83ec8faf004403c47d3886214f2341c4c7097215c2248c491091e12541e744918b5a12542488683070e1f4a341c5ad0d051f5658a846916351a0e34187d38fa6305c1cc8cc08fa70e8c1cb8c068d0712dc248849507121a0c3e8c0091ecd1a0e3418ca107463002341c39d073e305a060c1a5018117c62218e7a8bbf082c10491aa8bab456434144c98be2408a1c0c5ab0701130e9098287241d11ee6c482871b3d0f6e70182211da90ede2ef85d509990ece142812f19a9005603f801483ff08cc333909c80eb159c0d68d3e803f02548794015802a003426181ff00ea007c1db41ff87b6215400d823107660f6c42a847b10b2130c43f87dd003607440e681cf012a07fc17e885d042636cc1508da289870f6c42a801b04620c2c12743b390560c2412741ff82b618ec4308317197607fc437401f89860ecc00f44c38fba219c034880487b701fc0e881cd07b60b4c15c887b12ee21621edc4c900fe130c15d83db10f51f0672c82251cdd1ef61128ea08f6f01fc261c1d1039a130a1edc7dd002a00342d6807910ce0f6c034843110091ed606286c90dc211bc83b47b18ace490a3d7c05f1dc51eae233928e8f471a5c848478d88d2127a3c5c09504551dce0a381768edf031433190bf0d8d00762bd801c8ce31a2c2af90e68a63068c733452f8cfa19c430c40c1814604540348355018112b629884ad0a5d1436286929c8ba31bf46a14005800a17423b6c005258918c600286308ed300149604755800a4ab20a3c005028d14ce00285328e8b0014955473f800a48ca2c6c0050b191cb6002915a8e3f001488d4265800a0992375c00520651b9e002901a8dbf00143d546c5800a3ec2314c0050c5119ae0028f5a8aef00147ac44cf800a15da011c0050045133600284ce887f4a8c6d0407f8e7e01fc362801b0462072c0e7824f05fa0c2423d843f03ce1f9c45f8837042602540fe8d8e887f01fc00d8231049e0c2417e81cb039a073c26686e70cd6393c6c68213087d13360e581cd039e1c640e681cf0dbe02fe11182271b4501fe362801b046207440e581cd039e1cb480c873f049e01fc0f380bf099a0bfc15b87e3106602546c68da3044636ba266c8ad03aa133205fc015001a0b7c26680790dd501fe00d8015001a22a40ea80bf117e084c03c807e817f006c3f380a103fe0bfc18088c9106e235438f819f012a050c2338065017e449239fc72d0e891c666c687191cad1cb600d82310e5a1cfa266c01b03ce072c0e681cf1c9e0adc266474f884a18123a5c44b08151cb606681cb097a132c0e68c451a291b1625e84cb0d8a31143968745819a1c7a396c6c5003608c400a800d00ea094c2d4871e80ff072c0e681cf00fe393a38fc1cb039a491437581cf07b6080c38dcd8d0e33089472741c981a616d40e4407f840601fa375c1cb039a49141118209039a073c0fe8d2a8dcf006c11884cb0b52492496646df83fa07340e786d19d4a08846d746c5839a00540e5800d18b63452341c049040a312a335c1cd039e082c0fe8dad04423a8a0c9c191032515460d185508cbf068c47541258d520492320c1a918fd184e3168dea8a0b13645f644e989d2141229ac23b0a6917be34d92268193038c06445e989ca30e22dbc4d90b6d170e34d9268816b0014118801b016916760d18e6c8aa31a3486945358aa21a0a28ec19d233914661b886c4899b006c10988ac89934ae400d449d829a11e45b0447b83a2073480c443f9076) (ReplayFast.packedGroup 6 0x16942d786a5063e24441478405080618648c986810be617d41b1885304da2344430826a8403010c35283cd0796084406685af049609340678565023e03342d780cf0b4a032c12580430d4a0f2c46188d30baa080448084050806214e8c98e3b10a5234e19382f311a5230e47d87d11201214e54d8a9114fa0cec54c411f80861a941e683cb023e214c12580cd0b5e09342d2831f11fe49dc0fa81f3120a12fc00881e50bea0e2c024848f21560834921856711862432488c20f0412490c460cd9d044a398a429c11f00861a941e683cb0422092c06685af049a033c2b2c5d5158a2b6456a8d6915050dee10b86eb1001047e02186a5079a0f2c08f824b019a032c2d7824d0b4a033c18f828f120a10142f0927706f50f761cb8df886f70a7430c885d23261a042f987fb019220dc0cd837101be490c3ff83050ace0be6580908315a50a3e1ee87ac823f010c35283cb049603342d780cf023d080647d8327016e0be43fd8343232502de05b88530335047e0cc89010fa210142f0816880870f341e5824b019a16942d880cf0086047c10081dd03b612d400380411f563dc443e420186523f3c06780cd04023dc421a8603091e35e403088c084030a3c7c08200823f010c12685af0796159408f837a921f313c89781de921b2ed48418b9a92170d8c1b28909896a2f7208fc0cd1f9e491c44b8909203e047c8af49099f9e010420081df189e1f2a44bc8a705c6089443c47ef8512233a2b2c043049a16bc066824b07960dec7c280db1f9e09cc0848425203e457c3e5924707fe0fbc4538879112e07ec04d809d07360e842b2856719363bd21bdc24d0f65010e06785b10b4a093406580cd079a0f2c4848042846b20dc71d83130c5a1fbc8418b0b16ae2d3c1bd8234918301ec64183e71181242648481051ee21014084890b02a6055c1c484010f95242e081831092130ca421a81290c0635e4247806100f6320c1f3928d23a61f2a483c9ab135e0b344dd4843954a26f41698b06808716c42d2824d0b5e092c1e58043108524160fa8d0703e523fe562908315b1210e06780cd0f66491c7a583dd0f5a210c47f87af8f5e08a416b8d4091ff491c1ee87ad0f6610140c4901f200a23fc8af88c7060a20dc68a89030ace35d41b8924292072ad456982c1160d23fe202901f080604643ff829c87bb23fc67783a106e60f7247fcd7506e6490a021c0cf0b6209342d780cd0496010c2ea87ae8087033c2d885a5049a16bc066824b0796010a421c0cd023e101480f45d59a2a175447f8bd705f2231a3e8c219042e12dc3e845e7823e1812021c1990f66240c2f3800b0086062420188428bcf3d9c08484b70bce2f9c14e49039202491a47fcd150baa23fa0ccc8cd11f60c9c28688fb05da0662480ce7310f2089c45348ff892a07d247ec289055d008e0f7802291f7086410b84bf23ed1be606886f9107d18a62b4856b0c5222fa47cc64b0a9215d2095c5f7025523de523846b168d23ce16d82c712b523c62bb8a4e91df05042ce48ed81164602475c94d00d228b2473c96900d22b72450c4250c0a16e62dc88a090b7216c40048e58032085a0cbc559099906260c481970279238e273857091c326dc694899091bf1a4c3448bcc91bb0d9c20544e589c213949008ea08aaf382c2ab8d1317ca382c2ab836f1a25235633b88d4910b221440045fb8d3e17ec24748db90a23f8246cc2f1088e41d246bc5470add23362aa88cc91ab15642bb48d38336234606f8844919f18dc8bc4415882a10d2444c95b057224da375c011111117ee28683690bf61baa466c2ef0431232e3548816919302dc1b448c7904607ca462c1b302ed230e326862d11834a343e5480f901e1f2a32ac64d0ca9124e34f88c10c96124a460c5870462006c19585690d3e15ac32588bf8aee123a45ec67705d60aba322cadb15be2b7454b8a2d0c8a2b62453c8a724da0dcc91e48bb816e0d9245cc30b0602076c0ee8009228122de18b8733890a0fbc39948b58ac645aa459c5f9043d22c634e868690db076c0ee800710d922be04e846b102522b649b82bf12b522ae15f8ab4915312540fc48a39146364a453cdd11bae0dc467947e3967a1f8c4fb45ff9b6a17fc26648a58d121eaa20ac4150815228e6ca836d1b3922862df840a800b0014297488d897e223232ac655091d227e04e921c913b4854720489b9b0236241c98d82894b05cc25281c09133159c87d4897912e38b4687836f1c71225e44b837306da342a44bcd0906e238a22bbc6010bfa133210ac23100360cac10a82ed0aee066a44ac21d1127131c13848918aa6123a447c3b705392236263860491171a443498bb09113006409548058336201409580e10815216e20d84348cff19fc0b8816b10b5221e176808b18552216176819a9107192c329848e9103105c247487f865615dc41640f9830e065407c813c9067357c8f4405f80be20ca43ecd79086921ee1dc8fb290f33c6c8bd8d5106da3572171ce8110f20b8c69a487986da0dbc69d48778e8a186243ac09d0132254a438c09514b504de0998137033521be0468fb490db12d40fc486b8c1237f2434c1e5009217141528547099921860a7819a90bf108c1f2485d8cee19b430c485b8256066a42cc4f117a9215e278857090a710641b24851826a04ec0cd461d8286187486b484f909e)) (q (ReplayFast.packedGroup 6 0x3286925820f040636b259ac237049e0bf410c8b35042d277616289dc993b13cc8154c97846e325a64dc01102b2208a64ac5770559323e8a282371f2931f663e86a90b8931fe3de87ad24ae16d43e08c7e8f7b36843de8e6498ff36846c98e551b212816501852114092f5e2b08a2084830ccc19888cd17ae47d4120848f0552221263ec6a906621a1c634c0df04e1165e12c8597049d319e17e82168b2f032c12241678d16158404e846f02ce1b8c37287a10f8a43542cb46c18d820002629c5610d161eaa592c0dd238526b61808a92920f241c4dd82bb1359241e16989068c8f084c55f42b58c8e0ad24e6d083135d0b261648b25139e0af44e64b2585aa0b0c592491192220c7a593d06b093d27462b38b62856f2c9c62982b7059e277244dc89b062a281416889d084a30c9412843b5a29a199c1da4c638ac20ed47e0859898c315f491d489b91362b72625c6a91895314e4d882b915552c9e59389d105862a5a625c6a504b1311606f826e96af11a48634919862a0b4448c42518656093e128824e84fb09f45ab827b050e3afa61ccb990a422e5a5f2cbe506d130d6701904f1b3d304e0ea8acc84a3010c1284be59f961432595c09d045905ce0b9816f0335235633e88d4926708a4595822915220b1c4d540df81be24ca327c64f0ae50ad64d682b5135d22760a6889c96af39a47324b2b85b62f92585cb571825227623c88c491372a5c16989b08c8f0b3c595456f913622741cd83a11c55159627785470c8e15ba1c3c54f070d038e90885bd01c6037c2b2826a956708a45598a970a422d22559c5252535276e2a7838c92330adc4f14907862a0ae455942c9859e0b2415b89da91231a7430c47e18d4624622a7c54f11211c4658587e10e222cda26ec5d5120e1374619c2d923dd137626e8ad0982f1a1c4544be5858a27325d4c03917c929ae2358a6a96af14945ab8ba898272d5c5674c078a3e2b0a600c6670e4521de34e887697fb2fac47148bf865222fa4f2c2d5057a2792455c8ab11a109962fc826497db18045964b5f97da26e45af8ace97db30d4609481595be2ae456c881514592fae25f84b70a711ebe01987ae97cb00c401a8d8097bb29cc2918a3297a722342474aad93662ab415f8ac6979b420c5154b778fb629dc2928a3496eb28d45828afd0aa22b025b7ca3715fe2c1c38e8ac296bf0b645814b5b852248e25abc5230a3e2b42327c4ef0c9e151c2b845279f96125226bcac705b226ca1a5c4d70a4e0d2a5aacb5516ae39dc1cc8d9296af0e441ca8d9a96ab365c73a839f1d111fd610687f48fcf0a0c3f34833808620ca3bbc0370eed19c6231867091bf1a4446f482b8b1220aa416c32b1059040608e81008ad70a2417384b9096e481c10e45698ad615a40218015099912560f284948c430c543104265a3ce099217dd1e105f52d3e16d8982832f010c00a81968193032414e47d780121f5a58ccb1913ee2cf41678acc96332c6416582c9136d2c664e982d5153d1c4616a89d081af31a438880d6823f047c58c4b35897e2ca60088faa823f047c16a82db174d2c665668aff05b226da585c7e1152d2c261658a048fc71f8c4fec9fd13a60ad44ef49fd857e0b2c594498196ee280415f8b949267038c0cd4931a43a2ada497ca61058a2942160cab7154e0b0456148d191a227f2455c8ab137924ae5578a9f05762bfa223c4470909065e3738196924311a44904929924a33dc493c39319fd24961d083951acd079e58c81e716f1248e8e3848492431a3482891d88bff17fc247490983ea24240f9491f853a0c141384389811a0e2248ec8231f55246e16482d704512466316848e922f17e43c2476d8b061db2082c1051a92406248ac4350c06474a1dbc5810b060edc297491383ca07d424ac049092916fe8af85be921b120c0bb490b8a1a23222dfc713222e0d8a126c48f0b7e17c41264291852227cc16b8a048cd70634048866a920311742358a308fd711a43f547458ad615a42d585a90e8a21dc323838091f7111c20548dd8ed220c2469c381088618e2468cad305862dd2461c5430ef122de4db8acd057e2aba430cacd15fe2afc51986952411214e57a846514651fae2378a32808716b402147af806e35f22eac3150baa0b2416889fa8bab175411446d1840a082c72845d585b60b5c4e74565864e066a2a9cf4b0f5d0f362ec92a6879728dc51382c114550ece3688e5685f70c5c18d826305f50d3611182271b7901ee03d843485e307740ed84b50fd50ace01483b285230b6c16a8b98849b154c31c424b8aaa086211ace1d1d7a3b143f48ed484030c7c10482030e36491208fd27b13ed010e100824b0b5e010c08f85f90d4a0f341e580cd049a16940678687046a0a440ee84f70c310a4642e82910ac908d611a831f122223fa11ac6a50d0e17542fc828f080a0acc1888313046a19348ab817685670d34178831b07fa05da11ac4030bf20c44189864d22ba0acc0f28061084608d22eac5e110b915962f08f9c8403047c02186a5049616944668686823f047c021824d08623fda08fc5af023e03347e783cb079a010c352824b019609342d280cf0402225c211890a84033f3c06d8c1f1f0a0c9c6428295060a0c0c8c988b70b3e237208fc0430796047c100824b019a032c2d7824d019e0c7c2b28911152e2b1415a8aaa8acb) (ReplayFast.packedGroup 6 0x65a18dcded0726375a00fc4590b5e065c021824f0b0e0c6c18b80f905ce4064470801e88b322242d7819700861ab412488190332335445383b911922dcc24283ff08021ccc1f7900508b2186c48b8aff19022c0248bc903035a2a8c5838163151d240e4a6921d12b923ce0cb824f0e7a13d42c380f91a6a036a444c197085e23cc2d78197111223fa479c5af032e010c124888912c22b6456e8163150523266b48b0712d62a3c0b18b00833306e41248325033232bc6168897200a20bc05b4199919223cc0cc87ad063e0dcc940924291e71d1443c48c9914e06643d6831f06e636746de82231bfd007e02183cb06b2240c04a801e9113345440c8b6b12360a2480c48199a2a32bc4ee465f84a204da2bbc24f0b4a091200fc3cb06b249e4197801f02fa197a1c1c3830aed183634990170d2618322e7c5670b9d1ed6043881881f303e412247b1844a36c23b6c0dd0ff9065e2d681968567182426a82b289230da4464801102b1065e0cb842d09211bee43c88a707460e848c64387864e44741c3467586c60d9425f86fa892316bc0cb804309220f1c33a87b3076e14446894675832e0f1c2d78491008609242d286750a2221e44538897195e1d161138e728ceb12ac483830905fa0c2c33a84f50e8a243c44b47459a2a335418f87ad06e6356c6958dfe8ceb0c944008d0708360dea248c5af032e010c1e38b5b11360c2417e830b0922277456a896113622ae45168adf19aa028c0d287b48923065c1e380db09e9109e9028511084e1eca1dbcb4f1975079e2f28f90832f0edc0cb85af03ce1a9402180150921065e1db8197056913ee84189fc832f16b41988249064a0edc2d781e70d4a19d48c986190bea0adc0cb81db1f0a001c1b48896832f079c2d7804307a20adc35286191a2a13ec4448099114e0f0402f83b9110a065a33ac3b7064a09242d281e70b5e010c2c08c850c1e345468388890f5a0c7c15b806906e61ec44de463990f20b8c1118e72892325dc0f185f902421864871849105d61db434345f7877a066a2c0c6490685001602180150b02160c00243b78b5e079c35289170b5e079c33a81e70b5e1a941db88f32326010c00a85f70e8a22ac31c88b716a2246456446399942026431c82d5127517de0f385af076e23cc42e86a52326010c2fb88b721062b2448c88ab254e0c3c182845b145633544984919916e420c5548043115a06b434684a10efe1dac5868351116e11a445681ad0d1a12843be874d049e24647a983791ee517de2d78043076e17dc455830f11c335d465045f78b5e159c69843b78b5a0cc417e830b03ce0c2412485af00861a9447991930c3221741bd85f5155a33541db8c2d07a22c2445385f7077204fc4938b7311c12c2656f8ad91a962ae21dbc85d0d4a18640218015076e0bf4139860709f60c7c3d6819707a20ee41de889718fa02a463f4aad8b5e27766508d31044a3602438c87112fd24ee45682c312f1246645b88ad0d1a026448c47c78d1e1f1a48ccaad1a1622b231cc93f057a24ea17ac2f50c71065e2fa819691e717840f3488991122562456c8ad12bd21f6209920490b70ee43e545d18742353a223c8f323fe2c2411444198ba20d720f3c5ad03ce21f43d941e78d5a10d46bc89070612079c42d80430b5e16941e88919120e0c9444b84130832105c1e0848f190a30b41858331088e102a0f3c1e716b523ce90f8b9883cf010c124889b086a0c246bc8cad11e62de467681e705b627726c7c09912c12466657885b8b5e345421a8d790b5a1ecc4838309049232b412880430b4a0c2c17e885b063e356c4d48937136e24644de89910142007a6adc0691ab5216e198885b1a0d23ce479806713ba402a479c98911e62502335c1950cd53606926820f04063a8a3aac1870eaa05da6abc089033535561098a890aa22a3a323c64715112e9e6ab8ba71aaa27da5d3c2d305962e9a6bac099013a255484189509ad3159c6b3c7eb1bf535962b38cfe9ac718bc18847ef8fde0c6a493c56f025e33dc4938cf29903159c64041559ac612143998155042d358e399824b1245356e47989689aaf08a459e82d913a535561668a189267067c4a24919835a068c49a4907920e24644994d4b8ace187c4904d4392ee0ad25a7cd4305aa2d3a6a1c93f05ae2522483c9071265350616b8bb28e7b246c5628a97059a2b7215ac2c9056a1cf264dcaff159a0b3454f4447888e066a4f2c013193523462f090ce915723444f288aa9a7f178418c4d3587920f1c12c4d3392c202545164d2b8ace26f260fcc1f05fa3e1231cc5550c7132be1248caf1f09347656d856115bd345e24a891c8a2301842884d138132229a687c05f07892f4e12486ad05fe233410c91f517a5343602183d09a1744ec86448e9902623a4089c2210225342604a92651a51065e33b85f3032d341e19988cd091d2aae56e8aab05762a5a1acc35912d1341628488c8869f13c41a7491b92362e641688b3699df397c6cc82251d2920a62c78f7301724a5a2fbc6a9066220a42fb88c899cf153442b45119af20d8c8af85110561336e815914f0489335604e80991299332e2e492a49983163c6604caf84920bf460f4cad995e26c25bcccad05860b6c5bc417995b22a0c55c8adf02f228b2660c0b9048932ee49b896905b2257a657caab058e2b72656c9dd1fc9))))) (q (q (q (q (ReplayFast.packedGroup 6 0x40140848cdf200a10042188407084a041c08483f501f603a40c8818f031a04fc07c81b70086008c1239167110a19142b987bb06ae1a0c1808fff00c618cc24885310452291c5a388f711161672298c2d1176622bc5344491950628b456d853115b1018e0c8818d07ca018c2484645879e0ebc42d85648047401421881070212063c0c6812d0aa60a7c3db8023049d18ce73982e30442229a18dce73050605b20a7c14f063616460cc839b1df115963d6834d063e20dc49787c8874b0f941228cc124090c464538dd71b0e38043f48dca85c3054c6eb8dff073a37e20a9c1531e060e7c79b415387460e8477f414f9ed206646ff402386220bb40a7815305d2008c85341138cee19b42b240f9836e03e4066810302260ff48ae40f9819a03e2160c4250db509c60e883a500fe219c71d88548227101409e40f9880a010c212882f085e0f3c5bc901f023604641f8843107fa06dc7b8900503123f3c201853d01f2091c19989051a2a044c185829d05fa224c1388861098e3e842c885f10c660c7c41b83711611044e7e780430a7a091c4828d1505820c6488e85f10226191442088931c760b82420c34d063e0dc441b41138666091c021853d1f9e017c7748d07064e044c170cab30c650b06199853d20ce40347bb83271a0e044c559834c8227214c08940f987e210c421283fd1ee240140c48fcf049e4a142a982c1108205a488e88f301f10b0608c8fcf123e0c147bb84c1092223cc7b985151981096e108825b00860b9c449824713fa0f2c8cc82e10581224e173889317cd2f16128819a91e7306428784b5097e23cc7b3447b8442088c23d4b7b89b213542698ea08c672dec6fc4451a23a3f9c10e863308a1204e533846f1771044e409811310692dee74b82271e6d2de62788571229e1eec957854b000e43ba5b9cb0b18712306292852117610d36921834d11812dae408852518192d3e2b38b2a869b0d3492145318afa14c2592c82d049d2c7674b81fd1d5d2c360d0801c911b05247a2888d13b52ab657e855f160124ce0ce893294f7088c6e048d781ca0564222840a908b35446a6839b19e50c9e19388448a8f094446b44858a8e121253ac09514f529c68a88998924f249c59e4a6f8fd62ab451c45f18be229c453a846314dd2ab62358b00922f245c1144aa9a50e496a314c3290c5117c623585f09113125c44447e1864a1f82529c45b0f9524b600a80431259228633788a08c531a7c314490f8772243a30ec4670c3921a60e88868839309fc0e449fd96f649e24aed2291639256e2a69038883b10740cd493b8132253a498c7631aae31b2497d0950e5d17fe33785fe924f06b44b7491b835a476a48cc2d7058a25e248bca4505b22652486cb3f05b22752481c0df04d117c623785f08123052404848f380120e32478c0550669143e7a78f730a1d23866a48176907712a435845e9907617a473e84d51cf10c9e19382689177454c45d48df93ca3eaa469cdc307323b6245cca5b08ca2e4a360c42121b917c62328bc48b7f17c47e540738d8201ca1b2c66720a50bde2f8848e80b70ca41b185bf0ff6457c1b284c100b60bda287c71303e6143c02c83c49113237c3468697179d218606f87fe90a72404429483d8afa15ec54245f7a1ee17da17bc19b05ee311241dc5e909c6136478245278a4e3eaa418d1011609206629085988ed33bfc6fc83951e4d114e0a6845280c718b47bb836b08a21da40c7904d00c50396072927c875b1d341d646fd812e030a340c6fd107d17fe33b867d0d0217fa3b1c54b106113366608f4f1ee5121628684cc88b3040c7fc43d199d6083c6ce4199872a0e84795417583ea12543178174832f12d425f84c11ffe23c20bac1e5009207d40f988c7092a0044009883a82df3f346a883a319e505b66a98f1d1de60dc478240ff811620f207bc00b003245040ef40b58ace2b7a00fc01f0862065a00fc01f032e040c05a801f032e06c4802890c816b065c00f8103032e007c0d890050b5a05dc0cb801f03623dc407f80b50312401441787631ff2046c2d784790aa62f4c07b889681ff065c00f81b1200a16b40bb801f016a16bc021830301fe3f9c0cc912681ff007c0cb81b11ff2046c23c8043224e16140c49005105e1d8c02191270b622f941e240f78d5a0bfc5f240b5803e065c08180b5032e007c0d8900502ed02d60b78197003e06c41278251016a3dc492340b581ee03fc0b680b5026d05be0cb801f0362010c00a832506120bfc0ba816f105e3fe4253876317a60f4484980470e7e152c61f8be10c0a234a1e8c197003e05d425383090b5e206455543cb91120f2a00fc5ad08b2007a0ccc3b9112d007e470804307a216bc0cc801f10b635d4453401f8b5e010c00f8199032e116c2429019094611dc200882f10c240dc2bb4861860a0a2468a8cd510c2240c6848bcc890b007c22d85af008606642518485060a154a0ccc8e1003e16bc0cb88b90b5a06e4192869f008606642c28cd5114e0ee43e5865500be4772470c5ad0b5e010c43a8ca1122e23cc47f448591c21214430927509361df437082c1237a0f2a48bc01f0b5e065c18588b9155640645a585fd164a129a45cc30b1a2a22e484989dc919328ac04b895e803f16b400f4889925e0b5c15e8a52890b0d6404a83ca857725a44ad82bb12b1007e00f8459885e) (ReplayFast.packedGroup 6 0xa6a027c04f1ce2201c4308eea8fa716bc3e99060900f21ec6e78ee10b5a201a43dc04f1ce2373c11082271d7e3bac433c5ad19cd21861138dce908b0dc4068483b8bf22242417c03d1efd013e417804f1dd520be6e785ad1f9e3b84403c39f100d20b60ae8000900f3e2c77248059212007a027c04f1b9d1fe604688da8fcb007c1eb47b79af21c4c7f947afa0c2007a3b4c2f700c2007a3b2c42f20c11d6600a800b00261dca39fc3a51ee51c6620b890a8d7b13ac3ee467b9392270c4e3929313811206216853c888f0c3c186842d085e1372194c3c9078e111c19486a109020c3432586350322221c12a8f731982163c44083e48c6b12ac0bb4447865212ac240854b1e8a05da194c10d09020ca420383f51eae0c1c35084470cba19ec8068fe7080a10bc216928d13b60ebc1e383c907723f8429e8cdf0ac9111e1948481080e0fd47ab83071fce05ac1868405085e108425587651df646541e383c9186e31b4008854b100a220c49882a91eda0952194c3290e320c340118d3886530ca42d687188653043438c8683060e3ffc3dd842d0fca0c3435e84ab09021cfc1948f81088e462c1f282aa888f101c0858405088e064c31a82290a3e243231ac31b02d618d462d473f885a0c340868fdc8e3f217432e4719880a13d235ec10d19bd0e261c481768d63065468746539ca62c72323c2fd02b10dfe5aa827506fd17fe04e8a5c8bd3169c471412b8d0e04aa1e7cd0d079d17163ac922a8b13028c7e383550d8d155e2ab86971c95155e57e869115fd1436192841703c913966a184dc89a70c3412744cd9afe36241118d7c88772ea43d7442b8bca184a08bc07d153e25640d68a9100ca10ec53e80a1018e045c3668a9b0f023124215822888772a7c4ac806507ae0924264843b1529132604c8958887717bc190cf5d0185045e08b8487064206b406386cb0d8e1b343b586bd0f02132409f849b07aa0f6422d843b154a3ddc54e449993120254534441f8946343465343ed8b4e2ff203cc00b002601e2039c02900e50f2e4cd846f140d0e3e6b580f319f505860cf809702c10c762b3831c870733ec6fc83711bc10dfe469839f072237121bec57d1a5905560378154863b158c5d543138352219217bc4211a6d0bd6011804311310bce6e88eed07363bc2138c5c505ea123a0f6c50103d9096e3298572846b0e0c46a4215969a157c5a441f385562fb452741e58a1a0da20dbc9291089064e3b49219063904660468119032506265bb8a2d14d214845334179869a08141058718829328b456a8adb161a2b120a3c4e51f7104de6438f7882672e5c8418bb0809307940248f71200a1fe208dc6150a790466227838c820b29948418a5a8117022c06f82f3112903e659f902116b902be2ff841e8047033402184310a7a10c40578023020622740db842501f2010c7b8813d105e062408d915d0906329c7c5810506060c24923883b250a2f941e28515112d04160ed81dd10da002425a84b706d20e347b98f85112e2aac4088d30815f02bc02187d2815f008c0818105094e047419480f9008e10941278231016220b400d88070292051c0f780af074a21ec61581730f950416218842f0046040c44e81b7084a03e402180bd027a062408c811b22ba116c24183ff0bd2041417f824706120ccc5f2826903e63454495855715422acc083c563236d04160118103036e04f42178043079e45741ff8483031220bc21886b1020a0c0c14e928510c104160118103036e04f48ae84830862109407c882f008e093c1898215248e0e9431940fba0322d2c2e08104815b310c0568f0509b63c0a056c4d309aa3c1a011c0cd085e008c07c81b7008610942188179015a407c0c48f71023215cc3dd8683079e3e2c32b86530c961814205848f07da0eec22b40ad808610c429e8425004603e40db8109020e03ec66f81330f6e20b41928137117602b438f90c3093218cc4334179804603e40db825102f204cc20083f5026e454c056880e82f306dc02184310a7a03e4096901f1ee2046c12d824703e60bdc18582fd04e232141448c1f02f2243c1be8ca1112e02744088a3b14aa084c11a437d8a7a225c2484179808614f452981fb02f20df46508d3116d616421bec37d116a2dd48db86471da10df64188b770c12159c5b78d5515850bde0db8f7104b60ccc02183cf04a210c421280f904e2433c0ed81dd001212d425c860506fa0eec17b89da86fb07748678043086214f407c856f03f616740a74271836e3dc480f811b04b6091c0f98043086214f421280f91a2a09c41c7806f0c661242138d01f04b6091c02184310a7a03e402383cf105e0944011837d078a19e42c4827107fe1f2a138c04704e21cfc10c830112461f2a1bec05f23160efc2628d070e7d096e021901f079e06dc7b8882f04a210c429e8425004603e412792850aa6096c923837d121e229c04e83ca86fb0f14266918b096a12fc0ef8009043a43b4182883b1215096e07c8425086206dc80f8f710aa6010c1e7824f06fa4a1408c882f0046011c43f88af078a096c42d83ff06fd22be1e783af0a7a0e3c047856484b7010c29e850f099a345412d488b896a07720bcc9dd02f1215656c88c117651ede0998b248c8b0c7c3d6836f106d16761429134804710bc01145319ec23da41128ec280c707f47554023819a)) (q (ReplayFast.packedGroup 6 0x2a8415c8ab082cf21944589270829f008c02188b5029e2dd20a5c517048e008c02186150c22052c45a814f146a26e45ba8b05013a0bf428e89c0829f46dc43281a921f1052e06581bb00860c9418583011102049c5148c45158202742b18c3480ef0c6c1e480cb019a091c0dd802300860c9403b89b715fa2a242b1814b04be16640a7879d0dfe0b14519809d19fe1854701812f0e062cac0b382830426220458042c5848e2a240218afd05fe2afc3a084d31601097e12383c900ee010c57e8a8904be0bfc55f8741061a2c0212fc25f064a008c0dd824701960f2418d807700862bf40a58563151203345ee809d19fe36fc1b982131bb2140c7e784050806367c23d82fd1381097e19280230376091c06583c9063601dc0218afd02961aa42b1806f03320bfc5ee809d06022c043998d66833301bc400824b23ea1ac4247414f80860f2403b8afd0ac60c6c1238dff013a28cc0a7806f03323c0c17f87d0829f0f2403b831b00862bf42b18dff013a28cc1238a891da2084c17f8abe82972a242b189b722ce2bfc28f82c71bfe2abc04e8435025228cc0a5814f157d01de18d83c90196091c0dd802300860c941ba8a17138a148c2b1807722ce28646ff82c5013a10d44ef89a10252052c4f6814f9002084c768407780460f240218375142e158c2918247138a0c6c066807713a6075412f8e9d1f9e077443c83b9029d097e01183c906ea091c4e280770086285c2b1831b019a164492287131fd61af412f864480ef008c0218a170616286c17e874100ed164601183c900860dd450b856324c21e7437f81d31eea0c2438189a086eb0c6c1e480cd048e010c192806d0b222134291856306fe33fc930879f0e860ddc1ba83471f9a24941a88d7300de0eec32288030e1e0024130484d819a0f2418d806d017a213416788d2909b010c1858309220629cc04e8cfe8cb735dc8d58cfd00de089469d459180da459c1bf82db17950dfe29185631aed0c6e021857306ae1a0c3dd924f0336156c1e480cb019a091c0dd8023064a195c32d84d306020c2c62290930b2234544e088e910a61e2418d83b906fd1e26278889507e221322c8c0cd0d46091c0dd8023064a1c4c48e81f50c66063409289148abb2cd468a437b885a0f3a092c1250c923e72093cf75190a2242091c6a9064a092c400825f23ea0dec09181270256238a281c02313da140c1678abe8a072cc42818b8900ef010c1858247157e1aa401189ed00da0b0c5b489ad019a2fac03b82190c2a3e74144831e8a07008c4f68b8505aa2afa25dc6910975099e260826703f10fe60e483a307ba44c41fe8f14839307247e78d9c839307242028d8684f720941a641c987ba44c46f1833909be074c1ee855b0aba0d347f3806f05be0b9c11b8dcb1b5a09ec28181c90f1238041fc8df487bb16441c9839b1bae0ff42c8839b07b916466f683a31e4e156c1fe85908b9f16941eb44db850e136c2d98f790ebe1ea42e74191831e064239fc0b90e7d03ee0dc80fa914b1a84452405980b2331a358c67d0d6110ee1a3843a9237068c499419b8086066a0d7c1af092e428c011891a914310c445048e3864a341a0cbc4c5032d1a06142900286bb1a041ae48b1834611ac04e8fad093d2296316922286572d344b88a47114a2d120e7c19d033e068449f419b9162270c1e480db0a9a238c3dd8ce70656073c123819b149e0d8c51d4a4f8842270e19588b1046e008c21a8d79138528ee06684a3029227764538193013a06224e1c0231162091c3d9832b8ae622c411b82470656008c18282e709c90cae61885730a9a238c41d869d232622c419580231856033c37541cf8ae622c411b823b065630c406689c30c96073a4e1c8b1138630ac0048ff5019a08dc29e8d14938722c4618832b047608dc2b980cd0c5e073c29e8c9d1a29073e2a681cf100634542798876916322c42b949c194fa28944d58aa1153e15f40ce923a91634284180824e833715cc0cd83072141066e4e080b1004615cc89e84470366153432588ed033604a421a823b116127062b980b1004644f40d9854d11da0c1c0cd8c2b0dd6106c11d88828c8f0c2432349ad8bc2232a3b9c1b10ee51a6e34d86930d2a2e5234dcbb30d362e62031c0631cf1247e4b88095148d242e7e7829c81cf0a740b480e6808b0114718891f121524be1dc841e925313b43ee43298ae60f4c1eb832910e9247e6c580451c62247c7c5839f1c8d243e05e83d6808b011470b890f1c9a13c46c5891f044224a2022c90f1c9a01147fa4929a056387a48fc91f1c6216b4485c90b1c99247e2d6891e924710bc1e7491f9c9a243e6c583a307fa391a486c0551efd242e1d08d8a920b0334218807c91ef09d402748f3871e3cc41b88f1091b7236c237846914c9236e5358bb491ab11c421a4187831e061c0bb43a587ca330494a83a48a4f1ab412485268aef15dc12c48d396ba010c4b948c195b6158c56f8573117711bc6fd48af88ba118c5804885869a20dc1b687ac832306340c88884883b10742474899809a0fda44ac54b10ad0bbe1448fbc84bf17e412f82ef05ce0492440c30b1359132602184c890ff19f433b866f000e002c09546eb8dd61ed21d5c465075521ee7e7801e8cd719ac46a82b090c3015441c48078a7a407400f41d789c600ac141820903ad00a60148287041a) (ReplayFast.packedGroup 6 0x33412380230086459c08d805b02a6055c093812b02aa158c2cc87a50f361d6c382816700da282c05590bb245606ec7d18a15142215cc8fe89e30c061f820b3c04319fa0dfc04e819b0ae634ec2238213060229620aac12700b601dc8b3811b02a6055c095857d09761e6c38280cd05b6008c02181550ae6059c1bf8199037628343a082ff13d506ee3cd87050f4a1d6c85c90011f5e0de41a8821123123f3c4204199813a06644ce415580b6158c066916702a6055c0938077023604ac2be84bb05b61e6c38287a50eb601fc12381bb0046010c192844702aa02746ff87bb084211f41b188a71f9e1e24103830111bd0556223899d217242ec7d78379133e084c239859f132d04ae06682470256008c02189c900da33f41bf809d0ae6111c51f412b848e008c02182db084219ea093c24700ee016c41e815702a6046c10187090f4a1e6c3ad87050256097c0938a2f088e0bfc57487411575049e85c8faf21760de410981551452049c55e415585fe0554518425f848e097a095c15300b6091c03b811b02ae080c095825f950a4a4c2108a868257054c02d824700ee20f408d815704061c243d2875b019a459c0218563013a37fc095819b06ae36f4109825f06022aea12fc7bb2526400485d8351114e0ff4210878915d5080e1238ae7151a158c2cc82030f49055e0a9805b02360334065916700ee091c0dd8043064a148c28f856315ce2a3412f87db013a0eac57c822d04262b0c0ab8301016e15cc8d1422d9f5e1c1c116425f888e0bfc58387411585080e3ad922b08422bc20aac4710b3d054e0aa804302a6033408d809d00b6158c011889b0616128c2b988c1041e33fa0a9c15500b6046c8b380230086158c44d830b094615cc79b8dff02ba3924202815282ab008c0aa8a6913360b6c516415580460c2444d405b8046010c02d8adb14060b6c5db41278376010c2238475029a114c2b984f507f605da02dc247019a459c08d812700ee008c0218155177a2874581892d00da080c02d8189013a097c2ad87bb0ae60eac210847d178e0d8c3c488a684bf010c5de8cff181a108423e8bc319f60d4c0b782f719e9016e08d842102aa010c066811b088e30342b98023143a2c0c0368077177a091c8b381270d5e06ec5e1833b06a62df46ae830900b5080e32d8cfd0ae602742238a7682ab091c06691670236049c03b8023008605544dc8a090a4a108450790010eba3b7438581998406417a0b3c0430ae60bd46ff4155848e03348b3811b024e01dc02182db15ca052c2108aee829f11bc8e6414b8b8a46fa095c573116a37fa093c02300862a2c58b89c7163e14940368cfd0cb602742b98447147904967e78896823701dc1e7410790321f3c541407780ee0f2406682470376008c02183250236134c18583010922041c84987bb249e195c68a88df0e2607d441d91d0820f0f2403b811b0616008c083889a8237091c01180431022046c50089bf1406281c2be8b568237046c5dc8bb108d2352c8ec8b8b0efa0bfc17e86e114ce46cc5a4411b82362c545da87cf0e821e945c486e505fe0bf446d8a6523662d1a08dc1a910ca48ec3ea83651635041e19980770792032c12381bb0046010c19284d306160c0424881071eea32140ed812710ba14bc0038009001604ac309884a820f008c123830103760c2c091833301960334021832512220adc0c58c45024901de1e480cb019a091c0dd802300860c9418d80770296046c083814f0d46055418583010332059c12f831f00da268c44f89ee84bf0c2c06686a31f9e3dd464281db024e225c42e80070a19059e8b38435122232143098fcf02ce076c44b864d20ea0efc20e4155861a053e0aa82f50ace0c6c03b814b0236053c083804306120b3c5b14155863601dc0a5811b029e041c06682470376010c192815500da0bfc12f8d4b1642084c69e83330331097e0a5807702360bfc083804306120b3c5994155863601dc0a5811b029e041c0118043143e352c17f89ee829f041c1e480cd048e008c021814f143e268c17a90e91a9602743be89ef05fa1bfc95089d4829f01b40d4849b0efa1b840a7809d236646f467f856716c60bf45c6414f94f2352c2b38a571ae60bf40aa8733063e0ff41dc8f75112d041e29181068237052c03b82470046010c234846b029e046c87c8a790c82290208dc14f00ee1174235845b02960c6c06682470376008c02183250d460c040cc830b02ce0c7c036820f133e0d3408d861282cf3f3c7ba885b112d053e0a580770636033412382ff061a11742348043029e158c0b382f4829f117423480230086053c50f8167979201b444e840502dd053e34b92610f4a1e6c3c18705237246140bd89f1210e272a0a5c077048e008c021814b02ce053c234830d151e2c1418989bc82cf052c021830d1169053e0a582ff00ee091c0a78a811a960c34547414f80ee1dd40a582ff00ee0c6c12381bb00860c9456082131a962c14351819909063b320a5c0770636033412380230086052c0a7927310ca28d44dc809d08d6126c3be86e1236646f455082fd1581053e01180431352288c54581a9013a11ac2b1849b19fe37fc3be83730759052e03b831b0792091c02185170a7a062c0a58a23151611ac083414b8c2a1aa428b80cb048e06ec0118043064a052c16f814f061631147ce81671372))) (q (q (ReplayFast.packedGroup 6 0x24e05b81271806024c5fa412780660234654854506e62f7c1cf80cd062632aa05bc3ef07ea10ec0468c03073e32aa049c0390119008627080211fbe1cc42588792811b0db419b40899836022462b808d1986049c0cc8ce48113070c05b8ca50126022205bc22118f6049c672819b073e0c4c66b4089811a330c0448bf1004e049c672834f2262011465a8339009a08041f080d50d7102361ca8ca51f9e315c0938ce509e216b4815822118f502260938ce50112330c42c8ca5072a306a044c155024e339482683b90112023405b83ce82ab049c67281551a06315a0aac12719ca086467080cd0b4e055210cccb5024e339442c8ca506da0d6c35a872f1645049e60d812718ae0e847e78ca484030fc466641e38b5e0dfa0aad06122ce10cc1eb412b81121d72093c2271835046e17390188123086408d855d097e131c08e85e680ff0334048802300fe049c68a812b1a62016c16482010fb104ae021819b212613cc4198154824f024402d812700460b24021830f0ae5049e0488c971e9e01fc01182c9024e3f3c44b8ff680ff0244011804300b63fdc03f83450fba3d3c81486bd09ce191203fc04300b6062c01180910f66185403f812b03360c942cb412b8086016c5f5802301221f64164812b03c64914100c561061e22aa0f1c70f0606450a095c597202a0802048c05b0121026e76182251e0502460f1824f03e207bc011809b23160da420b809111fa108c2ea409180fe078c12781f103de026c1b481b30196010c1a280810122130c8c58bc5025605ac023412b8136078c12781f103de0da420b8043068a008c1bf8403025622440b9c30f09b904ae02185731221026e0f18043068a008c04d8447085a15cc29e8291024a244204dc24f0196078c02183450046056c1e78f7304e2043420a848307fe0ff404d829d054605ca04dc0431252010c2b980ad112e2044144812b041e37fc79e8e491dce026c7ea4271868a1c44138852f112a1af4488452f8c662ff4322441583c6010c1a281b3004604348ae88c5113a10543968f4517d6244220ad15d1f9e0a5c47e841505122f62138cfcf1eea424c44b41e38086093c06581e319b613cc2738d1483c7008c02187e103c63454138856316bd09c64bb8c85051214bc0ee856b0b2d078e8b381e312ee010c0d9818b22ce185c30880cb0fe209c438182e7040109c6127830f0516457420f92851982227413847e1a48a34c47ba9167051225da3edc56313a11f66011804324a2008c02182d5057a2782024c049003d1f56330801e8a8718242a185048c3b067c30e4355822a0d523cfc57b13ad1d2e345910a8dd3171432d40b7895602da12ac23f04a91b562668225044e3812368ce491c26089c6c346539d22057470744f99ac6197227bc6d500561ba21d6c75721d9018e1d68d03019a0c4c42c865300c60e7c3da43ad8da213e401e80cd20c220bc1d592910fae04e4028879f096e13dc1d687cb0e960e321d6c4a3083e43dc1d6479f984e1b463cf87cf00c60ff432983a30f69018e36880628f9f1f3c0fe820b1d651ed63da81fd041636b23cfc79f0f6a0e843e7ce9d040a395a3dacd9d040a36323cfc1fd04161dd66d683a11d6509461288c688edb09448e046eb84a21baa3aec2510ff11d5e12887b48e33094438c424184a209020f2c25103c9022e128808a84e30944138474184a2240a242c25109091cce128888c8e5b0944498470b84a2237a2fbc2510bed1c26128876c8b0309442c0470784a2345a381c25118891b161288d048d6309444f246a984a2276a06fc25101bd05ce128817282270944089454f84a2153a340c251182d193e128864e8cff094444140b784a202da126c2510499195612886548b7309442dc467b84a2228233ac2510cfd198612888508bf709442fd465b84a222a2320c251118d1716128882286cf09441b3438184a20e021a1c2510685166e128880a8b230944404455d84a2200229cc2510ffd14b612887fc8a3b09443fd450d84a21fda283c2510a0d038612880e08987094436240d984a20362247c251091d12ee1248712820f130c08384bb0a070bfc55c4107820e258456d8adf10aa3d940c4410790aa008c4d881a909862b7456d8adf1112347425087810f42091c08344c3958a2154810846915bd12ee47f8adf15b612ec3a08a828977215456f861f15b6157c2348247208a2582259cd33145a2b5455c8961033e028c0a08cd901891266205909303ba22943ec449184ea0a047128e2106da388a23dc34d00ee2aca22ec283008910fe04a8a6686ab15ec83483550eae1e6c3b586610b3510765b98b0b15890fee1288802877f0ee433a43ad8b9e0f120a9c03f02a50eae128802302761fda1bfc4eb0a1214e21bac251046e233412783310666064468b4365849e016c129433b812a28d20abc189012a34cc0ab8498864b1cb4297431b825e20b20e7c1cf23c629c2189c5ad096503b606980ec85ef0a2c6a442f584f244da16fc609041e14b2163c12f0d010b160218023137109f62da87e9103a4904397870d058e206a12fc4410a29080e4188ade826f035409b41bb9c5e254a0ccc4f302cf152c7df41578a42261a0aac05b0b2d054e02b8f7e825734446a38d7b0eee3542093c55d1221046e8fa88e280ef09f423d87bd087e0894261405b80b601dc1bd405b80ee) (ReplayFast.packedGroup 6 0xd7e24784431f910d6e84d8307937a0b6456942b5955222da0b9c18b0b5e05ca0c5c30d0fbe06cc183830f02e603341278beb03160ad47ba871101621c0c2728f810d7a1efc1f2852e82e70c3c0b985d9061a0ce641d82b482e70c340b941ff8282084c0ff4337822a06940348588865314cc1fd43138ac21c8a181ca2512b22a845528c5315390b962d6819b1a72153442b8f8b0ae61534476895b06622f141998c310336094c11d830d06020c2c325867f18563f9c22b841b00120d9c205865f0b210b2642e868685631dec3c087170d9a448417242a7854e016c94242a786f6459a14dc56315410a4e1908c48852311a457a426583de0992138c61910ba17e4489426f89fe3562136c5690cb909ae02883c484bf123c31886a884ab100c1fe8f3a833300d40cc41d19b3e36247018f3f033237da0e0ce8d1c82066642486f50db21bbc3af828705363de42338f7a830b0a0422e4019833214b400c821701bd048641482528143016c4ac842f135606940c28aa10492132453e80a102422a642bf90a90d8e1c14119821305fe2a4a090c121030b111c55285930abe06142cc842d156506163d286cf00b6256421789ab0132030c0348a968303010c1b24121878e2a82071c3cd0869004e00980e30b7a0a346a486590ca2195c0c080cf0196438c5e282a707e606140948023008613a40908ea9086904861e4838708061f2a05dc8850e79011e32f8661008d004e00981210806038c05d8185054a1ebc12c40bb8b4a0962009c5bd2386004c00c800b0cb20a34180916f01c6074419880df232a085c0e082a5047a02ec0c241c18cae0702090c0e30b7a0a346a481210602470c0dc829300160eac7b841c18bc619aa090c121051a40dc2f186570806038c2de828d1a92194432481d1085e0f3c2e783d7030a22fc2ac82a5077a1f52071c4030b7a0a3413680191f36352432c86570302038c4074181819e032c06f40e383a216f42f1858d030a0a3488483011e8e100c6a486590ca21924090818101c612ac0e0867b0cc212543f24219934a26641668994842f08e410b4121860e0a4c2de830f0cb209bc005801303a21dcc1358121061a178c10c82a504b232f4121c403003d08662de81d1030a0ac4373825484030a9428981f9002614e20e5c7bb0c09066611d91f480a7014c29f41858ca21924247415584861c1a095c5c503f1049e42e868081df1e2c0be8c72816f105c1df408d850204bc07740858c2a459a029c08d016e023402984ef0cae15d42a5808481c316c42474085824e02141ca80e0816f049c04283a1016d049e0298403011a324c0428053024e327c277839902ce3232093c08d19260e8c04240938a0e14ea044c475029a18d2042c08517fe0234605839d182a02246028c6b00a502361ff80528113014c04483ff18150226042839117fd02162018053810a023402983f11811014e042809317e602240298c150912049c26d8bf4824f3f3c0464093880a0236046808517fe02140298c15073a302a046c08517fe10045f9808500a6305401b808907263014244892f18060fbc6048f790a8a1d8426d836f0e762fd45e88093019a4ad45fc4085811a0e8404240af819a4ad2042c085011a3f3c1d183fd044e311a042c127011a32340578515010902be0938c8d033202240468155079e0ee41de83a3192604ac222882b070a11dc1d18c930916121c23c80af178229b42af8097177e010c4c540af991232441ef875f0f521d8439d85b30396320c1008185015e10042768c25187a3262100c09318be072c24585c5178a16ec2678c99007a0d7c5ed4199811a0e8c2518c9282ab02340aa83a3192505560938c8d011a097c042412b811a089c61d412787360232049c48d09160d82046c053011a327c2028c2f07fa00bc669815d00a6101461780891f9e0fc46288cc9050e43fc1ef408d80a602346588395197e24bc05b408d80a6023466e809306de2fbc066839f19a6128c85e409380a600cc04483950a8a32fc6648093016f0e7c66940938912121c049408d806602340444093894611045d64085844a31ba029c093016e014c5ff8085184a10041cc8c92816f014c1ca8053010a2fcc1c884011815014e0298c05012632340428c29073e100465c40858126014c0448085016e32347c680e1873e32e205bc08900a6024c042839507323e34649408597fe301405b8749072202146058bfb03360c4a05bc4890d763de4604839107de302a049c093016e16847e780e1189a169c2f485370a920fea070c22107da219c63b40b787da3042049c34f1f9e024c60e8bf30b5a08846738c208127022402992af001a00240038fcf09e22f542d083fd0126038405b8c410732311a070cbe307322fa205bc489257e1bbc3af8f79016e0fc465b40b789121bbc3af8f7907320fc46624093891a30145fa8bd1257e1bbc35a8747194602146018bfb0a9a40ac10e85750c5e17ea029c54b0bd2059c27885ad00a6304464c839f1f16333a029c08902ce13cc2788c4f0b5a122c0498bff1876322405b805317b502de018820d06e2146405e832880a702240b384f3189e13c404985ad1f16324c5ff8c3b016e32442b9848b019a04ac1eb83d318da12ac22383bb077a112c1fa867f01c22f143308c250842014c143815d054e0a7452440b780620f7c3b386f70a09)) (q (ReplayFast.packedGroup 6 0xd641d58da08093078444581b9049230b47de8048876305d40194397813a24ea0d1c099013a255a0a7cdff03920b8205accd5085e02d403a8937137a26440cf86891a5634644da847107aa22ea05ac12d00fa053c1cb83c707aa0ec405a845d0b5e128c2108cfb034618f468084030ed2229a22ec0b500d2159c4b543d5829e16b41cb43b1878e04b403e8cff11d6128c2108dfb08de068c56f439780fa15cc45a844b19fd053e2c9853d0ae622d46ff8203029e06220d1c96b15d20cdc5794075872e26ec1ea853d16060ec451b809d15ba01d457f81a320c2016c4b488e7076a33f21eac397076228dc0218969033e027403a8aff0346092454690a90d8e1d4c38289bb00fa239c2d683c719fe2b9c2b390bb217248fc1ea8b0687632b7403a8aff085e26ec1d88b03008625a421083c715e20cdc57343b180ea2bfc21781a320c20ec402d8968876301d457f84470b2615cc29e8b070ace10bc4dd8add03460ed40348d76872f01d42178afe8347068c22e4353980234b20d1cad103462c0c03a8aff088e28dc84787290d9e10bc4dd8add06a625a447386fc86a72b440d18b0300ea2bfc2238a37211e1ca43ad86e5085e23d41e4842115ce2bc42bd906906a61e7c0be83b1072e410a22ecadd15a2068c581869900ea2bfc583842f1376069c7a687270f42157c69685990af6117457383c912d1068e03a8aff034628dc2238b07085e26ec568804312d206ac04c90970e521b3c47380c28347068c56843d595f20de456184730b3d068e02181a3160e25a404a807515fe11f421789bb00fa239c83280c319f6198c36385ad078e1d4c67f8ae7072e41ea0d1c04312d206ac84b872901e30254237900880eb01d451b846b01e22c0c03a8a3703462d044b441a381e22c0c03a8a3703461e1c3d141a38e56423c02d8ad081e3010c4b48075146e11ac04a81a301e201d451b817d1a5101d603a8ad1090e2d44583407585fe0c345618b070c3e1a342b3846922521f143c1807512d2008c4dd81a907a9122e11d821d0c56123a243c30d21062b4222ec45d076a1fca22ec51f0aae2bfc242809920b10ed624281a500d2147c24486cb0d921b3c36e87990f4a1174184830d04060ed42108af1022a1674098445d8312121428f806909121b2c36e81a5017a108457881150262121c18582fd04063354206845c891302640614485890a26e2243d2c71566062407584859376147c4d8445d980e2ae222bd03d1409112e4dc896700d22b6a224c1c725762a5a222c1a308da158483686671d6d110e2388dfa88833ffc470441b86ea244220ac31f025e0742001c371000510362af874a87f3465c61989d5059a28721f7c4a30df50f8e4d282cb14c108866fd82211d990f865bf89e9057e2d9a1efc6a7102d0eee25a84bf03e232521d5c2791b2100b633b88bd055e0a2c3844027805a12bc68d80271b2500be5d48d93005e38221d1c6a5091e17d4343834300860ff4482801f04e2049c7428249000e00440ef84b7071617dc21884a4873f161c2c185851652475a0ffc7050e2e07fa1c9c5a30d050e462c3858523910e1e1a18c70870b092417f87b68703147c025437b908e2122135c05704d50d46141860923610cf6284918a804318240104339899612f42b842eb9abe15ca148c5a30c51024e02184e7229e024a130c1af065e297212dc5730bf2193c41d41718b5a22520b5c16b02e22f12115c1ab01461dbc115409387f6024a103c69d0c25078e30b861104bd074636a84cd1c2a088470e41c5a2ce16bc27587dd03c63d9c0048e5b17d60d941fd81c5071a098422484511ed9071e95b92bc838b10b491841c199d633e4680819919d1054e8e887b2811f0ce426e4083915e0a4457d404b87ba3cda018c48f05d614b2014c3c5079d00361fe802909e23d9c003800d11f200c42d5825a8063079420b83810d061212014c3f1005200c40258df722620e64792404b80620fc40148fcf080610140f1815307ca0e148968f3f03a2070470a8d271d42395c2d981c50096023c06a833d01061ae462c41c1880a3f3c01484030062054c1c283f103c60f9489681d11e7e0dec0f1840500523f3c20181c082a7078c202803107e200a47e7840302a6071c1038dff19fe08340e8420788063f3c0148031080a078c2068153038e3cfc10381c1a2620e640e04287875e0f3a0e0cf2b1e5e08340e042079a2235ec14380d50b661b4c41041c79b3e0e64047d1311d1900c61f880291f9e100c6fd8e991e763ccc2d9840503c6391479b80d5006210341f187670dee16da018c0d5067a3f3c74c803103860f941c28eb11a4635cc02588490dde1d7c0e386b31ef23b3404184370a2a3ca2014c1530051018604784510a2900a61fe83f1005201841cb83a3226237a2030cdf3073644c4790402988063f3c0f1840500520d441fc83970746081c1c380612262365a030c06103310e1e8988df0840f44c46c14061840e083403083b919ed00a62018fcf06a2078c1fc840507fa00a41cd822722623a22014ccfb1b0a37f46cd856700510e165ea84b509a10dfe6c381991c010dee6b78d111af606646b94359850623da01cc359123200e21b3c30b049d0af635881f883eb063c3aa40bf817e0eca01cc96913060af44bd403383ea190481f8912805b00cc016803919d50d862da827f2481) (ReplayFast.packedGroup 6 0x294a060c49311e2294a05bcf57016e3d5c1fa889c816f18b412c869f07e634e432e4083816e02d422d80c108c604fc0418309021a10bc2168075011226d41698a9c821b1084216810d07ea101c202842f00fa01d421791670142172c03a889b05a605b44da83bf08a5020e05a813f018211a405b845b010605340da8177029a042c07e8309153e259417f8f7d03b60264088413f818211a405b80b5027e020c12c815102be1784352849d056a16bc40b415f816a04fc04180c108d2127408f415188b602d405b80c108d204fc0418acd0d1e2a7c0a886650c36458c8b283d902be0b3403a415f95da2b344b2843122e626dc392811520a9054609f80c1016e11a454f89650ace2b3434781ab0f8e02641419070827f02dc12c842d00ea10bc06080b708420f1c09f83b709ae10bc051909f135e0cdc564413f92c22b141e18ad4818302d409f815115a610b4060807482a310b42178309108505262038176827f02dc4b5845b016a020c17c809906122a940da814d0612469c17f8177088230b4088c407075502de09f80b71602008c4de81a900862c1417c88b518c2091c54740b7827e020c05a845b08d2010c01189b715fa2ab40a680b700ea016c56681a71a5a425c00e86690cce1c943938ae30f8e1dac3d0876d0b921664088851708462bb420783d910ba115205bc14d0c0e016c05b413f80b6008c2168075060e02d422d8463085a01d402d8023027e26d416c8aca827f10b402d814d016f06cc011841109b902d605b8a6f016a008c02d813f08de26441ac8a2a827f02dc53780b500b6008c216835b00e902d605b8a6f085a02d2060c2d9085e26f205bc13f057e058c05b845b10a6030412c85ad0c5a06440f38c9a827f116c0b182bf016e214c09f80c112ca025c1858a9f0292424c1f983011f320eaa0a4c6a307e6184a09fc0c112ca025c1858a9f0c5a21cc1b590cb223a11540c6813f08a205248b785e318d624ac1578235079d0526316845502a2447418586a30c26424c1d591c30726455a09fc151061617640c890930756470c8da84c105221a0a060c023136e03041858a9f013a03ac09f83e907d605242ec81912126470c1d54149936e0b4c03a413f80862bf42b1809d004626dc0ce862d223a115455f813f02be1b8c3808b2b0426091c54440c1804626dc0ce804315fa2b34847809d0ac61c94394876b0dca1d440a4813f02be03a40758a9f0bca357c12980750182432c2058379068e0ea2129c62d0d3a1a1c15a414980862bf484787250ed6008c4db8f7707b20f9c5768115081e19a44eb40c187b20f9c8868aec815702ac1aa40b788b602dc066805b0792010c15f84650292108421680750a7a02740a785630a3e03042cc87bb0f4e0d8c1ab872b114e423c3c48aca829f010c16282d9159d030628f814e816f0afc23283490182094c31686a106160c042d685a5114a123c1a18403190a294c7f380b7085e01f4322889a84a703041e9842f08420c2c216807d0a7a094c1d18cd506c10e8e15f845b08ca0d24060830b085e10b429e807d114a100c1f98c8511360a3c0308a5286c30c0405c81bf0cae424c3418b7905ca1c0c1d2863307562a5a060c2bf04b20d844af8ac5119210bc21089af159203041e38ac686c310bc1ac8937085e10b403a8695078e26cc051878a8693258c04b896315ae10bc4da806900fa0d241e38af706c22b2c21683b50a7a33f21b0c42f136a0d6616c842d00e90d264b18ad7085e26d457080c108422baa15fc16314660afc03a842f13220d241698358869301d4217899105b228aa15fc163085a28ca0b1c45b08d62404316816313220afc1a44359861628921a4c3cd00ea0d242f282d314490afe2d6855b132206a43168a3506c228b48dc83590d3a176404986190ab606a451a91b906b217e451382bf00b628aa1acc7810f420d621b0c49707ad058e2358023129a06b421881630ab60e8c51a91b90f021e841b043a38b5a058e22d890108d6008c4a6843100ea18b41d181e7144a0b34515824902c6288a1d1c46b145a11ac51a845b1202008c4a6843100ea18b45bb8ccb06910d86516835996ee166451a43498cba1a8c5e642f582de0bd2190ccc106c90bd667d85d11ae50a4e190849a84f30264149422386b20eac3de82790f81088641a82210446089c6dd429590d6053a068cfcf003e145c2c982f50d5a092425d88a7052a321414480ad04e20d2410780750c1210ec06884ae869333cc6808cf119d218241b042f59f9e093c2c382730a2e0a546428289015a0d2417a8ddb009e01141b9812f2075034640f8ff101a10bd6107801f0a2e164c30480750d4a21743438f4f114e12b43cb87950e6a1e3c17a87c91b850d2628b8cf319fe33a46808cf10c120d241ce8075036e33ec42e83a2887731d46f14073809a01ca1ddc4ed1f9e201a100c66f04010b7e26a82de848319dc24a4217846e090208cc54f023100be21d802e840f13141dd41918bb2081a043c087042d062e021818a8307060c0c8408b831e022a1c8c043072112be14a829700890e3e01f838e8957053439944a5838a46a224ac66f0e31121e34e871e83e704740f9408b8306022a131c26305550c9e243906080630c9c1528030891b09e41428e06890f16b422ec42f08b911ce0228277009d117601183d687ab082c89f85b68757)))) (q (q (q (ReplayFast.packedGroup 6 0xc0e28403086a21740718fcf019a10140798d1500b6093c11b891081e70ff41f88043003622d412a8e451e6e35cc1598f3281d70604123801d0046108c07e87b2817b147c29180748007100c001405d87ba467a00ec05b049e02f4216805d008615cc00e867e817b0334251842d22ce016c1e4802300862d7c3d98b5b0ac6144443c8fcf01e6036c1a28d3101d501760668231008602f433e82a7047e08ec02e864f080632141a6831f0f5a308c05fc3b3017e1c6a02ec42d019a162c021805d10ae00347e7823b054e016c01180f390822d6a02ec4a3019a0a9c02d83c90046010c02e840b10fa10b426e82eb0df62d6a02ec42d008603cc2b98d5f00b903ce011805b019a0a9c25183c916b6109c37d40eb828e006c1c08074811b29740758b3c80e73a2474c839b1b3500ae14082751c4d000e1fe800310b210140e28fcf255e0fc41c7802b02a203cc6b6820b1a4100ae95784f102ce07041cc80f31ac1000e7e781c500062164202800d09e20fc41fe92af00123cfc046802b1d363a7c0398da0811b35f47098e1100e70e640b38162805704bc142802b1b323a4c73f8653041e0dc4039402b850a04bc15981371d2e10dc21c8c6d1d15000e10483f10006101401583ed02e205aa015c3fd0006023401581c51e7102360e28f30805716cc27183fd000610140c287e703ae18ec379878f0b9a181c0158e43094a04bc632402b89e216a4959856c800700ac42c8405001a145c106808d07e20ff4001816d255d0236202800d07e21364046818503ae182437a86f30de21b643c786b719660b7c71a831b1bbd023602284d9041a0614046812f1e260dc427b40039e32000c022416d82da0acc71b837106a105b647983511e2105ae0b5839906fe37d20b5cf2d1c7e066479141639d1e3a1c1598e0c82bf0b2c15c8a5082bb245c10c82d307c5053e7a781f70d0d042e2348f5e81130224360405780ae079207ec435001a460a02ec3270f7615cc3e6834f00ba10b42178421088e1fb41b482e50a5e226a02ec57307ae017400e83cf0ae619fc2c7836480bb0f5c0cd8023079e02cc20383ed0d0615cc19c842304b61a74192885d00ba1fb4340832080bb042c07e867502d6134c02e8826829718241b88d0082471f7c2ec85af0b5a120c24340ff831e42b2070c7ef062d01de1eb85cf01c100ce0a385ad028e048c12480b7061a16bc17f81b50d4a00cc46585d3080e0ffc470915d17b100ce021807d063e03fc01982b7003e071c201840500ed048e17f81b50492048a07fc0ff0b35051e0a5814707ad052e0a7814b085e28d421689b9061218820a7c14704b1052e0ad814712ce0cec216807502962c143448573116a006c3d58dfb08e22bda0a5c14712ce0cec217847d20c2112c00d8cfa828f051c02d8ace828f0cb40a5842d028d052e8418afc828f053c03a40ff84d20e443a040b18aaa03fa055c09300a502a60f9912a81271ef41138a7a80a741840298ea1015e3ad43e98f3d040a008c01e8f7f00ae3c7c04991cf06da363c701409380a6309c75040538126014c41c40939e0e380c830812d027201140c2809301ea3cd405487d31e7a0db478f84130db60ee405540a981523c1a049c20b012502ae1ca8f2e80a7452402280551d6a015c78f80511c064184096866103fa061405882551ed6057402986d7015502c60c281fd008a074c0a38f0718f203d43778f351ec620fc14f82a1009e171c0648f9a81570fc479a40938fa63cf2029c4df1a5d007602d81630046016c26e815f084211f4806805b031a0f240de80230316010c1828b5f0c0219dc337851d0126066c2ad8023008619f42f5805302da02ac00e80b1048a03341548201178a052c43789dc803b257400e879f034e264a055c16d02f602ac587417b8cee19bc049819b008619f40588245083a0aa41008bc5029621bc0c9414b880a242a055cb1325262c42029c55b004605ec0298a5b171e2dfc109809d0459014e2be83230336156c011804301561a4428f814b019a0d5c2ca80530f36189c3828213247e0b8c3c48b9c82f715f491a908506fa1e6c0bd81a70e0a08cc10989968297279c5c1814b170102ae4fd8ba101562e7a0c6c0430d06072a0afc02302be10d20b6c02316b5058e2f2802309b9057e30180230f66008c185890682a30f44105820919f905360e48dfe827f11cc141848c81832f5c50e40bb885e030412481bf016e0a2417e830b06123f3c64280430d5e01f400f84bb121202ec7ce8f8111aa0eec2d682e107de21d406840c18182043602190c08183030423f80c105fe09242d785ad027e1f44086413f8b5a16bc088c01f06ea0436488810380360882060c043085e128c1e385af0b5a1da4060801f06ea244466a8103114e0c04185918f0965040e0218cd5114e28b456f846f0441030625183c70ed216b42d78043080a030466a80b5109e37846c28cfb1b360e0c44c40c18836345205dc6b10a4d02de0f08fbd05e2007a041c19f012e103200dc0b501060c3405a80830036008c0c5401b816a020c0b980b501060c3c05a81b10206020c12c869f049e116c05b8425003614541c48cc116c23d143b184b70c5607741e684ab03de40141a083350b5e02ea00dc0b50106116c0818b61200a116c1278231003607d412c810d018215da086c45b16c223b444384b717aa) (ReplayFast.packedGroup 6 0xee20188848053038c08e8025169600ec13180a9021a19f419f80871fce00a2054c02501c6406401d828d067e0a7c2d785ad0b260d340bc80bf106e02a45bd86f8807716b42d7802501c62d2c3379019067e0a7c086803b02f202fc41b80a9050e0d72054c5af0b5a0094071833f01fe221201dc2e71f0600661738018804b010c47880f70086009402a82370fae338a012c5af0b5a02bc2eb805501c6010c2c9834d0f5a16942d880791efe009401d81d102022cb438980a909fa20dc018828d06da0f543de8609069504062d680af0b5e1eb41a680e30492027c1b68837084a0f9202ec05d0ade16740fd40ff821a010c5ea83fd080a003425b83cf0b9e04040c380ff0cc2038a080c10d0086173c1e7810104d60cd2080c10d079e2f5425b840307fa00fc07b8043002a16b41de80e30cc2237402a806300ea006c66a829481ef10c4071c04300f903561428c548197032c066c01d130d032e233815b0c7610fc2b98811239903160d08f4c816b027c906402396b6008c12c809f8086027c06580cd016a019406282d704f22b62062c0cd176602d40218065013e032c2f787810d9a122205ac09f16b6491c08e8459018a033434d8043019603bc05a846b1a8103362178b5a818b28b416b8a68813f2d6c2178ac516b6491c071809f07ca0d0400f8fcf14fe345204fc04312fe2e540d6869b1732038c25087810d9a1df43a686e10efe1dac5c8924716b61cf456280cd0b0a027c52d810100ca09e204fc5ed035a025c23586fd018a083c04f817d02fe18341e28161081e0de406a82c7074d038e2128b5a819f16bc02e40cd971e010c4bf80a3035a047425091330f020194366845910e20312065c96105ae2622059c46f08850296052868506e63bba058c01b0132486a02bc48f082e015a046c4d9118501fe271837a80db22d4185829a803b02cc03f806d00b603dc058801d004605cc046869d09f2116c8108b18816701b42ec808d80fe01b402d80b1003a008c0b98ba7021e057203fc05b003a008c05989f7016201fc0468043174a03dc2ff85631b12007402d80b300862e942b1807f0bfe008c0588b3d01ee032c06780d91fb6304c6cf40b38046016c059804313f2158c05889cf00fe2664235809d0f461df437f92a1135d02ce02d8105016201fc5228043167e06a407b80e3003a03342b1846b013a02cc6ec8cff041e0dcc47f410580fe06a409b8105023e17e403681450caa15e484c414580da1a7402d80f70162176427c41378352016c0218137174601fc52f814508c21b843be849a826f03dc08f819100d9047e02d80b10046010c1fc81a923721df4370806d00b602c40118173211a0572082c05b00463d2403680f70322016c0588023008605cc15c815f087a3b045b640f781ee016c02184e70fba0a9c0cd859681ef066c05880e3019a008c021805b21260d9426e871108460e9431940b180da02c4036807f0046007418590a3003a008c021811f16be2d6c2b191b9017a41aa075c60900e902ce2b18b2680db010c03680b3003a008c50b805b174a0b540a3406d816601fc02d801d0046428c06680430ae6440c0758acd13ee17fc5ca806d19fd03ae34c8f4d1a5a1c9c33387a1020a498458087eb06a502ce02d80f700fe04dc222846d2042010c059814705862dc4874877d0dfe11b48108445004600748518043063a2d3c55180eb0422186c17d413780460074851804316a228ac52f85610f1a1e043d0926114b503de03f802300b604dc07b814f134e0b5453140f7808603dc5d5414f80fe016c09b8023003a428c02185c309421e043c387a10e56423c5cd831d24c104de51c810f15a504ce2a890e90efa1b8423691bd044a1c72082cbb511b60c4a07bcb510086043c53c40b3803a008c02189a3142e2d944fc407f8166008c0c5807f008622d2059c0b3020a06a4011818b00fe03da082c0b30046062c03f805b003a010c0a38acd1602069c00d835281ef016c00e8043028e48ec17c8667124102ce03f80b300fe016c01189cc8167007401189b6816304142ed885d0616357c05981050196033c18788b301621a742ed848f0be60c141288133053a1a748c980cf0196008c021859703361bac07b8487043a12dc0ef887f23e62f12099c30511660c2c6af85db003a008c02180e9028e165c45b819b0d2e420c2438a2b156e116c47741058d3a0c2c6af83fb0c5e184405980cf1abe0074021859706ca3f9c2458757067a48c2059c0b31abe02c4185801d11fe0fec3158043191e1b7c49480e3019a217c32240b3839a0c2c34e8d5f0bb6038c00e80cd004622cc099819b23260f3c1f280b3078a0c3c182854b10ee13cc3198105130248941f04133819e1a7421588b30d3a176c81a830f060a0af2058c42306161a742ed8023019e02c4459821f10ba17d418783050266053c1ba865b057a001c2158ff51fee038c06680430a5d04ce0678d5f003a033401180431a2a165c7f380f703361bac918842b02b20902058cd5f07f618bc06784230616007402181330b2e3f9c05886c5246104ce6af842307f618b4185804307ca20341ba8929061e1934011801d2146038c06680430c8a041409982f5041204dc45c8563013a1a6483841379d32366c1d08e7681e70a740b488e5112503ae011804320de2eac87e8ba281c70074075802307fa)) (q (ReplayFast.packedGroup 6 0x10e00e83d28067068c66a8099013a0b5c4a840138066092400985e5016d004e12480330026010c02481f320c101260198659010a16b4201811080870cc4124830d00661a7c0ba8001048500ce2d78033086200cc1858049037209242d6830101220d34021817900ea1824022c7bd01260f6a021c24900660c2c2d683010d3e0c340dc83b10002129c30981970e1500ce1858249006602ec02184350d3e09c43d7404384920c34198803306021a7c02187b702ea01f400f40338b5a092418080bb07fa121c21a87b7120d00be2d68896800b001405d8005085e1c4400e804512fe00141e38b8f014600bc562842f13e6019c06386c70ee201f401984471736159c04c85ad19fd00ce562897f00ce16b452d8097006635945cd40338d5616b42158305172622e48038b7e800b0014218809f0372092402885af0b4a1ab401f811d0b5a0004253802d185a123c48886010bfa00f456f8407080209b2002c045003a0014562897f172a013c4f9817300ce018a002c01d00fa16b42c980050b5e0c2402d824900ae00cc05b8910800b001400e806514ca254c0dd805c80cb001401e801d00ca26144a08133059e25f417e897080cb001401e87b914020b3c8238b470d8e0bf412487171712444458a403d803a258451687b915b1001601e8adf0616001444d403d803a01f401e89411336281c04a830b0b5e092405b8150807b0b3c03282db0d5a0c2c5dd85f90079019644d8b4d000b16bc41d80050b01018e5cd805d8d1a042a02dc309070a10d202bc5f9049216944714051823a0dd408d855c809f00740228a5b12fe2b144f980670dfa01144f98a5b172a2b14366878121d2461c5cd8b990b5e22cc1678b36808b0cb4027809f008a420c35280510b5e18642168c5c80a310b41658a00809f0cb4218809e808b0cb42fc809e807f04740008458807b16bc3c2402f835a06945ca842f13e500a600e8258804b00741eb4023805210b40118b97005e482a011c02900462ee40178a03085a0c2c01e8bb6804700bc5018029004610b45db8025172e0c2401ec2d31691009619680b4804700bc501802500462e5a017c42f005100960128029921e0332012ca670c76032c5d7847100b6261c21f85731022204c6fd402394ce069c3478f4d0e5200740788986802f038c09c813b015e00f402180f70e72309c7de8fcf0fae01e47bf850d096a12dc25c8051002e0bbc80c4017808623b42bb86470d5a16943a7848f089a23ea000c0f7004600942d780e3025a16b409d8139005e0d340008e9d002e092403783dc802f00040718029004616bc2d6812d004a04ec09c802f069a02a409a8535075a010c04f80390aa6011414e40018b5a16bc01180e3025a0094014813b027200bc08680430002005c140803f044e1f3c08b403f80861ed408b402f8b5a010c01e8c27170e0bbc7e7850d096e23b42988035007e00bc6e58ee7044a3aea01fced31c02089402940359c36361c1128e48805f03543ba4029804a038c80c82ef0051008e011802501c604342d68043005e00d402980ab007a3ef41778f7f2032013c028857706120c2c17e803f040a0a845138aaf156a04cc553403f8f623a9a01ac0f70c1200942d7806300e900be01780e3027204ec07b80230b5e16b402180350cc2143411c8087007a01bc0b4805c806b03dc011818311da092425b84c7184e00a40648552805f038c09c813b01ee008c021803f005e3f3c014850d0116060c48582490aa500be7e785af01c604e407b8023004a16b42c98b7b02f202fc0e88501015618242ce82850a5200043ca878f19660fc4677402381ee010c03c87d70e72172401285af01c604342d680350002008c0bc8403005e093c356830906160bf440a803b181e4a4402b8fed0cc2191c46c844f22e900be0218249005e15da011c0350002010c3eb8739005216bc87680a70b0e09240118039008b16c439c840300ae0264451403580861f5c39c802901c6154c12481b9006a024410d830104ad00d639c8029004a16bc08685ad008601940bc892b00ea09e415d402f8b5a027c01d83c10581000613980e3021a16b40e181d30052000401a84d90416011414c81d1026a04ec2018535075a00bc1a187790dee04ec09a875700fe029e633824e80ff01d4108804300ca092411c8023007227f4330851b210631240d688ed05da218c55b82b10a82188c3764045806a082c00081d3005216b4021807f008a074414e80f302d218242c3807900ea1a9429c407f8212038a01ac0010b5e038c2d68109002f361c1138e488003074c0148273004a16bc071812d0b5a03a401a82270f9e00041a6807f051a3b9c0698403002d01fe14e80f3011608e433040018b6e1bd436c803504e6038c096809d000100d60e9802904e600942d780e3025a16b43da80351b5a02fc03f84031b4a03d41f98da880ff03a40e982731b62039c304807f1b5100d62d685af03a6213c01287b5006a00a40718593018a14042a180a7051a380c0548092814f09cc07481d3053a100c05340c58b5a16bc0e9884f004a1ed463c86f50db200d4014827301c604b41a680a90e6e372a054c08b05ce021c33040a798f21bc435b86f30e2a1bd436c86ef0e1a3d8c09685930a0214a430580a71b8603d41f98dc6814f00d406980ed054207a40f6825d05ba029c0ff87210189) (ReplayFast.packedGroup 6 0xe12021c403119603f201bcd79003e10d42018816803316bc012800380320bf400180bb006e044402140378032055c17e830b000635e41d28fe7228e128c00687ca8033000c05d8037032a0064155402d87fa012a00cc1bf0d5e0d9400c802c806f000c07d9061037e02ec357800f06ca10b429e802d00320ab4155805f0946010c7b9811100c20bfc18083f1228e0fbc0748036805b3304021400381761abc016800300a20ba48ab823f06c901460df80bb00060a8c5e2823d06c9000e01683750176003c03280511f9e100c35e800300d9019605d802d06ea003c186914700ca019c7e7840300db0f7c0af4067801e108401680bb06ca0194186842f047e0f941ba81bf0d5e10b423f85b901ea019c867808880cf451c83086391135019605d848080a302ec240805101760d9411f802d08420f941ba800f00ce01943b288a702a22a5a033c0bb08420f94016800f1f7a433c25384a307be076c00590cf093200da032c3e500ce04fc089802b10221964217806480cf229c00b849111450146016842107ca02ec007811701da03a4028806705a2047a033c43320c2096c1f74051810a3dd409f402d88420f9405d800f06160c240ab914703e200b408e82a320c2014403380e907de14f45f589290209019e05d842d006f41848a3853d07de20446c48dff19fe04bc0ae402d82ae08f4184830b228e0bf4139842107ca0dd405d81bf001e0a7c5e2802d054a17e429e80430e7e03940288067028e01d403680ed0d2236246ec8df71bfe37348d280370312080c01080d70c3a029a033c0bb0a7a451c0338077004620446fb8dff1b9a062429080d71776314c04540778eca229a033c0bb0a7a03a43b283ee80a3100c485402d82ae08f40df8bc5047e10841f280bb0d5e04647b98042801f003c30181291f0235e406e80510d5e06fc016828b02aa051417487b680a3003c0948603005a01da007c0870b5a02ec1e78249075e003c21a81b900ce01446168405027216bc2b2400f810e17e4203800e810f0094616842d010d019683082e100ca040a043c025085e100402183af0a7a1014830808706160bf48a387cb077e3f9c2b24087804a10bc20083f50a7a101404383e506ea4184319889a810f1abc0df804306ca330403080191ee6081c8c582aa80cf0f940dc8b4b203209042e082f6805f108c07e906105fa35e41248713049600ba032c20f05e9012e1ee814d00960e64795405d8df60efc3e54033805200cc032805d166d01960638033139e2cdc1e38b39066e108459d4033885e2cdc063803300d62a52019cb3d006603c406384a10f021b340618099018d017659e80c7139e01a4032817300ba2d0a019c0c70d261a341148033168501960638a4501fe11ac0b54033806610b402740338862019421680330bb200942d7883b09f5019601480650b5e1764139812d011d01962168066806700cc21889f6806700cc09d84310322034c4fa40338246019c0198a5d08620b2c4d040338246038c09180330d3a04ec2ec806704e613e422d902114b6019424d87810d9a030c0358a2a80cf048c0278067010e29148418a4a810f1a7409d85d9024613e422d8033010e03e42d78093107610c43f14093893640843c080c70d9a02547d48d28810f021c8108b41018d021e0628b3d0d3203ba033c04f00ce0c040918b2f0242291c5a3814124a9019e02780130602048c09d8067149603145988a9f16ba067c04a814100d6148c7f480c30d961b243a186e106ee0e740b240678246019c049808711620322033c123035a019c5218a25149a01ac8dc85230f02322c36687a10cce030c93082250561019e0d680d3012a019c3c086cd018610c409940678bb21a748dc849b16b2116c7c7404f86ce10c40b68587021e22cc18581230276064415a908302e202bc02782c300cd05c6841817101a62db456582c313e905c65158a5105862662069c09501a505b6185802882d7025c149415d88ae121208dc20b02b9044e089811a82d3005c1dd402d8cda00b20b3c5ad0a8d058e33e820082c316b48f4405380a635ea089c5ad0225057e29e847a824f1a94093415d89aa150a0acc27f04f900b633c802c82af02ec1b2414f815201ac4de411b8b5a0e1a069c14308c234a2019c0d3035e00cc08d41458666051207bc0f70451051611f8030807b00f456f413b8b5a009209bc26f1ae104d672c82251b21016e2af86711f822062019c1ab00b5007600e8032826700742244077803a01da091c01d0245048600e891e823f00740d1411b803a098200ac01503c5045e00e839682230074090410f802a0ca2086c01d0605042e00a825e821300746254105802a223a080c01d02ad03fe00e81ce81ef007419540f5803a1d62079c01d123503c600e892681db007466a40e9803a21d201cc01d0071039e00e88ac81c700746ba40d5803a0eda069c01d065d033600e9220819700744a340c9803a25b2063c01d12dd031600e8972816f007449c40b5803a2562057c01d12bd02ae00e893c815300744a540a7803a2582051c01d1281024e00e89748123007449b408b803a2622043c01d129d01fe00e894480fb00744a44079803a263a033c01d12f1019600e895080c7007449a405b803a255202bc01d1319013e00e893e809300744a14015803a0052015c02b08bd005e830801708b9))) (q (q (ReplayFast.packedGroup 6 0x11fc6fd402f803e01c401a8563005e006c04c8029085a451c4d28cd1006637ec34587ab08e2285201ac5630c0e006c04c8071006a04ec4db8521011500d600d802f013200a48a384a31bf610841e5851f1bfe07143e98dd914a605bc1b783bf1bc900be00980390ac6006c04c802f006a00a44de88190f4a1b3c061814f00e500d60388035005f00e42b1801b013201c4017803d136e20643ce86ff25420c2400a403d8c76451c0da860708ea0bfc18480150b96469c2208e03002a3f5c203802a805f00e42b1801b013200bc4da88190f4a1b3c061806b13fd00be01c8071005e016c4db402f88c618ec8a380390c0e158c036802e8073004c01c80750ac6006c04c8309002a4a8437f879d00da166201cc0710026158c00d8099085a0c244db801503aa08bc37f879d24c2280201ac30d143500ce51080291431006e01f801b00c600cc0248143007200d403f80f3093e1df4370809d1f2500e601980490036018c230846700fe00a40544035805202a403b803f0d16006c03180330092119c87387c30f4210b403e8819012100ce019802900ee02a400d8063228e02740594033806602a423b807f0276006c031803f013a158c2358dfa8067006c031807f088a00fa00dc01f0036005401480a9085a01f42e58033007e028c28f8c62806700a4054861f01560bfc00d842d019900be8b3847f1e6d006e1848012802b007c217801b006a021c00d801f034a0004034807b006610b4114808d0d1200a4210802f022a005401e82ff00be00e404c861f01861b2c36486dd0ed61bfc3cc8131221a08bc321863f05b6066200ac01f002a00a48a38087011a11bc04b805f1bf50056043801b003e0694000806908b611fc238803d002a025c0a1905a8037007c0149147011a10b41148061085e11c42af801b0a42459c83081331aed006e00f842d0052451c046855f009e459c00d8f3680c3019400f807b006602840304065803e00a48a3808d085a08a42909167010201945a284631e6e11fc07b4081810e007c216916704521484014914700d60204830805f1aed023600f8029085a08a421789d905b62a92045d1671bfd018600f802900c1021e0438089885a007a043c01f016a10bc18a80b6810310bc00f407b865a004a011c525004500a6217842d00260c2c0018906804b009404a802880f30a040e840778152158401f407380e22ed4039842f140d01ce56f82db177601c42168bb480e3125c00f4023817a01c2000c001004501c6000814680df0004060406d80020572033c00118190196000821480c30004086405f80021f6a02bc001020d014e000810080a3000445a404f80022aca025c001102100fe00080ca807b0004526403980022cca01bc001143900d600089d4805f00045a9402d8002268a014c00100ad009e0008a12804b000453b401f8002009200ec001143d00560008b5880270004014401180020d92002ca7500f1000600885ad002a033c00885ad002a1f2c000801f0026083c20f850f000a0dc41b9805307fe0f940fd842301d500560e280110b5a00b47e78013002216b4107801b002a0ff403940158026083c00d85ad08063f3c5bd8001080a3cfc0068593030a1de437886b7002a211401b4015838a003420180011f9e101479f8013041e16b45bd801b030a089c0008011002a140427f8da70876378403a841f0d4a3dcc13840158ef21bc435b859302360234295814b1bcd004e00080110b5a164c0db81c523563f3c00985df0036100c2028f3f002a046c0174015802216b400081b7001a07141fe8136802716b40258d2680230004009805f0b5a004412782310b5e0d3400e860706f2164c18f8043122212b43c887970d6a3d8c36181eb017e020441b804d1946207c0e88405004e01c400d80b1013208841158050802300743528fcf0002007c008839f10da3dd486782c880233f3c00e801f073e005401a800900222e1c0934035802600747e7801f073e005412785ad0102017c44b86a5006a2e1c0ef8265206a12dc742838d07160f1c7fb8459009e038201ac01d1f9e007c1cf8015000e321409340158a161c3c276800900290076009805f000201840b4800100be004c01e80611f9e007c0408289052e30b413985ad112e00740ad803500720264068403981aa00fc01c40358b5a225c056803500ca026c0338ed3044a3cf2033c7770d7e04bc6a2406599fa04bc188401d85120a5c6168fcf0b5a00740688dd71b0e38040ac8dca80c316b42d78043013d00f6009805f09ba16b4000809f085e16bc1e7804307720492009c5af0026017c2d680bb00c20004021891115be00f456c8d4b0a0501861248fcf0002000c402405f80be036c0008fe70a2a18dc1e3928917ee01bc12480610d4a0fec343882510f6345404c843101cd01860a9849d0039017e06d806f17ee000411883af0b5e2094650801f00360ff46f08383083236aa029c5ad05e501462518acc809733ac1cd8d1e80870a3c0068840806f0ff478b402f9a0244e4029401996f6011418f88370c123e5a007cd25044e33f2001c003004a003c00c81b9023a000409e401980061ab400c8005049204ec83080370e26010c01785f90c32418445388790bc217740ee8744805f000c00c86ad0086092483080370e2600141e78585002610d48e8807b0c06029424785f1005e) (ReplayFast.packedGroup 5 0x1d9400f40078006007c014800706ea00840228085069a0034005820b0096367a005c00d0006001c1ba8021008a007c014804b1b3e101c01083750006002c3d6800d0c4a0742005c00d0042000c0038375008a0214427801f0052218418f800b106e013402584091b3e0fdc6c4400b803e000c1ba8021008a218420483e5082a002a006c00306ea00840228085001a2184021400d80060dd40108045010a007c1479061007610a41f240078006001c0108375080e0112005c4290035001e0068007001616f400f8029085a10842179061003213bc5f084a902c2059c43486048033000c00c400d800e000c00f80290019002e00f8029001500368a3804500172cd417382172165001e00f8029228e001c0018375001609dc0e840078006001c00680148033105400d400d80260c2400f842d166a0214001802101da047c1a6852500a5000e00f8029228e007c7e7800309e9002e03c81350055002648880eb0699001e14e813f0029000e00980070012004411e823f104a000c2038085190a004c010891100860d341998331082a006c25390050dd21924217805680070ccc64280550806000c7bf90610cb6011c33b811880130024009842d0212001c2ec8011047e008441283430c1e0ffc08c8331044205242f886371a7d00264688007801a004411e823f00263f3c00c800703b6077c25a84b7066230b4199830b05fa002420590f7178a04ac154835e801303941268bc5055204aa003c019001a004c199833100160024008823d047e3f3c0108825000e07740a284b7071a233c3098318800f01040058009000e0c2c17e828903b20074103810b0552235c5e2401d83f216fc32d4019801a004c0da8c2d061207740ed84b700123d141c6847902ed00360098825003200340108333066201141a68609002208fc11e80d9003a09cc184830b005a232c81a8026805b008408f806700ea082c6cf402780420d347a78ffd106e210418f891109fe03b402887f51b3d006600688250042142c009801100b20cc4199823f01b2006400ec0150062088a00cc011047e004c198850b06120bf48b3800307f604ac22782bc801b2094010804503a20a1400a829d001a142c009801100b20cc419982fd047e037c29c8163023219ca006c825004201140e88285002a0034486906100aa002c133801300064712006c021104a0d3402281d1050a3cfc4888415003a003400c4021827600a48a3401d9e7e209413d8045008600843d6401b803e006c01780990052451c00e8567085a00dc3448033005a11bc3d58dfb08e2009a019c02f085a00dc014801d0ace006c04c8013007a009c2318029228e)) (q (ReplayFast.packedGroup 3 0x14000800d0c0e459c0058009000e04bc217801a8007007c7e780050002181c8b384a3002e0084210805c80030004007804a8003000400286070026459c0108003002a2aac44d80fb0172248a000c0050c0e004c8b3802100060054185801300e6029c00082fd06122ae40418a2c802b1f3c00b8d30801f00a400f400d8c0e008a004c0210da1001604480050025001e010800f1aed001600f8005061a01d48b3842f0612418400a8007059e01ba002c07522ce007c014800500ce001a002c07522ce008400180170f9e1ed401285610009001e0108d310007007c014914706ea000c0058007003e10b48b380088017) (ReplayFast.packedGroup 0 0x11000a0004006860722ce000c0108401080a0b82001c003003e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27913 : (runProg 6 (evenMask 217) (s27913,get4 s27913 0) p27913).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H2_R1_H1_R1_H4_R1_H4_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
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
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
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
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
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
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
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
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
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
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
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
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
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
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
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
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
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
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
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
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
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
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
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
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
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
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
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
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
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
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3898 := (m.poolC true [11] [16, 32] 0 1 (by decide))
  have Z3934 := (m.poolC true [35] [16, 32] 0 1 (by decide))
  have Z3942 := (m.poolC true [38] [16, 32] 0 1 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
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
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6039 := (m.poolC false [5, 18] [46] 0 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6111 := (m.poolC false [9, 20] [46] 0 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6339 := (m.poolC false [20, 51] [46] 0 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 24, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [20, 24, 45] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 45] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h22 h28 h38 h70 h84 h86 h88 h94 h100 h102 h104 h106 h108
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u24 := (R u88 Z1182 88)
  have u92 := (R u28 Z1394 28)
  have u30 := (R u94 Z1500 94)
  have u40 := (R u104 Z2030 104)
  have u42 := (R u106 Z2136 106)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s27913 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z4048,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z974,(R Z5017 u100 100),Z974,Z974⟩,⟨(R u108 (R u106 Z2175 106) 108),(R Z6064 u70 70),(R u108 (R u106 Z2175 106) 108),(R u108 (R u106 Z2175 106) 108)⟩,⟨(R u127 Z3062 127),(R Z7035 u70 70),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u1 Z200 1),(R Z4252 u84 84),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u28 Z1302 28),(R Z5210 u84 84),(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨Z2390,Z6436,Z2390,Z2390⟩,⟨(R u127 Z3259 127),Z7262,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨Z497,(R Z4580 u100 100),Z497,Z497⟩,⟨(R u94 Z1530 94),(R Z5309 u84 84),(R u94 Z1530 94),(R u94 Z1530 94)⟩,⟨(R u49 Z2598 49),(R Z6730 u70 70),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3531,Z7764,Z3531,Z3531⟩⟩,⟨⟨(R u15 Z741 15),Z4855,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1897,Z5655,Z1897,Z1897⟩,⟨(R u127 Z2834 127),(R Z6891 u70 70),(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3761⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4106,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u22 Z1082 22),Z5056,(R u22 Z1082 22),(R u22 Z1082 22)⟩,⟨(R u108 (R u106 Z2269 106) 108),Z6111,(R u108 (R u106 Z2269 106) 108),(R u108 (R u106 Z2269 106) 108)⟩,⟨(R u63 Z3136 63),Z7097,(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨(R u15 Z308 15),Z4362,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R u28 Z1343 28),(R Z5232 u84 84),(R u28 Z1343 28),(R u28 Z1343 28)⟩,⟨(R (R Z2479 u40 40) u44 44),Z6564,(R (R Z2479 u40 40) u44 44),(R (R Z2479 u40 40) u44 44)⟩,⟨(R u127 Z3293 127),Z7292,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R u79 Z550 79),Z4704,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5507,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2665,Z6758,Z2665,Z2665⟩,⟨Z3614,Z7804,Z3614,Z3614⟩⟩,⟨⟨(R u15 Z761 15),Z4917,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u38 Z1943 38),Z5741,(R u38 Z1943 38),(R u38 Z1943 38)⟩,⟨(R u104 Z2888 104),(R Z6916 u70 70),(R u104 Z2888 104),(R u104 Z2888 104)⟩,Z3829⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4152 u100 100),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1167,Z5101,Z1167,Z1167⟩,⟨Z2326,Z6203,Z2326,Z2326⟩,⟨(R Z3200 u30 30),Z7150,(R Z3200 u30 30),(R Z3200 u30 30)⟩⟩,⟨⟨(R Z375 u40 40),Z4428,(R Z375 u40 40),(R Z375 u40 40)⟩,⟨(R u28 Z1401 28),(R Z5255 u84 84),(R u28 Z1401 28),(R u28 Z1401 28)⟩,⟨(R u113 Z2531 113),Z6624,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3352,Z7444,Z3352,Z3352⟩⟩,⟨⟨(R u15 Z621 15),(R Z4741 u100 100),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5540,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2700,Z6808,Z2700,Z2700⟩,Z3652⟩,⟨⟨Z810,Z4958,Z810,Z810⟩,⟨(R u104 Z2010 104),Z5859,(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨(R u113 Z2953 113),(R Z6945 u70 70),(R u113 Z2953 113),(R u113 Z2953 113)⟩,Z3875⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4210 u84 84),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1260,Z5146,Z1260,Z1260⟩,⟨Z2352,Z6280,Z2352,Z2352⟩,⟨(R u63 Z3233 63),Z7198,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u65 Z447 65),Z4508,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R Z1468 u30 30),(R Z5287 u84 84),(R Z1468 u30 30),(R Z1468 u30 30)⟩,⟨(R u49 Z2549 49),Z6707,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3452,Z7596,Z3452,Z3452⟩⟩,⟨⟨Z693,(R (R Z4774 u84 84) u100 100),Z693,Z693⟩,⟨Z1791,Z5584,Z1791,Z1791⟩,⟨(R u22 Z2768 22),Z6857,(R u22 Z2768 22),(R u22 Z2768 22)⟩,Z3699⟩,⟨⟨(R Z914 u84 84),Z4988,(R Z914 u84 84),(R Z914 u84 84)⟩,⟨(R Z2105 u42 42),Z5998,(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨(R u106 Z3007 106),(R Z7005 u70 70),(R u106 Z3007 106),(R u106 Z3007 106)⟩,Z3990⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4062,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u28 Z984 28),Z5033,(R u28 Z984 28),(R u28 Z984 28)⟩,⟨(R u106 Z2182 106),(R Z6079 u70 70),(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R u28 Z3086 28),Z7043,(R u28 Z3086 28),(R u28 Z3086 28)⟩⟩,⟨⟨(R u65 Z233 65),Z4320,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u94 Z1319 94),(R Z5218 u84 84),(R u94 Z1319 94),(R u94 Z1319 94)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6535,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u63 Z3265 63),Z7268,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u106 Z501 106),Z4632,(R u106 Z501 106),(R u106 Z501 106)⟩,⟨(R u94 Z1538 94),Z5418,(R u94 Z1538 94),(R u94 Z1538 94)⟩,⟨(R u113 Z2623 113),Z6738,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3542,Z7770,Z3542,Z3542⟩⟩,⟨⟨(R u79 Z745 79),(R Z4866 u100 100),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R Z1919 u102 102),(R Z5668 u100 100),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u127 Z2846 127),(R Z6899 u70 70),(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3765⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4120,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R (R u22 Z1097 22) u24 24) u30 30),(R Z5061 u84 84),(R (R (R u22 Z1097 22) u24 24) u30 30),(R (R (R u22 Z1097 22) u24 24) u30 30)⟩,⟨(R u108 Z2275 108),Z6139,(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨(R u127 Z3151 127),Z7128,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u15 Z318 15),Z4370,(R u15 Z318 15),(R u15 Z318 15)⟩,⟨Z1387,(R Z5236 u84 84),Z1387,Z1387⟩,⟨(R u108 (R u104 Z2497 104) 108),Z6579,(R u108 (R u104 Z2497 104) 108),(R u108 (R u104 Z2497 104) 108)⟩,⟨(R u127 Z3297 127),Z7322,(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨(R u79 Z557 79),Z4716,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5517,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z2669,Z6763,Z2669,Z2669⟩,⟨Z3618,Z7813,Z3618,Z3618⟩⟩,⟨⟨(R u15 Z765 15),(R Z4922 u84 84),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R (R u38 Z1947 38) u40 40),Z5750,(R (R u38 Z1947 38) u40 40),(R (R u38 Z1947 38) u40 40)⟩,⟨(R u88 Z2898 88),(R Z6926 u70 70),(R u88 Z2898 88),(R u88 Z2898 88)⟩,Z3842⟩⟩,⟨⟨⟨Z88,Z4176,Z88,Z88⟩,⟨(R u88 Z1217 88),Z5109,(R u88 Z1217 88),(R u88 Z1217 88)⟩,⟨Z2338,Z6220,Z2338,Z2338⟩,⟨(R u94 Z3210 94),Z7170,(R u94 Z3210 94),(R u94 Z3210 94)⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),Z4450,(R (R Z379 u24 24) u40 40),(R (R Z379 u24 24) u40 40)⟩,⟨(R u28 Z1405 28),(R Z5262 u84 84),(R u28 Z1405 28),(R u28 Z1405 28)⟩,⟨(R u113 Z2535 113),Z6667,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3393,Z7459,Z3393,Z3393⟩⟩,⟨⟨(R u79 Z646 79),Z4749,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u38 Z1724 38),(R Z5548 u100 100),(R u38 Z1724 38),(R u38 Z1724 38)⟩,⟨(R u113 Z2731 113),Z6817,(R u113 Z2731 113),(R u113 Z2731 113)⟩,Z3666⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z4964,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u104 Z2065 104),Z5867,(R u104 Z2065 104),(R u104 Z2065 104)⟩,⟨Z2965,(R Z6967 u70 70),Z2965,Z2965⟩,Z3880⟩⟩,⟨⟨⟨Z159,(R (R Z4216 u84 84) u100 100),Z159,Z159⟩,⟨Z1282,(R Z5155 u100 100),Z1282,Z1282⟩,⟨(R u38 Z2362 38),Z6290,(R u38 Z2362 38),(R u38 Z2362 38)⟩,⟨(R u63 Z3241 63),Z7218,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z459,Z4532,Z459,Z459⟩,⟨(R u94 Z1479 94),(R Z5291 u84 84),(R u94 Z1479 94),(R u94 Z1479 94)⟩,⟨(R u113 Z2569 113),(R Z6713 u70 70),(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3460,Z7631,Z3460,Z3460⟩⟩,⟨⟨(R Z697 u30 30),(R Z4782 u84 84),(R Z697 u30 30),(R Z697 u30 30)⟩,⟨(R Z1815 u100 100),Z5594,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨Z2781,Z6862,Z2781,Z2781⟩,Z3716⟩,⟨⟨Z939,(R Z4992 u100 100),Z939,Z939⟩,⟨(R u106 Z2115 106),Z6015,(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨Z3013,(R Z7010 u70 70),Z3013,Z3013⟩,Z4000⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4076,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1023,Z5045,Z1023,Z1023⟩,⟨(R Z2214 u44 44),(R Z6091 u70 70),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u108 Z3105 108),Z7049,(R u108 Z3105 108),(R u108 Z3105 108)⟩⟩,⟨⟨(R Z244 u70 70),Z4328,(R Z244 u70 70),(R Z244 u70 70)⟩,⟨Z1323,(R Z5222 u84 84),Z1323,Z1323⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6547,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u63 Z3269 63),Z7279,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨Z512,Z4648,Z512,Z512⟩,⟨(R u94 (R Z1547 u86 86) 94),Z5458,(R u94 (R Z1547 u86 86) 94),(R u94 (R Z1547 u86 86) 94)⟩,⟨(R u113 Z2634 113),Z6746,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3560,Z7783,Z3560,Z3560⟩⟩,⟨⟨(R u79 Z749 79),(R Z4904 u84 84),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u38 Z1929 38),(R Z5711 u100 100),(R u38 Z1929 38),(R u38 Z1929 38)⟩,⟨Z2855,(R Z6904 u70 70),Z2855,Z2855⟩,Z3793⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4132,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1129,(R Z5068 u84 84),Z1129,Z1129⟩,⟨(R u108 (R u106 Z2284 106) 108),Z6164,(R u108 (R u106 Z2284 106) 108),(R u108 (R u106 Z2284 106) 108)⟩,⟨(R u127 Z3162 127),Z7136,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u79 Z334 79),(R Z4384 u100 100),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R Z1392 u92 92),(R Z5244 u84 84),(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨(R u49 Z2515 49),Z6595,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3316,Z7393,Z3316,Z3316⟩⟩,⟨⟨(R Z587 u44 44),Z4728,(R Z587 u44 44),(R Z587 u44 44)⟩,⟨(R u94 (R u88 Z1646 88) 94),Z5528,(R u94 (R u88 Z1646 88) 94),(R u94 (R u88 Z1646 88) 94)⟩,⟨Z2673,Z6777,Z2673,Z2673⟩,⟨Z3633,Z7837,Z3633,Z3633⟩⟩,⟨⟨(R u79 Z785 79),(R (R Z4927 u84 84) u100 100),(R u79 Z785 79),(R u79 Z785 79)⟩,⟨(R Z1998 u40 40),(R Z5783 u100 100),(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨(R u104 (R u88 Z2905 88) 104),(R Z6931 u70 70),(R u104 (R u88 Z2905 88) 104),(R u104 (R u88 Z2905 88) 104)⟩,Z3860⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4194 u84 84),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u88 (R (R Z1230 u84 84) u86 86) 88),Z5116,(R u88 (R (R Z1230 u84 84) u86 86) 88),(R u88 (R (R Z1230 u84 84) u86 86) 88)⟩,⟨Z2342,Z6227,Z2342,Z2342⟩,⟨(R u94 Z3216 94),Z7178,(R u94 Z3216 94),(R u94 Z3216 94)⟩⟩,⟨⟨Z406,Z4460,Z406,Z406⟩,⟨(R u28 Z1409 28),(R Z5266 u84 84),(R u28 Z1409 28),(R u28 Z1409 28)⟩,⟨Z2541,Z6692,Z2541,Z2541⟩,⟨Z3399,Z7486,Z3399,Z3399⟩⟩,⟨⟨(R u79 Z657 79),Z4757,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1765,Z5564,Z1765,Z1765⟩,⟨(R u113 Z2739 113),Z6846,(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3677⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R Z4969 u100 100),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u104 (R (R Z2078 u100 100) u102 102) 104),(R Z5955 u70 70),(R u104 (R (R Z2078 u100 100) u102 102) 104),(R u104 (R (R Z2078 u100 100) u102 102) 104)⟩,⟨Z2992,(R Z6992 u70 70),Z2992,Z2992⟩,Z3898⟩⟩,⟨⟨⟨Z164,(R Z4236 u84 84),Z164,Z164⟩,⟨Z1287,Z5186,Z1287,Z1287⟩,⟨(R u106 Z2375 106),Z6312,(R u106 Z2375 106),(R u106 Z2375 106)⟩,⟨(R u127 Z3250 127),Z7226,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R Z483 u42 42),Z4542,(R Z483 u42 42),(R Z483 u42 42)⟩,⟨(R u94 Z1483 94),(R Z5301 u84 84),(R u94 Z1483 94),(R u94 Z1483 94)⟩,⟨(R u113 Z2573 113),(R Z6718 u70 70),(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3489,Z7739,Z3489,Z3489⟩⟩,⟨⟨(R u94 Z709 94),(R Z4816 u100 100),(R u94 Z709 94),(R u94 Z709 94)⟩,⟨Z1828,Z5605,Z1828,Z1828⟩,⟨(R (R Z2802 u86 86) u102 102),Z6878,(R (R Z2802 u86 86) u102 102),(R (R Z2802 u86 86) u102 102)⟩,Z3733⟩,⟨⟨Z961,Z5001,Z961,Z961⟩,⟨(R u108 (R u106 Z2164 106) 108),Z6027,(R u108 (R u106 Z2164 106) 108),(R u108 (R u106 Z2164 106) 108)⟩,⟨(R u63 Z3037 63),(R Z7015 u70 70),(R u63 Z3037 63),(R u63 Z3037 63)⟩,Z4008⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4092,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1071 u86 86),Z5052,(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨(R u108 Z2224 108),(R Z6098 u70 70),(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨(R Z3119 u92 92),Z7069,(R Z3119 u92 92),(R Z3119 u92 92)⟩⟩,⟨⟨(R u38 (R u22 Z263 22) 38),Z4352,(R u38 (R u22 Z263 22) 38),(R u38 (R u22 Z263 22) 38)⟩,⟨(R u94 Z1333 94),(R Z5227 u84 84),(R u94 Z1333 94),(R u94 Z1333 94)⟩,⟨(R (R Z2475 u40 40) u44 44),Z6559,(R (R Z2475 u40 40) u44 44),(R (R Z2475 u40 40) u44 44)⟩,⟨(R u63 Z3273 63),Z7288,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u79 Z539 79),Z4688,(R u79 Z539 79),(R u79 Z539 79)⟩,⟨(R u94 (R Z1551 u86 86) 94),(R Z5471 u100 100),(R u94 (R Z1551 u86 86) 94),(R u94 (R Z1551 u86 86) 94)⟩,⟨Z2652,Z6751,Z2652,Z2652⟩,⟨Z3591,Z7793,Z3591,Z3591⟩⟩,⟨⟨(R u79 Z753 79),Z4910,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u38 Z1933 38),(R Z5715 u100 100),(R u38 Z1933 38),(R u38 Z1933 38)⟩,⟨(R (R Z2882 u24 24) u40 40),(R Z6911 u70 70),(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩,Z3823⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4140,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u88 Z1158 88),(R Z5072 u84 84),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨Z2300,Z6194,Z2300,Z2300⟩,⟨Z3175,Z7142,Z3175,Z3175⟩⟩,⟨⟨(R u79 Z346 79),Z4408,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R u28 Z1397 28),(R (R Z5248 u84 84) u100 100),(R u28 Z1397 28),(R u28 Z1397 28)⟩,⟨(R u113 Z2527 113),Z6615,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3323,Z7419,Z3323,Z3323⟩⟩,⟨⟨(R u108 Z606 108),Z4737,(R u108 Z606 108),(R u108 Z606 108)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5534,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R (R Z2696 u84 84) u100 100),Z6789,(R (R Z2696 u84 84) u100 100),(R (R Z2696 u84 84) u100 100)⟩,⟨Z3642,Z7850,Z3642,Z3642⟩⟩,⟨⟨(R u79 Z790 79),(R Z4934 u84 84),(R u79 Z790 79),(R u79 Z790 79)⟩,⟨(R u104 Z2004 104),(R Z5787 u100 100),(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R u113 Z2940 113),(R Z6938 u70 70),(R u113 Z2940 113),(R u113 Z2940 113)⟩,Z3866⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4202 u84 84),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u88 (R (R Z1234 u84 84) u86 86) 88),Z5136,(R u88 (R (R Z1234 u84 84) u86 86) 88),(R u88 (R (R Z1234 u84 84) u86 86) 88)⟩,⟨Z2347,Z6234,Z2347,Z2347⟩,⟨(R u94 Z3222 94),Z7189,(R u94 Z3222 94),(R u94 Z3222 94)⟩⟩,⟨⟨(R u65 Z434 65),Z4472,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u28 Z1413 28),(R (R Z5273 u84 84) u100 100),(R u28 Z1413 28),(R u28 Z1413 28)⟩,⟨(R u49 Z2545 49),Z6700,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3418,Z7589,Z3418,Z3418⟩⟩,⟨⟨Z669,(R Z4770 u84 84),Z669,Z669⟩,⟨Z1782,Z5578,Z1782,Z1782⟩,⟨Z2750,Z6852,Z2750,Z2750⟩,Z3684⟩,⟨⟨Z910,Z4978,Z910,Z910⟩,⟨Z2083,Z5990,Z2083,Z2083⟩,⟨(R u106 Z3003 106),(R Z6999 u70 70),(R u106 Z3003 106),(R u106 Z3003 106)⟩,Z3976⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),(R Z4244 u84 84),(R (R Z190 u84 84) u100 100),(R (R Z190 u84 84) u100 100)⟩,⟨(R u28 Z1292 28),Z5191,(R u28 Z1292 28),(R u28 Z1292 28)⟩,⟨(R u106 Z2381 106),Z6344,(R u106 Z2381 106),(R u106 Z2381 106)⟩,⟨(R u127 Z3254 127),Z7254,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z488,(R Z4560 u100 100),Z488,Z488⟩,⟨Z1493,(R Z5305 u84 84),Z1493,Z1493⟩,⟨(R u113 Z2577 113),(R Z6725 u70 70),(R u113 Z2577 113),(R u113 Z2577 113)⟩,⟨Z3498,Z7745,Z3498,Z3498⟩⟩,⟨⟨(R u15 Z726 15),Z4827,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1871,(R Z5615 u100 100),Z1871,Z1871⟩,⟨Z2806,Z6882,Z2806,Z2806⟩,Z3756⟩,⟨⟨(R Z967 u84 84),Z5009,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u106 Z2170 106),(R Z6039 u70 70),(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨(R u127 Z3051 127),(R Z7031 u70 70),(R u127 Z3051 127),(R u127 Z3051 127)⟩,Z4028⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4052,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u28 Z978 28),(R Z5018 u100 100),(R u28 Z978 28),(R u28 Z978 28)⟩,⟨(R u108 (R u106 Z2176 106) 108),(R Z6067 u70 70),(R u108 (R u106 Z2176 106) 108),(R u108 (R u106 Z2176 106) 108)⟩,⟨(R u127 Z3063 127),(R Z7036 u70 70),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u1 Z201 1),Z4314,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u28 Z1303 28),(R (R Z5212 u84 84) u100 100),(R u28 Z1303 28),(R u28 Z1303 28)⟩,⟨(R u106 Z2393 106),Z6442,(R u106 Z2393 106),(R u106 Z2393 106)⟩,⟨(R u127 Z3260 127),Z7263,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u106 Z498 106),(R Z4584 u100 100),(R u106 Z498 106),(R u106 Z498 106)⟩,⟨(R u94 Z1532 94),(R Z5310 u84 84),(R u94 Z1532 94),(R u94 Z1532 94)⟩,⟨(R u49 Z2610 49),Z6731,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3534,Z7766,Z3534,Z3534⟩⟩,⟨⟨(R u79 Z742 79),Z4857,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1911,Z5657,Z1911,Z1911⟩,⟨(R u127 Z2837 127),(R Z6893 u70 70),(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3762⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4108,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u22 Z1083 22),(R Z5058 u84 84),(R u22 Z1083 22),(R u22 Z1083 22)⟩,⟨(R u108 (R u106 Z2271 106) 108),Z6112,(R u108 (R u106 Z2271 106) 108),(R u108 (R u106 Z2271 106) 108)⟩,⟨(R u63 Z3137 63),Z7098,(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R u15 Z309 15),Z4364,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1381,(R Z5233 u84 84),Z1381,Z1381⟩,⟨(R u108 (R u104 Z2491 104) 108),Z6566,(R u108 (R u104 Z2491 104) 108),(R u108 (R u104 Z2491 104) 108)⟩,⟨(R u127 Z3294 127),Z7304,(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R u79 Z551 79),Z4708,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5509,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2666,Z6760,Z2666,Z2666⟩,⟨Z3615,Z7805,Z3615,Z3615⟩⟩,⟨⟨(R u15 Z762 15),Z4918,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u38 Z1944 38),Z5744,(R u38 Z1944 38),(R u38 Z1944 38)⟩,⟨(R u88 Z2889 88),(R Z6917 u70 70),(R u88 Z2889 88),(R u88 Z2889 88)⟩,Z3830⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4160,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1174,Z5103,Z1174,Z1174⟩,⟨Z2329,Z6210,Z2329,Z2329⟩,⟨(R Z3201 u30 30),Z7167,(R Z3201 u30 30),(R Z3201 u30 30)⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),(R Z4432 u100 100),(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,⟨(R u28 Z1402 28),(R Z5256 u84 84),(R u28 Z1402 28),(R u28 Z1402 28)⟩,⟨(R u113 Z2532 113),Z6627,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3357,Z7450,Z3357,Z3357⟩⟩,⟨⟨(R u15 Z622 15),Z4746,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5541,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2707 49),Z6814,(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3654⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z4960,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u104 Z2013 104),Z5860,(R u104 Z2013 104),(R u104 Z2013 104)⟩,⟨(R u113 Z2955 113),(R Z6961 u70 70),(R u113 Z2955 113),(R u113 Z2955 113)⟩,Z3877⟩⟩,⟨⟨⟨Z139,(R Z4211 u84 84),Z139,Z139⟩,⟨Z1262,Z5147,Z1262,Z1262⟩,⟨(R u38 Z2356 38),Z6282,(R u38 Z2356 38),(R u38 Z2356 38)⟩,⟨(R u63 Z3234 63),Z7199,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u65 Z449 65),(R Z4516 u100 100),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R Z1470 u30 30),(R Z5288 u84 84),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u49 Z2550 49),Z6710,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3455,Z7604,Z3455,Z3455⟩⟩,⟨⟨(R Z694 u30 30),(R Z4779 u84 84),(R Z694 u30 30),(R Z694 u30 30)⟩,⟨(R Z1812 u100 100),Z5585,(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u38 (R u22 Z2769 22) 38),Z6859,(R u38 (R u22 Z2769 22) 38),(R u38 (R u22 Z2769 22) 38)⟩,Z3703⟩,⟨⟨(R Z915 u86 86),Z4989,(R Z915 u86 86),(R Z915 u86 86)⟩,⟨(R Z2107 u42 42),Z5999,(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R u106 Z3008 106),(R Z7006 u70 70),(R u106 Z3008 106),(R u106 Z3008 106)⟩,Z3994⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4064,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u28 Z985 28),Z5034,(R u28 Z985 28),(R u28 Z985 28)⟩,⟨(R u106 Z2187 106),(R Z6087 u70 70),(R u106 Z2187 106),(R u106 Z2187 106)⟩,⟨(R u28 Z3089 28),Z7044,(R u28 Z3089 28),(R u28 Z3089 28)⟩⟩,⟨⟨(R u65 Z237 65),Z4322,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u94 Z1320 94),(R Z5219 u84 84),(R u94 Z1320 94),(R u94 Z1320 94)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6538,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u63 Z3266 63),Z7269,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u106 Z503 106),Z4634,(R u106 Z503 106),(R u106 Z503 106)⟩,⟨(R u94 Z1539 94),Z5427,(R u94 Z1539 94),(R u94 Z1539 94)⟩,⟨(R u113 Z2624 113),Z6739,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3543,Z7772,Z3543,Z3543⟩⟩,⟨⟨(R u79 Z746 79),Z4890,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R Z1920 u102 102),(R Z5669 u100 100),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u127 Z2847 127),(R Z6900 u70 70),(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3767⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4122 u84 84),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R (R u22 Z1098 22) u24 24) u30 30),(R Z5062 u84 84),(R (R (R u22 Z1098 22) u24 24) u30 30),(R (R (R u22 Z1098 22) u24 24) u30 30)⟩,⟨(R u108 Z2278 108),Z6140,(R u108 Z2278 108),(R u108 Z2278 108)⟩,⟨(R u127 Z3152 127),Z7129,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u15 Z320 15),Z4372,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R Z1388 u92 92),(R (R Z5237 u84 84) u100 100),(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨(R u108 (R u104 Z2498 104) 108),Z6587,(R u108 (R u104 Z2498 104) 108),(R u108 (R u104 Z2498 104) 108)⟩,⟨(R u127 Z3298 127),Z7359,(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨Z562,Z4720,Z562,Z562⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5518,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨Z2670,Z6764,Z2670,Z2670⟩,⟨Z3619,Z7815,Z3619,Z3619⟩⟩,⟨⟨(R u15 Z766 15),(R Z4923 u84 84),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R (R u38 Z1948 38) u40 40),Z5751,(R (R u38 Z1948 38) u40 40),(R (R u38 Z1948 38) u40 40)⟩,⟨(R u88 Z2900 88),(R Z6928 u70 70),(R u88 Z2900 88),(R u88 Z2900 88)⟩,Z3847⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4180,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u88 Z1218 88),Z5111,(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨Z2339,Z6222,Z2339,Z2339⟩,⟨(R u94 Z3212 94),Z7171,(R u94 Z3212 94),(R u94 Z3212 94)⟩⟩,⟨⟨(R u104 (R u88 Z389 88) 104),Z4452,(R u104 (R u88 Z389 88) 104),(R u104 (R u88 Z389 88) 104)⟩,⟨(R u28 Z1406 28),(R Z5263 u84 84),(R u28 Z1406 28),(R u28 Z1406 28)⟩,⟨(R u113 Z2536 113),Z6668,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3394,Z7466,Z3394,Z3394⟩⟩,⟨⟨(R u79 Z647 79),Z4750,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R Z1736 u42 42),(R Z5549 u100 100),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u113 Z2732 113),Z6839,(R u113 Z2732 113),(R u113 Z2732 113)⟩,Z3671⟩,⟨⟨(R u113 (R u65 Z847 65) 113),Z4965,(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨(R u104 Z2066 104),Z5869,(R u104 Z2066 104),(R u104 Z2066 104)⟩,⟨Z2978,(R Z6968 u70 70),Z2978,Z2978⟩,Z3881⟩⟩,⟨⟨⟨Z160,(R Z4224 u84 84),Z160,Z160⟩,⟨Z1283,(R Z5156 u100 100),Z1283,Z1283⟩,⟨(R u38 Z2363 38),Z6298,(R u38 Z2363 38),(R u38 Z2363 38)⟩,⟨(R u63 Z3247 63),Z7223,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z471,Z4536,Z471,Z471⟩,⟨(R u94 Z1480 94),(R Z5298 u84 84),(R u94 Z1480 94),(R u94 Z1480 94)⟩,⟨(R u113 Z2570 113),(R Z6714 u70 70),(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3462,Z7632,Z3462,Z3462⟩⟩,⟨⟨(R u94 Z703 94),(R Z4783 u84 84),(R u94 Z703 94),(R u94 Z703 94)⟩,⟨Z1817,(R Z5598 u100 100),Z1817,Z1817⟩,⟨Z2790,Z6870,Z2790,Z2790⟩,Z3719⟩,⟨⟨Z940,Z4994,Z940,Z940⟩,⟨(R u106 Z2116 106),Z6016,(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨Z3018,(R Z7012 u70 70),Z3018,Z3018⟩,Z4002⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4080,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u22 Z1025 22),Z5048,(R u22 Z1025 22),(R u22 Z1025 22)⟩,⟨(R u108 Z2217 108),(R Z6092 u70 70),(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R u108 Z3109 108),Z7050,(R u108 Z3109 108),(R u108 Z3109 108)⟩⟩,⟨⟨(R u38 (R u22 Z257 22) 38),(R Z4330 u100 100),(R u38 (R u22 Z257 22) 38),(R u38 (R u22 Z257 22) 38)⟩,⟨Z1324,(R Z5223 u84 84),Z1324,Z1324⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6555,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u63 Z3270 63),Z7280,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u15 Z518 15),Z4676,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R u94 (R Z1548 u86 86) 94),Z5462,(R u94 (R Z1548 u86 86) 94),(R u94 (R Z1548 u86 86) 94)⟩,⟨(R u113 Z2635 113),Z6747,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3561,Z7786,Z3561,Z3561⟩⟩,⟨⟨(R u79 Z750 79),Z4906,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u38 Z1930 38),(R Z5712 u100 100),(R u38 Z1930 38),(R u38 Z1930 38)⟩,⟨Z2859,(R Z6907 u70 70),Z2859,Z2859⟩,Z3794⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4134,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1153 u24 24),(R Z5069 u84 84),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R u108 Z2287 108),Z6170,(R u108 Z2287 108),(R u108 Z2287 108)⟩,⟨(R u127 Z3164 127),Z7137,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u79 Z335 79),Z4392,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1393,(R Z5245 u84 84),Z1393,Z1393⟩,⟨(R u49 Z2524 49),Z6596,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3317,Z7395,Z3317,Z3317⟩⟩,⟨⟨(R u108 Z595 108),Z4732,(R u108 Z595 108),(R u108 Z595 108)⟩,⟨(R u94 (R u88 Z1647 88) 94),Z5529,(R u94 (R u88 Z1647 88) 94),(R u94 (R u88 Z1647 88) 94)⟩,⟨Z2678,Z6783,Z2678,Z2678⟩,⟨Z3637,Z7838,Z3637,Z3637⟩⟩,⟨⟨(R u79 Z786 79),(R Z4929 u84 84),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R Z1999 u40 40),(R Z5784 u100 100),(R Z1999 u40 40),(R Z1999 u40 40)⟩,⟨(R u49 Z2920 49),(R Z6933 u70 70),(R u49 Z2920 49),(R u49 Z2920 49)⟩,Z3861⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4196 u84 84),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u88 (R (R Z1231 u84 84) u86 86) 88),Z5125,(R u88 (R (R Z1231 u84 84) u86 86) 88),(R u88 (R (R Z1231 u84 84) u86 86) 88)⟩,⟨Z2343,Z6228,Z2343,Z2343⟩,⟨(R u94 Z3218 94),Z7184,(R u94 Z3218 94),(R u94 Z3218 94)⟩⟩,⟨⟨(R u1 Z414 1),Z4464,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u28 Z1410 28),(R Z5267 u84 84),(R u28 Z1410 28),(R u28 Z1410 28)⟩,⟨(R u49 Z2542 49),Z6695,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3412,Z7487,Z3412,Z3412⟩⟩,⟨⟨(R u79 Z658 79),(R Z4758 u100 100),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1770,Z5574,Z1770,Z1770⟩,⟨(R u113 Z2743 113),Z6847,(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3680⟩,⟨⟨Z864,Z4975,Z864,Z864⟩,⟨(R u104 (R (R Z2079 u100 100) u102 102) 104),Z5962,(R u104 (R (R Z2079 u100 100) u102 102) 104),(R u104 (R (R Z2079 u100 100) u102 102) 104)⟩,⟨(R u106 Z2994 106),(R Z6993 u70 70),(R u106 Z2994 106),(R u106 Z2994 106)⟩,(R Z3934 u100 100)⟩⟩,⟨⟨⟨Z165,(R Z4238 u84 84),Z165,Z165⟩,⟨Z1288,Z5187,Z1288,Z1288⟩,⟨Z2377,Z6314,Z2377,Z2377⟩,⟨(R u127 Z3251 127),Z7248,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R Z484 u42 42),Z4544,(R Z484 u42 42),(R Z484 u42 42)⟩,⟨Z1490,(R Z5302 u84 84),Z1490,Z1490⟩,⟨(R u113 Z2574 113),(R Z6721 u70 70),(R u113 Z2574 113),(R u113 Z2574 113)⟩,⟨Z3493,Z7740,Z3493,Z3493⟩⟩,⟨⟨(R u94 Z713 94),Z4822,(R u94 Z713 94),(R u94 Z713 94)⟩,⟨Z1834,Z5606,Z1834,Z1834⟩,⟨(R (R Z2803 u86 86) u102 102),Z6879,(R (R Z2803 u86 86) u102 102),(R (R Z2803 u86 86) u102 102)⟩,Z3735⟩,⟨⟨(R Z964 u84 84),(R Z5002 u100 100),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u108 (R u106 Z2165 106) 108),(R Z6031 u70 70),(R u108 (R u106 Z2165 106) 108),(R u108 (R u106 Z2165 106) 108)⟩,⟨(R u127 Z3045 127),(R Z7023 u70 70),(R u127 Z3045 127),(R u127 Z3045 127)⟩,(R Z4010 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4098,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z1072 u86 86),Z5053,(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R u108 Z2225 108),(R Z6099 u70 70),(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨Z3124,Z7079,Z3124,Z3124⟩⟩,⟨⟨(R u38 (R u22 Z266 22) 38),Z4354,(R u38 (R u22 Z266 22) 38),(R u38 (R u22 Z266 22) 38)⟩,⟨Z1334,(R Z5229 u84 84),Z1334,Z1334⟩,⟨(R (R Z2476 u40 40) u44 44),Z6560,(R (R Z2476 u40 40) u44 44),(R (R Z2476 u40 40) u44 44)⟩,⟨(R u63 Z3274 63),Z7289,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u79 Z543 79),Z4692,(R u79 Z543 79),(R u79 Z543 79)⟩,⟨(R u94 (R Z1552 u86 86) 94),(R Z5472 u100 100),(R u94 (R Z1552 u86 86) 94),(R u94 (R Z1552 u86 86) 94)⟩,⟨Z2655,Z6754,Z2655,Z2655⟩,⟨Z3595,Z7794,Z3595,Z3595⟩⟩,⟨⟨(R u79 Z757 79),(R Z4911 u100 100),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u38 Z1934 38),(R Z5716 u100 100),(R u38 Z1934 38),(R u38 Z1934 38)⟩,⟨(R (R Z2883 u24 24) u40 40),(R Z6913 u70 70),(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩,Z3826⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4142,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u88 Z1159 88),(R Z5092 u100 100),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨Z2302,Z6195,Z2302,Z2302⟩,⟨Z3177,Z7144,Z3177,Z3177⟩⟩,⟨⟨Z349,Z4412,Z349,Z349⟩,⟨(R u28 Z1398 28),(R Z5250 u84 84),(R u28 Z1398 28),(R u28 Z1398 28)⟩,⟨(R u113 Z2528 113),Z6616,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3324,Z7420,Z3324,Z3324⟩⟩,⟨⟨(R u108 Z609 108),Z4738,(R u108 Z609 108),(R u108 Z609 108)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5536,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R (R Z2697 u84 84) u100 100),Z6790,(R (R Z2697 u84 84) u100 100),(R (R Z2697 u84 84) u100 100)⟩,⟨Z3644,Z7851,Z3644,Z3644⟩⟩,⟨⟨(R u79 Z792 79),(R Z4935 u84 84),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R u104 Z2006 104),(R Z5788 u100 100),(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨(R u113 Z2943 113),(R Z6942 u70 70),(R u113 Z2943 113),(R u113 Z2943 113)⟩,Z3868⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4204 u84 84),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1235,(R Z5138 u100 100),Z1235,Z1235⟩,⟨Z2348,Z6242,Z2348,Z2348⟩,⟨(R u94 Z3223 94),Z7192,(R u94 Z3223 94),(R u94 Z3223 94)⟩⟩,⟨⟨(R u65 Z437 65),(R Z4476 u100 100),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u28 Z1414 28),(R (R Z5274 u84 84) u100 100),(R u28 Z1414 28),(R u28 Z1414 28)⟩,⟨(R u49 Z2546 49),Z6702,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3420,Z7591,Z3420,Z3420⟩⟩,⟨⟨Z671,(R Z4771 u84 84),Z671,Z671⟩,⟨Z1786,Z5579,Z1786,Z1786⟩,⟨Z2753,Z6853,Z2753,Z2753⟩,Z3686⟩,⟨⟨(R (R Z911 u84 84) u86 86),Z4980,(R (R Z911 u84 84) u86 86),(R (R Z911 u84 84) u86 86)⟩,⟨Z2095,Z5991,Z2095,Z2095⟩,⟨Z3004,(R Z7000 u70 70),Z3004,Z3004⟩,Z3980⟩⟩,⟨⟨⟨(R (R Z191 u84 84) u100 100),(R Z4246 u84 84),(R (R Z191 u84 84) u100 100),(R (R Z191 u84 84) u100 100)⟩,⟨Z1296,Z5192,Z1296,Z1296⟩,⟨Z2384,Z6347,Z2384,Z2384⟩,⟨(R u127 Z3256 127),Z7255,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u106 Z489 106),(R Z4568 u100 100),(R u106 Z489 106),(R u106 Z489 106)⟩,⟨Z1499,(R Z5306 u84 84),Z1499,Z1499⟩,⟨Z2593,(R Z6727 u70 70),Z2593,Z2593⟩,⟨Z3500,Z7746,Z3500,Z3500⟩⟩,⟨⟨(R u15 Z728 15),Z4836,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u38 Z1873 38),Z5648,(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨(R u63 Z2814 63),Z6883,(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3758⟩,⟨⟨Z969,Z5010,Z969,Z969⟩,⟨(R u106 Z2171 106),(R Z6043 u70 70),(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R u127 Z3056 127),(R Z7032 u70 70),(R u127 Z3056 127),(R u127 Z3056 127)⟩,Z4032⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R Z4054 u84 84),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u28 Z979 28),(R Z5019 u100 100),(R u28 Z979 28),(R u28 Z979 28)⟩,⟨(R u108 (R u106 Z2177 106) 108),(R Z6071 u70 70),(R u108 (R u106 Z2177 106) 108),(R u108 (R u106 Z2177 106) 108)⟩,⟨Z3068,Z7038,Z3068,Z3068⟩⟩,⟨⟨(R u1 Z213 1),Z4316,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u28 Z1304 28),(R Z5214 u84 84),(R u28 Z1304 28),(R u28 Z1304 28)⟩,⟨(R Z2398 u102 102),Z6444,(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨(R u127 Z3261 127),Z7264,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨Z499,(R Z4588 u100 100),Z499,Z499⟩,⟨(R u94 Z1533 94),(R Z5311 u84 84),(R u94 Z1533 94),(R u94 Z1533 94)⟩,⟨(R u113 Z2621 113),Z6733,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3536,Z7767,Z3536,Z3536⟩⟩,⟨⟨(R u79 Z743 79),(R Z4864 u100 100),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1912,Z5659,Z1912,Z1912⟩,⟨(R u127 Z2840 127),(R Z6897 u70 70),(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z3763⟩⟩,⟨⟨⟨Z35,Z4112,Z35,Z35⟩,⟨(R u22 Z1086 22),(R Z5059 u84 84),(R u22 Z1086 22),(R u22 Z1086 22)⟩,⟨(R u108 (R u106 Z2272 106) 108),Z6131,(R u108 (R u106 Z2272 106) 108),(R u108 (R u106 Z2272 106) 108)⟩,⟨(R u63 Z3138 63),Z7104,(R u63 Z3138 63),(R u63 Z3138 63)⟩⟩,⟨⟨(R u15 Z315 15),Z4366,(R u15 Z315 15),(R u15 Z315 15)⟩,⟨Z1382,(R Z5234 u84 84),Z1382,Z1382⟩,⟨(R u108 Z2493 108),Z6567,(R u108 Z2493 108),(R u108 Z2493 108)⟩,⟨(R u127 Z3295 127),Z7305,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R u79 Z555 79),Z4710,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5510,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨Z2667,Z6761,Z2667,Z2667⟩,⟨Z3616,Z7806,Z3616,Z3616⟩⟩,⟨⟨(R u15 Z763 15),Z4919,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R (R u38 Z1945 38) u40 40),Z5747,(R (R u38 Z1945 38) u40 40),(R (R u38 Z1945 38) u40 40)⟩,⟨(R u104 (R u88 Z2895 88) 104),(R Z6922 u70 70),(R u104 (R u88 Z2895 88) 104),(R u104 (R u88 Z2895 88) 104)⟩,Z3831⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4168,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1181,Z5104,Z1181,Z1181⟩,⟨Z2330,Z6218,Z2330,Z2330⟩,⟨(R Z3203 u30 30),Z7168,(R Z3203 u30 30),(R Z3203 u30 30)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z4440,(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨(R u28 Z1403 28),(R (R Z5258 u84 84) u100 100),(R u28 Z1403 28),(R u28 Z1403 28)⟩,⟨(R u113 Z2533 113),Z6659,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3359,Z7451,Z3359,Z3359⟩⟩,⟨⟨(R u15 Z634 15),Z4747,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5546 u100 100),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2719 49),Z6815,(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3656⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z4962,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z2029,Z5865,Z2029,Z2029⟩,⟨(R u113 Z2956 113),(R Z6963 u70 70),(R u113 Z2956 113),(R u113 Z2956 113)⟩,Z3878⟩⟩,⟨⟨⟨Z141,(R Z4212 u84 84),Z141,Z141⟩,⟨Z1264,(R Z5153 u100 100),Z1264,Z1264⟩,⟨(R u38 Z2357 38),Z6286,(R u38 Z2357 38),(R u38 Z2357 38)⟩,⟨(R u63 Z3237 63),Z7201,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u65 Z450 65),Z4522,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R Z1471 u30 30),(R Z5289 u84 84),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u49 Z2551 49),Z6711,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3456,Z7629,Z3456,Z3456⟩⟩,⟨⟨(R Z695 u30 30),(R Z4780 u84 84),(R Z695 u30 30),(R Z695 u30 30)⟩,⟨(R Z1813 u100 100),Z5586,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u38 (R u22 Z2772 22) 38),Z6860,(R u38 (R u22 Z2772 22) 38),(R u38 (R u22 Z2772 22) 38)⟩,Z3704⟩,⟨⟨Z917,Z4990,Z917,Z917⟩,⟨(R Z2108 u42 42),Z6006,(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨(R u106 Z3010 106),(R Z7007 u70 70),(R u106 Z3010 106),(R u106 Z3010 106)⟩,Z3996⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4068,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z986,Z5035,Z986,Z986⟩,⟨Z2189,(R Z6088 u70 70),Z2189,Z2189⟩,⟨(R Z3092 u44 44),Z7045,(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨(R u65 Z238 65),Z4324,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u94 Z1321 94),(R Z5220 u84 84),(R u94 Z1321 94),(R u94 Z1321 94)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6539,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u63 Z3267 63),Z7270,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u106 Z504 106),Z4636,(R u106 Z504 106),(R u106 Z504 106)⟩,⟨(R u94 Z1542 94),Z5429,(R u94 Z1542 94),(R u94 Z1542 94)⟩,⟨(R u113 Z2632 113),Z6744,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3553,Z7773,Z3553,Z3553⟩⟩,⟨⟨(R u79 Z747 79),Z4901,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R Z1922 u102 102),Z5706,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u127 Z2849 127),(R Z6901 u70 70),(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3773⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4124 u84 84),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R (R u22 Z1100 22) u24 24) u30 30),(R (R Z5063 u84 84) u100 100),(R (R (R u22 Z1100 22) u24 24) u30 30),(R (R (R u22 Z1100 22) u24 24) u30 30)⟩,⟨(R u108 (R u106 Z2280 106) 108),Z6156,(R u108 (R u106 Z2280 106) 108),(R u108 (R u106 Z2280 106) 108)⟩,⟨(R u127 Z3153 127),Z7134,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u79 Z328 79),Z4374,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R Z1389 u92 92),(R Z5239 u84 84),(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨(R u49 Z2509 49),Z6588,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 Z3299 127),Z7375,(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨Z565,Z4722,Z565,Z565⟩,⟨Z1606,Z5519,Z1606,Z1606⟩,⟨Z2671,Z6775,Z2671,Z2671⟩,⟨Z3620,Z7816,Z3620,Z3620⟩⟩,⟨⟨(R u15 Z767 15),(R Z4924 u84 84),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R (R u38 Z1950 38) u40 40),(R Z5779 u100 100),(R (R u38 Z1950 38) u40 40),(R (R u38 Z1950 38) u40 40)⟩,⟨(R u104 (R u88 Z2901 88) 104),(R Z6929 u70 70),(R u104 (R u88 Z2901 88) 104),(R u104 (R u88 Z2901 88) 104)⟩,Z3848⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4184,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u88 Z1228 88),Z5112,(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨Z2340,Z6223,Z2340,Z2340⟩,⟨(R u94 Z3213 94),Z7172,(R u94 Z3213 94),(R u94 Z3213 94)⟩⟩,⟨⟨(R u104 (R u88 Z398 88) 104),Z4454,(R u104 (R u88 Z398 88) 104),(R u104 (R u88 Z398 88) 104)⟩,⟨(R u28 Z1407 28),(R Z5264 u84 84),(R u28 Z1407 28),(R u28 Z1407 28)⟩,⟨(R u113 Z2537 113),Z6671,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3395,Z7484,Z3395,Z3395⟩⟩,⟨⟨(R u79 Z648 79),(R Z4751 u84 84),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u106 Z1758 106),(R Z5550 u100 100),(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨(R u113 Z2733 113),Z6840,(R u113 Z2733 113),(R u113 Z2733 113)⟩,Z3672⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z4966,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u104 Z2076 104),Z5870,(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨(R Z2989 u42 42),(R Z6969 u70 70),(R Z2989 u42 42),(R Z2989 u42 42)⟩,Z3882⟩⟩,⟨⟨⟨Z161,(R Z4232 u84 84),Z161,Z161⟩,⟨Z1285,Z5179,Z1285,Z1285⟩,⟨Z2364,Z6310,Z2364,Z2364⟩,⟨(R u127 Z3248 127),Z7224,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z480,Z4538,Z480,Z480⟩,⟨(R u94 Z1481 94),(R Z5299 u84 84),(R u94 Z1481 94),(R u94 Z1481 94)⟩,⟨(R u113 Z2571 113),(R Z6715 u70 70),(R u113 Z2571 113),(R u113 Z2571 113)⟩,⟨Z3465,Z7733,Z3465,Z3465⟩⟩,⟨⟨Z704,Z4814,Z704,Z704⟩,⟨Z1821,Z5603,Z1821,Z1821⟩,⟨(R Z2800 u102 102),Z6871,(R Z2800 u102 102),(R Z2800 u102 102)⟩,Z3721⟩,⟨⟨Z941,Z4998,Z941,Z941⟩,⟨Z2135,Z6022,Z2135,Z2135⟩,⟨(R u63 Z3024 63),(R Z7013 u70 70),(R u63 Z3024 63),(R u63 Z3024 63)⟩,Z4004⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4082 u100 100),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1063,Z5049,Z1063,Z1063⟩,⟨(R u108 Z2218 108),(R Z6095 u70 70),(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨(R u108 Z3111 108),Z7051,(R u108 Z3111 108),(R u108 Z3111 108)⟩⟩,⟨⟨(R u22 Z261 22),Z4348,(R u22 Z261 22),(R u22 Z261 22)⟩,⟨(R u94 Z1331 94),(R Z5224 u84 84),(R u94 Z1331 94),(R u94 Z1331 94)⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6556,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u63 Z3271 63),Z7281,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u15 Z519 15),Z4680,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R u94 Z1549 94),(R Z5469 u100 100),(R u94 Z1549 94),(R u94 Z1549 94)⟩,⟨(R u113 Z2636 113),Z6748,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3585,Z7791,Z3585,Z3585⟩⟩,⟨⟨(R u79 Z751 79),Z4907,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u38 Z1931 38),(R Z5713 u100 100),(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨(R Z2880 u40 40),(R Z6908 u70 70),(R Z2880 u40 40),(R Z2880 u40 40)⟩,Z3797⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4136,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z1154 u24 24),(R Z5070 u84 84),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R u108 (R Z2293 u100 100) 108),Z6174,(R u108 (R Z2293 u100 100) 108),(R u108 (R Z2293 u100 100) 108)⟩,⟨(R u127 Z3165 127),Z7139,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u79 Z340 79),Z4400,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R u28 Z1395 28),(R Z5246 u84 84),(R u28 Z1395 28),(R u28 Z1395 28)⟩,⟨(R u113 Z2525 113),Z6599,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3318,Z7397,Z3318,Z3318⟩⟩,⟨⟨(R u108 Z600 108),Z4733,(R u108 Z600 108),(R u108 Z600 108)⟩,⟨Z1659,Z5530,Z1659,Z1659⟩,⟨Z2684,Z6784,Z2684,Z2684⟩,⟨Z3639,Z7842,Z3639,Z3639⟩⟩,⟨⟨(R u79 Z787 79),(R Z4932 u84 84),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R Z2001 u40 40),(R Z5785 u100 100),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u49 Z2921 49),(R Z6936 u70 70),(R u49 Z2921 49),(R u49 Z2921 49)⟩,Z3862⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4198 u84 84),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u88 (R Z1232 u86 86) 88),(R Z5128 u100 100),(R u88 (R Z1232 u86 86) 88),(R u88 (R Z1232 u86 86) 88)⟩,⟨Z2344,Z6230,Z2344,Z2344⟩,⟨(R u94 Z3219 94),Z7185,(R u94 Z3219 94),(R u94 Z3219 94)⟩⟩,⟨⟨(R u1 Z415 1),Z4466,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u28 Z1411 28),(R (R Z5269 u84 84) u100 100),(R u28 Z1411 28),(R u28 Z1411 28)⟩,⟨(R u49 Z2543 49),Z6696,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3413,Z7488,Z3413,Z3413⟩⟩,⟨⟨(R u79 Z659 79),Z4764,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1773,Z5575,Z1773,Z1773⟩,⟨(R u113 Z2744 113),Z6848,(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3682⟩,⟨⟨(R u22 Z875 22),Z4976,(R u22 Z875 22),(R u22 Z875 22)⟩,⟨(R u104 (R Z2080 u102 102) 104),Z5966,(R u104 (R Z2080 u102 102) 104),(R u104 (R Z2080 u102 102) 104)⟩,⟨Z2995,(R Z6997 u70 70),Z2995,Z2995⟩,Z3942⟩⟩,⟨⟨⟨(R Z188 u84 84),(R Z4240 u84 84),(R Z188 u84 84),(R Z188 u84 84)⟩,⟨(R u28 Z1290 28),Z5189,(R u28 Z1290 28),(R u28 Z1290 28)⟩,⟨Z2378,Z6336,Z2378,Z2378⟩,⟨(R u127 Z3252 127),Z7249,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R Z485 u42 42),Z4548,(R Z485 u42 42),(R Z485 u42 42)⟩,⟨Z1491,(R Z5303 u84 84),Z1491,Z1491⟩,⟨(R u113 Z2575 113),(R Z6722 u70 70),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3495,Z7742,Z3495,Z3495⟩⟩,⟨⟨(R u94 Z716 94),Z4823,(R u94 Z716 94),(R u94 Z716 94)⟩,⟨(R (R Z1843 u40 40) u44 44),Z5607,(R (R Z1843 u40 40) u44 44),(R (R Z1843 u40 40) u44 44)⟩,⟨(R (R Z2804 u86 86) u102 102),Z6880,(R (R Z2804 u86 86) u102 102),(R (R Z2804 u86 86) u102 102)⟩,Z3738⟩,⟨⟨(R Z965 u84 84),Z5007,(R Z965 u84 84),(R Z965 u84 84)⟩,⟨(R u108 (R u106 Z2166 106) 108),(R Z6035 u70 70),(R u108 (R u106 Z2166 106) 108),(R u108 (R u106 Z2166 106) 108)⟩,⟨(R u127 Z3049 127),(R Z7024 u70 70),(R u127 Z3049 127),(R u127 Z3049 127)⟩,(R Z4012 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4100,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z1074 u86 86),Z5054,(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z2235,Z6103,Z2235,Z2235⟩,⟨(R u63 Z3127 63),Z7080,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u38 (R u22 Z267 22) 38),Z4356,(R u38 (R u22 Z267 22) 38),(R u38 (R u22 Z267 22) 38)⟩,⟨(R Z1338 u92 92),(R Z5230 u84 84),(R Z1338 u92 92),(R Z1338 u92 92)⟩,⟨(R Z2477 u44 44),Z6562,(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨(R u127 Z3291 127),Z7290,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u79 Z544 79),Z4696,(R u79 Z544 79),(R u79 Z544 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5486,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨Z2658,Z6755,Z2658,Z2658⟩,⟨Z3596,Z7795,Z3596,Z3596⟩⟩,⟨⟨(R u15 Z759 15),Z4913,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u38 Z1941 38),Z5727,(R u38 Z1941 38),(R u38 Z1941 38)⟩,⟨(R (R Z2884 u24 24) u40 40),(R Z6914 u70 70),(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩,Z3827⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4144,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u88 Z1161 88),Z5099,(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨Z2317,Z6198,Z2317,Z2317⟩,⟨Z3194,Z7148,Z3194,Z3194⟩⟩,⟨⟨Z353,Z4420,Z353,Z353⟩,⟨(R u28 Z1399 28),(R Z5253 u84 84),(R u28 Z1399 28),(R u28 Z1399 28)⟩,⟨(R u113 Z2529 113),Z6620,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3325,Z7421,Z3325,Z3325⟩⟩,⟨⟨(R Z612 u92 92),Z4739,(R Z612 u92 92),(R Z612 u92 92)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5538,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R (R Z2698 u84 84) u100 100),Z6791,(R (R Z2698 u84 84) u100 100),(R (R Z2698 u84 84) u100 100)⟩,⟨Z3649,Z7852,Z3649,Z3649⟩⟩,⟨⟨(R u79 Z793 79),(R Z4936 u84 84),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R u104 Z2007 104),Z5835,(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨(R u113 Z2947 113),(R Z6943 u70 70),(R u113 Z2947 113),(R u113 Z2947 113)⟩,Z3873⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4206 u84 84),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1256,Z5144,Z1256,Z1256⟩,⟨(R u38 Z2350 38),Z6254,(R u38 Z2350 38),(R u38 Z2350 38)⟩,⟨Z3224,Z7193,Z3224,Z3224⟩⟩,⟨⟨(R u65 Z440 65),Z4496,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u28 Z1415 28),(R (R Z5275 u84 84) u100 100),(R u28 Z1415 28),(R u28 Z1415 28)⟩,⟨(R u49 Z2547 49),Z6703,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3434,Z7593,Z3434,Z3434⟩⟩,⟨⟨Z689,(R Z4772 u84 84),Z689,Z689⟩,⟨Z1788,Z5581,Z1788,Z1788⟩,⟨(R u38 (R u22 Z2763 22) 38),Z6854,(R u38 (R u22 Z2763 22) 38),(R u38 (R u22 Z2763 22) 38)⟩,Z3688⟩,⟨⟨(R (R Z912 u84 84) u86 86),(R Z4981 u100 100),(R (R Z912 u84 84) u86 86),(R (R Z912 u84 84) u86 86)⟩,⟨Z2096,Z5994,Z2096,Z2096⟩,⟨(R u106 Z3005 106),(R Z7001 u70 70),(R u106 Z3005 106),(R u106 Z3005 106)⟩,(R Z3982 u84 84)⟩⟩,⟨⟨⟨(R (R Z192 u84 84) u100 100),(R Z4248 u84 84),(R (R Z192 u84 84) u100 100),(R (R Z192 u84 84) u100 100)⟩,⟨Z1297,(R Z5208 u84 84),Z1297,Z1297⟩,⟨(R u106 Z2386 106),Z6410,(R u106 Z2386 106),(R u106 Z2386 106)⟩,⟨(R u127 Z3257 127),Z7256,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u106 Z492 106),(R Z4572 u100 100),(R u106 Z492 106),(R u106 Z492 106)⟩,⟨(R u94 Z1527 94),(R Z5307 u84 84),(R u94 Z1527 94),(R u94 Z1527 94)⟩,⟨Z2594,(R Z6728 u70 70),Z2594,Z2594⟩,⟨Z3505,Z7747,Z3505,Z3505⟩⟩,⟨⟨(R u15 Z732 15),(R Z4839 u100 100),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u38 Z1879 38),Z5650,(R u38 Z1879 38),(R u38 Z1879 38)⟩,⟨(R u63 Z2815 63),(R Z6884 u70 70),(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3759⟩,⟨⟨(R u28 Z972 28),Z5011,(R u28 Z972 28),(R u28 Z972 28)⟩,⟨(R u108 (R u106 Z2173 106) 108),(R Z6062 u70 70),(R u108 (R u106 Z2173 106) 108),(R u108 (R u106 Z2173 106) 108)⟩,⟨(R u127 Z3057 127),(R Z7033 u70 70),(R u127 Z3057 127),(R u127 Z3057 127)⟩,Z4036⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R Z4056 u84 84),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z980,(R Z5020 u100 100),Z980,Z980⟩,⟨(R u108 (R u106 Z2178 106) 108),(R Z6072 u70 70),(R u108 (R u106 Z2178 106) 108),(R u108 (R u106 Z2178 106) 108)⟩,⟨Z3071,Z7040,Z3071,Z3071⟩⟩,⟨⟨(R u65 Z232 65),Z4318,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1308,(R Z5216 u84 84),Z1308,Z1308⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6534,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3263 127),Z7266,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u106 Z500 106),Z4628,(R u106 Z500 106),(R u106 Z500 106)⟩,⟨(R u94 Z1536 94),(R Z5312 u84 84),(R u94 Z1536 94),(R u94 Z1536 94)⟩,⟨(R u113 Z2622 113),Z6735,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3538,Z7768,Z3538,Z3538⟩⟩,⟨⟨(R u79 Z744 79),(R Z4865 u100 100),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R Z1918 u102 102),Z5661,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u127 Z2841 127),(R Z6898 u70 70),(R u127 Z2841 127),(R u127 Z2841 127)⟩,Z3764⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4116,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u22 Z1095 22),(R Z5060 u84 84),(R u22 Z1095 22),(R u22 Z1095 22)⟩,⟨(R u108 Z2274 108),Z6132,(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨(R u63 Z3140 63),Z7105,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u15 Z317 15),Z4368,(R u15 Z317 15),(R u15 Z317 15)⟩,⟨Z1383,(R Z5235 u84 84),Z1383,Z1383⟩,⟨(R u104 Z2495 104),Z6570,(R u104 Z2495 104),(R u104 Z2495 104)⟩,⟨(R u127 Z3296 127),Z7306,(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨(R u79 Z556 79),Z4712,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5511 u100 100),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z2668,Z6762,Z2668,Z2668⟩,⟨Z3617,Z7812,Z3617,Z3617⟩⟩,⟨⟨(R u15 Z764 15),Z4920,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R (R u38 Z1946 38) u40 40),Z5748,(R (R u38 Z1946 38) u40 40),(R (R u38 Z1946 38) u40 40)⟩,⟨(R u104 Z2897 104),(R Z6923 u70 70),(R u104 Z2897 104),(R u104 Z2897 104)⟩,Z3832⟩⟩,⟨⟨⟨(R Z87 u70 70),Z4172,(R Z87 u70 70),(R Z87 u70 70)⟩,⟨(R u88 Z1216 88),(R Z5105 u100 100),(R u88 Z1216 88),(R u88 Z1216 88)⟩,⟨Z2331,Z6219,Z2331,Z2331⟩,⟨Z3208,Z7169,Z3208,Z3208⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z4448,(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨(R u28 Z1404 28),(R Z5260 u84 84),(R u28 Z1404 28),(R u28 Z1404 28)⟩,⟨(R u113 Z2534 113),Z6660,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3392,Z7458,Z3392,Z3392⟩⟩,⟨⟨(R u79 Z645 79),Z4748,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1712,(R Z5547 u100 100),Z1712,Z1712⟩,⟨(R u113 Z2727 113),Z6816,(R u113 Z2727 113),(R u113 Z2727 113)⟩,Z3661⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z4963,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u104 Z2064 104),Z5866,(R u104 Z2064 104),(R u104 Z2064 104)⟩,⟨(R u113 Z2958 113),(R Z6965 u70 70),(R u113 Z2958 113),(R u113 Z2958 113)⟩,Z3879⟩⟩,⟨⟨⟨Z158,(R (R Z4214 u84 84) u100 100),Z158,Z158⟩,⟨Z1265,(R Z5154 u100 100),Z1265,Z1265⟩,⟨Z2358,Z6288,Z2358,Z2358⟩,⟨(R u63 Z3238 63),Z7217,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u65 Z452 65),Z4524,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u94 Z1478 94),(R Z5290 u84 84),(R u94 Z1478 94),(R u94 Z1478 94)⟩,⟨(R u113 Z2568 113),Z6712,(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3458,Z7630,Z3458,Z3458⟩⟩,⟨⟨(R Z696 u30 30),(R Z4781 u84 84),(R Z696 u30 30),(R Z696 u30 30)⟩,⟨(R Z1814 u100 100),(R Z5588 u100 100),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u38 (R u22 Z2773 22) 38),Z6861,(R u38 (R u22 Z2773 22) 38),(R u38 (R u22 Z2773 22) 38)⟩,Z3706⟩,⟨⟨Z922,Z4991,Z922,Z922⟩,⟨(R u106 Z2110 106),Z6014,(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨(R u106 Z3011 106),(R Z7008 u70 70),(R u106 Z3011 106),(R u106 Z3011 106)⟩,Z3998⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4072,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u28 Z990 28),Z5044,(R u28 Z990 28),(R u28 Z990 28)⟩,⟨(R Z2212 u44 44),(R Z6090 u70 70),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u108 Z3100 108),Z7047,(R u108 Z3100 108),(R u108 Z3100 108)⟩⟩,⟨⟨(R u65 Z239 65),Z4326,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1322,(R Z5221 u84 84),Z1322,Z1322⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6540,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u63 Z3268 63),Z7271,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨Z506,Z4644,Z506,Z506⟩,⟨(R u94 Z1545 94),Z5456,(R u94 Z1545 94),(R u94 Z1545 94)⟩,⟨(R u113 Z2633 113),Z6745,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3555,Z7775,Z3555,Z3555⟩⟩,⟨⟨(R u79 Z748 79),Z4903,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1923,(R Z5709 u100 100),Z1923,Z1923⟩,⟨(R u127 Z2852 127),(R Z6902 u70 70),(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z3774⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4130,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R (R u22 Z1102 22) u24 24) u30 30),(R Z5065 u84 84),(R (R (R u22 Z1102 22) u24 24) u30 30),(R (R (R u22 Z1102 22) u24 24) u30 30)⟩,⟨(R u108 (R u106 Z2281 106) 108),Z6163,(R u108 (R u106 Z2281 106) 108),(R u108 (R u106 Z2281 106) 108)⟩,⟨(R u127 Z3154 127),Z7135,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u79 Z331 79),Z4380,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R Z1390 u92 92),(R Z5243 u84 84),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨(R u49 Z2511 49),Z6594,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u127 Z3300 127),Z7392,(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨(R u28 Z579 28),Z4724,(R u28 Z579 28),(R u28 Z579 28)⟩,⟨(R (R Z1630 u24 24) u30 30),(R Z5522 u100 100),(R (R Z1630 u24 24) u30 30),(R (R Z1630 u24 24) u30 30)⟩,⟨Z2672,Z6776,Z2672,Z2672⟩,⟨Z3632,Z7817,Z3632,Z3632⟩⟩,⟨⟨(R u15 Z768 15),(R Z4926 u84 84),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z1977,(R Z5780 u100 100),Z1977,Z1977⟩,⟨(R u104 (R u88 Z2904 88) 104),(R Z6930 u70 70),(R u104 (R u88 Z2904 88) 104),(R u104 (R u88 Z2904 88) 104)⟩,Z3859⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4188,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u88 (R (R Z1229 u84 84) u86 86) 88),Z5113,(R u88 (R (R Z1229 u84 84) u86 86) 88),(R u88 (R (R Z1229 u84 84) u86 86) 88)⟩,⟨Z2341,Z6226,Z2341,Z2341⟩,⟨Z3214,Z7173,Z3214,Z3214⟩⟩,⟨⟨(R u104 (R u88 Z399 88) 104),Z4456,(R u104 (R u88 Z399 88) 104),(R u104 (R u88 Z399 88) 104)⟩,⟨(R u28 Z1408 28),(R Z5265 u84 84),(R u28 Z1408 28),(R u28 Z1408 28)⟩,⟨(R u113 Z2540 113),Z6691,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3397,Z7485,Z3397,Z3397⟩⟩,⟨⟨(R u79 Z656 79),Z4754,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R (R Z1761 u100 100) u102 102),Z5562,(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,⟨(R u113 Z2738 113),Z6844,(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3675⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z4968,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u104 (R (R Z2077 u100 100) u102 102) 104),Z5872,(R u104 (R (R Z2077 u100 100) u102 102) 104),(R u104 (R (R Z2077 u100 100) u102 102) 104)⟩,⟨(R Z2990 u42 42),(R Z6970 u70 70),(R Z2990 u42 42),(R Z2990 u42 42)⟩,Z3885⟩⟩,⟨⟨⟨Z162,(R Z4234 u84 84),Z162,Z162⟩,⟨Z1286,Z5183,Z1286,Z1286⟩,⟨(R u38 Z2368 38),Z6311,(R u38 Z2368 38),(R u38 Z2368 38)⟩,⟨(R u127 Z3249 127),Z7225,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R Z482 u42 42),Z4540,(R Z482 u42 42),(R Z482 u42 42)⟩,⟨(R u94 Z1482 94),(R Z5300 u84 84),(R u94 Z1482 94),(R u94 Z1482 94)⟩,⟨(R u113 Z2572 113),(R Z6716 u70 70),(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3488,Z7737,Z3488,Z3488⟩⟩,⟨⟨(R u94 Z707 94),Z4815,(R u94 Z707 94),(R u94 Z707 94)⟩,⟨Z1822,Z5604,Z1822,Z1822⟩,⟨(R Z2801 u86 86),Z6872,(R Z2801 u86 86),(R Z2801 u86 86)⟩,Z3722⟩,⟨⟨Z960,Z4999,Z960,Z960⟩,⟨(R u108 (R u106 Z2163 106) 108),Z6023,(R u108 (R u106 Z2163 106) 108),(R u108 (R u106 Z2163 106) 108)⟩,⟨(R u63 Z3025 63),(R Z7014 u70 70),(R u63 Z3025 63),(R u63 Z3025 63)⟩,Z4006⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4084 u100 100),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z1070 u86 86),Z5051,(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R u108 Z2223 108),(R Z6096 u70 70),(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨(R u108 Z3114 108),Z7052,(R u108 Z3114 108),(R u108 Z3114 108)⟩⟩,⟨⟨(R u38 Z262 38),Z4350,(R u38 Z262 38),(R u38 Z262 38)⟩,⟨(R u94 Z1332 94),(R (R Z5225 u84 84) u100 100),(R u94 Z1332 94),(R u94 Z1332 94)⟩,⟨Z2454,Z6558,Z2454,Z2454⟩,⟨(R u63 Z3272 63),Z7287,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u15 Z531 15),Z4684,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u94 (R Z1550 u86 86) 94),(R Z5470 u100 100),(R u94 (R Z1550 u86 86) 94),(R u94 (R Z1550 u86 86) 94)⟩,⟨Z2647,Z6749,Z2647,Z2647⟩,⟨Z3589,Z7792,Z3589,Z3589⟩⟩,⟨⟨(R u79 Z752 79),Z4909,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u38 Z1932 38),(R Z5714 u100 100),(R u38 Z1932 38),(R u38 Z1932 38)⟩,⟨(R Z2881 u24 24),(R Z6909 u70 70),(R Z2881 u24 24),(R Z2881 u24 24)⟩,Z3799⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4138,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u88 Z1156 88),(R Z5071 u84 84),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨Z2295,Z6182,Z2295,Z2295⟩,⟨(R u127 Z3166 127),Z7141,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u79 Z343 79),Z4404,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R u28 Z1396 28),(R Z5247 u84 84),(R u28 Z1396 28),(R u28 Z1396 28)⟩,⟨(R u113 Z2526 113),Z6607,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3320,Z7413,Z3320,Z3320⟩⟩,⟨⟨(R u108 Z604 108),(R Z4734 u84 84),(R u108 Z604 108),(R u108 Z604 108)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5532 u100 100),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R Z2694 u100 100),Z6785,(R Z2694 u100 100),(R Z2694 u100 100)⟩,⟨Z3641,Z7849,Z3641,Z3641⟩⟩,⟨⟨(R u79 Z789 79),(R Z4933 u84 84),(R u79 Z789 79),(R u79 Z789 79)⟩,⟨(R Z2002 u40 40),(R Z5786 u100 100),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u49 Z2932 49),(R Z6937 u70 70),(R u49 Z2932 49),(R u49 Z2932 49)⟩,Z3863⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4200 u84 84),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u88 (R Z1233 u84 84) 88),Z5135,(R u88 (R Z1233 u84 84) 88),(R u88 (R Z1233 u84 84) 88)⟩,⟨Z2345,Z6231,Z2345,Z2345⟩,⟨(R u94 Z3221 94),Z7186,(R u94 Z3221 94),(R u94 Z3221 94)⟩⟩,⟨⟨(R u1 Z426 1),Z4468,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u28 Z1412 28),(R (R Z5272 u84 84) u100 100),(R u28 Z1412 28),(R u28 Z1412 28)⟩,⟨(R u49 Z2544 49),Z6699,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3417,Z7588,Z3417,Z3417⟩⟩,⟨⟨(R u79 Z660 79),Z4766,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1774,Z5577,Z1774,Z1774⟩,⟨(R u113 Z2745 113),Z6850,(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3683⟩,⟨⟨Z888,Z4977,Z888,Z888⟩,⟨(R u104 (R (R Z2082 u100 100) u102 102) 104),Z5970,(R u104 (R (R Z2082 u100 100) u102 102) 104),(R u104 (R (R Z2082 u100 100) u102 102) 104)⟩,⟨Z3002,(R Z6998 u70 70),Z3002,Z3002⟩,Z3974⟩⟩,⟨⟨⟨(R Z189 u100 100),(R Z4242 u84 84),(R Z189 u100 100),(R Z189 u100 100)⟩,⟨(R u28 Z1291 28),Z5190,(R u28 Z1291 28),(R u28 Z1291 28)⟩,⟨(R u106 Z2380 106),Z6339,(R u106 Z2380 106),(R u106 Z2380 106)⟩,⟨(R u127 Z3253 127),Z7253,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z486,Z4552,Z486,Z486⟩,⟨Z1492,(R Z5304 u84 84),Z1492,Z1492⟩,⟨(R u113 Z2576 113),(R Z6723 u70 70),(R u113 Z2576 113),(R u113 Z2576 113)⟩,⟨Z3496,Z7744,Z3496,Z3496⟩⟩,⟨⟨(R Z719 u70 70),Z4824,(R Z719 u70 70),(R Z719 u70 70)⟩,⟨(R (R Z1844 u40 40) u44 44),(R Z5613 u100 100),(R (R Z1844 u40 40) u44 44),(R (R Z1844 u40 40) u44 44)⟩,⟨(R (R Z2805 u86 86) u102 102),Z6881,(R (R Z2805 u86 86) u102 102),(R (R Z2805 u86 86) u102 102)⟩,Z3739⟩,⟨⟨(R Z966 u84 84),Z5008,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u106 Z2168 106),(R Z6038 u70 70),(R u106 Z2168 106),(R u106 Z2168 106)⟩,⟨(R u127 Z3050 127),(R Z7025 u70 70),(R u127 Z3050 127),(R u127 Z3050 127)⟩,Z4020⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4104,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1075,Z5055,Z1075,Z1075⟩,⟨Z2241,Z6106,Z2241,Z2241⟩,⟨(R u63 Z3128 63),Z7081,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z300,Z4358,Z300,Z300⟩,⟨Z1341,(R Z5231 u84 84),Z1341,Z1341⟩,⟨(R Z2478 u40 40),Z6563,(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨(R u127 Z3292 127),Z7291,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u79 Z545 79),Z4700,(R u79 Z545 79),(R u79 Z545 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5506,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2664,Z6756,Z2664,Z2664⟩,⟨Z3613,Z7796,Z3613,Z3613⟩⟩,⟨⟨(R u15 Z760 15),Z4916,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u38 Z1942 38),Z5730,(R u38 Z1942 38),(R u38 Z1942 38)⟩,⟨(R (R Z2885 u24 24) u40 40),(R Z6915 u70 70),(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩,Z3828⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4148,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u88 Z1162 88),Z5100,(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨Z2319,Z6202,Z2319,Z2319⟩,⟨(R Z3199 u30 30),Z7149,(R Z3199 u30 30),(R Z3199 u30 30)⟩⟩,⟨⟨(R Z374 u24 24),Z4422,(R Z374 u24 24),(R Z374 u24 24)⟩,⟨(R u28 Z1400 28),(R Z5254 u84 84),(R u28 Z1400 28),(R u28 Z1400 28)⟩,⟨(R u113 Z2530 113),Z6623,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3351,Z7422,Z3351,Z3351⟩⟩,⟨⟨Z618,Z4740,Z618,Z618⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5539,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R (R Z2699 u84 84) u100 100),Z6792,(R (R Z2699 u84 84) u100 100),(R (R Z2699 u84 84) u100 100)⟩,Z3651⟩,⟨⟨(R u79 Z794 79),(R Z4956 u100 100),(R u79 Z794 79),(R u79 Z794 79)⟩,⟨(R u104 Z2009 104),Z5857,(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R u113 Z2952 113),(R Z6944 u70 70),(R u113 Z2952 113),(R u113 Z2952 113)⟩,Z3874⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4208 u84 84),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1259,Z5145,Z1259,Z1259⟩,⟨Z2351,Z6255,Z2351,Z2351⟩,⟨(R u63 Z3232 63),Z7196,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u65 Z446 65),Z4500,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1447,(R (R Z5276 u84 84) u100 100),Z1447,Z1447⟩,⟨(R u49 Z2548 49),Z6704,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3451,Z7594,Z3451,Z3451⟩⟩,⟨⟨(R Z692 u30 30),(R Z4773 u84 84),(R Z692 u30 30),(R Z692 u30 30)⟩,⟨Z1789,Z5582,Z1789,Z1789⟩,⟨(R u38 Z2767 38),Z6855,(R u38 Z2767 38),(R u38 Z2767 38)⟩,Z3697⟩,⟨⟨(R (R Z913 u84 84) u86 86),Z4987,(R (R Z913 u84 84) u86 86),(R (R Z913 u84 84) u86 86)⟩,⟨(R Z2104 u42 42),Z5995,(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨Z3006,(R Z7003 u70 70),Z3006,Z3006⟩,(R Z3984 u84 84)⟩⟩,⟨⟨⟨(R (R Z193 u84 84) u100 100),(R Z4250 u84 84),(R (R Z193 u84 84) u100 100),(R (R Z193 u84 84) u100 100)⟩,⟨Z1298,(R Z5209 u84 84),Z1298,Z1298⟩,⟨(R u106 Z2387 106),Z6412,(R u106 Z2387 106),(R u106 Z2387 106)⟩,⟨(R u127 Z3258 127),Z7259,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨Z496,(R Z4576 u100 100),Z496,Z496⟩,⟨(R u94 Z1529 94),(R Z5308 u84 84),(R u94 Z1529 94),(R u94 Z1529 94)⟩,⟨(R u49 Z2597 49),(R Z6729 u70 70),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3528,Z7763,Z3528,Z3528⟩⟩,⟨⟨(R u15 Z735 15),(R Z4849 u100 100),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u38 Z1880 38),(R Z5653 u100 100),(R u38 Z1880 38),(R u38 Z1880 38)⟩,⟨(R u63 Z2826 63),(R Z6886 u70 70),(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3760⟩,⟨⟨Z973,(R Z5016 u100 100),Z973,Z973⟩,⟨(R u108 (R u106 Z2174 106) 108),(R Z6063 u70 70),(R u108 (R u106 Z2174 106) 108),(R u108 (R u106 Z2174 106) 108)⟩,⟨(R u127 Z3061 127),(R Z7034 u70 70),(R u127 Z3061 127),(R u127 Z3061 127)⟩,Z4044⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27913 ok27913)
