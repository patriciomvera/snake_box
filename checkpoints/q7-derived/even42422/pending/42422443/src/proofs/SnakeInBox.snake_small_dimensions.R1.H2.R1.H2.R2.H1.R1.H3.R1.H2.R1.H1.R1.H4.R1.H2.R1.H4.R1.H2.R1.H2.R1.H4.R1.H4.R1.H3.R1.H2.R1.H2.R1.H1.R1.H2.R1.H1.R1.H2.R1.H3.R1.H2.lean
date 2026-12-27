import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1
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
private def s39227 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3506473) (lf 8117450179329202356244) (lf 90117)) (node (lf 2751766533) (lf 92365419511832) (lf 1062968271932588092) (lf 2751766533)) (node (lf 1035945575865442498) (lf 981897974907617358) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 1958119) (lf 1004423676470984774) (lf 1958119) (lf 1958119))) (node (node (lf 2885787659) (lf 3277139) (lf 909830483788398628) (lf 2885787659)) (node (lf 61026049810471) (lf 864785696924631068) (lf 61026049810471) (lf 61026049810471)) (node (lf 8781650092566125297862) (lf 882782499154460684) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 8855513644349823500462) (lf 6567707497755597504520) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 12013723795) (lf 107214866432024) (lf 7231952432688632627242) (lf 12013723795)) (node (lf 101717107957911) (lf 864783495485456424) (lf 101717107957911) (lf 101717107957911)) (node (lf 119311307415701) (lf 108858027065380) (lf 119311307415701) (lf 119311307415701)) (node (lf 8389615707) (lf 972891877848776712) (lf 8389615707) (lf 8389615707))) (node (node (lf 85835946946058649289785356) (lf 95668451147822) (lf 7231952437086679138354) (lf 85835946946058649289785356)) (node (lf 8389107771) (lf 1135026964408533082) (lf 8389107771) (lf 8389107771)) (node (lf 12839366271999406669852) (lf 891810589130145842) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 2023663) (lf 828743699055018004) (lf 2023663) (lf 2023663)))) (node (node (node (lf 1204363) (lf 3506487) (lf 8707854076080038838292) (lf 1204363)) (node (lf 8486285992611741450374) (lf 864786790262095896) (lf 972892981386952772) (lf 8486285992611741450374)) (node (lf 12175328513094792527882) (lf 981902372954128470) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 16107995304) (lf 1099000918181838922) (lf 16107995304) (lf 16107995304))) (node (node (lf 147336437276682) (lf 3490145) (lf 1098987168514752548) (lf 147336437276682)) (node (lf 11216124835161333678120) (lf 7084369465202851627036) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 50033618231379) (lf 860278798225293332) (lf 50033618231379) (lf 50033618231379)) (node (lf 7852679251) (lf 118756382900232) (lf 7852679251) (lf 7852679251))) (node (node (lf 117108525670533) (lf 878297595318222876) (lf 8707773023381373927466) (lf 117108525670533)) (node (lf 35737953558569) (lf 1135002775152721966) (lf 35737953558569) (lf 35737953558569)) (node (lf 119311441748167) (lf 134148203995172) (lf 119311441748167) (lf 119311441748167)) (node (lf 70926889492541) (lf 9002677717688710758412) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 121508719730837) (lf 1135009371618508858) (lf 1098997068280528946) (lf 121508719730837)) (node (lf 864795044787617948) (lf 954858784957300782) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 778327) (lf 882806688410271800) (lf 778327) (lf 778327)) (node (lf 8657969217) (lf 6567806583544469602324) (lf 8657969217) (lf 8657969217)))) (node (node (node (lf 4630814725) (lf 3195205) (lf 118758664650788) (lf 4630814725)) (node (lf 12416524455) (lf 981890277923356696) (lf 8707854103567829532742) (lf 12416524455)) (node (lf 13624713357) (lf 860264503768612872) (lf 13624713357) (lf 13624713357)) (node (lf 1941613) (lf 990907373118521426) (lf 1941613) (lf 1941613))) (node (node (lf 1171471) (lf 3441009) (lf 1099008059235991588) (lf 1171471)) (node (lf 8929061901273685835922) (lf 8855364982673246896156) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 133605092909203) (lf 1004411578487455764) (lf 133605092909203) (lf 133605092909203)) (node (lf 8121131093) (lf 846751500763267080) (lf 8121131093) (lf 8121131093))) (node (node (lf 14429905047) (lf 107214598930486) (lf 118759604289584) (lf 14429905047)) (node (lf 105565532897448) (lf 1080966176693944378) (lf 105565532897448) (lf 105565532897448)) (node (lf 1777878) (lf 1004400584847409194) (lf 1777878) (lf 1777878)) (node (lf 141304224719069) (lf 846753699786522636) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 86441664369572614215221262) (lf 981901280086278228) (lf 7748524324844804292664) (lf 86441664369572614215221262)) (node (lf 35737953509409) (lf 9298239977124063477814) (lf 35737953509409) (lf 35737953509409)) (node (lf 1892581) (lf 1099000917242314812) (lf 1892581) (lf 1892581)) (node (lf 3293449) (lf 1062930883168043028) (lf 3293449) (lf 3293449)))) (node (node (node (lf 11208351879) (lf 3162443) (lf 945853783786012708) (lf 11208351879)) (node (lf 8633859947400709554314) (lf 1080983764853276696) (lf 1099008065946943596) (lf 8633859947400709554314)) (node (lf 1062963874826322060) (lf 122610043125768) (lf 1062963874826322060) (lf 1062963874826322060)) (node (lf 15906676909) (lf 1062970465587028060) (lf 15906676909) (lf 15906676909))) (node (node (lf 14027071629) (lf 3416479) (lf 7305793449980110340134) (lf 14027071629)) (node (lf 7852204053) (lf 819749701456150568) (lf 7852204053) (lf 7852204053)) (node (lf 64327135043605) (lf 1099000914557960212) (lf 64327135043605) (lf 64327135043605)) (node (lf 7986798647) (lf 7674692286165279014920) (lf 7986798647) (lf 7986798647))) (node (node (lf 6107389979) (lf 131954482970736) (lf 936857579513495600) (lf 6107389979)) (node (lf 103916399583387) (lf 113261241368654) (lf 103916399583387) (lf 103916399583387)) (node (lf 8191345281055680184474) (lf 107764957872176) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 1056887) (lf 9002839847275296391180) (lf 1056887) (lf 1056887))) (node (node (lf 1318945) (lf 1135039060579942512) (lf 990910677626093624) (lf 1318945)) (node (lf 680003) (lf 963875879816708160) (lf 680003) (lf 680003)) (node (lf 7852630117) (lf 1004423676336767044) (lf 7852630117) (lf 7852630117)) (node (lf 3522845) (lf 972878684514353172) (lf 3522845) (lf 3522845))))) (node (node (node (node (lf 155659) (lf 3309867) (lf 8117459186528457113620) (lf 155659)) (node (lf 56628003266567) (lf 100067101294616) (lf 7453376426261984362564) (lf 56628003266567)) (node (lf 8486466157489704943750) (lf 113257751511118) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16040911047) (lf 1098987168514957382) (lf 16040911047) (lf 16040911047))) (node (node (lf 9597722763) (lf 3424599) (lf 1062952873400696868) (lf 9597722763)) (node (lf 131403384971431) (lf 981879287236476956) (lf 131403384971431) (lf 131403384971431)) (node (lf 8781650092016033906830) (lf 936825694683004940) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 13577380161132323242064) (lf 7453151213295266594824) (lf 13577380161132323242064) (lf 13577380161132323242064))) (node (node (lf 14161436819) (lf 116561319460888) (lf 972880885014036522) (lf 14161436819)) (node (lf 100617327796375) (lf 954855486422417448) (lf 100617327796375) (lf 100617327796375)) (node (lf 134705007206549) (lf 114355585286180) (lf 134705007206549) (lf 134705007206549)) (node (lf 16980599019) (lf 8117513223126915891208) (lf 16980599019) (lf 16980599019))) (node (node (lf 85837127663781805736230924) (lf 95668451344430) (lf 9002839868166017318962) (lf 85837127663781805736230924)) (node (lf 68723839311901) (lf 131952939040880) (lf 68723839311901) (lf 68723839311901)) (node (lf 121510733455517) (lf 945860937054306354) (lf 121510733455517) (lf 121510733455517)) (node (lf 1958079) (lf 909808493555646484) (lf 1958079) (lf 1958079)))) (node (node (node (lf 1597587) (lf 3440955) (lf 828753594659684388) (lf 1597587)) (node (lf 26940786663461) (lf 95665565057048) (lf 1062968272469459012) (lf 26940786663461)) (node (lf 15772278987) (lf 1080983764853325914) (lf 15772278987) (lf 15772278987)) (node (lf 7315742763) (lf 118761215221840) (lf 7315742763) (lf 7315742763))) (node (node (lf 11610988683) (lf 3228003) (lf 118761215098916) (lf 11610988683)) (node (lf 1466419) (lf 837755300651417628) (lf 1466419) (lf 1466419)) (node (lf 102157552558725185994768402) (lf 105013292957716) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 16846332147) (lf 7674593206973476683784) (lf 16846332147) (lf 16846332147))) (node (node (lf 116558232961156) (lf 878307490923020316) (lf 9002947950159027896362) (lf 116558232961156)) (node (lf 66524279136281) (lf 954863188104085558) (lf 66524279136281) (lf 66524279136281)) (node (lf 119311441649815) (lf 860288695038050342) (lf 119311441649815) (lf 119311441649815)) (node (lf 68726792364093) (lf 846753699786424332) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 8117414157133615939732) (lf 954870336271843392) (lf 7231970454783723536440) (lf 8117414157133615939732)) (node (lf 1135012671898615964) (lf 95665565466670) (lf 1135012671898615964) (lf 1135012671898615964)) (node (lf 1827023) (lf 1004418177973239864) (lf 1827023) (lf 1827023)) (node (lf 17248952513) (lf 972870987932844052) (lf 17248952513) (lf 17248952513)))) (node (node (node (lf 10000375941) (lf 3342661) (lf 103358119936036) (lf 10000375941)) (node (lf 1400875) (lf 1135012667535654936) (lf 990910678834053194) (lf 1400875)) (node (lf 14832771269) (lf 74773166325768) (lf 14832771269) (lf 14832771269)) (node (lf 1639378441399517284) (lf 1098993770618060882) (lf 1639378441399517284) (lf 1639378441399517284))) (node (node (lf 1433743) (lf 3539313) (lf 846767993437683750) (lf 1433743)) (node (lf 7852204083) (lf 9298113862040845713436) (lf 7852204083) (lf 7852204083)) (node (lf 8929206032956583854226) (lf 945860935041040404) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 1135041812513980628) (lf 936823494652854280) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 31338296188937) (lf 105564659540032) (lf 936852081955274800) (lf 31338296188937)) (node (lf 105565532897448) (lf 954868685662224448) (lf 105565532897448) (lf 105565532897448)) (node (lf 50033349713947) (lf 909832139498405930) (lf 50033349713947) (lf 50033349713947)) (node (lf 141304224522429) (lf 990868890009862156) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 1564833) (lf 1135023667417153620) (lf 9002902921859335503928) (lf 1564833)) (node (lf 96718788228421268019740704) (lf 954865382027067450) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 1876131) (lf 909834889686761540) (lf 1876131) (lf 1876131)) (node (lf 3260685) (lf 7231925398996240449556) (lf 3260685) (lf 3260685)))) (node (node (node (lf 13356032135) (lf 3293515) (lf 1098976173398310948) (lf 13356032135)) (node (lf 130304812884139) (lf 8053850136) (lf 130304812884139) (lf 130304812884139)) (node (lf 1695823) (lf 1098983321566609416) (lf 1695823) (lf 1695823)) (node (lf 7584211023) (lf 1099000919389798492) (lf 7584211023) (lf 7584211023))) (node (node (lf 114358739894408) (lf 3359103) (lf 8117450189224807006246) (lf 114358739894408)) (node (lf 7852040213) (lf 954857690277511208) (lf 7852040213) (lf 7852040213)) (node (lf 134704738771155) (lf 12818186276) (lf 134704738771155) (lf 134704738771155)) (node (lf 16577781975) (lf 9002857859474782650376) (lf 16577781975) (lf 16577781975))) (node (node (lf 14698127515) (lf 13087637624) (lf 1098989367538040880) (lf 14698127515)) (node (lf 138001260109979) (lf 116559776055380) (lf 138001260109979) (lf 138001260109979)) (node (lf 1810525) (lf 115455096930352) (lf 1810525) (lf 1810525)) (node (lf 974959) (lf 972885281047347212) (lf 974959) (lf 974959))) (node (node (lf 4362346521) (lf 819740897712504856) (lf 9003002001051137835064) (lf 4362346521)) (node (lf 1728707) (lf 981890279936835648) (lf 1728707) (lf 1728707)) (node (lf 7852564517) (lf 1098986069003329604) (lf 7852564517) (lf 7852564517)) (node (lf 3178789) (lf 7231970434992514236436) (lf 3178789) (lf 3178789))))) (node (node (node (node (lf 1138821) (lf 3178801) (lf 972891878654083092) (lf 1138821)) (node (lf 88859811120682653817520134) (lf 116559775957016) (lf 8707755023276515573828) (lf 88859811120682653817520134)) (node (lf 5436383241) (lf 963886874932985940) (lf 5436383241) (lf 5436383241)) (node (lf 15503777959) (lf 1004418179181199434) (lf 15503777959) (lf 15503777959))) (node (node (lf 11476787339) (lf 3178845) (lf 118760409694244) (lf 11476787339)) (node (lf 1071961176664260774) (lf 1135001674567352348) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 62128917192783) (lf 122610043158540) (lf 62128917192783) (lf 62128917192783)) (node (lf 132507192107217) (lf 9002677715489687502856) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 46730922074131) (lf 13087014936) (lf 7674728333653995716650) (lf 46730922074131)) (node (lf 9076653869361651925142) (lf 837765199745728558) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 9003002018649834406036) (lf 14496292900) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 16846315707) (lf 8707854069482969071624) (lf 16846315707) (lf 16846315707))) (node (node (lf 103914386186381) (lf 981891933365026870) (lf 972885283597484082) (lf 103914386186381)) (node (lf 139101174472891) (lf 7084369475098456277038) (lf 139101174472891) (lf 139101174472891)) (node (lf 16980353237) (lf 990896933328093234) (lf 16980353237) (lf 16980353237)) (node (lf 8658067577) (lf 990873288056274964) (lf 8658067577) (lf 8658067577)))) (node (node (node (lf 1409359877) (lf 3375425) (lf 118758396182564) (lf 1409359877)) (node (lf 31338833174537) (lf 1080963973643681816) (lf 972888583474593862) (lf 31338833174537)) (node (lf 129207314800843) (lf 1135026961187274842) (lf 129207314800843) (lf 129207314800843)) (node (lf 16846266603) (lf 1062963868517138495) (lf 16846266603) (lf 16846266603))) (node (node (lf 11610988677) (lf 3424615) (lf 990907372917112868) (lf 11610988677)) (node (lf 102816619585683) (lf 7896071240443822080028) (lf 102816619585683) (lf 102816619585683)) (node (lf 120410953392339) (lf 860288693830090772) (lf 120410953392339) (lf 120410953392339)) (node (lf 16577880243) (lf 9002758780282980319240) (lf 16577880243) (lf 16577880243))) (node (node (lf 1677910035) (lf 107212853674012) (lf 882803388063301680) (lf 1677910035)) (node (lf 3825541145) (lf 1080963977670688822) (lf 3825541145) (lf 3825541145)) (node (lf 8191327264458147414166) (lf 945847187588923430) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 114852675792889672121417788) (lf 990868890009763852) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 270363) (lf 1080971125838446656) (lf 9002857885863061717048) (lf 270363)) (node (lf 516143) (lf 8855301946572114755638) (lf 516143) (lf 516143)) (node (lf 106390194929471084095471648) (lf 1098979471933562936) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 3195139) (lf 846758097833033748) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1105927) (lf 3260743) (lf 114354578391076) (lf 1105927)) (node (lf 102816082665643) (lf 113257751363608) (lf 990910679236706384) (lf 102816082665643)) (node (lf 14832771213) (lf 882810539452432392) (lf 14832771213) (lf 14832771213)) (node (lf 16980484331) (lf 120960775348316) (lf 16980484331) (lf 16980484331))) (node (node (lf 11745222791) (lf 3424633) (lf 6936777503711955402790) (lf 11745222791)) (node (lf 3422855189) (lf 9298140883638609985564) (lf 3422855189) (lf 3422855189)) (node (lf 64327672045651) (lf 118757188689940) (lf 64327672045651) (lf 64327672045651)) (node (lf 1135041812513980628) (lf 972875385174114312) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 10330428896601853558792) (lf 116561320181844) (lf 891820483057057840) (lf 10330428896601853558792)) (node (lf 67623924949035) (lf 1080969475228827712) (lf 67623924949035) (lf 67623924949035)) (node (lf 121510733439179) (lf 122610043404330) (lf 121510733439179) (lf 121510733439179)) (node (lf 139104127525053) (lf 9002812825677532119052) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 1564827) (lf 119857706958938) (lf 972891881070002232) (lf 1564827)) (node (lf 869299194305118368) (lf 927847084408291392) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 1892515) (lf 936856481008582724) (lf 1892515) (lf 1892515)) (node (lf 3408153) (lf 972875385979420692) (lf 3408153) (lf 3408153)))) (node (node (node (lf 1677795333) (lf 3457359) (lf 909828284765110308) (lf 1677795333)) (node (lf 129754989961386) (lf 138546787581976) (lf 129754989961386) (lf 129754989961386)) (node (lf 100949364644900102929432590) (lf 105012755988492) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16175194343) (lf 630578717038575624) (lf 16175194343) (lf 16175194343))) (node (node (lf 1204243) (lf 3506559) (lf 972891879862042662) (lf 1204243)) (node (lf 11363716799950965997588) (lf 94569275260968) (lf 11363716799950965997588) (lf 11363716799950965997588)) (node (lf 121510330785941) (lf 105015708942372) (lf 121510330785941) (lf 121510330785941)) (node (lf 66528440393785) (lf 8117450172732132589576) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 14698111115) (lf 878301994572759086) (lf 118761349333040) (lf 14698111115)) (node (lf 9224227824150620029082) (lf 981902378054402134) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 68725718605909) (lf 134153237332016) (lf 68725718605909) (lf 68725718605909)) (node (lf 2105591) (lf 972892977628856332) (lf 2105591) (lf 2105591))) (node (node (lf 12953329821) (lf 85768349646872) (lf 9002893916859104002108) (lf 12953329821)) (node (lf 14295801989) (lf 1135012667535917120) (lf 14295801989) (lf 14295801989)) (node (lf 1876165) (lf 936857580520210502) (lf 1876165) (lf 1876165)) (node (lf 3309861) (lf 7748479269057321205780) (lf 3309861) (lf 3309861))))) (node (node (node (node (lf 1138823) (lf 3391797) (lf 9002956945263654748180) (lf 1138823)) (node (lf 100616656707719) (lf 131952938975256) (lf 972891881875308612) (lf 100616656707719)) (node (lf 180325276221448) (lf 9298140914424935563348) (lf 180325276221448) (lf 180325276221448)) (node (lf 131956832239784) (lf 990902975072010314) (lf 131956832239784) (lf 131956832239784))) (node (node (lf 7453250302387237781643) (lf 3375457) (lf 945864778902454308) (lf 7453250302387237781643)) (node (lf 62125695688745) (lf 783712103512260636) (lf 62125695688745) (lf 62125695688745)) (node (lf 1712335) (lf 1098955282677751820) (lf 1712335) (lf 1712335)) (node (lf 17248952529) (lf 846751500763168776) (lf 17248952529) (lf 17248952529))) (node (node (lf 46731190542357) (lf 138551552344088) (lf 7674737340853250474026) (lf 46731190542357)) (node (lf 4362543159) (lf 963865989312331822) (lf 4362543159) (lf 4362543159)) (node (lf 1761367) (lf 122610311200804) (lf 1761367) (lf 1761367)) (node (lf 9298289549712696230074) (lf 666609713886167052) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 121506840682645) (lf 864793393975787578) (lf 9002920932959310135346) (lf 121506840682645)) (node (lf 106115557073053) (lf 7822284274044454305838) (lf 106115557073053) (lf 106115557073053)) (node (lf 1135028616763703452) (lf 1098983324385181746) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 8658034801) (lf 6936723450620822208532) (lf 8658034801) (lf 8658034801)))) (node (node (node (lf 2483134469) (lf 3506497) (lf 828755793682972708) (lf 2483134469)) (node (lf 31339370061833) (lf 102261024309272) (lf 9002956972751445442630) (lf 31339370061833)) (node (lf 15906513099) (lf 1135039055815180400) (lf 15906513099) (lf 15906513099)) (node (lf 16040943787) (lf 118761350226002) (lf 16040943787) (lf 16040943787))) (node (node (lf 1417357) (lf 3309933) (lf 129756868476964) (lf 1417357)) (node (lf 837769598262853778) (lf 864776898415689756) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 120410819158163) (lf 882810540257738772) (lf 120410819158163) (lf 120410819158163)) (node (lf 9224480056519836713138) (lf 972870987127537672) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 12282159251) (lf 963877533915988008) (lf 846777889042399280) (lf 12282159251)) (node (lf 66524816023593) (lf 954865387127341114) (lf 66524816023593) (lf 66524816023593)) (node (lf 14564376788) (lf 1062940778773078054) (lf 14564376788) (lf 14564376788)) (node (lf 139105067180253) (lf 972868788372684812) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 221207) (lf 1135014321366990912) (lf 8117450199120411656248) (lf 221207)) (node (lf 1564847) (lf 954863183003811894) (lf 1564847) (lf 1564847)) (node (lf 942181) (lf 118760075132988) (lf 942181) (lf 942181)) (node (lf 3285391) (lf 936830091722620948) (lf 3285391) (lf 3285391)))) (node (node (node (lf 9597689991) (lf 3424585) (lf 846774590507466788) (lf 9597689991)) (node (lf 129204227498123) (lf 116556286296088) (lf 990910679370924114) (lf 129204227498123)) (node (lf 15906414733) (lf 936823495659749384) (lf 15906414733) (lf 15906414733)) (node (lf 16980517101) (lf 129757339123820) (lf 16980517101) (lf 16980517101))) (node (node (lf 14026924173) (lf 3187075) (lf 8117396146029278461990) (lf 14026924173)) (node (lf 4094107669) (lf 1080949680529866780) (lf 4094107669) (lf 4094107669)) (node (lf 64327135158293) (lf 1062930883168428052) (lf 64327135158293) (lf 64327135158293)) (node (lf 8121147495) (lf 972878683709046792) (lf 8121147495) (lf 8121147495))) (node (node (lf 1946378259) (lf 119859855065178) (lf 118760409694256) (lf 1946378259)) (node (lf 94905178124558541550600218) (lf 963883581498376270) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 138003407855819) (lf 1099000916034355242) (lf 138003407855819) (lf 138003407855819)) (node (lf 9445872513899808129212) (lf 7674674273965792755724) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 1826967) (lf 13087211616) (lf 972892980581646392) (lf 1826967)) (node (lf 1153027620231119008) (lf 954868680561950784) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 1990851) (lf 118760409915460) (lf 1990851) (lf 1990851)) (node (lf 3375389) (lf 7305739396888977145876) (lf 3375389) (lf 3375389)))) (node (node (node (lf 11342520453) (lf 3293521) (lf 990893079265738788) (lf 11342520453)) (node (lf 1433647) (lf 8855193845887406506012) (lf 1433647) (lf 1433647)) (node (lf 114912858267791) (lf 860285394758287372) (lf 114912858267791) (lf 114912858267791)) (node (lf 16040943791) (lf 972854494452875272) (lf 16040943791) (lf 16040943791))) (node (node (lf 10134659219) (lf 13087637528) (lf 936842186350526506) (lf 10134659219)) (node (lf 93696104730989123407855654) (lf 7084369471799921393704) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 121510599237829) (lf 122608163455012) (lf 121510599237829) (lf 121510599237829)) (node (lf 1693419988264583224) (lf 972886380290555912) (lf 1693419988264583224) (lf 1693419988264583224))) (node (node (lf 33537050976269) (lf 927837191689322542) (lf 134154915053616) (lf 33537050976269)) (node (lf 4362575931) (lf 1135024765385277526) (lf 4362575931) (lf 4362575931)) (node (lf 53332555767837) (lf 1004406082942500914) (lf 53332555767837) (lf 53332555767837)) (node (lf 2056439) (lf 747678904554389524) (lf 2056439) (lf 2056439))) (node (node (lf 352291) (lf 94569274605592) (lf 972891881338437692) (lf 352291)) (node (lf 5302181895) (lf 954876377143345230) (lf 5302181895) (lf 5302181895)) (node (lf 1892455) (lf 118760544919622) (lf 1892455) (lf 1892455)) (node (lf 3227943) (lf 9002857866071852417044) (lf 3227943) (lf 3227943)))))) (node (node (node (node (node (lf 155653) (lf 3162411) (lf 9002893894868871446548) (lf 155653)) (node (lf 10773348921001831055364) (lf 1080956277062172696) (lf 1098997068951617596) (lf 10773348921001831055364)) (node (lf 963883583311200390) (lf 8855419053356566134862) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 2023655) (lf 1062958370959122502) (lf 2023655) (lf 2023655))) (node (node (lf 5033271307) (lf 3391829) (lf 936852081955274788) (lf 5033271307)) (node (lf 91277957943850287122137102) (lf 927836091707932700) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 8191291231262545068174) (lf 891789698409218060) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 1974385) (lf 6789068426640514777096) (lf 1974385) (lf 1974385))) (node (node (lf 14161207443) (lf 107215269134360) (lf 7453313361573549899818) (lf 14161207443)) (node (lf 135802102669491) (lf 9298023796645367906344) (lf 135802102669491) (lf 135802102669491)) (node (lf 134704738771093) (lf 122608834625572) (lf 134704738771093) (lf 134704738771093)) (node (lf 8389615675) (lf 8707800026287440527368) (lf 8389615675) (lf 8389615675))) (node (node (lf 85837127663781805736280084) (lf 107214061436974) (lf 7305739413381651562546) (lf 85837127663781805736280084)) (node (lf 68723570860061) (lf 131952938975328) (lf 68723570860061) (lf 68723570860061)) (node (lf 12839492374438441861148) (lf 1004411580500721714) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 2023647) (lf 846758097832935444) (lf 2023647) (lf 2023647)))) (node (node (node (lf 1335435) (lf 3522871) (lf 9003001981259928535060) (lf 1335435)) (node (lf 8486322021408760414342) (lf 954858784151683096) (lf 8117513256112264724548) (lf 8486322021408760414342)) (node (lf 12175328519691862294538) (lf 9298140915524447191126) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 1925227) (lf 945870277333106768) (lf 1925227) (lf 1925227))) (node (node (lf 1206980094170578948) (lf 3514795) (lf 945866977925742628) (lf 1206980094170578948)) (node (lf 1369155862660497448) (lf 8855256896282189807644) (lf 1369155862660497448) (lf 1369155862660497448)) (node (lf 63227757748243) (lf 747678908379611156) (lf 63227757748243) (lf 63227757748243)) (node (lf 7852679219) (lf 1062924286098178056) (lf 7852679219) (lf 7852679219))) (node (node (lf 85771907383428) (lf 878301993364799516) (lf 9002920928561263624234) (lf 85771907383428)) (node (lf 35737953558553) (lf 837769597792239670) (lf 35737953558553) (lf 35737953558553)) (node (lf 135804250415315) (lf 134155384815652) (lf 135804250415315) (lf 135804250415315)) (node (lf 68727329366109) (lf 76969035464716) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 121508719730829) (lf 927848738507571264) (lf 8707854092572713254962) (lf 121508719730829)) (node (lf 1135012671898730668) (lf 8855392014166615818286) (lf 1135012671898730668) (lf 1135012671898730668)) (node (lf 778319) (lf 1004411580903374904) (lf 778319) (lf 778319)) (node (lf 8657838145) (lf 6936741465019331723284) (lf 8657838145) (lf 8657838145)))) (node (node (node (lf 9463472261) (lf 3227973) (lf 1098971775351734308) (lf 9463472261)) (node (lf 11342766217) (lf 105559559241752) (lf 9003002008747719229510) (lf 11342766217)) (node (lf 15906611403) (lf 630578720997998600) (lf 15906611403) (lf 15906611403)) (node (lf 13429788193594314408036) (lf 1004423677276291154) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 5301985295) (lf 3457393) (lf 7453250308979743342630) (lf 5301985295)) (node (lf 4094107699) (lf 8043735265026314502172) (lf 4094107699) (lf 4094107699)) (node (lf 8929206034056162730178) (lf 909808494965243924) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 8389566549) (lf 882780298319101960) (lf 8389566549) (lf 8389566549))) (node (node (lf 963870385950048390) (lf 102266125443130) (lf 990893079265738800) (lf 963870385950048390)) (node (lf 105565532897448) (lf 102266125090874) (lf 105565532897448) (lf 105565532897448)) (node (lf 1777876) (lf 882810541734133802) (lf 1777876) (lf 1777876)) (node (lf 141304224719037) (lf 882782497342357516) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 1319067) (lf 116559172075604) (lf 972886383511781432) (lf 1319067)) (node (lf 96718788228421268288241712) (lf 864793389479493690) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 1925349) (lf 891820491177246788) (lf 1925349) (lf 1925349)) (node (lf 3178765) (lf 1098959680723877908) (lf 3178765) (lf 3178765)))) (node (node (node (lf 13355835527) (lf 3195211) (lf 118759201587236) (lf 13355835527)) (node (lf 8633913990596238000266) (lf 119854821228568) (lf 9003074078436385194076) (lf 8633913990596238000266)) (node (lf 1062970472298791052) (lf 990866691188293640) (lf 1062970472298791052) (lf 1062970472298791052)) (node (lf 16980484269) (lf 1062972122370768988) (lf 16980484269) (lf 16980484269))) (node (node (lf 14027071625) (lf 3441021) (lf 7453367402570055188518) (lf 14027071625)) (node (lf 4093943829) (lf 837764099965665320) (lf 4093943829) (lf 4093943829)) (node (lf 12544308438262509879316) (lf 105014500835364) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 7986667575) (lf 972880882732335112) (lf 7986667575) (lf 7986667575))) (node (node (lf 10537361555) (lf 11543707683) (lf 118760543928368) (lf 10537361555)) (node (lf 138001394393259) (lf 1135020367338766414) (lf 138001394393259) (lf 138001394393259)) (node (lf 9224371956933029675162) (lf 107758515421232) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 1056863) (lf 972880883000770572) (lf 1056863) (lf 1056863))) (node (node (lf 2214830105) (lf 138551552344184) (lf 1062968271664152632) (lf 2214830105)) (node (lf 1614019) (lf 9298122889031309770816) (lf 1614019) (lf 1614019)) (node (lf 7315693637) (lf 1062957277017636932) (lf 7315693637) (lf 7315693637)) (node (lf 3359007) (lf 8117396136133673811988) (lf 3359007) (lf 3359007))))) (node (node (node (node (lf 286739) (lf 3326251) (lf 9002902902068126203924) (lf 286739)) (node (lf 56628540137479) (lf 102266124582936) (lf 7674737355146901635140) (lf 56628540137479)) (node (lf 5436399685) (lf 1135020364117311566) (lf 5436399685) (lf 5436399685)) (node (lf 16040911015) (lf 1099000917913403462) (lf 16040911015) (lf 16040911015))) (node (node (lf 10403029131) (lf 3359067) (lf 1098981670956531748) (lf 10403029131)) (node (lf 131403384971407) (lf 94568469757980) (lf 131403384971407) (lf 131403384971407)) (node (lf 1712209) (lf 945832893937762316) (lf 1712209) (lf 1712209)) (node (lf 111225898279995991998988336) (lf 7674512142180183867400) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 7748434236364146507923) (lf 117658683621400) (lf 9002857878166480322602) (lf 7748434236364146507923)) (node (lf 135801968418983) (lf 8043744278822639026216) (lf 135801968418983) (lf 135801968418983)) (node (lf 134704470204565) (lf 115461539381284) (lf 134704470204565) (lf 134704470204565)) (node (lf 16980599003) (lf 990910674404868104) (lf 16980599003) (lf 16980599003))) (node (node (lf 86322065875085) (lf 107214061633582) (lf 7674692309255023198258) (lf 86322065875085)) (node (lf 8389107741) (lf 1135039059036438640) (lf 8389107741) (lf 8389107741)) (node (lf 16980353243) (lf 118760075051058) (lf 16980353243) (lf 16980353243)) (node (lf 1827007) (lf 936830091722522644) (lf 1827007) (lf 1827007)))) (node (node (node (lf 7158066364012550996100) (lf 3506491) (lf 846767993437601828) (lf 7158066364012550996100)) (node (lf 22542605918217) (lf 864791188308672536) (lf 1098997069488488516) (lf 22542605918217)) (node (lf 13893197963) (lf 119854821277786) (lf 13893197963) (lf 13893197963)) (node (lf 8255266859) (lf 122610043715664) (lf 8255266859) (lf 8255266859))) (node (node (lf 1155211) (lf 3260771) (lf 1062963868517138468) (lf 1155211)) (node (lf 3959873587) (lf 9297996768450533867548) (lf 3959873587) (lf 3959873587)) (node (lf 102158438002440724053245970) (lf 860285395295158292) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16443662547) (lf 972868788104249352) (lf 16443662547) (lf 16443662547))) (node (node (lf 954848892909928580) (lf 954870333855924252) (lf 1098997067743658026) (lf 954848892909928580)) (node (lf 4362543145) (lf 963870387358842934) (lf 4362543145) (lf 4362543145)) (node (lf 135804116164807) (lf 1004403883113906214) (lf 135804116164807) (lf 135804116164807)) (node (lf 114852675792889672658419804) (lf 882782497342259212) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 8117414157133615939724) (lf 963877535526600768) (lf 7674692312553558081592) (lf 8117414157133615939724)) (node (lf 532543) (lf 1135002771931267118) (lf 532543) (lf 532543)) (node (lf 12987084341976450695248) (lf 118760075100216) (lf 12987084341976450695248) (lf 12987084341976450695248)) (node (lf 141304157569216) (lf 9002776801278559600660) (lf 141304157569216) (lf 141304157569216)))) (node (node (node (lf 13221601413) (lf 3162439) (lf 107756703318052) (lf 13221601413)) (node (lf 10994736881380318601250) (lf 954876376337989656) (lf 1098997069891141706) (lf 10994736881380318601250)) (node (lf 15906513093) (lf 747672311309844488) (lf 15906513093) (lf 15906513093)) (node (lf 1639378441600868452) (lf 1098993765584724050) (lf 1639378441600868452) (lf 1639378441600868452))) (node (node (lf 1695887) (lf 3252619) (lf 936839987327270950) (lf 1695887)) (node (lf 4094058533) (lf 981870487116922908) (lf 4094058533) (lf 4094058533)) (node (lf 8929206034056095482002) (lf 945837291984273428) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 138554908754148) (lf 118756382998536) (lf 138554908754148) (lf 138554908754148))) (node (node (lf 84626873552489231146975240) (lf 107215270019136) (lf 118759872757808) (lf 84626873552489231146975240)) (node (lf 12886417576) (lf 963875884916981824) (lf 12886417576) (lf 12886417576)) (node (lf 104576584825608357357961290) (lf 936842187357421610) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 139104664527069) (lf 1098955282677366796) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 1826977) (lf 981902379597906006) (lf 7674755362948341383224) (lf 1826977)) (node (lf 106115557171361) (lf 7822347334334842257472) (lf 106115557171361) (lf 106115557171361)) (node (lf 1925351) (lf 909834883244310596) (lf 1925351) (lf 1925351)) (node (lf 3293453) (lf 7305712375291212873748) (lf 3293453) (lf 3293453)))) (node (node (node (lf 7305658333200028598407) (lf 3342667) (lf 846777889042399268) (lf 7305658333200028598407)) (node (lf 130303739125901) (lf 138546787385368) (lf 130303739125901) (lf 130303739125901)) (node (lf 44535523139655) (lf 1098953083654496264) (lf 44535523139655) (lf 44535523139655)) (node (lf 7584210991) (lf 1099008059235991647) (lf 7584210991) (lf 7584210991))) (node (node (lf 114359947870348) (lf 3383707) (lf 8707745999584586399782) (lf 114359947870348)) (node (lf 11363464596172407341076) (lf 963864889532268584) (lf 11363464596172407341076) (lf 11363464596172407341076)) (node (lf 119311307530389) (lf 6375735332) (lf 119311307530389) (lf 119311307530389)) (node (lf 16577781943) (lf 7305793433487435923464) (lf 16577781943) (lf 16577781943))) (node (node (lf 12550627475) (lf 138550009159804) (lf 945870276460675120) (lf 12550627475)) (node (lf 138001260044443) (lf 1080980470345105492) (lf 138001260044443) (lf 138001260044443)) (node (lf 53332555817045) (lf 14497079344) (lf 53332555817045) (lf 53332555817045)) (node (lf 974943) (lf 8707745985290935238668) (lf 974943) (lf 974943))) (node (node (lf 6509830169) (lf 864776894657298456) (lf 9003074058645175894072) (lf 6509830169)) (node (lf 1613893) (lf 9298140903429819285568) (lf 1613893) (lf 1613893)) (node (lf 6778560549) (lf 1099000917779185732) (lf 6778560549) (lf 6778560549)) (node (lf 3195173) (lf 7305757411287486660628) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 1204357) (lf 3211569) (lf 9002947938064399990804) (lf 1204357)) (node (lf 100617059377319) (lf 117659287601176) (lf 9002902928456405270596) (lf 100617059377319)) (node (lf 180325276237892) (lf 9298122900026426048596) (lf 180325276237892) (lf 180325276237892)) (node (lf 16175128745) (lf 118760813355082) (lf 16175128745) (lf 16175128745))) (node (node (lf 11476885643) (lf 3244381) (lf 1062957271447273508) (lf 11476885643)) (node (lf 1071961176664260750) (lf 7084333436405832597532) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 7584096337) (lf 990868890211549196) (lf 7584096337) (lf 7584096337)) (node (lf 16175194321) (lf 74770012209160) (lf 16175194321) (lf 16175194321))) (node (node (lf 1946329107) (lf 10939727896) (lf 972885283060613162) (lf 1946329107)) (node (lf 9076653869361651826838) (lf 864786797510000686) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 9002984002601856041108) (lf 14967046180) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 16846250203) (lf 9003001974662858768392) (lf 16846250203) (lf 16846250203))) (node (node (lf 121508719730843) (lf 107214598307894) (lf 9002893911361545863218) (lf 121508719730843)) (node (lf 103916399599773) (lf 819750796135940142) (lf 103916399599773) (lf 103916399599773)) (node (lf 14832803997) (lf 990889780932476978) (lf 14832803997) (lf 14832803997)) (node (lf 8658067569) (lf 1062930883167944724) (lf 8658067569) (lf 8658067569)))) (node (node (node (lf 2483101701) (lf 3408193) (lf 990883183660941348) (lf 2483101701)) (node (lf 31339370061861) (lf 100063611633688) (lf 972891882009526342) (lf 31339370061861)) (node (lf 8634058124478159274122) (lf 131949449314400) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 15906726091) (lf 1062963868517261392) (lf 15906726091) (lf 15906726091))) (node (node (lf 1155205) (lf 3178861) (lf 1062964968028782628) (lf 1155205)) (node (lf 133603213631667) (lf 8043645193033766928412) (lf 133603213631667) (lf 133603213631667)) (node (lf 133605092925651) (lf 860290892853379092) (lf 133605092925651) (lf 133605092925651)) (node (lf 16846315731) (lf 7231889363602151653384) (lf 16846315731) (lf 16846315731))) (node (node (lf 3691192343) (lf 1134996726765027356) (lf 936846584397054000) (lf 3691192343)) (node (lf 8120639529) (lf 100067101835318) (lf 8120639529) (lf 8120639529)) (node (lf 9076798002144061571222) (lf 118758396649510) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 139105067245805) (lf 1098955282677268492) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 270359) (lf 105564055994432) (lf 7674728341350577111096) (lf 270359)) (node (lf 1581247) (lf 864791192066850870) (lf 1581247) (lf 1581247)) (node (lf 12987084341976450596896) (lf 882810542942093372) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 3219847) (lf 882786895388868628) (lf 3219847) (lf 3219847)))) (node (node (node (lf 2617319431) (lf 3293511) (lf 14495907876) (lf 2617319431)) (node (lf 96218878664843) (lf 981901273039798296) (lf 1062968273274765392) (lf 96218878664843)) (node (lf 15906513037) (lf 882780300131205128) (lf 15906513037) (lf 15906513037)) (node (lf 15906726061) (lf 122610312216668) (lf 15906726061) (lf 15906726061))) (node (node (lf 13892706439) (lf 3449251) (lf 9002812839971183280166) (lf 13892706439)) (node (lf 7852154917) (lf 1080949679992864796) (lf 7852154917) (lf 7852154917)) (node (lf 51132995624981) (lf 122610043224084) (lf 51132995624981) (lf 51132995624981)) (node (lf 138554908639444) (lf 9002812823478508863496) (lf 138554908639444) (lf 138554908639444))) (node (node (lf 10330428900450345598984) (lf 117659288232022) (lf 909834881834975280) (lf 10330428900450345598984)) (node (lf 94902964506261946789871642) (lf 105564659974208) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 138003542139091) (lf 990885382885965866) (lf 138003542139091) (lf 138003542139091)) (node (lf 9445872513900345131228) (lf 6936804511016068513804) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 1826971) (lf 119859854442586) (lf 8117504242315940200504) (lf 1826971)) (node (lf 1153027620231151800) (lf 9298086860234290741312) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1990891) (lf 945863686705791044) (lf 1990891) (lf 1990891)) (node (lf 3424537) (lf 9002812830075578630164) (lf 3424537) (lf 3424537)))) (node (node (node (lf 2751668233) (lf 3490127) (lf 936849882931986468) (lf 2751668233)) (node (lf 129753983303820) (lf 774711505353768988) (lf 129753983303820) (lf 129753983303820)) (node (lf 100949364644899552838074382) (lf 76972189581324) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 16175194319) (lf 630578717843881992) (lf 16175194319) (lf 16175194319))) (node (node (lf 3422724115) (lf 3539327) (lf 8707800042780114944038) (lf 3422724115)) (node (lf 1499191) (lf 1135001675372658728) (lf 1499191) (lf 1499191)) (node (lf 134704470319301) (lf 103358321360932) (lf 134704470319301) (lf 134704470319301)) (node (lf 1693423836756623476) (lf 8707745983091911983112) (lf 1693423836756623476) (lf 1693423836756623476))) (node (node (lf 14698373275) (lf 837765199141748782) (lf 1098993765584617520) (lf 14698373275)) (node (lf 9224227824150619963546) (lf 117659287683158) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 51133398294557) (lf 134148203995184) (lf 51133398294557) (lf 51133398294557)) (node (lf 2105583) (lf 990910674673303564) (lf 2105583) (lf 2105583))) (node (node (lf 1581217) (lf 1080949679992307736) (lf 972886383780216892) (lf 1581217)) (node (lf 1026937276495052932) (lf 1080969471739166784) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 16443613413) (lf 1004417079401119814) (lf 16443613413) (lf 16443613413)) (node (lf 3326245) (lf 972880883537641492) (lf 3326245) (lf 3326245))))) (node (node (node (node (lf 1204359) (lf 3424565) (lf 990910675210174484) (lf 1204359)) (node (lf 127005875314855) (lf 11543707672) (lf 8117504248913009967172) (lf 127005875314855)) (node (lf 1663051) (lf 1080980466318442580) (lf 1663051) (lf 1663051)) (node (lf 131956832239784) (lf 1004423676739420234) (lf 131956832239784) (lf 131956832239784))) (node (node (lf 1155085) (lf 3408225) (lf 118760543928356) (lf 1155085)) (node (lf 62126769446959) (lf 8855220867485170778140) (lf 62126769446959) (lf 62126769446959)) (node (lf 16174948559) (lf 105013292859412) (lf 16174948559) (lf 16174948559)) (node (lf 1153054011731837136) (lf 882780298319003656) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 5704458261) (lf 94568940011548) (lf 972886382572257322) (lf 5704458261)) (node (lf 3825655849) (lf 95669055127598) (lf 3825655849) (lf 3825655849)) (node (lf 65426781003847) (lf 129755190755364) (lf 65426781003847) (lf 65426781003847)) (node (lf 2072701) (lf 6789068428839538032652) (lf 2072701) (lf 2072701))) (node (node (lf 103914654638221) (lf 878307492936286266) (lf 972891880667349042) (lf 103914654638221)) (node (lf 139101174472877) (lf 864786794020339758) (lf 139101174472877) (lf 139101174472877)) (node (lf 1826911) (lf 1098976173398679602) (lf 1826911) (lf 1826911)) (node (lf 8658034785) (lf 7674593213570546450452) (lf 8658034785) (lf 8658034785)))) (node (node (node (lf 4630618117) (lf 3522881) (lf 846770192460890148) (lf 4630618117)) (node (lf 10920724715757726105608) (lf 102262634922008) (lf 990910678565617734) (lf 10920724715757726105608)) (node (lf 14027415693) (lf 107764958093380) (lf 14027415693) (lf 14027415693)) (node (lf 16846250187) (lf 118761349439570) (lf 16846250187) (lf 16846250187))) (node (node (lf 10537246853) (lf 3342701) (lf 134154915053604) (lf 10537246853)) (node (lf 1089973376620322978) (lf 9298023790048298139676) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 133604958691475) (lf 882786897200971796) (lf 133604958691475) (lf 133604958691475)) (node (lf 2007157) (lf 8707628889501600137224) (lf 2007157) (lf 2007157))) (node (node (lf 14429642899) (lf 95669055676462) (lf 882806686598234160) (lf 14429642899)) (node (lf 66524816023577) (lf 963872586382098490) (lf 66524816023577) (lf 66524816023577)) (node (lf 14564376788) (lf 1098983323579875366) (lf 14564376788) (lf 14564376788)) (node (lf 139105067180221) (lf 7453250294686092181516) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 778267) (lf 113260637192270) (lf 8707746009480191049784) (lf 778267)) (node (lf 1581121) (lf 981884780768084022) (lf 1581121) (lf 1581121)) (node (lf 876647) (lf 122610043551804) (lf 876647) (lf 876647)) (node (lf 3293443) (lf 945837291111579668) (lf 3293443) (lf 3293443)))) (node (node (node (lf 10134560903) (lf 3457353) (lf 882803388063301668) (lf 10134560903)) (node (lf 102816082649227) (lf 1135023662652096536) (lf 1098997070428012626) (lf 102816082649227)) (node (lf 15906611341) (lf 945830694914506760) (lf 15906611341) (lf 15906611341)) (node (lf 139104396091565) (lf 134154915668084) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 14026924169) (lf 3219847) (lf 9002839861568947552294) (lf 14026924169)) (node (lf 7852236857) (lf 9298239962830412316700) (lf 7852236857) (lf 7852236857)) (node (lf 64327672045637) (lf 1062972117538930708) (lf 64327672045637) (lf 64327672045637)) (node (lf 8121147479) (lf 8117396129536604045320) (lf 8121147479) (lf 8121147479))) (node (node (lf 1946378251) (lf 11544060000) (lf 990899676335603760) (lf 1946378251)) (node (lf 103916399648939) (lf 981897980007891022) (lf 103916399648939) (lf 103916399648939)) (node (lf 120410684874907) (lf 105015306240048) (lf 120410684874907) (lf 120410684874907)) (node (lf 9335178535360133824700) (lf 7748461250260765179916) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 1564815) (lf 138549404860512) (lf 8117513249515194957880) (lf 1564815)) (node (lf 565315) (lf 8855392024062220468288) (lf 565315) (lf 565315)) (node (lf 1990819) (lf 122610043617348) (lf 1990819) (lf 1990819)) (node (lf 3391773) (lf 7453313349478921994260) (lf 3391773) (lf 3391773)))) (node (node (node (lf 92368171745412) (lf 3162451) (lf 1062950674377408548) (lf 92368171745412)) (node (lf 26941189349415) (lf 783720903631814684) (lf 26941189349415) (lf 26941189349415)) (node (lf 131405666967695) (lf 801717705861644300) (lf 131405666967695) (lf 131405666967695)) (node (lf 16040911055) (lf 9002641686692668473352) (lf 16040911055) (lf 16040911055))) (node (node (lf 10403094675) (lf 95668450738200) (lf 6936777505910978658346) (lf 10403094675)) (node (lf 93696104730989123407855638) (lf 819747497601056808) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 134705007239381) (lf 107764957872164) (lf 134705007239381) (lf 134705007239381)) (node (lf 1693423836756623416) (lf 8707754990291166740488) (lf 1693423836756623416) (lf 1693423836756623416))) (node (node (lf 51129237020685) (lf 963865988708352046) (lf 1098999263142838320) (lf 51129237020685)) (node (lf 35738222026781) (lf 119858310938714) (lf 35738222026781) (lf 35738222026781)) (node (lf 68725987057693) (lf 882810542271004722) (lf 68725987057693) (lf 68725987057693)) (node (lf 2056431) (lf 765693303332306964) (lf 2056431) (lf 2056431))) (node (node (lf 1368227) (lf 783718697226534936) (lf 9002947960054632546364) (lf 1368227)) (node (lf 98531217821735768159698950) (lf 963883576398102606) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 7986798631) (lf 118760544133190) (lf 7986798631) (lf 7986798631)) (node (lf 3309863) (lf 7674728321559367811092) (lf 3309863) (lf 3309863)))))) (node (node (node (node (node (lf 286725) (lf 3195179) (lf 7674737328758622568468) (lf 286725)) (node (lf 1368103) (lf 92367030124568) (lf 9003002003250161090620) (lf 1368103)) (node (lf 1035941177349128326) (lf 9298140911126400680014) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1892551) (lf 1062972120894373958) (lf 1892551) (lf 1892551))) (node (node (lf 5033385995) (lf 3424597) (lf 118759872757796) (lf 5033385995)) (node (lf 91277957943849737030778894) (lf 954857689472204828) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 8781650092566125297806) (lf 1004411577950584844) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 70926084186161) (lf 6936642379230459625480) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 12013756563) (lf 113262784528408) (lf 7674674290458467172394) (lf 12013756563)) (node (lf 101717107859607) (lf 8043708250025619996712) (lf 101717107859607) (lf 101717107859607)) (node (lf 134705007206597) (lf 111063492804644) (lf 134705007206597) (lf 134705007206597)) (node (lf 8255135803) (lf 9002947931467330224136) (lf 8255135803) (lf 8255135803))) (node (node (lf 85837127663781805736280076) (lf 1080959579020197934) (lf 7674674294856513683506) (lf 85837127663781805736280076)) (node (lf 4362575901) (lf 11543707744) (lf 4362575901) (lf 4362575901)) (node (lf 14832853205) (lf 1004413779524010034) (lf 14832853205) (lf 14832853205)) (node (lf 2023615) (lf 882786895388770324) (lf 2023615) (lf 2023615)))) (node (node (node (lf 1597579) (lf 3359035) (lf 9003074038853966594068) (lf 1597579)) (node (lf 8486322024707295297670) (lf 95663954444312) (lf 9002956971651933814852) (lf 8486322024707295297670)) (node (lf 99740291233317385788735498) (lf 1080981565830070358) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 7449976939) (lf 1004418179583852624) (lf 7449976939) (lf 7449976939))) (node (node (lf 147336437276676) (lf 3539297) (lf 118760812396580) (lf 147336437276676)) (node (lf 1369155863667154990) (lf 9297978754052024352796) (lf 1369155863667154990) (lf 1369155863667154990)) (node (lf 63228026183699) (lf 1004393986301149204) (lf 63228026183699) (lf 63228026183699)) (node (lf 7718199347) (lf 1098953083654012936) (lf 7718199347) (lf 7718199347))) (node (node (lf 954848892909928580) (lf 837759151358033948) (lf 972891880130478122) (lf 954848892909928580)) (node (lf 66524816023607) (lf 864791195556511798) (lf 66524816023607) (lf 66524816023607)) (node (lf 119311441748119) (lf 860285396503117862) (lf 119311441748119) (lf 119311441748119)) (node (lf 68727329366077) (lf 801717702841630732) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 6936696433977169445004) (lf 954868679756480547) (lf 9003001997752602951730) (lf 6936696433977169445004)) (node (lf 1135012671898730652) (lf 954858786567913518) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 1827035) (lf 909828286174543928) (lf 1827035) (lf 1827035)) (node (lf 17249050865) (lf 7453250299084138692628) (lf 17249050865) (lf 17249050865)))) (node (node (node (lf 10000343173) (lf 3260741) (lf 97859890708516) (lf 10000343173)) (node (lf 12416524425) (lf 1080969471201902616) (lf 9003074066341757288518) (lf 12416524425)) (node (lf 14832722061) (lf 666607518017028104) (lf 14832722061) (lf 14832722061)) (node (lf 1639371844329750628) (lf 1062964968028889170) (lf 1639371844329750628) (lf 1639371844329750628))) (node (node (lf 1171595) (lf 3482023) (lf 7674611237864660615206) (lf 1171595)) (node (lf 3825623077) (lf 954848889352650780) (lf 3825623077) (lf 3825623077)) (node (lf 8043744303020015894674) (lf 1004413777510744084) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 139104664576213) (lf 891787497708060680) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 31337759301641) (lf 107214867365946) (lf 1098979471933243440) (lf 31337759301641)) (node (lf 12886417590) (lf 1135009372222488634) (lf 12886417590) (lf 12886417590)) (node (lf 1794139) (lf 882798991828877354) (lf 1794139) (lf 1794139)) (node (lf 141304224653533) (lf 891789696731316236) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 1319063) (lf 116561319559252) (lf 8117459206319666413624) (lf 1319063)) (node (lf 96718788228421268288241696) (lf 9298023806540972556346) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 1990885) (lf 891820484734795844) (lf 1990885) (lf 1990885)) (node (lf 3195149) (lf 6789203541226405904404) (lf 3195149) (lf 3195149)))) (node (node (node (lf 11208417415) (lf 3244363) (lf 990889780730806308) (lf 11208417415)) (node (lf 8633913991695749628042) (lf 1135026961187029016) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 1062970471896088716) (lf 1004423672310235144) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 9298240007368016167084) (lf 1098999268176199772) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 87970460827784) (lf 3506557) (lf 7674728331454972461094) (lf 87970460827784)) (node (lf 7852236837) (lf 864785697729937448) (lf 7852236837) (lf 7852236837)) (node (lf 121510599237843) (lf 122606686879780) (lf 121510599237843) (lf 121510599237843)) (node (lf 16577880279) (lf 8117414143935113560072) (lf 16577880279) (lf 16577880279))) (node (node (lf 10537361547) (lf 11544060024) (lf 1098987168514752560) (lf 10537361547)) (node (lf 102816351084699) (lf 963886880033259604) (lf 102816351084699) (lf 102816351084699)) (node (lf 9224371956933029609626) (lf 111057050353712) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 1007735) (lf 9002857861673805905932) (lf 1007735) (lf 1007735))) (node (node (lf 4362346525) (lf 94568469200920) (lf 1098997068683182136) (lf 4362346525)) (node (lf 1630403) (lf 981890278326222912) (lf 1630403) (lf 1630403)) (node (lf 7315693605) (lf 1062957271447494724) (lf 7315693605) (lf 7315693605)) (node (lf 3440927) (lf 8707691946493453205524) (lf 3440927) (lf 3440927))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3359023) (lf 972888580119150612) (lf 77978150488493595035746308)) (node (lf 88858040197222780681601030) (lf 105564659515416) (lf 972886384317087812) (lf 88858040197222780681601030)) (node (lf 4765294601) (lf 1080977168320561230) (lf 4765294601) (lf 4765294601)) (node (lf 16577781959) (lf 936859779543466058) (lf 16577781959) (lf 16577781959))) (node (node (lf 11476770955) (lf 3391835) (lf 891820483057057828) (lf 11476770955)) (node (lf 131403384938639) (lf 1080958479038808092) (lf 131403384938639) (lf 131403384938639)) (node (lf 6510223439) (lf 118760074739724) (lf 6510223439) (lf 6510223439)) (node (lf 13577380161132323012656) (lf 972858892499451912) (lf 13577380161132323012656) (lf 13577380161132323012656))) (node (node (lf 1220629) (lf 117660831105048) (lf 7305793452179133595690) (lf 1220629)) (node (lf 7010591510958326464662) (lf 92367030583336) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 9003002018649834406084) (lf 115455096930340) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 16980598971) (lf 1062968268442927112) (lf 16980598971) (lf 16980598971))) (node (node (lf 103914386186389) (lf 1135002774548742190) (lf 972880885550907442) (lf 103914386186389)) (node (lf 106115557187757) (lf 138550008840312) (lf 106115557187757) (lf 106115557187757)) (node (lf 14832853149) (lf 118759201955890) (lf 14832853149) (lf 14832853149)) (node (lf 9445859000902036996286) (lf 945837291111481364) (lf 9445859000902036996286) (lf 9445859000902036996286)))) (node (node (node (lf 1089541) (lf 3522875) (lf 936839987327189028) (lf 1089541)) (node (lf 31339370061863) (lf 954863182198259736) (lf 9003002007648207601732) (lf 31339370061863)) (node (lf 15772377291) (lf 1135026961187078234) (lf 15772377291) (lf 15772377291)) (node (lf 7181262891) (lf 990906273606893648) (lf 7181262891) (lf 7181262891))) (node (node (lf 11610988683) (lf 3309923) (lf 1098992666072973348) (lf 11610988683)) (node (lf 3959840787) (lf 7600923335263932383260) (lf 3959840787) (lf 3959840787)) (node (lf 102158438020455122562727954) (lf 801722103908155412) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 16443662515) (lf 8117315064743311228936) (lf 16443662515) (lf 16443662515))) (node (node (lf 116558702747780) (lf 963877533110681628) (lf 828760191729549360) (lf 116558702747780)) (node (lf 4362543129) (lf 981884785868357686) (lf 4362543129) (lf 4362543129)) (node (lf 118211661586583) (lf 882796792805621798) (lf 118211661586583) (lf 118211661586583)) (node (lf 114852675792889672658419772) (lf 945832893064970252) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 8117414155484147122316) (lf 981891934036115520) (lf 972880885953560632) (lf 8117414155484147122316)) (node (lf 516155) (lf 7822284278442500816950) (lf 516155) (lf 516155)) (node (lf 12986944728738600452128) (lf 122610043519032) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 3162371) (lf 801722100888240148) (lf 3162371) (lf 3162371)))) (node (node (node (lf 13221666949) (lf 3211591) (lf 108856349163556) (lf 13221666949)) (node (lf 10994736874783047434250) (lf 113256140750872) (lf 972892982192259152) (lf 10994736874783047434250)) (node (lf 14027366541) (lf 860288693024784392) (lf 14027366541) (lf 14027366541)) (node (lf 139104396091627) (lf 1099000918718709842) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 11745222795) (lf 3375481) (lf 118758396264486) (lf 11745222795)) (node (lf 4094058517) (lf 8855419025868775440412) (lf 4094058517) (lf 4094058517)) (node (lf 1744981) (lf 1004418175557320724) (lf 1744981) (lf 1744981)) (node (lf 138554908754132) (lf 1062924286098276360) (lf 138554908754132) (lf 138554908754132))) (node (node (lf 10330320810210796666888) (lf 113261241720910) (lf 990895278289027120) (lf 10330320810210796666888)) (node (lf 1531963) (lf 981890283426496576) (lf 1531963) (lf 1531963)) (node (lf 104576584825608357357961242) (lf 118760074985514) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 139104664527037) (lf 972875385442549772) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 1269911) (lf 117658683703382) (lf 972888582535069752) (lf 1269911)) (node (lf 141300197728441) (lf 927847082797678656) (lf 141300197728441) (lf 141300197728441)) (node (lf 1990887) (lf 936856480001851455) (lf 1990887) (lf 1990887)) (node (lf 3326221) (lf 7674647256766074994708) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1122313) (lf 3359055) (lf 882806686598234148) (lf 1122313)) (node (lf 130304812884109) (lf 131949449314328) (lf 130304812884109) (lf 130304812884109)) (node (lf 61028331806791) (lf 860268902083624972) (lf 61028331806791) (lf 61028331806791)) (node (lf 7449731119) (lf 1099008066416705644) (lf 7449731119) (lf 7449731119))) (node (node (lf 114359947870344) (lf 3408255) (lf 9002893904764476096550) (lf 114359947870344)) (node (lf 11363716799950966112292) (lf 94569275064360) (lf 11363716799950966112292) (lf 11363716799950966112292)) (node (lf 121510330785989) (lf 105015306240036) (lf 121510330785989) (lf 121510330785989)) (node (lf 16577650871) (lf 7674728314962298044424) (lf 16577650871) (lf 16577650871))) (node (node (lf 14698111123) (lf 138551552737404) (lf 118761215098928) (lf 14698111123)) (node (lf 7010609527555859234970) (lf 116559776251988) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 68725987057755) (lf 14967046192) (lf 68725987057755) (lf 68725987057755)) (node (lf 115457138689183988937637950) (lf 972886380558991372) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 6510092321) (lf 954848888546885656) (lf 7674728343549600366652) (lf 6510092321)) (node (lf 11953940565910645915652) (lf 1080969471202164800) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 1941733) (lf 909835982755938374) (lf 1941733) (lf 1941733)) (node (lf 3227941) (lf 7453331363877431509012) (lf 3227941) (lf 3227941))))) (node (node (node (node (lf 1335429) (lf 3244337) (lf 972892978165727252) (lf 1335429)) (node (lf 96218610196615) (lf 119858310889496) (lf 7674755369545411149892) (lf 96218610196615)) (node (lf 1477224662940811272) (lf 981901273442500692) (lf 1477224662940811272) (lf 1477224662940811272)) (node (lf 16175112361) (lf 118760812568650) (lf 16175112361) (lf 16175112361))) (node (node (lf 13624369291) (lf 3277149) (lf 1098986069003108388) (lf 13624369291)) (node (lf 1071961176664227982) (lf 7600842270470639566876) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1513271053890756686) (lf 1004423672578670604) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 17248952557) (lf 801715503818375176) (lf 17248952557) (lf 17248952557))) (node (node (lf 46731190509587) (lf 8053612568) (lf 8707746001783609655338) (lf 46731190509587)) (node (lf 9076653868811560468630) (lf 927837192293302318) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 9003002017000365523092) (lf 120959097602084) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16846250171) (lf 9003074032256896827400) (lf 16846250171) (lf 16846250171))) (node (node (lf 88521223348365) (lf 107214598504502) (lf 972886383109128242) (lf 88521223348365)) (node (lf 139100906021037) (lf 819750797746552878) (lf 139100906021037) (lf 139100906021037)) (node (lf 139103053717661) (lf 1004423675128807474) (lf 139103053717661) (lf 139103053717661)) (node (lf 8658067553) (lf 1098959680723779604) (lf 8658067553) (lf 8658067553)))) (node (node (node (lf 4630585349) (lf 3440961) (lf 1098969576328445988) (lf 4630585349)) (node (lf 26940786647049) (lf 864793387331960856) (lf 8707800060372300988486) (lf 26940786647049)) (node (lf 14027415749) (lf 1135039055815114848) (lf 14027415749) (lf 14027415749)) (node (lf 15906726059) (lf 1098992666073096272) (lf 15906726059) (lf 15906726059))) (node (node (lf 11611119757) (lf 3244397) (lf 1098993765584617508) (lf 11611119757)) (node (lf 133602945163411) (lf 864776896805077020) (lf 133602945163411) (lf 133602945163411)) (node (lf 118211795902611) (lf 846758100181942292) (lf 118211795902611) (lf 118211795902611)) (node (lf 16846315699) (lf 7453250292487068925960) (lf 16846315699) (lf 16846315699))) (node (node (lf 5838675991) (lf 94569275613224) (lf 118759201587248) (lf 5838675991)) (node (lf 8120639513) (lf 1135007173199233078) (lf 8120639513) (lf 8120639513)) (node (lf 9076798002144061472918) (lf 122610043371558) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 139105067245789) (lf 6789149493632830849036) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 270351) (lf 107215269593152) (lf 7748515317645549535288) (lf 270351)) (node (lf 1564859) (lf 9298023804341949300790) (lf 1564859) (lf 1564859)) (node (lf 843877) (lf 882808887433527356) (lf 843877) (lf 843877)) (node (lf 3227907) (lf 891794094777827348) (lf 3227907) (lf 3227907)))) (node (node (node (lf 4764803079) (lf 3342663) (lf 134148203610148) (lf 4764803079)) (node (lf 129204361732267) (lf 116554675683352) (lf 1098997070293794896) (lf 129204361732267)) (node (lf 15906611397) (lf 891787499385962504) (lf 15906611397) (lf 15906611397)) (node (lf 139104396091621) (lf 129756869156972) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 13892968591) (lf 3506553) (lf 7674674288259443916838) (lf 13892968591)) (node (lf 7852154901) (lf 85769960816668) (lf 7852154901) (lf 7852154901)) (node (lf 64327135158341) (lf 990873288258060308) (lf 64327135158341) (lf 64327135158341)) (node (lf 2023543) (lf 7231952413996934955016) (lf 2023543) (lf 2023543))) (node (node (lf 10330428900450345582600) (lf 117660831809622) (lf 936856480001851440) (lf 10330428900450345582600)) (node (lf 94905178124558541550665770) (lf 1135012670757371968) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 121510733439131) (lf 1004423674591936554) (lf 121510733439131) (lf 121510733439131)) (node (lf 9445872513900345131196) (lf 7231952416195958210572) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 1237135) (lf 119859854639194) (lf 8707800052675719594040) (lf 1237135)) (node (lf 9445602264933595545760) (lf 7896161332227578953792) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 1925315) (lf 945863680263340100) (lf 1925315) (lf 1925315)) (node (lf 3473689) (lf 6936804515414115024916) (lf 3473689) (lf 3473689)))) (node (node (node (lf 9740061028098481635332) (lf 3211601) (lf 945857082320945188) (lf 9740061028098481635332)) (node (lf 1062952877763674252) (lf 6420223628153316507676) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 114912858300615) (lf 1004393985764278284) (lf 114912858300615) (lf 114912858300615)) (node (lf 16175194287) (lf 6789032397843495747592) (lf 16175194287) (lf 16175194287))) (node (node (lf 5570207763) (lf 107212852920344) (lf 9002947947960004640806) (lf 5570207763)) (node (lf 31339772796967) (lf 6715398561528040243240) (lf 31339772796967) (lf 31339772796967)) (node (lf 117112149942421) (lf 105015977410596) (lf 117112149942421) (lf 117112149942421)) (node (lf 13872528070710259515448) (lf 9002893888271801679880) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 8043618171440365453450) (lf 864786796906020910) (lf 120960775323696) (lf 8043618171440365453450)) (node (lf 9224227823600260169882) (lf 1080981569856733270) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 68725718605853) (lf 860288695843356722) (lf 68725718605853) (lf 68725718605853)) (node (lf 2105567) (lf 1098997065730392076) (lf 2105567) (lf 2105567))) (node (node (lf 303139) (lf 85769960259608) (lf 972888582803505212) (lf 303139)) (node (lf 1630279) (lf 9298239982621621616704) (lf 1630279) (lf 1630279)) (node (lf 15906676933) (lf 945864779774967878) (lf 15906676933) (lf 15906676933)) (node (lf 3162407) (lf 8117414150532183326740) (lf 3162407) (lf 3162407))))) (node (node (node (node (lf 1335431) (lf 3359031) (lf 1062968269248233492) (lf 1335431)) (node (lf 100617059360903) (lf 138550008840216) (lf 8707800059272789360708) (lf 100617059360903)) (node (lf 12175328519692063694914) (lf 116556286394452) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 15436906664) (lf 1062960569982378058) (lf 15436906664) (lf 15436906664))) (node (node (lf 1206980094170578948) (lf 3440993) (lf 990900775847247908) (lf 1206980094170578948)) (node (lf 62126769446953) (lf 783712105122873372) (lf 62126769446953) (lf 62126769446953)) (node (lf 1974481) (lf 81370236092436) (lf 1974481) (lf 1974481)) (node (lf 1990771) (lf 891787497707962376) (lf 1990771) (lf 1990771))) (node (node (lf 5704491029) (lf 107213927710748) (lf 7674755355251759988778) (lf 5704491029)) (node (lf 3825655833) (lf 1080959579624177710) (lf 3825655833) (lf 3825655833)) (node (lf 12618104422856248672278) (lf 129749620613156) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 68727732084845) (lf 6936642381429482881036) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 103914386137229) (lf 981891933633462330) (lf 9002947954557074407474) (lf 103914386137229)) (node (lf 139101174472861) (lf 9298023799943902789678) (lf 139101174472861) (lf 139101174472861)) (node (lf 794719) (lf 1099000916571226162) (lf 794719) (lf 794719)) (node (lf 8658034753) (lf 972868788909555732) (lf 8658034753) (lf 8658034753)))) (node (node (node (lf 2483200005) (lf 3547567) (lf 909820588183601188) (lf 2483200005)) (node (lf 10920724719606218145800) (lf 927847081589604376) (lf 1062968272603676742) (lf 10920724719606218145800)) (node (lf 14832722117) (lf 14497079391) (lf 14832722117) (lf 14832722117)) (node (lf 16846250155) (lf 122610043732050) (lf 16846250155) (lf 16846250155))) (node (node (lf 11610988677) (lf 3285391) (lf 1062970465587003428) (lf 11610988677)) (node (lf 1089971177395601554) (lf 8043708243428550230044) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 133605361377491) (lf 1004410478975811604) (lf 133605361377491) (lf 133605361377491)) (node (lf 68727597867093) (lf 9002776794681489833992) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 12282159239) (lf 107214062059566) (lf 891813885987192880) (lf 12282159239)) (node (lf 66524279021593) (lf 981886984891613242) (lf 66524279021593) (lf 66524279021593)) (node (lf 14564376788) (lf 1098969576328912934) (lf 14564376788) (lf 14564376788)) (node (lf 139105067049149) (lf 972870987395973132) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 188431) (lf 113262784675918) (lf 9002893914660080746552) (lf 188431)) (node (lf 35738222010417) (lf 1080963973644025910) (lf 35738222010417) (lf 35738222010417)) (node (lf 942187) (lf 990895278490615868) (lf 942187) (lf 942187)) (node (lf 3318163) (lf 118757188304916) (lf 3318163) (lf 3318163)))) (node (node (node (lf 11208302727) (lf 3490121) (lf 891810587452260388) (lf 11208302727)) (node (lf 6862972516324592599178) (lf 117655797940248) (lf 9003002015344788996178) (lf 6862972516324592599178)) (node (lf 1062970472298791108) (lf 118760074706952) (lf 1062970472298791108) (lf 1062970472298791108)) (node (lf 16175177901) (lf 134154915053663) (lf 16175177901) (lf 16175177901))) (node (node (lf 10805682313) (lf 3375485) (lf 972880884745601062) (lf 10805682313)) (node (lf 3825508373) (lf 1134992876326813724) (lf 3825508373) (lf 3825508373)) (node (lf 51132995510293) (lf 1098983322371915796) (lf 51132995510293) (lf 51132995510293)) (node (lf 8121147447) (lf 8707691939896383438856) (lf 8121147447) (lf 8121147447))) (node (node (lf 3959660571) (lf 13087637600) (lf 1062957271447273520) (lf 3959660571)) (node (lf 103916399648923) (lf 113261241172046) (lf 103916399648923) (lf 103916399648923)) (node (lf 138003407790235) (lf 105015708942384) (lf 138003407790235) (lf 138003407790235)) (node (lf 9445872510601273245884) (lf 972878683977482252) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 1826959) (lf 138551552344160) (lf 8707809059874974351416) (lf 1826959)) (node (lf 581699) (lf 954868682172563520) (lf 581699) (lf 581699)) (node (lf 8929278100447367282850) (lf 990899682979577924) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3440925) (lf 7674674278363839266836) (lf 3440925) (lf 3440925)))) (node (node (node (lf 1138699) (lf 3195219) (lf 1098979471933243428) (lf 1138699)) (node (lf 61026184060971) (lf 819749700650844188) (lf 61026184060971) (lf 61026184060971)) (node (lf 131405532717255) (lf 846753702135431180) (lf 131405532717255) (lf 131405532717255)) (node (lf 16040911023) (lf 666607514057605128) (lf 16040911023) (lf 16040911023))) (node (node (lf 12013707411) (lf 107214061027352) (lf 7453286339975785627690) (lf 12013707411)) (node (lf 93696104730989123407757334) (lf 819747499211669544) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 121510599237781) (lf 107758515421220) (lf 121510599237781) (lf 121510599237781)) (node (lf 1693423836756607032) (lf 972888579313844232) (lf 1693423836756607032) (lf 1693423836756607032))) (node (node (lf 51131384569877) (lf 963877534318641198) (lf 1099008059235991600) (lf 51131384569877)) (node (lf 68723839311931) (lf 1080983768879988826) (lf 68723839311931) (lf 68723839311931)) (node (lf 68725718556701) (lf 882803389875388466) (lf 68725718556701) (lf 68725718556701)) (node (lf 2056415) (lf 81367081975828) (lf 2056415) (lf 2056415))) (node (node (lf 1400995) (lf 864783491727163416) (lf 9002956967253887303740) (lf 1400995)) (node (lf 127008023109831) (lf 8855401038958056620110) (lf 127008023109831) (lf 127008023109831)) (node (lf 6912794663) (lf 122610043633734) (lf 6912794663) (lf 6912794663)) (node (lf 3424553) (lf 7748515297854340235284) (lf 3424553) (lf 3424553)))))) (node (node (node (node (node (lf 90119) (lf 3260715) (lf 972886381095862292) (lf 90119)) (node (lf 30239724216359) (lf 95669054717976) (lf 9003074060844199149628) (lf 30239724216359)) (node (lf 1035945575395639430) (lf 1080977167783559246) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1892519) (lf 1098987173548294214) (lf 1892519) (lf 1892519))) (node (node (lf 5033517067) (lf 3359063) (lf 990895278289027108) (lf 5033517067)) (node (lf 96218744414351) (lf 963864888726962204) (lf 96218744414351) (lf 96218744414351)) (node (lf 8781650092566125265038) (lf 909804096918732812) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 62129722499121) (lf 7231790284410349322248) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 14161240211) (lf 116559171977240) (lf 972878685990748202) (lf 14161240211)) (node (lf 135802102669479) (lf 927833888658145320) (lf 135802102669479) (lf 135802102669479)) (node (lf 121510330671253) (lf 111057050353700) (lf 121510330671253) (lf 121510330671253)) (node (lf 16980599027) (lf 972892977360420872) (lf 16980599027) (lf 16980599027))) (node (node (lf 85837127663780156267462668) (lf 1080971124630487086) (lf 972878686527619122) (lf 85837127663780156267462668)) (node (lf 8389140541) (lf 138550008840288) (lf 8389140541) (lf 8389140541)) (node (lf 139103053766869) (lf 936846585403932722) (lf 139103053766869) (lf 139103053766869)) (node (lf 1958111) (lf 891794094777729044) (lf 1958111) (lf 1958111)))) (node (node (node (lf 1335443) (lf 3391803) (lf 91262686642212) (lf 1335443)) (node (lf 1384489) (lf 1080959575597105176) (lf 990910678431400004) (lf 1384489)) (node (lf 14698537163) (lf 1135024762163822678) (lf 14698537163) (lf 14698537163)) (node (lf 7315742795) (lf 118761216008272) (lf 7315742795) (lf 7315742795))) (node (node (lf 10537246859) (lf 3162467) (lf 1098989367538040868) (lf 10537246859)) (node (lf 1369155863667154984) (lf 7084387479601361141788) (lf 1369155863667154984) (lf 1369155863667154984)) (node (lf 102158438020456222141603906) (lf 1004396185324437524) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 16577896691) (lf 7231871349203642138632) (lf 16577896691) (lf 16577896691))) (node (node (lf 116558702747794) (lf 864780749122306076) (lf 8707800044979138199594) (lf 116558702747794)) (node (lf 31339772715033) (lf 927841590339813430) (lf 31339772715033) (lf 31339772715033)) (node (lf 135804250415303) (lf 1004400584578973734) (lf 135804250415303) (lf 135804250415303)) (node (lf 68727329235005) (lf 828739301008506892) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 8117288054694580748428) (lf 954868679756505152) (lf 9003074055346641010738) (lf 8117288054694580748428)) (node (lf 1135011022429847708) (lf 9298113871936450363438) (lf 1135011022429847708) (lf 1135011022429847708)) (node (lf 1827031) (lf 936849883938816056) (lf 1827031) (lf 1827031)) (node (lf 17249050817) (lf 7674611227969055965204) (lf 17249050817) (lf 17249050817)))) (node (node (node (lf 13221568645) (lf 3293509) (lf 101158828245028) (lf 13221568645)) (node (lf 101166412513416) (lf 105561169854488) (lf 972892981789605962) (lf 101166412513416)) (node (lf 15906463885) (lf 105012487553032) (lf 15906463885) (lf 15906463885)) (node (lf 1639378441600868458) (lf 1062972121699680338) (lf 1639378441600868458) (lf 1639378441600868458))) (node (node (lf 1171591) (lf 3506545) (lf 801731996492890150) (lf 1171591)) (node (lf 3825623061) (lf 8855392004271011168284) (lf 3825623061) (lf 3825623061)) (node (lf 8929188018558074372242) (lf 936830092729516052) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 139104664461525) (lf 909801896485978120) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 31337759285257) (lf 105564660326464) (lf 882808885621522480) (lf 31337759285257)) (node (lf 12416630952) (lf 927847087897952320) (lf 12416630952) (lf 12416630952)) (node (lf 51133398278219) (lf 1004411579963850794) (lf 51133398278219) (lf 51133398278219)) (node (lf 141304224653501) (lf 118756651433996) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 1319055) (lf 116561319755860) (lf 8707755016679445807160) (lf 1319055)) (node (lf 96718788228421268288176160) (lf 927843784262795322) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 1876163) (lf 1004411581708681284) (lf 1876163) (lf 1876163)) (node (lf 3244301) (lf 6936777493816350752788) (lf 3244301) (lf 3244301)))) (node (node (node (lf 13355901063) (lf 3260747) (lf 1062947375842476068) (lf 13355901063)) (node (lf 103915460059277) (lf 131948912312344) (lf 103915460059277) (lf 103915460059277)) (node (lf 1062970472298741900) (lf 1062924286098661384) (lf 1062970472298741900) (lf 1062970472298741900)) (node (lf 1957999) (lf 1098999263142862940) (lf 1957999) (lf 1957999))) (node (node (lf 936836692953890952) (lf 3539325) (lf 972885282792177702) (lf 936836692953890952)) (node (lf 7852236821) (lf 927836092513239080) (lf 7852236821) (lf 7852236821)) (node (lf 119311307530437) (lf 105014769303588) (lf 119311307530437) (lf 119311307530437)) (node (lf 16577880247) (lf 8707709954294892953608) (lf 16577880247) (lf 16577880247))) (node (node (lf 12550643867) (lf 11543707715) (lf 118760812396592) (lf 12550643867)) (node (lf 138001260109995) (lf 981901278542774356) (lf 138001260109995) (lf 138001260109995)) (node (lf 9224371956382669815962) (lf 114355585286192) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 1007711) (lf 7305793435686459179020) (lf 1007711) (lf 1007711))) (node (node (lf 6509830173) (lf 783712100156669976) (lf 8707854095871248138296) (lf 6509830173)) (node (lf 1663171) (lf 8855419045659984740416) (lf 1663171) (lf 1663171)) (node (lf 7852564549) (lf 1098986074036666436) (lf 7852564549) (lf 7852564549)) (node (lf 3490079) (lf 9002839851673342902292) (lf 3490079) (lf 3490079))))) (node (node (node (node (lf 1106053) (lf 3522863) (lf 9002920916466635718676) (lf 1106053)) (node (lf 88859811084653856798556166) (lf 113261241024536) (lf 8117459212916736180292) (lf 88859811084653856798556166)) (node (lf 5436399625) (lf 8043744303011894837332) (lf 5436399625) (lf 5436399625)) (node (lf 16577781927) (lf 945866978798223434) (lf 16577781927) (lf 16577781927))) (node (node (lf 13624254603) (lf 3490139) (lf 936856480001851428) (lf 13624254603)) (node (lf 855780147877691534) (lf 94568469954588) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 7583965263) (lf 118756651819020) (lf 7583965263) (lf 7583965263)) (node (lf 16175194349) (lf 8117233999950018412552) (lf 16175194349) (lf 16175194349))) (node (node (lf 1677893651) (lf 119859854393368) (lf 7453367404769078444074) (lf 1677893651)) (node (lf 9076653869361651925158) (lf 819750801236213806) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 8117540287063797563540) (lf 14497079332) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 16846315739) (lf 1098997065461956616) (lf 16846315739) (lf 16846315739))) (node (node (lf 121506572230805) (lf 878307492667850806) (lf 9002857882564526833714) (lf 121506572230805)) (node (lf 106115557187741) (lf 6863008546213539004462) (lf 106115557187741) (lf 106115557187741)) (node (lf 139103053766813) (lf 122610043469874) (lf 139103053766813) (lf 139103053766813)) (node (lf 2105473) (lf 118757188206612) (lf 2105473) (lf 2105473)))) (node (node (node (lf 872488965) (lf 3350935) (lf 945847186716147748) (lf 872488965)) (node (lf 26940786663433) (lf 100062001020952) (lf 9003074065242245660740) (lf 26940786663433)) (node (lf 14698504331) (lf 9298239996915272777818) (lf 14698504331) (lf 14698504331)) (node (lf 16040960235) (lf 1004423677142073424) (lf 16040960235) (lf 16040960235))) (node (node (lf 10537246853) (lf 3342691) (lf 118761349333028) (lf 10537246853)) (node (lf 7718002739) (lf 7822284264148849655836) (lf 7718002739) (lf 7718002739)) (node (lf 102158438020456222074355730) (lf 1004400583371014164) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 16577880275) (lf 8707610875103090622472) (lf 16577880275) (lf 16577880275))) (node (node (lf 1237015) (lf 107212853477404) (lf 846774590507466800) (lf 1237015)) (node (lf 8120705081) (lf 100067101638710) (lf 8120705081) (lf 8120705081)) (node (lf 9076798002144061571270) (lf 936839988334166054) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 114852675792889672658288700) (lf 118756651335692) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 8117414157133615890572) (lf 107215269396544) (lf 8117414170323392626744) (lf 8117414157133615890572)) (node (lf 516151) (lf 864791190456238134) (lf 516151) (lf 516151)) (node (lf 12987084341976450695200) (lf 1098983324787834936) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 3187075) (lf 828743699055116308) (lf 3187075) (lf 3187075)))) (node (node (node (lf 882786900221427845) (lf 3227975) (lf 111055640854564) (lf 882786900221427845)) (node (lf 10994736881380117200906) (lf 1080977167783411736) (lf 8707809073069113884752) (lf 10994736881380117200906)) (node (lf 15906611409) (lf 828737104602660872) (lf 15906611409) (lf 15906611409)) (node (lf 16175177963) (lf 120960776134748) (lf 16175177963) (lf 16175177963))) (node (node (lf 13892706443) (lf 3408249) (lf 1098969576328527910) (lf 13892706443)) (node (lf 7852236851) (lf 981870488727535644) (lf 7852236851) (lf 7852236851)) (node (lf 51132995625029) (lf 118760074805268) (lf 51132995625029) (lf 51132995625029)) (node (lf 134706416615636) (lf 6789203534629336137736) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 10330428900450345598996) (lf 116559776604244) (lf 1098981670956531760) (lf 10330428900450345598996)) (node (lf 33539064487979) (lf 105564659777600) (lf 33539064487979) (lf 33539064487979)) (node (lf 104576584825608357357895706) (lf 118758665084970) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 139104664395965) (lf 8117369110137863028748) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 1269903) (lf 117660831187030) (lf 9002920936257845018680) (lf 1269903)) (node (lf 141300197728417) (lf 8855365002464456196160) (lf 141300197728417) (lf 141300197728417)) (node (lf 1892547) (lf 936856487451033668) (lf 1892547) (lf 1892547)) (node (lf 3375385) (lf 7748434233061047418900) (lf 3375385) (lf 3375385)))) (node (node (node (lf 1677795335) (lf 3440975) (lf 891813885987192868) (lf 1677795335)) (node (lf 103365704237196) (lf 1135039055815114776) (lf 103365704237196) (lf 103365704237196)) (node (lf 100949364644900102929465358) (lf 666609717040283660) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16175194347) (lf 5460866824533992112136) (lf 16175194347) (lf 16175194347))) (node (node (lf 114359947853960) (lf 3441023) (lf 972886382303821862) (lf 114359947853960)) (node (lf 11363716799950966112276) (lf 1080958479844114472) (lf 11363716799950966112276) (lf 11363716799950966112276)) (node (lf 134705007206611) (lf 122607492284452) (lf 134705007206611) (lf 134705007206611)) (node (lf 1112522164304265398) (lf 972885280778911752) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 12550627467) (lf 819750800632234030) (lf 1098992666072973360) (lf 12550627467)) (node (lf 9224227824150620029098) (lf 1135023665873649748) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 53332555816989) (lf 122610311200816) (lf 53332555816989) (lf 53332555816989)) (node (lf 2105595) (lf 972891878117212172) (lf 2105595) (lf 2105595))) (node (node (lf 1319069) (lf 981870486713761816) (lf 972885284268572732) (lf 1319069)) (node (lf 15369674949) (lf 105561170116672) (lf 15369674949) (lf 15369674949)) (node (lf 2007269) (lf 1004413780866187334) (lf 2007269) (lf 2007269)) (node (lf 3260709) (lf 7674692292762348781588) (lf 3260709) (lf 3260709))))) (node (node (node (node (lf 1597573) (lf 3326257) (lf 8117513229723985657876) (lf 1597573)) (node (lf 127005338443943) (lf 11543511064) (lf 972888583340376132) (lf 127005338443943)) (node (lf 180325276237832) (lf 8855419056655101018196) (lf 180325276237832) (lf 180325276237832)) (node (lf 16108011748) (lf 122610043666506) (lf 16108011748) (lf 16108011748))) (node (node (lf 13624500363) (lf 3318163) (lf 936857579513495588) (lf 13624500363)) (node (lf 35737416622121) (lf 7822203199355556839452) (lf 35737416622121) (lf 35737416622121)) (node (lf 16174948559) (lf 1062926485121916940) (lf 16174948559) (lf 16174948559)) (node (lf 16175177937) (lf 828737101985251336) (lf 16175177937) (lf 16175177937))) (node (node (lf 1946361877) (lf 13087211544) (lf 7453376411968333201450) (lf 1946361877)) (node (lf 1515577) (lf 954858790057574446) (lf 1515577) (lf 1515577)) (node (lf 9003002018649834291348) (lf 120952655151140) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 16846119099) (lf 666609713080860684) (lf 16846119099) (lf 16846119099))) (node (node (lf 103914654638229) (lf 1135014320695902262) (lf 9002902918560800620594) (lf 103914654638229)) (node (lf 139100906021021) (lf 9297978763947629002798) (lf 139100906021021) (lf 139100906021021)) (node (lf 16980353181) (lf 1062972119552196658) (lf 16980353181) (lf 16980353181)) (node (lf 8658067521) (lf 6789149498030877360148) (lf 8658067521) (lf 8658067521)))) (node (node (node (lf 1409392645) (lf 3473729) (lf 801734195516096548) (lf 1409392645)) (node (lf 31338833158153) (lf 954865381221548056) (lf 972892981521170502) (lf 31338833158153)) (node (lf 14832771275) (lf 138546787582048) (lf 14832771275) (lf 14832771275)) (node (lf 16040943819) (lf 1099000918584492112) (lf 16040943819) (lf 16040943819))) (node (node (lf 1286285) (lf 3260781) (lf 120960775323684) (lf 1286285)) (node (lf 133603213598867) (lf 8855301932278463594524) (lf 133603213598867) (lf 133603213598867)) (node (lf 133605361361107) (lf 1004406080929234964) (lf 133605361361107) (lf 133605361361107)) (node (lf 16309182643) (lf 7674611221371986198536) (lf 16309182643) (lf 16309182643))) (node (node (lf 5838921751) (lf 878301994170105896) (lf 1098976173398310960) (lf 5838921751)) (node (lf 35737953443865) (lf 864793394579767354) (lf 35737953443865) (lf 35737953443865)) (node (lf 9076798001593970114710) (lf 1004423674323501094) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 139105067245757) (lf 7231871351402665394188) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 778273) (lf 1135012670153392192) (lf 972885284000137272) (lf 778273)) (node (lf 1564855) (lf 927841585239539766) (lf 1564855) (lf 1564855)) (node (lf 876645) (lf 936852082962071612) (lf 876645) (lf 876645)) (node (lf 3252619) (lf 909808493555744788) (lf 3252619) (lf 3252619)))) (node (node (node (lf 4765048839) (lf 3375433) (lf 828760191729549348) (lf 4765048839)) (node (lf 102815948431499) (lf 1080980466318344216) (lf 9003074071839315427408) (lf 102815948431499)) (node (lf 14832672909) (lf 909801897895477256) (lf 14832672909) (lf 14832672909)) (node (lf 16175177957) (lf 129756868477023) (lf 16175177957) (lf 16175177957))) (node (node (lf 9597722761) (lf 3539321) (lf 972878685722312742) (lf 9597722761)) (node (lf 4094107685) (lf 1134992876326617116) (lf 4094107685) (lf 4094107685)) (node (lf 46734814781461) (lf 1004423673115541524) (lf 46734814781461) (lf 46734814781461)) (node (lf 8121147507) (lf 7674674271766769500168) (lf 8121147507) (lf 8121147507))) (node (node (lf 1269787) (lf 119858311487578) (lf 945863679390810160) (lf 1269787)) (node (lf 94905178124558541550665754) (lf 954876382243618894) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 138003542139035) (lf 1098971775352168490) (lf 138003542139035) (lf 138003542139035)) (node (lf 9445872513900345000124) (lf 7305739392490930634764) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 1564823) (lf 131954482479200) (lf 9002947957855609290808) (lf 1564823)) (node (lf 1153027620231151776) (lf 8043735284817523802176) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 1925283) (lf 1004418178778546244) (lf 1925283) (lf 1925283)) (node (lf 3490073) (lf 7231952420594004721684) (lf 3490073) (lf 3490073)))) (node (node (node (lf 11342520455) (lf 3260753) (lf 118759604289572) (lf 11342520455)) (node (lf 129754989961356) (lf 7084306414808068325404) (lf 129754989961356) (lf 129754989961356)) (node (lf 131405666967751) (lf 765688908842614796) (lf 131405666967751) (lf 131405666967751)) (node (lf 16040943823) (lf 7231754255613330292744) (lf 16040943823) (lf 16040943823))) (node (node (lf 5570453523) (lf 11544059928) (lf 1098997067475222566) (lf 5570453523)) (node (lf 93694038668630720082395158) (lf 6862972514117985091624) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 134704470319253) (lf 103360468844580) (lf 134704470319253) (lf 134704470319253)) (node (lf 13872528070710259515448) (lf 7674737322161552801800) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 1286173) (lf 878307492130979886) (lf 129756868476976) (lf 1286173)) (node (lf 1548349) (lf 117659287879766) (lf 1548349) (lf 1548349)) (node (lf 68725987057749) (lf 860290894866645042) (lf 68725987057749) (lf 68725987057749)) (node (lf 2105535) (lf 9003001976861882023948) (lf 2105535) (lf 2105535))) (node (node (lf 319523) (lf 1134992876326060056) (lf 9002920938456868274236) (lf 319523)) (node (lf 5839118407) (lf 8043735292514105196622) (lf 5839118407) (lf 5839118407)) (node (lf 16443547845) (lf 1004418178912763974) (lf 16443547845) (lf 16443547845)) (node (lf 3211559) (lf 8707709960891962720276) (lf 3211559) (lf 3211559))))) (node (node (node (node (lf 1597575) (lf 3424567) (lf 1098997066267262996) (lf 1597575)) (node (lf 8486322024707362447522) (lf 819750793317302296) (lf 9002947964452679057476) (lf 8486322024707362447522)) (node (lf 12175256455500754599946) (lf 1135023662652194900) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 16108011688) (lf 1098989367538212938) (lf 16108011688) (lf 16108011688))) (node (node (lf 147335430619140) (lf 3473761) (lf 1062958370958917668) (lf 147335430619140)) (node (lf 1369129474381430824) (lf 9297942725255005323292) (lf 1369129474381430824) (lf 1369129474381430824)) (node (lf 1728595) (lf 122605478903828) (lf 1728595) (lf 1728595)) (node (lf 8255348851) (lf 936823494652755976) (lf 8255348851) (lf 8255348851))) (node (node (lf 117108525670547) (lf 783715955829489692) (lf 972888581595545642) (lf 117108525670547)) (node (lf 8120639543) (lf 95669055324206) (lf 8120639543) (lf 8120639543)) (node (lf 12618104422856248573974) (lf 134153237332004) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 70926889558125) (lf 972858892767887372) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 121506572181645) (lf 107214866939962) (lf 9002956961756329164850) (lf 121506572181645)) (node (lf 139100905906333) (lf 927837187193028654) (lf 139100905906333) (lf 139100905906333)) (node (lf 778331) (lf 882810542673657912) (lf 778331) (lf 778331)) (node (lf 8657969249) (lf 9002758786880050085908) (lf 8657969249) (lf 8657969249)))) (node (node (node (lf 4630683653) (lf 3178821) (lf 936842186350477348) (lf 4630683653)) (node (lf 101716168335497) (lf 954868679756480536) (lf 1098997069622706246) (lf 101716168335497)) (node (lf 15906463941) (lf 134153237332063) (lf 15906463941) (lf 15906463941)) (node (lf 15772246187) (lf 990907379560972370) (lf 15772246187) (lf 15772246187))) (node (node (lf 11611119757) (lf 3375473) (lf 1098999263142838308) (lf 11611119757)) (node (lf 1089973376418857106) (lf 927827291588378652) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 120410953375891) (lf 891794096455729172) (lf 120410953375891) (lf 120410953375891)) (node (lf 8389599349) (lf 828737101985349640) (lf 8389599349) (lf 8389599349))) (node (node (lf 14429642887) (lf 100067102187574) (lf 936849882931986480) (lf 14429642887)) (node (lf 106115288719529) (lf 102266124894266) (lf 106115288719529) (lf 106115288719529)) (node (lf 14564376788) (lf 1099000915765919782) (lf 14564376788) (lf 14564376788)) (node (lf 141304224719085) (lf 801717702841729036) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 778263) (lf 1135020368882270286) (lf 7674737348549831868472) (lf 778263)) (node (lf 35738221944865) (lf 1080963974181027894) (lf 35738221944865) (lf 35738221944865)) (node (lf 106994141370981130044981282) (lf 1098983325056270396) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3211529) (lf 990873288056373268) (lf 3211529) (lf 3211529)))) (node (node (node (lf 13355786375) (lf 3539273) (lf 936846584397053988) (lf 13355786375)) (node (lf 8633913991695816810658) (lf 119853210615832) (lf 1098999269853921372) (lf 8633913991695816810658)) (node (lf 990906280788394124) (lf 118756383383560) (lf 990906280788394124) (lf 990906280788394124)) (node (lf 16980484325) (lf 134155385634932) (lf 16980484325) (lf 16980484325))) (node (node (lf 14026907785) (lf 3391869) (lf 9002857875967457067046) (lf 14026907785)) (node (lf 7852204069) (lf 783720904437121064) (lf 7852204069) (lf 7852204069)) (node (lf 64327672045589) (lf 1098959680724262932) (lf 64327672045589) (lf 64327672045589)) (node (lf 7986896951) (lf 9002839845076273135624) (lf 7986896951) (lf 7986896951))) (node (node (lf 6107144219) (lf 131952939393136) (lf 1098986069003108400) (lf 6107144219)) (node (lf 138001394393267) (lf 1080977171810222158) (lf 138001394393267) (lf 138001394393267)) (node (lf 9224371956933029675210) (lf 101161445556272) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 1056891) (lf 8117396131735627300876) (lf 1056891) (lf 1056891))) (node (node (lf 8191210140627507527822) (lf 131954482544752) (lf 9002956965054864048184) (lf 8191210140627507527822)) (node (lf 614467) (lf 9298113881832055013440) (lf 614467) (lf 614467)) (node (lf 1876069) (lf 990899676537126980) (lf 1876069) (lf 1876069)) (node (lf 3490077) (lf 7748461254658811691028) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1006739467) (lf 3227987) (lf 882808885621522468) (lf 1006739467)) (node (lf 25841409253391) (lf 837764099160358940) (lf 25841409253391) (lf 25841409253391)) (node (lf 113813078204559) (lf 882810539720867852) (lf 113813078204559) (lf 113813078204559)) (node (lf 16040714415) (lf 666607514862911496) (lf 16040714415) (lf 16040714415))) (node (node (lf 14161191059) (lf 107214597963800) (lf 9002812842170206535722) (lf 14161191059)) (node (lf 101717107957927) (lf 864783493874843688) (lf 101717107957927) (lf 101717107957927)) (node (lf 134704738771141) (lf 108864469516324) (lf 134704738771141) (lf 134704738771141)) (node (lf 2056315) (lf 9002920909869565952008) (lf 2056315) (lf 2056315))) (node (node (lf 51131384569869) (lf 981880387217866798) (lf 6936804531906789441586) (lf 51131384569869)) (node (lf 4094124061) (lf 119858311135322) (lf 4094124061) (lf 4094124061)) (node (lf 12839492374438441861204) (lf 1004410480989077554) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 2056383) (lf 801722100888141844) (lf 2056383) (lf 2056383))) (node (node (lf 1466531) (lf 954855485616750616) (lf 990910677894529084) (lf 1466531)) (node (lf 118211393151111) (lf 9298122896727891165262) (lf 118211393151111) (lf 118211393151111)) (node (lf 13208400242012120989734) (lf 990900776048754758) (lf 13208400242012120989734) (lf 13208400242012120989734)) (node (lf 3457321) (lf 972885281584218132) (lf 3457321) (lf 3457321)))))))
set_option maxRecDepth 524288 in
private def p39227 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4dfe2ce81e70af216ba92ec6070c3148b6811922d09ae49729bec7710ef21d4a263c6b7098d4dee8af8fc309ae45ca263c109098d4de63d292e926de1772457c3e70c7e17721b8c3b506e1202e31480810b7e0934457882f10154dde07f84c8a6eb42bc2679090a6e7169c29e537180ba088a261c5a50b4e130a9b7c60f0c161e329b6c3e901fe131a9b5c70d06e14ba63d292e8a6d30fa426347c1912e1f029b3c04500f54d96189813d00f54d8e1f286050809087e0fd8607043d4d860f783970b2e4d721b9c3b506e54d7e1da870d06e54d760b381aaa6b718fc04b8262a6b31e4435f872ea6af07bc05a80ea852b0ee414a5355876607c41e8534fa69e093a9a9c29126a319f433c85dc849f07e4040824ea69f4a943e1534d8f261cba9a5c03b268d4d260fc8087049d4d1e2f183ec908f225c42353458e9e3c4e27d86cc9e133c2478984d51de14d0e2e585cd0e314d062e185c50e314a36308928ca67f04740c1533d913e4cee46288c30d194ce606480eaa66f0e7499ac7a707ad4cce3cb83c4a66307cc1eb48818bc22202997d2a50fd1424e2f6909281df021c12640e981de071c074532d8196039a917d32d0bd21794917532da126178484a532b8212132a17dc3af05f54c161d59304a6530f9403180d508114c9e17f928c856b00ac94982b506214c962d392950056058c0ef480d91d62032991c89b264323843ed47078e121c1c2ee531f83e64c7606480eca6374144865822b1d914c6631b8680844307ec110528d83f64a321ecc3b307b14c5e2f78618a62b1c2c2c78758a62707cc077531182be153a242c5a901aa1212987c70f096e158a986c59d03da4c142d8930b9072228645188a0a61307cc076530787361d52982c1ed07914c0e02492ab00554bbe382816106ad4ba6337878ca5cf16941da87170f194b6635b810905794b4606488b583e603920d7c6a70d9d06b60d681c3035d200e2df92ef0c911efe3f587bd91b61efa3dbc6750d351ebe2e285c90bbe17b42f7907723c647940fa87bd26060b948d692e905a64c148c3883f10860afc3d787b7069a0d6c40188b5220e18a41258645053245023dec7f10f7a211c96892d923594b463f887bd108e1fb43db88b50be246dc1ed9077008217bc8f285ed23c6177c39283ed0c924b4431391cca5b317c48db85ef0bda478c96c8f5d07b641dc02091e50bbe4b341f68fe1099a01240ce92e702554c162f891b70bde17b48f192d91eba0f6c83b804123ca177c17482e505a63f848d6918701fa01240ce812b099a0fb2981c5f1236e41dc02085df04054c06024819d02454bfe386878ca5fb4b7c3f652fb82ee048a97cc88711d61f3a968c4e109b613547f091e123b203fc96852f78e46192297ac02f013d4b462e385c5099a135496852f38b8e170420252f18b7e4bbe45988d9114d4bb63138644a5d70ba47f052e985d20b4c7f080fd230d4b9e1ed92cd07da3f8426a80ff23b14b963148644a5c70d840ef52e190864b7e46588b4a5bb05dc09252db88a23d7296cd077007247940fa85df0b9217141ed92d905d2461c7f082e501fa0afc8d6834d06b6441c0408629049e200c3d7883f11660fb43618648a5b317bc96bd07725ab0b4c8f252d38dda050418852d1a3b21544264486190c2236441f52cf90c223643f452cd8bce00fc27083eca5971a54347878ca5931bb40a08532a58f079c0e085af0fc623ac44c52c590c223643e152c382f60292960c1350db64afe0a992bd8df64aee3eb88a311a94ae624b92b78ce61a6a95ac1c7038a0a543c08312a56719d414a52b1875e04cc36e82fd0df6207447588cc825b1c2c2b14127825a004c093464b8c0e090418280650445191e32585b70c8d4abe9558122a55b189c32452ab81f603e40ef44858cfe12123aec3b90cfe0a52149c3b905251d6e3ad876f0eb94a0e0ff9282a55316a42424853912e214a953c8d910c1212e3d7884aa54b23644014005800a0004314824c91031c94324484d8c52189c88747b98f7222023d9c7b310994a8e43288cb10fd4a86324929f90c2236445947f791b61fda94ec5ef0be24252147c3b9051d21a63de8868900b1fdc46d8804a537140494c47f591b21fd294cc3e307e54a5e07f84eb02554a5609d813f00554a4e09e813900550f5e1d983d6a5231c2c0b48562a51f17b434d528d80d2088a945c5a5092e109c2425289871e07c41eb4afd904a23ac46e43c787560f1a57cc0fd05791b4e03b807900551b3636985c50d990c6e18d832f06320cac57e431b95f22ecc18d8b0095f30c7c1998af894574a1c9448335063e28aa944d28717660c745235287865e0c641968a32a50b46dc26791d8a50703f435682bca50307140e681aaa4ff071c0e781aaa4f3136c26791dea4eb0bfc1a2420383ea080a938d27524f249c2936d26d24fe0b0c16b905ea4ff462c1629082a4f349e484582c5231d49f63bb876f04ae0dca93ad27505b60b0c16b9068a4e749cc16d82d720a949ee3bb876f02ce0dc293cc2c905be416293bd04905a644ba938d27124eb49d416782e520ad49d683e82cb231149ce82382e5228949c6835917f05a646c2937c32d065e245a936d18520e60b2c8d5526b80c201940ef5269809204aa933d26724d200bc0198f16a4d3499c73e80391cdd499e0188037007a39c2932c1ed0789) (ReplayFast.packedGroup 6 0x1f763ee87d3029d239e0b985648fc31f844735421819603b2a0fc2b1061950761328272a8370924139541981924d5aa0bc05d0441505633980cb257203ac22392a8a827181c11053c58ce6032c94793c5090d50460b48564a81f19a4237540d8c82119a2a7c15f0aea1c042a7540b892616caa04c4270ac9501e97e8648a7df4fbc23753f5816e07bc9fa5405819602dc075540382e61c5c2b254018232060a9ffc7810a694ff605c80eaa7f70d641248292a7f307949fbc7a1078d4fd606580eaa7e7032414953f18f460f1a9f7c41b08c94fb632f86c70ea54fae9918184a7d3196495c53cb81924f2a9f3c7a3078e4f9698585b0a517032c94553e3a7ae1a329f0c5ef0c394f7e05c8466a7bb1c2c2b253db8cd20fdc23853d9a6421f429ebd3cf0b654f563eb8838a7a70fdc20b53d18b624f3e45088c6a79b032412893cb8cea0a4a9e4c67f05254f1e2f893c58c0a18729e1c7b910894f0639893bf917a226a9dec0b7034d4eee42387e4a77313f4093538983e20f629bcc05900b6077a9b2c5ed0c314d4e3398486a68f412c2f39054a6671e54988c57b276d4c3626a8fb2a5ef19d4148482d905a2292974c1090d6e0afa963cecd0bc63b0a961c6e305f94ad6007801b02554ac62459265813603a2479c72f0bc21cc2478c1fb26f10a361dc828c901707e440542b5876e0ad2477c59d258d23b61db936491d70ee49a948e9a73248aa2d7c79b0b5d238601b92c291bf178497b48db87564c3246cc3292561234e2cf93888e131c2497448cb87564cca462c3db268d03be31680ee91471ea434d48978b3e4c42447c1c925690f261d583c8849707e4125424d83f20932212c3df084916c62ce85b085fb0ebc17e421183ee0842107c1f7041d08360fb820c85070ec4141442187be108217cc3af05f10bde1d782f686ab0eb41aa428587620a1241ec3ab24c90f161d583c487870eac1e143ed87b60fb2255c3e109550fee1ee83fa894f0f8425344af87c212ba254c3e10951153e2cf854e88df168c237454b8b3e152a41dc83d107520b641e882c904720f4411480f907a203a0e0c8a303811f7e45187de90e7228c439485d9146223a417c8a310b91f5e45187d6902f20bc40b47f3905e1fca3e6c82f0f99003644b800c90f3225c43c47cb912e1f2a461c8c5118521c6462887090b7231442d47ff918a1ffa2ffc8d30bfd221646988849037234c40d488991a6222242cc8d310b122f647088de911b2384446488391c2220a413c8e1104d20664708818915323ac45447bb91d61eea445c8eb1115221e475888690db23ac436482591d6209240ec8eb1039225645e88949127232c44948659196219240ac8cb10291f1e46587c690eb236c43a481391b6204a3f3c8d90fcd1eb646c87ac90f7236443d476d91e61db2458c8ed0ed922b6478876c915723bc3b648a991d21db22ffc8b10bfd16fe45585be914f22a42df47e7914e16fa3f2c8ad0b7d07063f381c08fc71f940e047bb8fc60702006c7bb00191ed63da800c8f631ec400647ad8f5a00323edc1e70b3a16c444d88e10fb605740c188df0e061cbc44c88eb104a0b541ab4353875a0d4a1abc3ad06ad0d661d683588a9b167c2a6451d8b42147228fc5a10a3d11ce2d1847288e3168c238441f87be107a211c3df084510761ef841c895b0f8425653b78b3a16ba2d5c59d0b5516b62ce85aca29b07b48a65387876a4e1a1f9c3e307e504b62d2812ca6e307ec9b848af83fa22ba9b5c3b526d54d8605b9360a6ef0fa49bb50938be2424a993c611264d4c163d19304a69318b49a453b583e64ce2995c6b726554b361ed92cca5e7017c97952ef875a4bba987c5a5261d4ace1dc92b2a53717c494d52918b1e4a42148c3b9052112262d4848884bb07f412e426183fa098212fc1fd04bd157e2d2855e88670f9c2194af983fe2be2241c5a9090512062d48480890f16a4243430f876e0c3a189c3b706250c561db831486eb0ed41ba436f876a0dba1b6c3b506d9088e0fd8222844b07ec112426383fa098a15cc1ff05710af60ff82bc89970fa426544c587d21312203c3e5080d14de2d385368a6b169c29a45338b4e14ca186c3b706190c461db8310a5130ed494442c183fe0b0215dc1ff05750afe0ff82be84cb07f4132440987ca1022202c3e5080910061f2840088070f9420144c987d21322297c5a70a5d14c62d3853087a70ecc1e943d587660f521e8c3b307a14a2e339928a8acf16942b345638b4a158a2b0c5a50ac115962d28564a73f0f949cf44c387d2130a9adc1fd26b54cde0f89336a593169c96452d983fe4b62969c3b725a5192e0fd864aa76717bc36553b1816e4ce29d7c0ed00c208829d6c14f275722743e9c8d30fa54ea607f812aa74f173436547fd91a61ff240fc8d3103d4e960b381a4a74707c41eb53a18c9a19542ee428d8f1a0a340ef539f80d21844204539d81a20334015539b8b9e007c110514d8b3a1e8c2d74f499f7e45340bc8f48a4fb05bc93e5399a732136426a8ffea73340542709220898f0fa4263539787720324959539582ba060a911c4d924454e4e06281dea72317b430e538f8f3615e49bf938d83ce4e2e45281830fc320f43f0538982c21c14250854ca70f1c341b745b38b3a16ca1f9c04707e54e16303861ca70719c433785dca7032274468c8d311a1)) (q (ReplayFast.packedGroup 6 0x13dc9b455c585a635eaae1c3b5076e0ee415d82b90b9a006c11255c1876a0edc6f3958d1af556fe040809eab7b0ed41dc95bb8c7e025c13255b98c5a10823dfc7bf040556de2d180c3038156d61db83b92b6718440348224ab631fc4ad7c7cb013d56b6041959eab571484ad4c05f080d569e043862d0845569604180a2ab47148429d55a1908e0fb2acfc7f10f96028aacec6ab0d91566e1da83b72b33042435b82c0901f013494d476d901e1db2acbc49b01d956561da83b92afd564e5a98323166556461da83b92895338e24e80ea99433284671558f833a0e82ac6c6ad0575562e46f94710145562604080a29a5300840944d258f8e1fb2650cca11a4a0b14ac38d28a92f0134a4b5587876e0ecc1a255858be24a62ac1c5ef0d9d56060229576a4d3067c934557f811a0972abec52126d955ee29095798c0a101aabbc0ff025134ee2fb84ff07e532861da83b70576534c3568ca105d234eaabac50b2ae7013494c55718bee0fcaab7c74d074555b62f883f2aad71aac9bb535389364d4aab4c3871195559e1d687031151559640e8830aac720ec3b646b58b9a101435a556183fa07ec14846b5898214da358c6b50d61557e36e82ab063e0be2aaec7030e61556e7ee91d705d241caaacc6c50d8e4d4212ac293052a095410b85dcaaaf4edcaaad3810df911be061846eaaa702dc0f781aaaaa305cc38b8562a99f1e54a67554f818a031c015554d82ba1c0c1ab554b872a4d7aaa4c6eb0629551e3ca856d0b6155161cc83d6aa871b8c09b82fcaa830a5433c8773251154fe1c18b40aa7b15ec0c2451d826a1b6c28e48b1903e20a2413c827116154ee44e889f11a2230c37d87690d11208e2d9953710462292981c08d03fa4c0a606c49318192b06249848d15814fae0f3815f0ade4fac9db55398652549aa9bc32902661b7417e5535942e2364597553382fa05fc78f553195122e042b78a90951315b42bd8a88aa5f050429b49f78ada27daa96c1eb02a554ae36d86f6aa5304cc09a8b2aaa4f04cca8f416382c60692083c1070206077aa92c04700f5548e258852e82cb06ac9ae816504c55486008801900f5547e3cd943b83d650eaa8ec5750845546e120861caa3307a41c387972a2f0cb41e25515876a059c0ef551382ce0dcaa88c01b003a007c00c81ef016e1b4c06380e6aa1f1ea495c40bb8b2602ec1f884668e2b1dbc3888715251e1772a86ca710ada298aa7cc59328725364015548f84c219dca4753f5a7ea53e2a85c48f1811542605b80e8981b123460655078cfe035424353f589164fd2a60c137298154160cb92aaaa070d64a80c827106553fe04694fd8c6a0982a7dc2610122023407554f9a9ea2e142468b60a7e307b49f854f78b2e1d62a7ac39f0cc602fc13b54f382ce4daaa78c6ad0d9d51ee0af8573267d239ea5d817311ce0dca310c8a928f5187e30f85c10c4153be2198464843b034410e8294a9db12c429954e1a9c205b415c54eb8be61b2aa61c67f2985538696c94e1057553a631e8262a9cf045c0f18182a9cb1c0439854e38fae20823eec7dd031152bea578182a9c31ad42b154df82720c32438c871113d537605f839326b9536e1548314a9b3058c08f81a6a9af0aac97754d58aee07aca6754cd826e5332a69c0fd057153460a08534a99f4edc9dfd3bf0e5d53362d083ad0dc60aaca65c2fb2993208c3b654c7a73a0a52a5fd4bf09621de42b154c587d20f9c2b054c381aa0a52a60c6e305f552fe25885610a6610bc94a54bd890a4d6c9e454bb885e05c42b254b98036048aa5bc427296d4f669ec8180a88b511443754b78ede1dcca5ac5652967073c95454b1867e0f643b88773294152be3ef882aa95b1f4c3f154ab8fc21cba3edc57b0fb552a60e78564a94f04cc0a754a5813609caa4fc21305220a3c3c0949ea94710dc2b354a184260a54a4fc1d5062552763088069080d51461c69450a79303549e4549b813e05663e688488227044c0ac5499808a525e2f7948ca92b02dc9965493808a4de40155491839e03b2a47c63f2551502638594088cb7196c34d547783ce0464a3b937ea91b142c94c53e783da4f9aa45c0fd0251239e130825d0c7e239a446c88d113552263ef8838a8ab1e9432d87b6a8a3515412883d70386071ca285487843a0ac401554858f524cc2a41c16302ca1b4a992c0af264951360ae944ca903058c0b2802aa89b0e0ca26547f889e09daa3ec0b904ed4cd60f99334a8f722fc34554798b6651de9d58154a8eb1dc43bc8758a8e71924a38c7cd117551be128826ea8db19643ac546b8dca1e32237c66d08dd1ac6358878ca8d31ea41eb546783e24d72a32c79f286d514e0b39452a8c7190413b54618076028aa2fc0bf04e9517631e8264a8b70e243cb83c6a8b315ec3ca85b0a8af197413b545584a21dbc3b98373039e508aa29c25128a3508ca27c77b06e551363818358a89718d412f5449917a20caa23c5b30832216c44f53e98f4a4fa2a22c8890a3d510e097810d029951069eb868aa87f2394a1ec8a10b5550ee2d993ab02a550e605d8121034d19e614782950cf2098aa1bd43127e150d61e293d502a550ce9498312a86320e4a17c8a10b6550b60618470a8571c5c2b3415982b2060aa14c0b1015200aa15bc711056d509e06380ec856f05ac15b8374a84b0324a11c2510525) (q (ReplayFast.packedGroup 6 0x1f92997d32f269159a607e812aaccf006c15e4da3899a14ea695c5a70b52368c9cf8d2a98eb169c2d48c74accb08fc9b85663811a0982b30c50326e5597e02e9524acbb0bfc15d565b8342049ab2cc32d2caf053cb2ad3d5078930be6178adaaca709ec6c85651804204aa617cc2f0ade30d2b27c56f16f9588607e81229a0706842d285092c41339636e88a88fcb33949cf8d02894b1eb425287e68987169c2d284e70985002e2a383df2b6a219c43487b90fca002c256564d8b4e16a469a939f1bf958162d385a52c09592e1698d8eac93017c9b356478b4e1502b22cd37273e3802b21c6350cc951063cf9440ac831ab4b1fc0fd057d58f6ac48159118958ee46888aaac7307ac3cd93b727034e0437d563789fa4dcab1ad3ad276d58ce43088c4ac63189c43f87b910ca21142118001118958be31385470839130e26284c30026171494c560189e65802b16c5f709fe55cab15c5a70b5257fab14c491182d589e27a9602983316945648c190ade307ab12c5a50b52588e04b863f086558863a78598ac3f1ab415f561d8b4e1694642561b86b60e82ad0c0412b41586618a8344984b0134280812893df27bc6128a5f0af62992612c56f0aea29aa5fecbfd1849585e99e85b0ac2b4cec1e45613918a0564af45611813e583e3e387b4ac1b1c1441394d6ac1706cc2d94c258b4e16a45fd848f18492ff624985a70b5212345fe533ba67620dab04c05d00f5581e13d820eac0b03fc26556038b4e169499556018d56130a995c0ff098932161f4932a98eb32149cf8c74abff017c20155fd8db61e7419d83c92bf720d446886fa958715b456155f98c4e4b862f192e0abef4e049db55f58b3a15dc35e85af13ef4e0437b49ef93de27dc4f855f389e60fca97fc7a525fd57c602b820ea997181caee4e958dba532a740ce8105a60b5473e4e819d020ba474a55ef8b7a12b2af6c0832b6157ae385855eabd3020c04f55e782d2159aaf2c0830c4e1082127c629049d577617f8222abb31c343aa55c19a16080aacdc2ff0579561e376952ea543020c31392a1084155be01c80331ced364610782a3102a1fe26bbc3b70766089c1a04d75a7860fb268fc2290405342e3fb87ea99eb0ed41d981a119e9341602085eb07d932c626683ec99571e741e28ca991ae1bda63cc3b5076655ba636c2c30f1631b46bd82d1197131b665482c30f1632ac63c82d118d932ae6858cb1195613742708d911a0a366268dc6ab0d9d32c61689587058a32c268ac2672b29342e2f580411a1632ac1f688490fe63452659c0f7196534562f58041076e0ecc10182c5044e0d0c6584d0b85a217ac02083b707660fb442487f304060b7411383431ae934161da83b3034633d63a783a499671a942564ca985861e2c6548d7705a232ca676c5f30da132a6161878b195133a63c58ce7859635ea654c2cb05c632aa638c6290c91235e41d88d685871e2c161958719e10b0e6768c711952326c62382f5076a0edc1dc83b3058633d40ce83a104ce339c674827b17220cbc5ca4cc98c0a56aa654c2c719d91e2e6548cc918e2566c67d83b5076e0ee41d982b929a60aec0108c9b0ba61ab41328d1f19ce57043c583a50746068c13695d91a2a1c8c68d478b9a3e342c67d8c9b09ae1dfc1da878b0eee0ecc38d95d90742068c9488d150a2a1d4c2238d050a8e2d9aaecc26d1a3618a4af288b90c91570668f8c9b05ce33d26d7c7f5041d33266548cc90bce33ea664cca9076a0edcac68d1e99530aa465485eb0bd25702654d5d92bba32a4acd8cc909ae1384af18e489993332417483b5076e0b746d752e187da4b843224cc9876e0ecc1a18041044e5682654d59b1992578c66e84d51952010462382292b41579642392ccab4356841014dafab1a36baae9c5ed2ba5578e1da83b72b195786029814700e9577e314864907064d22aeec3b5076e534aaedc4d707d95686ad087f0abb30aa41da83b729a65704aebc2e91971570e31488deab6b020c2a384229bbb00841604dcfa5fa1912650cca10fd131066208035005e31fa620cc510076310267fc7c319434a9c2104c4799420edc1dc821f0482311c67f8cf12bae326a67fcc4719420edc1dc821f0482570c67f8cb105a235d267fc2dd2bb131a62f784ff2531313634d8616988f0edc65083b9043e09041218c69188e33fc16f8c4c99ff31a462385e9076e32841dc821f044e00cc1018c47006633fc63485e919420edc1dc8607044a006c00787f1108e373caed83ec9b9f1fb496f87f10f9600cc2f48ca12b6a370c2078dcf1bba31fcaea809e9bbb114c21d84511bc637246ee929b8e464ab267fcc47076e32841dc821f048231a43038225001e4a6c16f8daa988f32841db83b90c0e0894007821f048656d467f8c4719f64a6c6874c69876e32841dc8607044a003c634929b1cb6006c0078df98a1604a2634cc6919420edc1dc821f048233ec6cf8de725060b146bd4c6999420edc1dc8607044a006c007821f048637e463481290a063172703c5030a8537e6ada8df9081a381aaedc4cd025137e61db83b90c0e089400d800f2b6a10346fc85030251576616295c31955311e2068c46abaf0b1cae18cecabab02040418d432b7a3722ae9c6970c2d5746194833b1649573e0d08124ab9b04d4a9595cba576053aae4c5f30e961b22ae3c6ab01fe) (ReplayFast.packedGroup 6 0xc4a833c5ef0d0e170c2e087290e4a42fc83e90ad253a0ef422884371e66429c01d9703044e419caf457038d0e42b42e185c115ca57a424c822d05321f0c3409035254a0a24b629042adf7165c09556f78ee61c7c1e9877b20d617bc3aa96f72df62d52b7bc5f120fe17bcb7b908aae030cd450656fb865e2e3238fc5ef0e3d5be608d8a84ac271f2caf450878b8617043c496df01ca5a640648680a10313ec2a14cf7899a150a38fc3170ef61dcc3aa871f0c3e33dc5c587210e521c9494e82451d4a2e2420886fd11aa50f45c14cf78ee64cc467b4e99881a428267bc77b0ee61d5438f861f19ee1c9412296e2814b1b7437d40a1814a00040504cf78d0a1a1c18b8cf716aa2e341df86fd11aa22842d98b8699ef1a1c34283170e520e1c5a986fd11aa22842d58b4e8e3f1dec3b987550e3e422a679c05f26c51c7e2f8907f062e1c7c113824504823a64815803519e62e2c3618723082257e48439083086e4202679c77326621a1c3428cf316aa2e1c41e81ed286133ce34390830d0a3a64029803519ee33cc2e185c10cce1c8c38e90872c260a6c228843709323ca484086812bd203243e180e50fea0784106820f078a1b84ab156138e46421c5a98451086e1af4794961321011c7e3b9871f17162176579829d26622d5238fc5f1062e1dcc38f87230e3a5be4577885d26622d4242ec297163a032442e848b170620f40f693e490bb421c83f96fb01d21184075806d083607840f783c514322a345c1883928ee21745b588970b0a2df2b7dd0870bbe026c22280b721022a3431381e50c8a0f1445c8839108e1f7c9668188adf317c483f96f78d0e420c39190870d86114421b8f2921025bd601d9612adc72d5414d83852dea2a4406490bd83de02dc07250678f8a1264409868104f20a7a145d0890bde0a2c83d82db21811c9e19e8a0c8517422430f90c10ef61dcc3aa85c52dc65bec1458b8b0e4e1b0c1c490bd16d6164c546428ba1121dec3b987550c3e430412285c52dc65bec12087890f0e0a6cb7b970105165c0c1c3838505ce0b3c5488f932df2419ab81c77b0ee61d545a257018b86170434082611642032c046838901ca07bc53d56ff91a22302b7bd6ff2a265bdc53d838916415bfeb7e8b2106fa2c42b7ec0c9051d5b8e3bd877307ae0cfc0e196e306e22be41738f92adf72d5435f8b52adf3059c0f78af90602077ab7bc373039e0a3ab7ac38716415bce44f88c30d115bc6b77832f065a29b2b77cbf3066a2912b76c38717155bae35f832f23612d16b75838706f22d12b75cb3707022d52b74cb532dcf0cb450d56e594f60a6c54056e3a1120b3c17390672c7e3e4ab70c6c30d822e32b6fc1c3039e0392b6ec1ef03495b6e02f8404adb319fcb5452f389321a0278ac47725e53c4678a87271e21599e0f780e49dd30bfcb3395dc9dcb3ba43918ee4adaf22a4b6ac8cd0ded5b4e3928b8aabc3024c130553f951a54fc5c547bf80661efa12ad35104a951e60f594788e2b1dec38a548783fe521a15ac5d90569576e01f95da846308c4af055f58f2257d2b68c02f014954f60f3953ca9ab1e54a6a48e78e2e239aa0ac49d28291f6e1c087daad571804b55569d820a5a72486c1e712195b3e01c8202a5ff0ed497f56cd80760fb2b60c5e3255956de1d895b6a8a70e4ca2954398b2650e29f6c59127d94f6e24793da8b5f16742d756a38f362362af9c2432d8155f63d483d8aadf04f4b51552f8dda54baa4ac499292955ae2fb95f2aa9b0104ab754ff87065532a2dc4eb2af951660f2945aa813079ca2c534b8b1650220fcc3db269503be0fc80ee907b1e8c41e535384d653fa948c4f72ad5268606593529333169494849338386073c0754925933224944d0837b126524961be8389124926664cc89b70706249ab65c94d091a256ab64c947052e24d2b63c1ff03fa0e8c1d4816706e95b16040862904995b0e0228128a9a31bb4a6856c18bde4e123e3c6010c061e323dac1f50f6a1f1c08e80a2aa8b07c4aa256b98b125ae2b5fc6dd05f55af6046808905255aee2d8887108e15ae625896b782d2158ab5ad23b246e151c91856b385ba0b84752432780e60c9ca9656b188661172b57c5cf0b8e185ab56d6ad0822103c90656ad9df2102c77746b5803604ec35a46378c6e10cab55c62f0bda1772b54c60908095a9e3c487810b4e04fc29a96a580c6077ab51c21906255a860f780c703bd3f2e7e582d305a2402a7e5cfcb05d2465ab4fd21124261c8c90747bf84561efc03a569d83a60744b4dc6b1057d5a662d480cb03bd5a5e0f4814eaa5f54bc0a084e90a6924362b793b69217242c48685dcad2b224c43f569383da07a45345691ad22047408b8a3ead2327ac08d8aae85df0aac177568f87364cd2b46c6770bb95a2e3bd92a891b71e8c46d5689811a098ab43c7730ef61d4ab42c15d06fe1e6c0f3856f276e227444c889b11a2209499086fd25de0b540c156838932032c9fec1f327f952560f79494a7f7055c0e793faad03127434d567f83ce060ab3ec1e7030959ee0ee81cb19c538863cd952a9ab33884b128d58acf30ba416a8ceeacef1aac26556759aa2589470b56738d5a1b2ab38d63b2a5559be44388cca7d71e6c9f5566dacda33bc1718d78acdb0b441668cf8abdf151caf795b4acd70d6c149485390a61fc23f2c5a70b52)))) (q (q (ReplayFast.packedGroup 6 0xddc1c492cf17155e7e0f2838911955e761719478af370e141e25799ae2a2bbabc9c79f2f255e5601c97952b7d5e5e01c80a12f2b34941015793ade616cabc8cf0d2f1f48a4206923c9d033a0474882d11da55e36450914ca59f1dec3b987550eb21aec2b49557171106269678422830f061c0d88188af174d6437ac7650de95e263cd947882ab1bf446a87d702a305540d98150aaab55542d9578782ba4e3e08e938eaf0b06e40c15783903e5afabc0c57b28124c8c0c4520ba4161a1c908cef321d65e04908520ba4164394776978180aa17f410747db8f2a1f6abbfc40501a20a3ab6cd76300d25b62bbec59308c95c2e2e185c126725c2abbdc5430a82139429b577982d61b4abbbd05705aa3e02bbac79d28692efe2b4846694632efc19a831f14612efe5df831d14d95dce85682e11f155dc60328222ae175c2c075543583d250d2bb7c2d51ef541768508f8705aa4172bb6d2e906295dae3c487870f0201ec1a3801b26f23a8cb865769aa5e0d1abb3c58b0ea55d960b98374aec701a41105761979e12345f6575f8ef61e1c3b987810c960a32baecea1045e40c2752ce811d4955963ce81e92ac957eeafd83c4a12f3a7c84b908e98372f6cb888c1aaeb729149858a6693ef1afc4fb85b2aeb318dc22e532982e605a41d3506780ce14a42034ea386ba0afa23bc1eb0dba04cc3cd906688133a8c23b8408a13f1614258850ca0cf16cc44e903f8fa6207c468903e881319fc3c4878708124ca400c9066a07f5afc0a782d50ded3a8e33f8ea288ef19fc3c487870a525aa400c80d1207d0bc60f780b7210d0bb608d86c105e10a2e145847705da1dcc84f9758ae0f090c189509fae0e427c03683770f022e241218a192e271e740f4833b078a20d43e99712ae0f1dccb7b8aef16a20a5c58e867f16a20ddc5af8a19066e5cf45c1509f8b82427c12385f117125c1c74b906d2e461044ba69072a13f1dcc84f9759adee2d4284fcaef14320cdc0398e9685db11dc1458317213e01b430f82ed067e2864babcb31171204ccbaa952d17055d5636e87cf0fae207446a82fb05562d041c88b8b2ea71e4435f86f685db0ddc5a88b89047e01b450c879d062e1dec3b9878103d20f1441a87d31036054c0aa812f02662cc418a82a90236045c1768b6b151a1aec35f8b8b0b2a1d4ab96c1ed2e595d4632581deae7b07a4b96c48d2e115c3602e805b0629427e18b847705165c341e5861f067e28645988b890dba427c245972cae771e6cb97c1eb0b655c3618b847705160ddc5a885ef171228643ce877b0ee607a41e288351072234445086fd0d7e2e0c5c593b70ad21d4a78ac0ed170607bc9db8a8d0ad215ecb97447785161dcc23b970d2dee3c52b53d0ad0592417a78ac5c50f02187c1218f152d4e5c94a4f8313061e0d6c09c82beae1b11dc3b996f708ee187c123970d2e755c96b928b3306322d4ab9dd73d20f55c8e836973b1d2d5c3651582132d4f5d2c19a9746ac330d1c18281de88ef11dc979c2450c3d4b8e503829913f142ae099943a88ef0a2c23b83cb0b86170430f8241213e4bcc843909f01b217c42e187890f0e19fcb7e9689011a0d840ef90ab2e92019cb5450ab8b8e15040599294a13f170c2e0970ca12707acb82506780ce40fe33c92e3051d3a8eb54840100320344b53867906c20a3a402c805041d1f7613d8ade88ef0a2c2e185c10c3e091412084771d464bcc12082450bde1e043ee4ea38d0e0c5c1bb85c30b821e04074902d2c32598c340903f019609ec0768b1316360784b8447dda0ce02cc3ee4477848209142f785c30b821e048498ea3081a104484f90ab08ee4d8c340800f2e455d3e42f883b078a0794050574d88ee01a420253d380da0c945078a09062604bc0a08a130db64f4aba5ca0d0536281a74cce991d495d267509091081a426a84bc40d212d3c562f8822720f641b434390732e7a090c78a9741205241bc13c85fd00ae41dc10787fb01be211c7938cf703f15cf62f8906d048e3a5cb9e868720e6170c2e0868108ee5cea9e9c3f727a6147c4438856ae8f5cdc5a9574588ee5d0e0349362ae83170cb9fc5c125e55596a9b956507895cf633f821526c65cee206906eae732d4c14d8323163e084c599573785362c7ab99d73315cd5cd61b08262ae670fdc575573180e62b92b97d68717155cb65c181eb2e571e6cb82572983d25c22b93c33b067a2b92b92c31f065e2c92b91c7dd20cd5c860998b2eae3f07bc545571d822e5c6e9d685b2ae330fdc28f57178236053ab8ad71505360a7456f571595ca0a64589571382a604bc099831316615c460f69708ae0f0cd450c47dd8b8e170c3bd87870ee61e0406496192e0e1f72843d0872e1f0754072570da63e03b4b85c0cb0d01586606496fd01da5a241ad81c52c314c2e8a6930b10795c263d1943110795c1e2288752adef07cc1ec56d3893203b2b0dcb6f0d7e2db2833d6fd019203941a281c503de586c18a485d8b221d4a3eec3a30752029c0cd951525260d1238fc11703c61f721dfc0cb01c90a2e3b9828b0e3e0f4c3bd83bf16a221741de85ef0eaa5b4c83e485d8ee60f4c5a8877b0bde1d545c596eb17110efe3b9871f07a61dec3c086870d0a5bdc2f7875520ce2d5442e829b077a0efc5908b8d2e062e1cb82d3810b655c0e36d86dd16f22cd40a0929d8426) (q (ReplayFast.packedGroup 6 0x3bfc2708e888e3b39bc9668e7a8db3080c3f8884707da1fa43fa8ebb1961102620483ed1dd51026266854308123be2209c6f10756122c2e4861f05161b5c178908703de07842ef82270066080c3f6881504f20a7c3d092d12dbe19fc3f887c1062e122c2e0877b0ee61b641fa8405001e014400d85ef00ea1c74209885f10b620ec44f83c50b660ddcb8f875507122e1a38ec03304061fc442387cb07da13342a181250e3a5e5c04f8119203e136c80d8083086e403238ecf75259a3c7a36cc67f04f2177c113803304061fb496f87f1108e1f2c3f487f527de17bc2f886d924221c7404f807d000e57a442b884d2be2438a42bc77b086e18dc2b188572be2439c45fc5430962150242bd0e12426483c10785bb11bd1c7679b95f11ecd1b6620683ed099a150cbc786d91eda10dcaf492308de30eac2e4828b0c3e091c2f882270bbe1bc4aa682030fe21f2c423871d2e820a2442b83ed1cee56fc7594857899a150c73c95bf1d711c762e4828b0bbe187c11385f10de2553410187ed25be20543f888470f821fa49529087038a17041d582472e9a17bc3b996f70f021b5c13c8289053e215c7b588bf086e5dec38e805500ea32848db48bf844e22fc02a8075194246f488095c3237122fe909910d2b86483a42bc40d07da13342a1978f22365b147b6484da41257a47b346f18b820eac2e4828b0c3e091cba685f10bde089c36b867f042a1bc238ed20901de4432378c43b01c203642e485c70bbe1e243c38781015602cc228802b2556041c28a85430a5e1bc438e8ef505d23a1a38ec04104061fc442383ed1e12133c78346f18a2a00cc10187f10fda211c96f978f0db225244748b5707ee2d9236cc40d0db2231236bc5c32e7e0eaa34fcb4f0bff0a6c58d43ab8b92187c14585c30bbe17043b980e90e3a0eacb7b85ef0be23abc3409663019603b40e28ead2e8e1e6412382050be217bc11381f50bbe199c01982030fd21b5c7198e31243a475492b91270d120f6c20686f1118222fc2ff88a90c561a7c3f346d78bbe089c01982030fd24a9c95297470f3211a42f885ef0cce1e0474583f508fa1b5c6e891b31b9a487c90a9111109a1bc404393490826109442b870511511b5e11397470dae3adc589833b140d3ade14d97008daf472c36b91049d17091c75b86291d160a6c5068ee7081a46cc90c81470a82150c7728ffa9dcf46fc91981470a82150c8028ee589d614da757c2470ee65bdc38e82790cfe0854bd396a91d5a3a2c31492349d5b3c1416f8ed69d17089c01982030fd21fc43f692a50f822054126829f000e01d465091192365328619d97388e3b123c2498b5d0cfe032c58d80ed053607cc5a746d78c4e021c65045fb8bfa0fea178c28b0c3e0eac12082270bf61a1436b82f0881357c475542f18b865bf4b4480e101b217c42f7877b0ee60bc4228875308123bd47788723170e2a440f39446881319fc13c85f10bde17142ef85c10f121e1c02082030fd21fc43f687f5108e4b7c46284cd196257c438e93630812014400d8067041e077c2dd81730c92132477287291e1132c675884db1d591b5e30f824104f2089c14585df0066080c3f487f10fda1fd4423881525be0a7c1dd85c32dfa5a2413c843b01c203642f885ef0bbe114436b97ab21da438c94d90e892935a7c95692088daf19fc2f785c50b821e243c38781081a231426686d70e3b13342a186d9a47e136c91d45fb84825bf41248279075603842f885ef044e177c2e0877b0ee617ec7578ef30082080c3f487ed0fea2054af8829f1df60eec2048ee70eaa114478896e28bf7170cb7e96890cfe09e407080d90bbe199c01982030fda205414f87a10d12230442c85df0066080c3f888470fd21fd42f884510bf643acaf884128bf717bc2e285df0b821e243c38781081a0fb426685fb0daf4d8c200801b00ce077c0b98543099214ca2fdd24109b649121d5c241062e089c2e185df0b821dec33383ab0d02598c06580ed03c2070c0f981ef2e8e1e642fd871d05362d3c4a48a0d2e0a16cc36b86d90dba22744688cb128f20ba437e4cb183ea00cc10187e90fea01bc3f382110c52431238ecb1b16265ee453d45fba24e43cc344827b118e50bc58d43ab8be217bc2ef866704f219fc06482f101da078465886851dee4d8c007805100360eac7828eed0082080c3f88847259a231474584cd02490eae01982030fd21fc43f687f5108e205496f829f07563c0c6e890e5243e083c2dd85fb0c922204465871d2ac53c0e46284cd0a86049492a92cd20213bde7818ef71dda3aa4020920bab8257c2781c03304061fa43f887f5108e482c20692330a8613344624cb19e064874019820324a61fc42a18847196132860208ca104055ee60f6970906ee0dec1b98b10af6f054c95d86f6af6b286418b833f16622e2423b8b82af67050418957b186762862775ceeb2be23a9abd7c4fd2cb544562b485ac9b5f1e6446c482f9b5e1fa220cc689083220bc4634f6ba22a5e547b557ad8d7a1bf2bd5c0531d77083417983449d5f3aec1448eaeaf53001432457a78cfe0a2410a96a91d6d5e963148645000b22cc45d92a50fe600141015235a43a103491a55f18bfa57c29f7c2130689446620691be9d6f444488c840d1d6d06d645088730b5616cc2b481b527dd5e8e0828ea2af43204c3f58202a59f) (ReplayFast.packedGroup 6 0x21b475191cb08dd4e360f980511d5e19d42a192f98b82185487490a921e208a45794ea38a8213947515241a4824bce08b8a8f08ee29f2751c33f02823a8cac352cf8ace4ab60e68536a48307ac79b85ad037204cc44d924114f94a6e0f987732dee1e041c8834702823a8cbb68536a48b014433a86731d5e1a4c922877b0ee64fb402886751d5e2c82922d24524a72c542468b1aa48b150c5909337024e3c0c808432782660c9a920d3212cfd48d60618ebb826e3aea909c70102be4846397920f8fc2060a904c13528691bd646888bd0de9472e20d845ca2530cecb9446f58d7e1bd275dc3f70dc63aea75ec5411d7a150a751c7890f0e1e04bb18405062a006c0318ea29d5f014430a8eaea24f0e1c9854eaf9d5e014433a910d1d5e286c2e080510cea43ac0f990e90ee65bdc75783170ce619d43b986670f022bc458f8b61170a01cc061879503d612342d9943b113204bc099813510da2ccc5bb8471062a0fd4ac38f0925d24a24547511984c20244072510d95e22d4c14b8b1ea1eb04cc3ca943aa1e70cbcb8050ed89ce14da758c38915153abe757861500a13abe87680510ce619d47578f0721e60a5c58a8eb1163543ce3398ae715da3ac62468eb0a1db0eec7574f0793f20a5c5034eb1ae4e0e1cb944eaf80a219cc3c88eb115ca28345a78b47067a07acb988eaf091a2d2c2d995392a3e5c1444e8899164a06e43b2885911a2222c20b97ad07ea2d24ac3849f09622d342b6854c9d63014433986750bbe17040f990eb21d217bc2f88eb10d06283c50b848d0d7e43b2758cf0700a243ac2f885ef0b8219d40f990e90ee65bdc18b94850f2219cc34185c50b86177c35f90ed21e62bb458d80731d62055408d81172ed62da405d8a8aa1e71e440f586fd11aa22849db85690af6123454180b708cd43b690f90ad21ea010411497a1054d43ae24e80509d7b12c4ac34eb181d23ac4b31827b1d7943a6a0b93ae8d7b07acafa86bd0eca5352872c58f2821438eb0780a2a1c3572c37b50c586b6097a77ccef902a1421e3cd85b2a0bb559cb6a4f6b903a3daa802cb6d168615e40ae8fcba71616b274ac79116ba2cfc59785a30e060aac0998e949ed7209417b827b06a93d9e99185ac9e6f4eb42d64f1582820c52788c48d2f113c2608b838b281215ec44e889b0fa64c840a681b92cfd3c1e32b80509e0b44a413d90f4958f045c08d8ac69e07045cb7c4effa9925afa77dc3af2c193a969c685b09d033a047524ef98d7e1e443e887d7117a235437ac6f50e593bde9bc94f89deb2e245988a8d02665d540f18ef49d473a8c0ef4ef5822e053a779c6bf170d3bc6380963a9dd704cc3cc952d1dcf1f5c46a80a49d7751142384eb782660a2a759c1ef2d313abe09a8e3125f2054a756cb8b151a3a9e2bd838926153a2e24881eb2f253a2609d84c89c6304d47184e87839a0c5273dc5650abe05b49b44e778f464f9441e48238f36208a737c133022e23a2718c3f70a3f1b6c28f482383d6208a658c79f0b6532863cf85aa92933f2c82e48e983c64f640a748c1870a29f244fd7992e2a2d4414b8b1c80a317b4028485f941a281c14d8a1890b70914b7b485780820fb2426c48f1799204e05992928fd71b7419486fa8fab07ac38ec4932f251bc619f8a0c85e352b40a7428b8f4650ea028c2f10c3e01440368a190de21c745a8831717121e74145848b0faa104c54647d583de02dcb85441383d2045c1c2965502a10a2e17885c90c3e01440368a190de21c745a88b8905162e0c3ce84128e3b0c5c3b981f3067e5d5c1eb46f18c3e014417887732dee2d4450c8b8906761ebc036877b0ee61e042a193ed1716090c1c397128db304140ef43ab81960eaa36bc48f09262d7220ac6dd02664afa209c3172f3a5c42204c79f092650ea178c05125e60bc21d5c08b011e5a64833848285e31dcc2e496f70c3e014414582430bde01b43bd87730cce1e04178829b0f420eac5c28a17163607a419d867f16ba123c204977502a60ddc3ea87d70eaa230c46a8b870d121c9437e4409825e04cc1898b2e87571e8414d824300da1e0424983ab0812286ca1d812f02660c4c599440983da124c3d0877b0ee6199c3c097050b665c2444e889f06ee234446187550dfa1a24392970316410eaeb7382430f020cecba5867f27a50bc65068b4f16a607ac3cf84932a7216cc592889d06261f4c097814d05ba547a028c2f100a21724145861f17122e0c18b8409091612340748b5f016e032c54680ed075607cc5a84409862e5ed45a881ed2e221e6c2d9889d11a20c5c17286fc875707b43d185ef1e2a229441d92cf07890bc602885c90c3e089c14585df0ee65bdc1238b510be22e24178827904260a8c5988813064a1fac101803300823b52178c0510c3e091c10285ef0b8617043408b8917061dccb7b8b5103da032c3ce85c90b8e1dec3c09495093203a407680ab0166071450c833b2d463c543d78b31114a150cab7831110764fb401583c5056254fa028c6f10756122c2e4861f0516104c36b82f1210e07bc968867f04f20c5c24582270bbe17042f785f10482553410187e90fe21fb43fa87cb108e205496f829f0f4210241fa8405001e014400d86d91cee3bcc7538ef5082a083cba785bb11011b6610187f1108e0fb4266812504061fc4423871d07da1f2c36c84372bd2))) (q (ReplayFast.packedGroup 6 0x39bc1c88b3f02ba0aacb5f88210fbe1f5cadb818102962d7404d806d077d39bea0b894f0ee65bdc38e8a8b022e2cbc36e813303c61e6418b8ef321c12cf60248122967718bc332471d8ee607ccb7b831729aa41743b981f307ae0e440f5879906ee5bdc18b86830cfa1dec3c081172eda15a42b7871d0d76573459d815d1cde2cb459584b10ac6157c0e684272632182429b4b3b8f32045cbb6856f0ad22c8c59e8b3b1cde12c40ab85628e3b1dccb7b831703e60f5c1bb8799022e5db42b481eb0ef6199c38e87529cdf1e6477596e31cde01b4958505da9aa1e6482e8b351dd65b8c036848b092203b40658b62a9ab29f4775847700da122c24880ed01962a0a82ec1eb0f325d5a4a7c77303e60f5c1bb96f7062e505c33e80510cce253c99b92890d920aec82e8b8516da2e345a186c30e06535282ec79912a23bfe58d8b3f165e2e1c77983b105561c0c09986dd1b363bfa4a8c1eb12a22dbcb7c8b3492a3167435f86bd1652417459c494f8ee607cc1eb83772dee0c5c4a78b8516da2a3c3cf938a929f1e643b981f307ae0ddcb7b8317282e01443678f031c6207acb93894f150a5be453e494f8ee607cc1eb879906ee5bdc18b877b2eda4e2c2b48951129e5aac3a94e3196d22a2c7188b2eadf304ccb7c5727ae4e2dbc9c58a90ae4f07ac35e975715092c5614d8b14a82f19f4a0b869f03d619f4a0b97472f1e5c9c87997290b2a07acbb497852d0d5ca633e97472e521afcaaa578f8cfa505cba397272dca1a7abc4c1fb03fe0c3abb4c6670e395b9633e96e503c643ccbb497858d7655563cc84932aa95da633e87992dca078c87997572e52045c333976906ee5e22bb4c77b0ee616443ab575787165d5aa0bd7270cfa1dcc0f986fd2ed25d3c944867d016e164ca0b81cd03aa04f4a1c807b01c9505e3c4877b0f0e1dcc3c080b729b20afc18a936f0442505c03090bcaed319f43b986fd2e3a1e64b7b805103e60f5c18b97270f02078c08b978b0d761b2cae683912f0a0504bb483e50c125d8c18a81ff057e177400d86772d515e2e33e87730dfa5bdcb8e81f307ae0ddc18b9739022e078c3cc867d0cce5d5cba69789aeda15a438e9686af0b2c6414c8aeaaedb078c9db889d11361f4c990976baf0a053ababc57b2eab1afc751cea3276d5d3e539829914f53cde0f58117030606e479b471d8c821c72ba6caf305322c82176c6fd05da5ce2ba0c6010c315ca65aa829b164152bea7f838302ba52bab93c67d2e4e5ca434f573f8c02185ab94c7730dfa5ca2b9ccaed05322c6ab94c6830c3d5c9e33e877305da1bf4ba38819092607ac3cf85b3113a234487986c10df15c7e14d8a7aae2b2274467c8d10df1206658b829b16911bf619f96f685db1e7c341889f2dee07cc18b83d706ee5c549c5971d0d821bf424584910df24f4c467806d103203b417680cb046a2b9ab8ecb1f05322bc237ec6bd0dfa2bcc99b8a72a71707ac08b93ad0af24dfc0dc938aae2b2c5c14c8ae8a57b4af40a75713865211dab46c67b2d195be636e96f8a7574eac0a656e782825b9cac3570b9ffe401c2068e8cae0b0cb4b2a570387162a02718c1330dba078cb7c4887910e38c2b80c7730cce4a2499b8a0b2ace2872b2ac1e92ca95be608d86c121c15b9e35b8314adc704cc0f5831d2e395b561f483e512aa561c4a0569f806e438ab2bc7c30145595608b83852cad5836299852f027e1012afac3e907ca14baac9d5d12b25572e0ff83e90d6e177233ec6750cfa014430b54b1867e52c4ae0c213111d558e47b88f90bb954fe4b289690bb953264ad895d0bb952b64a789510bb9511e19280a4a88b010c03d542f85ce42ea849c6db2125504616a9062a75b07ac08c93ad26fd221e36d8887119a1bea9f7c5e504054f962598542a7a7046c9e953d98966561a9e9c6c102a94ebe7818a11023a27923b0d2950a691bf63cc86c10df2235446788a10fae206437e8a1702360bb411a81508dfb32c4650937f03d615dc4f2933714391be637e87610df14e363a786cca5f32e2c99b8a8c9e0f1afc3cd8f06a537162c2b252538d86047427152458dba02941559705119a06cc40e96bea0bb1b7482e4fcb8d82586a593c48d164d3c1e75185aa9d5f12345414ea3913a226c46888bd2f1501467518eaf0ef61dcc50e93ed1d4601447578a1d0cea19cc7e58a0d0c2a3c1a7e5ca11141e521499b837707222794505811d02ba285c24681e70af23f2a751c0510c2a3a8a744c5351d1214ba886c09104c13a8e02886751d46494c92286550ce61dec3b985ef0eaa1d4c88683770ad25c9c97c8b4f168e123492980510cea3a8c92286550ef61dcc2f7875506ee1d4c2b4910d2e4e4be49f6929aa5f30a5c9858aeca5372d3c5a4973103d616b444e87d302360542929c0511d46491432a86730cea2b7c5898073066e2c543bd87731636494c3d1973d28f20ddc3aa86c702362c5a922cea31d5e014433a861521d72c84579829716a93a8e875924500a252140f986730cea17142e185c10ef61dcc75193370722097c2f8861521d24a6c2a0840125f24fb40938f031ffe102c80352f9a1e209ec8924ea39d5e01443398ea323972e1c2468b629d47014487586570c2a3abc3b996f7248a4e341f781f3290a19cc33a85c50b824be45c68b8716c62bcc3cd81eb00e616cca9c8899166a) (q (ReplayFast.packedGroup 6 0x1a4c8748f048183049c24e901281771dcc0f983d72dee052c33e80510176030409886730f3607ac3b996f7062e0d1c4089337164e3abc099894e9023122c339877303e60f5c1bb96f7062e1e0440888e9016e5444b6580eb2d52572ca6c81d507d214da474c6730ee65bdc18b91cb0f3607acbab8eae90231e6c3b9866712a25c9a098c0bb02611c764a0893f270504c60a587732dee07cc1eb80c10f360ddc18b83bb00a21dec1a38227054e204440b887b117623a423b8941127e4e0c098933725121c72098c477099a1e6c0f592f324823bd453e971b0af615bc09a81312a52191c25484b3093a19649274ef588ee490453e857b166923a63cd87730cce23a499b8951a5122542474c1eb1e065c6c0998b29271629f2060c31716620304245896112be0ddc0f98ef529b24be2060c31708ed02ee3b981f307ae5bdc18b814b0cfa01443c086fd2126122c05d866f0ce619c4a7d90e901822c7447494e32b971dcc944933709161e6c2ce81f32dee0c5cae585d929b302dc2c980e901d624cca6c81a7008a553aae5c6710cde199caaa93830d7e24f44a2895507621c0ca7bc6db2ce1538e24581ff062a02dca6ac1d501d523a6474877b0ee6247448d938320ba0e9c36293ad8cb2217282ec77b0f020acc176c2ed062923a6338866f0f3607ac1bb877b0ee65d5c08b976d0ad215bc47493ad27b241749c153d987d20f9c2af8958a75b1e6c0f589530cb2573435d9686963b050418a95cb2b0e1014b6d806301d923a6aaa8b8126524c3a060c1f30cfa424c24587730dfa01440a580bb0ce243a433794fb2dee0f5c1bb80c1266e1b343e7853d1f961f7689590bb21ee08a43ee47cf8ce219bc3c08141062a572c2a1853281831e043b9877b00a219bc33880c10f3607ac18b8f03024e2a1453986c12b9a2a1c0a0831529e24f4c1178f9e81831e6c18b8177022e4e2cb93976d295a15a42b78b670cb21d4ca7886ab282e0c5205dc7732dee07cc1eb8377062e257c4b092f901822a3499b8b3b016e164c05d80eb29b2553a060c7732dee0c5c0f983d706ee4be458e83b10f3607ac2ce9757022e2e2cbb683910ad215bc5a08b7d02ba4c645ba8135029e23a43e7809b0f76030407553198ef612c4ac3855f0c12109c98c52f98f362dac35e938b25f1424e3b996f7062e1bf49d686710ce619bc0f5908711364c8444c886d113a1f4c028879b0cfa199ca6a94e3266e53dcaaf8b2116c65554a16909307ea4f645bc555f83d6421c44e88d12a8d55564b5896d0bb9551e35f86f8a9ef07ac843889d11a23f2c37c54e38ee65bdc18b86fd275a19cc0f59087113221b43cd867d00a2199c3c08a7b1506247448d9093018611c49c18a8707ea0504ac393e5a7ca14d2a6ac7732dee07ac0f983d706ee0c5c08b814f02a206e403681810136502e24e80e8a75b0144ba04ca98676546435f8ca8a5c70e149c54efb96923bec59252b196220de458952118cde1dec0b3951306e207f413082b3004a4e0a82ec6c50cb21d4a77fc57d24213bee09993ac875f1e4477f414b8cfa052cba583af02961dccb7b81f307ae0ddc18b877b0cce417499b928925c61bf450b8a0914362874505859d0f3e1b743818efb299a2854b5c8a12a0bb19f40a587732dee07cc1eb8377062e4b8c37e8a171412281c4f28a1b0f3e079c82e8a1d0722282c0ae92b12815505e0e6812ca5630aac44e8899103e2094aaf827b06a50ebe0a587732dee0c5c33392b1266e4a2497186fd142e28245088a1d1436282c2ce879f075e1b7436087032dad4ac60a587732dee07cc1eb837725620e4450b8a1113ca286cbc38a0aa5c719f40a592e2a5630c5c50b89e5143a286c82ec79f1dff079cbab4b15962a2d1a775c5d50d0139be3bd877329ed1a7e0ae837f267d0efe0f5811b0aee58d2176c1cd06e9052e33e82ed0d06052c2e685d30d021a7c1df8e2183de2c8a596c6c50ea50efe33e82ed2e8e43cc33e82ed2e8e07acb7288190d825552176c67d0296173434185d30d0207cc59182ed0ee619f4b8e86fd077d0bb633e814b0b9a1a0c2e9868103e60bb4591c0cb016e126407542ed8ee607cc1eb8e2107220ddcb7b83170cfa052c2e686830ba61a043bd82ed0d8a2c8c3cc8b2d026639bc5458b3f03c6045c155814f29c65afa737c0cb1dd601b4b694b2d965e29f408b976d0ad215bc5968e31896e109c2af4b238cfa1dcc37e978b2e9d0bb63cc81f307ae0ddcb7b831705da38c4a6a938b16462ca2710c67d0ee65bdc0f98e211cde1b7409983170f3241745458ef31dcf078c08b90e09cdf0c5c0f9905d165d38863cc96f7062e1bf4b9c974f2e9a07acbab414b8cfa505c0a597472b26208434f849308ed2c8e0f581330f32253e08b8ee7029d2086587829b1649052e3b981f307ae0ddcb7b8317282e19f4028877b0cce253c0a5933725121b2c15d8821163e2e145998b8d16861e7c0f581330e060aaca668f6b16ee226446e96b916fe15b4a7286872a8d20863b99289266e5bdc18b867d0cce1e6477f87990ee607cc1eb9289266e0ddcb7b83170ef6124c38ec1eb0b6611dc44e8b350e3a234435f96b91c422caa38ecb3516462cb435f87030ada533a0a5d41702960efe5c28a8f16661e7c24996e28297253c3b981f307ae0ddcb7b8317282e19f438e8b1b15162cbc0f18133022e) (ReplayFast.packedGroup 6 0x55b4074485d87d20f94ac389548e3b052c0f7936116462d045af83792e791a460a5805116a2251c4a5938311d21e6c0f586c1023657345a58691169a15acaab4691897a266228ec79b03d6030405d814b00a21dec3b990f30a3a1a4442e894f0e3a0ddc460813312a21b143ab8569276e22743e9881f12c3053c16696be92a32c744a8471d8f36014441e883511a204c435d86c50dee1b7438e49518e3a4e0c09996551235253e0a5879b10ba19cc0f5877b0ee63c0c4b08377118204cc36e814f21c21f4c35d889d0eae15a49db485d951a2c9c59846918f362d444a3894b15024e0c1df8efa8a3b02ec879879b0182052c33e805110ba253c348851d12da0ddc337877b12a223c458ec385123914763bd8773261615a428e83a128d9147641e883511124c2c2b491290916147447883e707c6196422e48f18f121dec3c38781270623c40fe81ff05d914763bd87810d8a0acc35c849f096e12cc28e8b710ade2a1a348c67d02961e6c05d90f300a2030442e894f0ce219cc337877b024e3c0c4b0837712da2544a5686cf0d821a424b6c38506f229fa4b0cf0303d644a441e848b106a20e43e987df029e05440dc806d01d2026c0c0973d1505253e54683852caa4c2c09a85690ade15e45ba8b7d26322daa42ec77b16a2251c4a58a810cde4e0c08b885d2eda15e4474c3bf169121761bb837f12a22cda060c0bb01822e1c5a79519106a2344779833b0df1030605d90f311d207bc4b680c10176052c1a2896110ba253c028877b16fe0e8c5a2930b0ad215b49ec8b1d03fe176c365927096ff052c4b0894f0cde07bc33e877b070e44a4985848b0ad215b4a7d95132d8e4f6458e494f83de251c4a58b25129e11da593c1332ca92c760f78b1c92db23a40f780c10176052c4b08b2710bb25ac4b6885c964f052c05d80c111d225840f7867d00a21dec3c08b2716fe2d14894930b091615a42b693d929b207bc0fd94e296ff19bc0f7877b02ce48441bb96c722524c2c24585690ada53ec9ec837505664e0a593c1ef128e252c4a7955e92c307bc4af896116a22e2c1c38b1da252253e24594d891d302ec0a588e90ce6253c5aa8a9116c60e14b96494f8ce607ac4a78ea7070e3abc894495185660dbcaf08370929f1e6cbab8a8091d33ab45a8475f9d4e29f2060c0bb0182564c1a286cd1f961d7a408cea715091bc60b782608183052c05d80c10cfa0144378475f8a864792378c77b0cde1bc40f78fcb0d9a43cc33886730ebe0ddc1d1816710222d54aaa91290566122ca7d837490231af45a4972d16ad1d7e9088b450a86480a378cfcb0d9a049c78186918a86407a060cb5117162dac19d83870d7902ee0a580510ee607cc1eb83770176286447b88f91436285c9c180c1266e0e444f28a0b02ba4e3c50883bf8d8a04c63bd87732759030605d8a17143a030450d8a090dba1e6c2ce87732dee0c5c35f83af0dee2334b8089e4818302ec50e814b143223e447b8a1714361dcc0f996f7062e03041d7885d13c9030605d8a1b143a1dccb7b86bf07761bc40a58a1903e6030205dc77303e60f5cb7b8317029619f405d8b1f17122e141d886730b3a07ac5b080c302622ccc09983bf171a4cdc1c88a8f1686045c0ae82f0877f02ec3b996f7062e2e140988b3302660efc5b6879503d619f458f81f307ae0ddc3bd86670fc62a3c9448b4305561c0ca668f6b16ee2264b5c93b70ada2dfa1dfc795077d04c633e80bb163e052c5c4867316c2030c5c281eb0b3a01444b48965270619c433783b10ee607cc1eb83772dee0c5c3c086fd02624cdc1c88a8f1686045c0ae875f0d8a1a448748b1d10222dda348c1eb0ef61dcc24586910ea615a47b38f368ebf2d0c0ae8117170a07ac2ce8b1f07622db4802938b0af2122c3af869f21d21f6441287bb06ae04bca6d413181761dccb7b814b171225a44b28b8503e60f5c1bb8317171a04c43f18a8f10bb1274a6c47e38f2a045c2bd976c826302ec5c687730dfa052c5c481f316da1b0c060c693026102ee3b981f307ae5bdc18b814b0cfa02ec5c18b1b0ce60ec45ae85a301860304597813310ba4cdc1c88a8b167e078c0ae82ab2f061f8a42ecb1b07621dccb7b83170ce62e1c3c88b2f0dba04cc3338ef31d2a4a247738a8a8f9f075407640c18cfa02ec58d814b170619cc5ae80c30b4601444ae895b27060ec4338866f0ee65bdc18b81f30f021bf4060848b29f643a482e8b3f0f9e4cdc54581e3022e057458e8b73102304d417847dd9f2a08a47cf47cf817601444ae814b1706256c9c181f30cfa19bc060848b29f619c43b986fd21d2417459f96f70ce62d742d18b1b07620c5c3338781170e3bcc3c8870311d104c633e867121d219bca7d80510d9a1f3c29e87dc81831dcc02880bb12ba052c5c1895b27061dec06081310d8a1a3c42e413181761dcc06093371516045c33e814b170619bc0f983d70722097c37e86711636049c40890e91f4e09ec7cd40c18ee65bdc37e80bb02962e0c3398b5d0b4601444ae895b270619f458d83b10ce219bc0f983d7062e199c3c08b871de61e44060813125122cfc381881121d223a658e94f716e520460a5849d170504c65c387911de62a2c1d381e3022e0accae68b73028212cc18a97632b0d03063b986fd02962e0c338866f0cfa2c6c0f986cd16d2046c060928904be))))) (q (q (q (ReplayFast.packedGroup 6 0x28d40ae941b06b20d4c3b282c90de51f46b0589eb149251b435f857b0de61d94a67428583060cd40a641bd86ee09da0c1c14d0f325b94028818327ea582c24985b3113a2294468883b0df21aec36081bd101a5a1c1bb83951f3627ac51a8a3f2d0a161c52041bdac16472c54f96ee83074e040a687992dca01b402881bd101a0ddc1ca88891ed609cc124955f018a03ac0f0828515322ad45e1811702ba05440aa87d10d764c840c196869533104c54c42858f321e047cd849300da51e42d9943b050a22640dc882517620d4c1548bbd862208fc18a4bb1822e2a9a444c06d0f121e1c24580db01c622240ef8273153b024caaf48898f3204bca8f9775156a078c960815317c21f5c0a088d5014a2eba406c27700a106f69c0814d00a25b949c7806d037a2b6c49988891ed609cc13b8377074a095c1ad880d0da522263cc8bb10d7e055408b9510901b1e64406849328f250ec0869691026a042c25a8888901b124c89441bda7020534b72806d00a2122c06d80e303790a165e0811708ee2ad20dec7990f121e1c139827706ee0e941b081df025e547cbba8bb11d762ad20a6d38100da4b8ca3d8a9d177a582c0a6965517e61e8c209414da70251ec97196e500da014433387810f3e5c3c18b8a2b29222e6c24985b3113a22643e9880d029a06f40978313040a506c142570f8f3e124ca3c57018a861ebab7cc1ff020a1b4ab77c79d07892b6e1f28adaadd7467416590aca317420c8c582d323f529be4f98ea714dd5b9605c8050adaf045cbb64bc1822e2a825ded47b022e2a725d8cbf117570a6c5d54aa397622f045518ea717795b4e35682bcab972a7cae54adb87ce2b6cb63c0cb09055ae63cd879d17d957ee3ce95faad5b031c03556718ef6099c1b8955eacab5244b775635ad42048aa48c32f2921582e0f681e703d627aa005c5fd0015578651587aeab972fd41c58ab6aabf18e41325555ad5a3c0490c840d2465544654c8ab4a9f7051c80854f78bde5cfaa71c5f12e7d536e0f780b501c953563cf976ca99b182420054ad838a5c3aa48c32d28f751ec5364a9d953a2ae2a3dca47053628a2a36c9eb071629224f3c1e503d227cc14d89e6a703014405c938101d2502e24c9318a7eb299c521829b14494f96ab782b48ec357d43b053d9a4de26d419a890295570de41c2838715553abe75785408f9f07143e74eaf8f0214dc75783e92705472e8e58a46a79f09cc13b839304c94eb652181e315694e3e0fe8272a48349045f6538b817203a29c0c0510172502a99fc1e72f012b662f6973e953b2a7414d8ad895332a6456953198f121dec3c387730f8e5cfc2e1868095330a6c54c4f9ba61620f42b488352d0e23447cd52f98d8e5a1a979c3872dd53bae0f283850fc252240c04aa9870a0de455444bb8ef61e042ec86b9097600aa56dc5cf1dd52a7e56d829b070a0e1c54f4adb870a0e1c56d52e398662fbc14d8ba891132f8c1d78ab090df1b6c1fb847110de21b444488992c165c62045c08b0112077a95ec10506ba0ae2031c0630809493e04981de99434f3c650524197ea0ebc55b5211891a268a8e5ca49075e27aa893c11d13e1424e0e19490a07f143c28b86ab0d9540b628680ff02454016338867301d25b6c3c093830d6a3abcaa781c501d53f2e2c2855e9f4f0cd41d74f9b8d761be27b5c1c529a9147619d851c9ecf045c0f187910d7e02ea79bc3f50a6d3c1609783149df74ba418840c18e0215d40af80c09d471afc3cd8ea291df15bc0af88ee9deb1614aa84ef3adfe1be2773c6db026a4af275dc1170d7e05520c1c56903053abe9f285369d5b1dec3b9875508b61d5a754c1e70b62227444d881f26420bf40dc967c9d2b04cc36e903e99cb15e4bb64b7f92060ca44c74b71a10e1b6c9c04b458ad21452593c74d0da12c8e2c8853a963b21cc41c49698c025b6a4aecea9046a40b24aac48d07ee16cc438942c92a3007420248e98186123475d47e183ca5e6a38ec1fb048d1a4611a8eaa8cfb15dc89345af8b9a174c340414b822e0e140f1814b0789147608c81e9071215f4465814b906a20e43e987df2ed503060c187e126b102ee09986dd21c101460a5867d00a21dec33380bb0182286450388f711f2286c50b8a0d0ce64e0c0f68a0f0b5e14744f289510f3616741d88a1d091a16cc44c886d285a0fd41fb8a1309665ae4ac38a1514121c04672451d91ee23e49c1851d077e28722d7ca171436284434885af11d228722d7ca0d03da15dc2d788a5107643ccab446919422285c3cd89e526fe229441d8a0d21e60e1441e451d941a43cc75340c18176052c028877b0ee603045c4896512d22e145a993830a3a2a3c348871d27ea1654362875706ee253e19697108e3b19cc5b08b53171a0e1c196973c8d2314745478b8516da23a45a987a303d62e342bb93b7114a20eca8c451d96a625944b493830a3a2e341df8b8516da1e8c19692e28a3b2e145a9832d1d4d030605d814b00a2030428e8b83169e1a445458951169e1a444748a8a8d23256c4ae938306761e741df81e9070a0f1441c87df022e2da4b2a841328f606e409a806d16f64cfc0c08b73097a15a404d96df0259147605d80c10a3a43cc348871d129e25462ca81ef093a02dc32c813108ce24cc28581a6929f02ec060851d21e61a4438e88e9893a02dc2cb865908ce) (q (ReplayFast.packedGroup 6 0x40da96bd2d7230d14b62968067080d104e1968412ab0b012cac257d98c6610cabebc60d0f195f563e38616afa75f1c30f57d18c0e091a5f0d22b17c23c3a75dcebb239126664cc870b2b8e1d4aa66d49d052a19fca664ef39de61db2be7c3e707c61192b3bc5172cee143abe6cd252b111db63cc868c8507168c1d8866d0eda0a0abe5c66508c95f262f786170b9a560abe3c2470c0e185abe2c5cd0c2d5f0e3028616aeeb2d241bc8b38a2af455c8ac49518ba225428adc5cd00c53efebba915b22f613847df57c18b82172c332555f873e198c3ad42fb906a20c440f88252abe0beabdfc5950eb55ef62c8875aa7c71e6424993e2af771e74982c1ed26095ee63bd876f0d355ece30986150e0d5eb6302861aac2f090430f4a79846a298253bc79f03ce585a53aca7514f20a6c53b57ab82f605fc7d8578f87ca5e3a5fac79f0f2a2fd2bd3cab517e215d45f2579d985230d42ba8ad2846300c41185151833e4542b93c6412e4d29be3cd8a6ead731e64b5c56e78dda5b9aa16c66d28591ad637286b4a1cb1c2c87257638dda5ecab8ec6112ec553ce1cb94f28f6b00f43da44a587c21292a5fd4c5297d5b66b8e8cb08c17182cb6c579b91da0c4c0218f6aa6cb1a3c9b257998a6e1502bc7c6090bb94eae0f593aaaf17004c00d807aaf0f18042f8861aaf0b037c13b57838ffa20d2bc0c015003a01ea340c6010d01088602e8220aef307342b1537b87da3eee2bf88439126210a762cec51f764deabbad7751f86136c7d9577589be13748af53d181920392501c79f27a21a2a4fdca0313fa0a6c4fd576d95ca27e419d8af0abfb07a4afe55b9810e56e2b84d70916a1436e11b822b21b55dae0fe8270aed33f5c7f384d51fbd08863058220a68f4d1c2f485eb22bd5d862968566aeb75d6c27084d723bd5d6e8de84d923694586b188cb2a2af45e42708fbca2a3012427893a89d8b4dec26c84e122ad3b0e762915522a23b0a762d16122a2102c7625161a2c23b228a8c40f08224542babcecb219a08ac829574fa2c645642068ecaae8f5d1c8b653658c024d92510c29914415d36ac38540ae971f3c84980ed2d32018a3dfc0530f7d5d1e765841122b11b660ff86d8ae731274a054f118d6e3c42b94c5eb2f2951ce314808128e6027ab93c5e3245d45862069160a75b44ec89e840d1d7d27c64f893acae3b1e7c99e533b8f424cec9fc5719962611bc5a3487190e211bab8ac54321db43b42a0560b865202ea9d6d60b27595c26b848a8c953b1e04304960d2999265654e8994a02f405c26a9000a863057c2b7967e909b5d84249884ca61b268c48189b11d1626ba5bfc7a107912a7654e833b16fd3eee9868fbaa60b50c4982543783da1e8ca1b570f88b6039ab84c37b1681204e05588128de34e1c378936aae0f13f42a140a984a602a413949f1ac1607a40f289f0ad7f02e423056858a8612d42a0550b84a2059c1c98372a41f09441ca82709867483c398482da81220b4a264c0d981a542c6194995932a245a4fbc79b13ed595683b82d1230d57ee2068f68ab975afcaafc1b906ad547e2c894f091af1afc46b9518a9f70e1cb9e54af873609da46bc8d70df1524632e938ea8f707f4137508783d65c54843541ba5d2561aa00c05704214fbe19a9546a3970e7c3bd87730b2e472a9c9c57d28014e063c89310a6ff4dfc3609714a60f0cd43f152e386523d9a802c77b0ee64012967c37f07022aea537c79d14dd03061c580c090b7045c42d524183da16ca8e5c6630eb11b6636c802aa00b11443ac4f9b82361b0c2714f3d81fa2cf25b8c79b16e13c4608484c89d773b7c20691bc9d5f030c437c48d0f3621ba5f9c6ab09d21b3a5f6c6dd064a57ea2fdc0570bf52f9e3bd8773260d2f86206923e95b31a3c56c4bcf81fe14325e1cf3904f63cf25e0cf0129f647425d8d0a920220ba492a4b2d8ef61dcc5964adb94d20cbc5214aa3835613f40d244bb8ef61e04967414da702053402887810976127405c8f6b048a5c1a54ecb7f064a23fa25dc14d00a2197425d485b855652ba25dd3810ee6216c25d4a999f1e00e478f4a6f8f222fc2530c03927dd12ee9c0814d00a228ac25d4995936a0c8c4ca44bb817212ec51ac3e707c6279e24e8460897702e49c780770ce65aa403c82270976070c0e280e3048a1854139900527063abc4f38f5d20ee478c1f980390bca080caf691cd087a025c9878636897702e49c780770ce65aa403c8693048a18547b580eb04ee09cc80293830de63abc062835b13ce41dc8c383f305a212ec2858fe093cf1504444d1d1101b46dc20591c28fa3124c2478a4c829b2b640a646d98f121e1c08086d8829b4e043b9885b263238840a6425784ae0262379c7890f0e557c54e9392850b05bcbbc41838f420f120a6c0512dca4e3c9c0806d0f0205340c19655050a1bcc3e893f5148a27ccbad960b2e125cb42b7848b149e2984499934a8fa35ae43e88bed156e045ca3c976d1e22122c2b78bcf12664d2c5f347d1ad721dec3b989e72dde20d43e98151158e2a64894930b091615a456d92f90ea61b14b46841315811bce02896e503790a16b2a95cb24820a1453793f4850b49040369775025e04cc551827304ee0e941ad8bbc83070534b7280510f32060ca48828527ea27acb0584930b66227444c88d1104a1f4413b8377072a) (ReplayFast.packedGroup 6 0x1c941d5859b0d7e302c09886c117f104c638584b1025a07340e885370c0a185c09887a50f194fa62d1859f0b3a300404783ab0916543c2ce859f18564fa435f8c2ca7d316742cf85a327d23002a87d73f0c2e1814a1ac0cb090d4afe2cf85a10b3a308261ec5a30b4216742138bfa8e4b10f495f84431bca58c42cf859d187a4afc21e8443088a58c41d585a30b3e16746008de5037e1d8c245950f18562f9495c87a5185a03a43928a5f00da0ceca1a57ffae7e185c3028486987b30f461452bf8b3a58c42cf841114be30ac19a876b036e06fc3b192beaffb1e0423e8536ad2b19ccb9f56518b46167c2ce8c00ac6b032c9ab56318756168c2ce858b084e16145fc95ab8d86302a9bbc0112ca14b7630186e50bb9366e02684f5253135a6a2d85cd2b55347626d8e509a2305ec433862d912a1602212c04b2531021e2d1859f010e18b4212408f8be2023a321c62719be4a7c3214c3f99be30fc0cc4d0d88025b6c62f852118b5334636192a098ab18a4a034c3b833a3cf2047c08f07551d762d1859f0eb9210627893768333167c2ce8840832b167c2d086a1094d023e2f6808f1bca06646e2840f1bb2314c0ca87f110f2168c2ce8c3d092906562f68de519fa30ec2e2859b032a32041748a6119760b941698227008a31546da8d7d2f16016cbd19634832b17b46f28cfd187617242e385c50b36010c1748cbb19a2377c2968dd509d603fc9d49369032a062c292808b292514b62cf85a10d4213442969695094d33460cf93b88a5b167c2ce872309a215fa0ccc08f19fa0664047852d1baa17b46f28cfd19a2314c6888d0d1901344601986a10b3e168468887e90fe221ec3e584af0012027a688ca6105be0b4c113822b1b4235f49938d2c9a1b0b946da819d167a03f41698d7c99a31a842f68de519fa30ec2e485c70b3e166c2d08cf300be01146688c81015600ac07884af10fe219466f8dcb08fe5ff2668c0450d42167c2d0803918aa1fa43f8887b0f96129c25784cd001203c496e80a28a5b023c67e852d1bb13156022887714c130f63438d628a5b1714a2d819985d232ea047c5c90b8e17142ef85c10b3610442058d1d011e317c6fd8c3d1a2233cc02f804110ea38ec2968c5507da4b3426684db19a24ddc728804501fe155401580cf03be06649d44c5580be17242e3883f254e337c70a82e919a2011407f842b0055023e2e285c10b3e16740478c4918aa010443a8c5b28b61484622840709c24b3400d884526d22254272884118c521d62cf85a11a19023e2cf85a1011e340402088751bea343626a86a11b36231243ac2e9197e13acac048418e4615fa047c5c119e656a4290808f1a1a33dc02085c12b521484462884110ea168c2ce84950d0e35a2047c05f0b92171c2ef859f0b36168426a86a1094e1ee4b18884507da4b340fc802d0082327463982c31a0e023c23f802b2ffb03749554d1d8bda177c2e0859f0b42380c68e8c671cae56a402085211c8a135435083ed1b374f0c25340898112023c9544cdf8b46167c313841c90ef089c03d475d8106107a1d5c3ab19be1d746f4803f0822102c6358e5d1c121814ad485211c96135c6d887b9108a0fb42f58d208ebb0eac66f85a30eba31ac20780311c1239742f8860510ee003c0258407193214847258d9b1b62134c7338455087a39acb7cd7e11c3d366e2f885a30b3a21f443a84950d06185a43bc59f0b3a4a6443b84cd09ce13e4bfe8c988ebb0eac66f80470eba326472e85f110ef366c73585a30b3e4a6422084cd09ce387c7258627083a4a8c6d8475daada0eac66f96f910ee1d72bfece671c965fee0bd8db12d2a16023aec3ab19be011c6cd8e6b0b4616743ae56f9899a167c2ce87b9112a36c472584ed1cce59260bd85809b63167c2d080f50951366e2d1859f0b3a17d422c92991932115421f84cd1cce387c0bd80830b02355e20f8c3fa54e22421d5c3ab2ff51d7624a86871ae50eae1d597fd18d50eae6b983ab1932348402085eb0b4616742058e5d1c12592430295a9044e14841018e4b0fe21f2c4238879013e0fb424a8083099e1a1c70f8e67088639aa1d5cd73187e166c245840b1cba3824b2483e500be33cc30290672b52090c12280cb2ec634f43ae8db101ba0eac98192ab03be355c36996f904f625bc17a8d9aaffb1044bfdcde9101e3972aafc5972abd0f4e3d383d2aff3189c2114d1f8bd6347abfbc0812f2a09ec2db824ca4d71e7c2d84e7783da39da82dc49b00c53f2693582249e9f416c17482d31f913cc679882d31e9d5e863748534a9d30d8ca74505b9f0a0b5482d42918cea4accbd08290afeb172c2e1861cafe71ac415d49c7938e272436089e2938f1b0c35f89c6aea35d449594c058032033411192b28d670fdc60246af8d661abc3c657f18dca1e343598536af430334131410f821e01d2031d3630c0a018c03492b285435e8415057ef8c0e088a57ec7910e06513457e872eafdb1c0ca268afd26b15fae35486a70f195fa612093849c631c3c71857e78e1a0dd29cec11f02424e729dfc319055620f4a8083549b5b1e542bb86c30e064efc2d54dab9b5a36ac0ef57e58bda185abf1c6db0df55f86af492c52bc9147e09a851ea7ab4f545bf57df80e61022beec7690d195f6e1ce9484aedf1274231540583de126ca024f259e2e0b547925037aede))) (q (ReplayFast.packedGroup 6 0x4c60b88130811f19dc2b385a10b3a168c1d58bfb011e122c1f883fd0a4210b427d85a30b3e167460089bd137633cc302870f2126158a216c3f10a860ff21f8c3ab0cee159c1f89299001e4d8a1f8c59d0756168c2b389bd137616845fd859f1802023c27f850509620fc421694bf0dd20734a7646778ace168c2ce83ab137a26ec2d08bfb0b3e3004047867707fa60441f9956b0a0a3434a9146778b3a0eac2d185a117f6023c35d876b036e06fc3b18a4d1812150c27f952f27d2353c5db4555873251a21fec3ab2d1633ccc0643ab8ace122c1d5867707fa023ca5b87410b0a1b42241c1f307a111fe2f7861688fb1cbca2496ee87fb16741fe859f07561dac3b1843118561e943d48c2d17ca32a452f44318b8a5f121fec08f0d560eac3b9876f0916109c240847f25510eae047848b090627341d585c50d521aac1fe89db086211fcb4a92a88863023c2e2876b0b3e166c3b1859d182a4cb471843fd811e0eac3558555139a120c3b5859f0b361d8c2ce848b084e305427d8e3108fa56aa1d5c555139a120c047859d09160ff421883ab09f6270c2b3968d084e58c21d5c567091627341fe84310aaa120c2cd859d0db20eaa218c3e907ce0f9439243abad1a0eacc07870f0bba10c495481db27261e321fec555139a120c047859f0b36167424589d3182a274427784fb2b560ff42b3968d0bba52543bc87852faa193c95b54958a6607540eb92a90c761e32718c6c52fd630b46158a5f076632a45f245558aaa19de2cf859d011e1aec3b581b7037e1d8c6158a5f066a4384bdb811700da52545654555939a120c047859d0916109cc0394a907d21aac25883fd13861554a5a87130e1e19ec2f9845c8aab023c33b8554939b5834241859d0b4230444e689cf0b3e3084047848b2ec238c4213980709e611742f9968d296659c2bb0c59f0b3a168461084270b3e16742d08c2109161814a5456718e1e17742188564ac1b16842ce84831822167c2c28c20abeb1aa435596b68907133404786cd0b3e16742d084831842023c245858b0b3e16742d08c210e1613342138e7b0d56601aa55c6052b51120e0658482a7d310442078dc4a7271de4295847e9a9f0ca4bdb4cf78afa52ac9c9467b8bee4a6400a85dc8aab17bcbc744bb8bde1b22241ccf7011e168c2cf85a10916120c25d87810cee19fc2aa869d0d5a1aacad5853308fa073470a8e3b1b1a03dc257887f10ca021c20f875d1a9e01f464796712cc515563c095f5011e19ec2f7968c8977120c047859b09164aa4243855507fa19ec2f783e7097519ee2cf859d13a1120e245848330091556bf586ab0d4e075c29944838ace023c24585550d561e04afa86770cf6120c2ee45678bde023a2aac7812b5614cc23e856689071dec2458555039a109cbb084828aab00543c48781099a167424585350a6611f494c93e92d32155422f80b912b54fa62ed84cd011e070c9a586d0875717342e883fd301d04c60b6802a811f4fa4098808f0b4616842ce980b17f626ec4de83ab301a5834c0883f30b0a12c4686c6e9085b1c3c68685dd085a157ac08cdfb081e317ab06c1310b3a168cc0583ab301a16845fd93e9011e122ca91853525320fcc0e281d50096039a686c4bd2c190eae2ce85a3301616845fd81310c0a34341d5960d8dca58321d5c59d0b46602c4de89bb0b422fec9f48131011e0eac202870f0bba003c68698111f9710b47e558118b3a168c5fc92991c7613546ec4d0d880a003c9f48131011e127c25892991a1a10446ec580fad1a1204243843103aa5e842ee580d9bb2102c6fd580ba7d2109c245808f2d2a602606592a8ad1737642088c5e8acf07340ea968b0acd601621392a888ff073c23f8566abcf1e9430b55ab8a6214bc0ea8781090d4cb62cf859d0b465a5460044bb88521772098c59f0b3a04c425d83ab0d8230aa4edc48109061e040ea8536826356ac098808f0b421674c04932d07d2602caf38c2713b66012c05c5a10b3a122c9548481039e14849a58c26a65b6024ad58131011e1674245980b0e4a0f9499692a92c62073c4ed870b0acd602e24598070b4216742c58c26b01312ec36183aaa9531204241877b2951601e2af85610ef652cac00c6050a6d56ae2d1859d075612ecaf395aaa85705cca1555e78262162c38588bf0abd12ee09885a30b42167425d93e92bce2fec5fc8c0b0962161caf555e78b421674af39800b007162c2af55e78916023c09893e9097616742a188bf2bce4aa424081cf07ca1584b18858713b5579e9f488bf265b150c098877b1f9512ee1d5859f0b3a12ec35f8c2a89770eac2d1859d09761afc60444bb8916023c09898030b3a12ec9548481039e0f9429096310ac21b662c289c2897704c4c01877b097612c47e544bb8ef61e04245808f0262600c3b387630b3a270c4e2968d097a12ec2af95e70ace1ae406583ff0ad22b140e1817102e60aa436c8bc929fe02cc1c18825265a23741f987310c821182c02c4bd2d19600e2d0859d300330442d0859d091604c42d18bfb011e6004954848101a655e2c00c5a10b3a27342d18bfb0b3e30844e7877b2d1a12dc7e5563189024aa429083fd039e1c3c2b3472589761202387c70f0e261772098c5a30b4216749f4842717f604c49f484270b4616746044131811e0f9c9f4842d0b3a168c21389bb25ba) (q (ReplayFast.packedGroup 6 0xe3418b86bf146e1c0c46749ff93fe3144511829914aa3144511866b14225a3c52d8909120e27b453b8a4b89225a0c5254c5194b22844b478a5b1212314412481f3120e27b4064829328a21afc3b98a3707160f643818317119f4d6446788e2992b0b5482a4c7f83e6505263cc7a92ded31465088c5106ee31e452d8909120e27b41c68a372fda2962628cc7f144631e452d8c5103e6241c4f6948514ae0f4452c833f0d9a1afc4ff838b0532453a63fcc7914b6242448389ed0716296435f8afd146e51445084c5198a2296c63cd68f1421314648389ed071628445168a590db3314436c8a3698a3296448481f3120e27b41c683d1062e29540f38ea29213241c4f6857b14a9241e52c8a1103e20e6499b8a5b0766241c4849331016a1dd41e88c51067e28b45fe8a3702ce49ec93e935d034a03f4a49947f262531460f8839928d2187a5fec3810db1097612e8091249d2bdebad976891b3081c46c4af58f02088418949db82b202724e6c45f2fb2119a402c5d10b92185a2cacf4f23260b4480144d98b96092e2e18616841b358462389db18a208bc02984d90f1635ec4028de30b2a350c31489cd19f6179401982030fd24a943fa824b055608324edc9db1ac216544e683b507722ff41228af515ed2ff667d84d90f1635ec1628d9e95eb165426c878b1af635844e683b707720aac57a44d98b2a136440294a4962311d467945958b2a276e6b08c47045233ea3c4c5e51b9e29822cac59518fe0ee41da95bb1b9220146f18cfb0eef298401c95ec8b2b33ec68a89db1b65136640287890eee1654b408d6109b2367c58883b705362cc41918a189623311c1da83b707720ecc5898b25139a0bd412f825d1af6174c6ee44d9900a35841da83b9076613649ad95951622279c44f4b1189b256540ed81c9048a03922cac3b909b20edc58783b504be174c12e8021058235ec1558b1089b320146b083b5076e0ee46a189cd16222c3c26c94d30b2913665fe8db3076e0ee458783b5162232e426c8595855635ea26cc77f076a1ddc1db83b907665664af18dd31bce0e8c1d084d90ea6165458b4bfd87720ed458883b316261dfc3bb837706fa0d3c5908d7b2bc61d52402cd61076a0ee41d9880517fa56444e692b098830084008812297fb33ec40283b507722ff46a1863504ca008467383b5076e0ae25feccfb06ee092413789db813633a2402cd61188e36cc6328d43139a276c6288053045e31e41368c7f1882201467d49db9ac236cc63289cd188e0edc1dc83b313b633ec1148adf16262c3c1228d9f0646281a4edcc65188e1e240ed826d18fe33ec5fe95d50072276c02b8dc319e61814ae992a898f336cc67d8c791bce575c1da83b729a65712632c2692b212ff6ade809b19f600e4aea8c4703b607246b089db00ae370c679847501d5276e6a18c47139a08a42da49d180725f824e6cc4704f6350a33dc66d2469128ebd58f1902fa3d02006cd190cf600342518de10882386c2d4844d1c5e22e4700846b08b2398c05c8d6f0d0e2d7a45cc5a70b520fc233dc4a31bc2003422c84a31bc2003422687870eea1a6a251c4a313b63192251c00d01be2742006cc950cf631942518de11c6200e400682271172273430d85ed0bde398c73481f910920ba416987cd19ae3654050804501fa4bea4e6c9cd001922e664a81dd03961a0c45c8e630d2e03aa45cc1f92bf2212470d87cd2c4a56fc6aa44a3894622e4717844b2ede00342f882270c3627363038d6f045234da45cc1dd0396122c07544a3992a00e4b12843f1aaa398c04085e509461a0c97295af1171128eb128d55087e398c31485e5192a020433d8c650072003421a8e2f0be216a46798e0107ba089c0fa85a70b4a186c2e585cd0bf2181c2198d37013e008402b87c309962ff43d687e70946390a006cc951f9e37840068e1b087e398c53087ed25be58946aa86290bca10d43228e2f0d0e35ba006c67b18ca3f3c6f0800d0bd239a469d8e52801b3254041867b18ca3f3c6f0803903ea080c4e6800d05d239a24e6ccd7101e394a006c7f12c5638041ee919f139a003402b8d37256f090cb2f519fa932335a7e7cc95007217ac10187f1108e0fb4718c4cd0a86394a33dcc950cf639a42f48fcf1c3638c4b1297951aa93f3e33d8e690bd232546868e31846a35ba686c083007256c4101467b992a00e40fa8d6f046a19ec70083dd0bde38c470d808313b6378404f8d0d0f861eb44e6957519ad38c6b128d552f2a17ac2f28de1087e398a33dc2351a1a00e42d385a9273e34dc33d8e1b2c4a35546a7c27b100919ee33d89db1bc119ee04183df0b52169c9cf8d3707ca08d4686803903ea5804721809f0f861f2c95287ad0fe25fdc4e680f714f2355466b8d951cc618d428586050d5a19ea686c5a70b52014c02a964493b7169c2d4840d07e238024e8c5a91c5e102c2088e0119e631924e6c0f501e63654b0e8e428deb1e5c19788cb106a1bd441949c381ea13644dec6a1095920be4178fd309aa3f3a417c4e109ae467a402c0810b691cbe0b6810a8b6b1cbc2db85b5100a0932397c2030e4a1fa42dd92a504991c9641782028db30c7c15586dd0e061b6446697528db3207441295ca8cef5c7406a97428acf15ec0f394ce885b07141ec43fd83de02d40d543f18c0a10021d5c6ab09e61b220b8c58b1801) (ReplayFast.packedGroup 6 0xec04082ad02ee562410487c2855b082c6a68c8d1a1e0b2c6dc8081007618a42f183db188e1bfc104d2a5049e5b140fb82af055a1f9c10487ac8dff0ed41d988b318e21c6c1d2420b841636e41658d0e84170ee41da95bb06aa396c32083eb1a2a082c3f0874f08c9082e1aa8e5b07720ed4add8e13188e07dc68a86ff199e189c2f1820b146e38e40e481d1034e13bc9c6420b87720ed4add86ff199e03cc68a8c8d06ee0d5472d864107d6311c232874f0fc205dc489820b041220a2489c3b9076a56ec709808300760f6c62381f721c520a62b483b5076e0ee41d98b8f172e2e443818b9303da533a3f0c3b507660e9237fce1306aa396c3bf81d119ea159472792911c72151c267916086ab343c17cc3b5076e0ba41698ccf29a6362a0d8c2f90362198c50d42f98dfe29c44898a6d03620d54064829505f24cd4523829d140a286c1099425146628ec13b834514560aec05a8aa9055645fa17cc35501920a4c1248295040a244c53681b107720ddc5318a05042628cc3f093372d1e5bdc1c882f913ea0c5c11f8a3b02ba0aac96883532d7a20a4a74881f0f1a550c2d38a5c8fc30d5406482950362244c5368a63140a084c51983770526092452387a1143650941cf8a3b145627d415587e102ba54041a946ff922629b40d883550f4e291c14e8a0514360324a1282950dfe0a4a538c5c50b9a244c30b42f986ee0d54064829304920a540d893372dee0e444fa8a3b02ba0be2531c29d148e0e6c50d4a518b4e51aa17cc317040a1b541838a3305560d4c45882f89227244c50d4a0384820a5248ac45104ed244e0d8849d28a923ce2e685c50c391bfe12488f2836306c4523835501920a5414982490dfe29b414e8a0514365094479cce714751bfe37f89f5105b0324405c1ef016e338a37fca710362291c534857b06aa032414982491436509451d944d2f1a20aa0d8ca7114d21e541aa83b9122e244c06481f3052a0a4c40581b10dfe1c0c3808a3b14c6096c2d2817303be20b44fa81e7262120b603281f301920ee41c783d106e20c140808347028608fc99292d0836329c45348a1b06aa03241498249052a07cc1dc942514760e040d889f50af65024a26815d091620ac07587df013659f20d8c38103e61e542aa83992a8a4d5c05a94db14da0f443b787750916017411f8d37068e49ac18281b103be0d640b4882514c62374a3194e490170d54064829503e629c41dc8899104a202c4fa882d143650941cc954529b628ec1e8877507024fec11f9618905b1bfc3818a3b2a16286a405c899104a0d540648293049229c4a268a3b28a2286a370c4b11de90d561aa8a688dbf13340938fbe86ab1b7c53883550dc215a42bd950d13ea05a4aa943558dbe29c41aa867514da19fc52884910ee60ddc68c8a4714360e34aa28a3b0fb627d2370c67514da19fc52884910f3e1dcc37085b1114a286c41d882d1016291a416c6df14e20d5433a8a6d0ef64fdca2c837d13ea542c51d480b8ee64cc2370c1e703da27d49d18a468dbf0d5433a8a6d0cfe294424886670dc2202c36f8641140607b499a8a468dbf1b7c4fa86e11cdd202e37086df13ea1dec3b98917122615a43ac87570be655649a88a592bea15ac53146e18dbe27d41aa8377073a346452346df9436079c1aa867514da19fc52884910f3e33a42d888a510761b7c523838527ed1b7e33a8a6d0cfe294424881e70f3e33a42d8889b26420d543338a030c82245c489945114762f9caac869f14b10d56028835514e233a469d435586aa27d4028867514da19fc52884910dbe281466b87db14751b7e33a8a6d0cfe2944248805106aa27d441696fd2812229441d889b117a4c8444c81e70f3e168c3338279122a084c51986df1476514465c8a468dbf20942bd870302ba51341c195672aba23cca9e86df0dc2202a416c24904a220b451d435580a219d4536867f14a212443cf877b0ee65514a858a4714765a4c14e8cfb06fa1c0c2d88a051cee226444d88a5062e209445e883b269a32e4164949f04920d5269dc05114d234ec8e589f49a7719fc528867514da12443cf81e70b62226445288251076014433a8a6d0f025a3c523829d070a060c5158a05062e084ca4f830f049209441548a3b02ba0d4a67dc67514da032414e8a0500a229a43bd8cfb2dfa085469b8ce914e134de2b4891712261c6c2bd85772a1a27d452c94bb02d202fc0f794f89a3329a433f8a510cea29b4248969328c933ee1248a690cfe294433a8a6d09221e1c1dc891712260144128825319f628ec538950d105a15dc4fa8a5902d202fca6d81ef1ded33ee5348ce98cc61dec3b98569122e244cb4387592ab20e7c52c857913e9339e5348205042628cc15583792d261e8c94393bf078a1d9441a881f05f1335ea288a47053a4f34536455583e2155265cc3bb145655a2628c1410dda4b4c18a8213069529de0b684b90ac1292e9558128946f0f6caed86a5277528b61ae82c093ff090c56c829493db17acb6648c38f3220d441b88d111865f7437d49098f3e124c92248839106226a483c34b0625233e1bd93f902ba540a1e9c39b07a51b6648389ed03e62844b478a5b0db20f44abe838d14aa295c51b8a4b0fb51b664678a112d1e296c52c890713da0cfc516838b0db1233e52c8a112d1e296c48489ff14ae1ea4a4296f706ee)))) (q (q (ReplayFast.packedGroup 6 0x1b6c4c795871355378e0ce85149bc32ea44d64ddd817e252a6e9c11d0d863bfa395c6c30e5537261f383e90e16600a6e1c58d1751367e33f8d9e9b73266c380942b1359367e1f283e701aa12226cad259244e135492f4d7b87c60fa492c922709ae406a6b7c0bf08c934de3398480975305a4a624b0d892e120251dd27b2745205e245864108b9184617290628c1b3fb47fa85471fe10daeb0f92e9020a04b2156d02123460b54931423b855a08ec30f89691af64e5c82d9743161a362c3d487a511b207bc152d76d163908ee156861f12d218446bd8d6f0d060ee413c962b00be01b45d49743251a362c306836b0f1a1e3c3d2823b04664f1c34c9385297a17bc46c81ef00f628ec0168d3725a60d6c6ca8849102e0a945df92f3143a104c5484d958bbe36546cf8db385ca46f26cfc5df07da1334b804d95a3523f548d884e107d934de1568ba90c3e25a41dc962b251a18346bd836b0f1a1ea41a54bbf970a298e5c68ea7151d08ee9e3861f12d22ea4ba182ad077258ac946860d1af60dac3c686990f521e943c78d8b040a34dc03688d903de07845318a17170a2a2c5a78b87067a5e7cbc1823a94c7298c5a98b8d151e06c419b8ea694c72efc9db889d0ffa43cc11d436b92d2184431e89690c2235bcab083b92c560f941b54611a5ee19dc149436b8cee184494681412a42098c38a836b14c534de156861f1a6e18449cb4d8b80be511269bc61f2c5625a415696db29864a343068d7b279218d46b7952104c605041dc8d3706b60d8c188878d079a0d2a69bcd7b055a5b6c9e494c3251a35bc30f89692ac2548469b96db279218d4a908d8b04c534de31a826307ca4b4c1598d369b175b6ca61932712d2558402f83e5288a416c499871506e135ee30f8ba912d25d0c6bd8497161935ee156861f175219dc4b4942300be511482d94570cee4d5c3d287a9074935de8eb90ad05ae47ea6b7d49d298657fa6b5cff721120ba49034d619ac20b9437f4d619ac23e541678f7e9ac30b3417390689aab164428a4d4fa9865aa414a4d4d8e8a1ce43c64baf89325d0a5d4c2ad00be530cb548b9097270e9413b4b3f8d5e1322586c69b0c0a4e4257fc3932749183630686ed2b512bee3b896f684af05bc12b4a25967e2ff45974a0183ce15bc75248d98196126c07542adae3a017c30f93c70c0a33ccbfa939112d2187424d928f0f1e1dc43d287a9288a032c07581ef00f60ab446c834b2f352366875831b163a28045a98a0d162623645924a01852e29ec7538b1a855b032c07581e11ed609dc13982ad06ee0d6c18a831b08ce15a45008afb078a0a5c41a88d1261628945c987eb17512bee0f78afb14862ebc5f88bef1ece2ad257dc1ef15f6291cb6b8ab895f707849db8ea3113a292474a8bb494030c6c5008b0115fe3a8c5814a01878a4c2c41a8b0d14023a5457d4ccf999e5b326a1c63d06c609924b4c67312d116567a785948c631614a5f462f8c5e18c43c6432982660ca4a964d3b80a22e4269bc6570bb934662f9959c9a2b407c7c782d31fa1343e16f82d7240533ee33086530bb927ce563811d13e52c765768ae514e63a9c5794473963a11ca67ad4e9079a1e32674c39926a92e5618e8b94978b0e2c5e24ce78f4e5762671cf7109aa3dd266bc1f9199f00eca4d4cb98b22145a646c5092cb5317613494fc98ab09dc0468270947f1b6451f4be78c6a09ac3324b97a5d24b4a5c8c0c905292e3e065867309364aa2554c6590d35216631a826b2d11105e2498cb1113a21642498416954f1bb478a4a71a26e0b447e145958b2a4252536c5511e2122c61c082ab29ae22c4a604a6381c6077a52ec4752e8528ee0229608946f11d42024a338aa213224fac2d305ca0ba47e346ff8dfe0b44171918e8dff3fe41658fd28c93084c14a418582ba0e0c0c242f9a8364b4a156c01100865072105c24523a108261058e551a1e0ab46dc82f9191a34546a68209041a311c2268e271ad60d562f2822904f61a1cbd242f99ad6082c72a8d0f00720d5462383b5077208a453087e90fe24a943e588291a9a56ecad28e128417343c104820d0bea0ab46dc8c47076a07240e883b305f21d341d183a51ad609b41148c8d0072082c0298c5d29320fcc28281a685f30be472d4355855a36e41da83b302ee0e941d083550cc639521aac3b3055a36e41da8177074a1c6c62386ff1a1e17941aa8c8d1a2a35346b5827b04525ea21aacd0f0bca0d541d983b5055a36e40bb83a50dfe393c38d81d703b607240e883b702f6192466788bb29a61fcc6c58a61058a35dc6d549138a16049a1aac3b3055a36e41da8177074a1d3c1aa482984f65b1237fc3b5077218a43138d4d2b76384a156c6ff055a333c16695e31b151f8655592cf154d1bfe1568ccf05ce396a156cd0f076a0edca6982cb1b15082e6238c651a9a353c6b54209841239541f5820b0dfe32341568c6c8dff082472a820b18ca35341aa874d1a1e010462383b507660e940bb8d6b2f9a347a105cd0f0416362c1658db886ab0d5472d42af89b65b32156c3b5076609b4ac7420b876a0edcaf18e5b05d2534c6674209876a0edc1aa8e5b041256346c542099a1e082404d83eb18da082c6a680410bc6075c1da81db039207441d982cb058a36e46d5819d074a35dc38d8c55040508261058d4d0c52178c1ed8c47191a) (q (ReplayFast.packedGroup 6 0x5c1f283e7216e489c91d92490bd60104205925101be3dcc041809f0f9a21241f684cd025235ea4c7c2e505c6407a4bbd2d5230d24b634f801f002e01ea494c3e3002e4644b108ffe920716dc04184212b6a11ac85b88d32151239601480172b9d234e2f1844f217120ae1f383e9248e135c806469f87c60f9c34f921707ca173caaa95d32452189c2e386170d0624b41138eef21221cae019872a8fb7189c395c5e51b9e080a1dec3bd08e11a7e3ed83e507c61a7cba4872b10561a44469840d1d5616b43fa87e91a3d234e41583e521de0f9c91883e32e9217ac39595550d3e171c2e786172ba61a0cbc886271b9e347a415c5c72fd20f8c1f297490bd61cac34f83e711a6103411a923123860b7416f82c505ae401c91f919523e659041ad834d1056446a469c3e307ca5d242f5872b0d3e0f9c77e8ed904660b7416f82c505ae3a347878ed11dc659041ad834d1d7220ae99782028fb70f941f185d905e600a415e974910563b441f38efd0e5655542e385cf05a61f6c787482b87ca10342ec82f300520af48ca83e7246200d41f195550b8e173c169923f0fb7185c36795d30d061334afc97908e5700d40208ea08d3f0f8c1f2974e8d235d7411486908cf317ac10145ad8bfa50022a4d3992456407c26b925a89231de43aa44718b8e173c238849d0c2d11c64d783e507ce5b1c4d1848d032625dc061866d0b3a12444dc83b107d237242a48679135a24a42b781e70b5a226443687bb08e20fdc46989aa8cf3372401283e30b2e02dc4e64549892226e46e489ad02ae057c0b089291336165c1cb95528923263c24886790a921f6c49485930d8626a233cc9af0fb624a42b4856d1bc11246248864107c60f9c245869f08c1152624886410fb624a439589b51352124432089af0f2a16743ed89291056064c4bb83b107c60f941f383e90d3e271c4d8866b0cf2163423089ad0932268c2d581b5113a226447288ad110a21b49a686d527b6503c1bb89ab0a6e240c09781cd03d61eecb6e8549021a138a4e3c69f0922190451a49b58fb624a42c9898f892219043ed89290e573774be7469f8fb602dc4944491832625dc1d8882b135e1a7c248872b0fb624a45d489ad0ada263c6f389b4931f1e542ce943d11591cae4d787950fb624a441585690b2626a43958569092226bc3ca943e892312444d889af091648444a5c3e507ce34da248c68307ce12441f296c7032625dc335930c892326bc4a585690922064c4bb866b0f2a1f6c494882b07c602dc24c8593089e268c4d481b511ca1caa4a5c683135e124438d87db125226bc5d489ad0ada07bc3ca882b0b8e17541f183e7016e119433294dd133616ac1c093c089230f941f3848b09225b1c4d147db8fb626ba469d587131e04cc481482b87ce0fa43818db88fb71a7c4da87911bce064c4bb83b107ce0fa42ce81e70af64edc44c88a1115a559c6dc469f832625dc1f283e70cce19ac33689b1161a268a33cc19312ee0f941f380c313461264b6341bd817209ba0c9c6791b3e268c4d7848d032606f433c892907d20f9c34f942b135a057c4dc89af0f2a0e2c0f385751d4a045c481469f832606f433c899b137224a46cf89a3004a17541f183e7135e1f6c245849113624f2c131865d2d7d19e6415869f019219e4501482b83e655f4b57469f819219e414a81f3002e5824076849d2d5d19e633a85c72e7d06f60c981bd1b924cd41c880250baa5a3c13193f3019219e43d396f703e600a40ba975e851b114c07641bd832624a44d781bd1b3e268c0f38641091a19644d886692f2506f64a58193125226bc0f383e307ce483c4cd96bf017211942458569222a164444d89a926421a7a0c9c193051a064c33189c68327064c4e394190916367c4d189b9105a26c433487931b8626b40de8641135e15b4b7985aa837b06f43c08193138e02d4be785691b8626b44dc882d13621e4c0649453133607bc9e8806d2832122c1f283e90b2626bc4d485ab113a22643e9888b11a626acac385371206263c097831d2a5906f60c989c7016a0324a29899b1b8626b40b089b9105a26c43c98d9f134619a4381941909160f8c9f98249135e06d441581bd06b1271e0c9894a851b0f8c1f380b70b2e11920c9c5d90052171c01285d507c60fa499b819317520a3470d82bd1476098c36593cb27e61dcc02893a31c4e271a70dc28d03262ea499b85d90b8e00942ea83e307d252c43658e43071e098c9e593f31c4e01444e3c515138e386a721c0c9004a0a34aa081ef003e17542e783d707a21dccaee93f31476098a146c0c9003e173c00b94db1c8652c403d41938192064c1cc80b528fe4d5a0c9ce4f296207bc064801f004a17542e7954103264fcc131838f147657741e8419383de1e043b987870ef65bdc9d1830503260a32727c0c90bb200a401285d50b9e0af472195411476098c9f987732dee4e8cb3281a325a1390e064954529b633a43b99665052928ee1c78a3a9c7327d437f4223860e088a480c90f28562402718c3e507d204cc09a89cf9326561c4e74e2f83d63a8a713c5c70baa0f8c1f38399033a5f2a70dc3e307ce0fa47df916922f645cc2a389c0925b171c2e7861c9247248cac3892c9c2742fc83282c920f138067988f76938b0f9c1f495ea925724ac2be857b138924ae4958577125d379e1f283e90dba) (ReplayFast.packedGroup 6 0x7c48c8541066a0f941f49587132e2774012847681773dec7d082d31f5500a61c783bc804b252c24989e0802f05840128193002e245c48881a32ea6235445088cd0f220ec41f283e70b3a0ebc47a899d121e1c042b688a90b56199c336848b0901005e01281930bb2171c36583e307d2159c23e84710b9e1e4435f85d503d6005c4ce85930a2a043405d856d2aad005e3c8802907c6005c1f4812312461454ba985692bed17562b3892f004a05842b3847d08e2173c3c881930762267437a866b0baa06dc4ca89d31de25d4a37ac1f1073251a44eb45d588fa11c401285670b9e1afc3c881930bb2171c365859307c60fa428a810d132a38c487045cf926207c41cc94691322276400f81eb0b9e0e044cf8167016a2a8a2e7c99d13aa15b49db889b117a1c041f183e70e62190405f977c88fb159c01281930bb2171c365838708fa1bd44984567804a064c2ec85c70d96159c23887970b9d159e2ec85c70d96005c0148177024600940c9838b0fc6045c0b082790ace4e6c4ec86bf1fce005c01481770246045c0f1834705e61e4435f8fc32b9a1f7449b456787161f8c08b8567067e27647b389928acf3f9c35f89d883270f9c1f4831727b2064c48b8ce913b224c43ca81eb071615ec08b93b711364c84a18897d11a5064e18b86bf066a244467488f50716159c3818701120105860b0926f032623f419a898a82c317642e386cb02c2245c4c581930f2e175237ac99d13aa27642b6930a82c300942ec85c70d96205c23e8161122111f61c386bf0f220f8c1f38ca90b9e07a43b289230dea11f432085691add205e0c98983032623f4238801f1f4e1504490851903e20e6449c946908ee124c4c34161870e0f8c1f381ed26165c4437a8569102d0096012816108e11756a8c88391142173c498899d13b227542b6914c8b9f00a41f1801707d205dc0a5812316890d6609a9696834717642e385d50b9e0f941f486db0dba242cac388fe82c31e5c2ec85c70baa173c47c953f12e232a2012c5d90b8e17542e7802511f254fc48e8fa7299100960f8816107a205842e3802503e226742ec86cb034617541dd81930b8e17642e783d90f1e1ea4332892911f254fc4ac81eb0ada0cd4baa41618b8e00942ea83bb032626742ec86cb0b9e0c5c4d6838f125a54fc49e8959128a1e4435f859f17fa05844a0833f10ba4e6c36d952b119a2094ab3835904fa0a0486741a387c60fa40d18de2935b267401285d90b8e1b2c2ea85cf07ce0fa4a9f89590d7e47f48fb85470b264812012c38708e200942ea819304c20ddc1c58381123a2514a89876f251119260648648935319ac9f1494b891612344a589be92ab19b44aa49a386723a9a4cec589175126561f283e90db61b744e749918f261e444ef490187ce0fa4480497d87064e524b8c6db0dba5b5249cc3e507d225c4ac3897c926f0f941f489392b0e24da491c3e507d21b6c36e892281770f941f495cd0176272cac38990920b15bc0f38795242512062408904925b1c0c380899c925317642e385d50b9e532401285d5120709dc139838d04c923961c494e729125462469c99f2856275243bc1d30f1920ae6718f688d3f1fd42d643bd82ce0db200fc90312520ef400f892d10ee20ac96d82450d3d21de34f83e5081609148e1482b84161a7a00fc3bd12521a7c2e385cf1056102c00f907721520914472401f925200ec1de869f003e005c1f3807b044e091433c95ed239920ae494803b07ca0f9c9188083013e24a41f2909b00761a7c00f80170f961fc443b8678877b24a4481869f003e005c1f2807b044e0ef4415909b0bd6010433c87f10f96211c46995e91ed9234e1f483e5246e00a41f684cd09ae49a4803482b8d3e005c00f807b0486089c18b8929004a1754205882b134645b47b790f12152015c2fe85eb008219e439287e904f209ec3fa91250b5a0984179826709062652415c92908160ef434f8017003e01ec121803b11a6020c8b690f12152027c6928d1e877b0c5c1f3916710560ddc1de49a38d3e007c00b80df00f6090c1138929004a17542e78f471e5e3ce42f580410cf2015c2fe87e90e4a1fd413c8bc30b5a098413282f51e9a0d6cae9978491a71a7c00b801f00f6090c113892912060fa401d8083013e1f0c3e687cb0fea21243f88679215e40c446995db0b5a5b347c782f305ea135483192832175239624e861a905724a448183e7214a47d42f580410466080c3f8884707da1334472882a933716842cf84ae92530f8c84889031252266c91582cb05a247bc6468ffe93370f8c49482d3212124a61f19091120646444cd922b05d23ffc17291ef034224a24cdc3e31206266c7ff85c72ce60f8c84889030e9e0b8c8f7499b8bb200a42e380170a125bec368492b8bd65682481c99b0d3e0f8c1f283e707d224ac84890a5215e426c9ba840b2152037c797803b0106027c3e187cd254e212448196cc9257266c34f8029003e0f8c00b83e707d201ec11389a3242e48842a389a91256143c09181771752256405a8f692f2e02842db87c313574a9cada492b938227145d4892b139126a61f483e3244200a400b84cd09a604a47ff43bd89060ef24d1c69f002e007c03d822700520f941f485eb0082080c3f8884707da133426784dd246e40542058125249a05dc06f97971ee1266e34f802907c6))) (q (ReplayFast.packedGroup 6 0x251c4af893f069e256c9f88831104a554c0b494d712ad0a060e0859706a500560e080b70c3207fc0fd822704fe07041a9802703fa00542cb9281035a0c543b887790eae04a4285850322123d8c8f79729210906f60ff81fd06a64e1c0de894284ff070405b827f091607041a985971266554a13fc35304fe06f40ff81fd050109fe0de827f069e07fc0fe8353270e250c0e085972aa605a44ab870512b61e7c2ce80b7035a4a040c0866b0762176c01380230bae12644a689510866030c17786410d16188446386d510e64f6c4a985370a6a13ac264434f83820d4c0c0829b266e251a177c1c106a6165c0d685c9002a1d6ca46846485034e1c4a1827f0382060499b834f0536251a13fc1bd038207fc0fe8353270e257cbed894306f2251a0e0c1c106a6198cbb581c187aa07fc0fe8353270e06040fd82ef1286246c4ad815d03ce186c40490c906a20a0413f82ab127e070499a89468c3707fc0fe8353270e186a0e0c59d03020ec40ff81fb0f464fc441c883103821cb4454481b8ade225a177c18103fe07f41a9938712b6014499a894705de0a6c4af85db0b92175c2e888f72a7e1e94894848b15510f561a99335037a07fc0fe8353270e251c17790fb2076009c00a82d1024620ca1ded33506a50db62ba94e686a70f540ff81fd077a06f44b5881b06a60e241b681671235206e2ed85c90d96216c0c081fb03fa206a42dc809030207fc0fd81fd24ee0b4c81d827b205520ce0c081fb03fa3ec47d1827b1f310ef61de83d5136e06042ed85c903f607f44d986cb0d7e206e8a790df04f6442a404c18103fe07ec0fe90fb225e09ec868462b811e36da1dec3d5128e18ac1ea8947136e0ef41c5892686a70d4c4a3472d8daa3c12315c6d1124916d641c887308dd0f560c081ff004e07ec0fe8015037a0f54396893512d6081c2da8029123618ac1c5811702463e622dac1bd03021cb41ea8935040e07fc0fd89430b6a0aac868472d837a2024396893e901306f449f8181101219ac1ea81bd076207fc0fd8aa7126a25ac47b894312a61e4c38185a112ca1b6c45588d1067a5f8a404d485037a257a396c1ff03f607f41b7836d0ef23a1a1eac1bd03e607fc0fe83d507ae1dbc1b7893f0dfe06f44b546ff92ca2ff44a143d583fe07ec19f830f061a1dc40e283d48c57176c2e485d70ba2558a30cc5c90ba2186230dc94306fe246a2dac96b0702250a0c0c181090355840fe81fb0ef61e1c3b992f707721724bea434f83fe07f4899834f21f10deebf383a086a70df44a142ef92360dec4a1424d80ae16d20d4c2450c35060649d81fd049a1204126865d271e0d4c4c6809b05de247c419897302ba0ddc0d4897503ca18ac41c87df11d20602315c85b06ee06a44ba883d13010d4e177871b131a247c0d483a511ba1eec4bf42ef849a0bae05a9490849b0bbc37f824d2abe247a126c8e9035225d41c281e5130a1e8442d83c51062209441a881b0dfe20cc4b9815d0e5a3bac1ab82eb06a618ac01c8081049a20243e595be906707fc0fe8395270d1cb6155896f03fe07ec553897b035225d41c281e5130a1e8442d83c5106a1f4c1ac88fa8dff0bbc0d48975131a20cc48f83890e5a20e441887df104a23744bf87bb12e60e94a7f88d3021a0b5437f48dd835225d40af857511ca23ea469c1a912ea0e240f2815d0302026ca3d48339066216e0d48975065a23ea419c98d077a25cc0d4897506fa38844bc89812e7a23ea177c2ef0b92176c365472d835225d4a8c88fa877b07fc0fe839307790bbe4c2885b123e0bbc1ca874d12e605740d489750e5a1e8447d883301364e3a419c1a912ea079408b8181264220cca8b485b873e0bba396c1a912ea07fc0fe8377270e0de44b946d1816a51ea0d4c93b035226341cd82ef83fa198c13841a991f224ec47f896f11fa23d446989730bb607fc2e4871b0e06216c48f81f1073251a44c28793120a1cb447188dd1036209415582ef29ae463c1ab810d12fe1b440ab8589035124160fe864128bd23e647f896f063a23ea42dc8fb03c623fc4b788d312e623e442d48ff91fe0cfc480c5c90ba2187247fc1ff03f610b6187830d0ee210b247ac8f511fb234c4b9837f070223fc4c641bd83fa06f247ac8fd11ea263247ec8fd11ff4cdc48f48fd91f623d44c68177004e005408b812311fe23f47c148ff83fe27d447ec39b127523e62bd898091eb1afc4c448d383fe07f4014891f11a623a608b88fa8dff07fc37f908a91a707fc0fe802911d24e1c4c688f5123e0e2c3dd88d312fd23d648f838b03fe009c00a88fb0246045c4fa8f8291d30e3449d48d3920a26023ddc1730f7522f6303824326e12176290949c902f032cacb451fafc659bc28f47dd8cea2bd23ecc5730afa15e461644a389463d223ddc1ff03fa1c5c1ba4731870e0e1456446f782821bb4bbd94d08deb1e84b0a45d983d24f54b4b45d58f3e0f8a2e7c1ef1545171e33688e88b571e8c982456784ce53a2240c65d04e111f6121861a88ef1dec3ab447183de4ec21f4c7bb0fb206021f3c795276d0f960f5960a864b1b7419286f6803f1e0429b4017802e150c00f4025893a117200bd6af093a5abc012801687c707acb8d41a38f3624320c9c7a72ded05860f780b527a1053e19a87d311a2053c17386f6804b0f8c1f386590b22117200bc01713c6) (q (ReplayFast.packedGroup 6 0x137c17d43c799c238dc26e83c688db13442678e37078f112c6f543ad9c9a389426d844b1bad0c6610083591832198c542820106b2306432c86410b4a0eb42b781e70632305c3cf93d70b4a16a45fb86690f3e1a221d6c20106b230643318b6886b308042d2835915862b121acc5a50af615d460a42fb99a6338426884db199a130c65e4201840215a40e581d32779080617d82010dc6580c1ac839f09422e143608e3d2cc239321acd60304020d642b882fb0b4e265c29e8e3c86b30bec37183770ad2072c0e985a516f602fc1cc839f034e2f942d28c2d0f2e04342d285a71842297c0f4897485f7080437185a50aee15ac17d835917020e645f54359873e0e745a642fb840215ac371837705f60e7c2d285a916b65cb42d2832d14290bee100856b0aee1b8c1bb85a517020becb88832d14c90bee0ee848b26ad080637183770ad2072c0e985a504022d9c05f8399034e2f5c08685a5182a1e8c0f685a7181e25d452942018dc60ddc2b481cb03a608041d682fb16de02fc1cc81a717be0d641968a5a86b32f7c2d38c13021a20f441a87d306b2296a17dc5690396074c9de86e3073e0ddc1ce8b490b4e2d9410083ad0f460e5c59c870503da0bec59485690f0e1df40ec87750f0604342368311055259049778753104a19644188b6b107a0f1c14d832b162e5284574446d8b4e2d9418b883d106a1f4c1ac8a10875b2da41cf8c1e84031b8c1bb81770ad2169c0e581d30b5215b43808b6917f2304405f94dd0732069c5e48bd92c061e5c4ce88b1177226bc1028201135a0eb40ec859b0f0636a41888d2b055211b428d882725dd08064cf85a70b524e7c1029603136237dc63a8df30a8e37bc1209625086a10e458487e51a8e371c70282012c7926c62d38c110b520fdc5fc49af83b21e0c18a82a925de2094418951914a926b6120834a933f169c60885a917f207643c18313040a0fdc695499d865a2952250c5a70b4a2dcc5bd84a116d1265e2d385a5184e30b42508c1e8dc715a40e99552863316942d4962917ed0bee371831905560bec1e24995ac96397a4c9cdbb1a260b9472f49919c2e151c71e498d826a0f8a4c5cd8f05a2344a4c4c98919c2327c1698cae931359e46ce82d11a45261e28b96050a19235e19a88d6930b07a45f6465b8f4a196a32bc64f0cae17724c1c20b1e0110560f4879d08292606b8e94d0895703d426b84aa8dcb1b9409d853092ff17bcb39497d8f4a2aa24bdc2e91f8925e6385976692eb04d4b2c436d82be0db24b9caa706891bfe00a839d07320e3c37f4971a26645bc169905092df3c8c79f82d31e9525ae8a2904705a644b2484c31f121125663cf868c92af12c429846ff92d61bfc49f49538be62c9a4a8c5ed0cc9019e03396a4929b07bc05b8593129724a40d34945812e18fc1304943a1160b5482c40d381a600aa2c3c4b129da161ca0b4941806657b453c46e58a5e534437282bc927b1744303860500d600aa49dd6ad005524e617c97432ec51c262ee87090c2d11f6303847c8c131824beb4017802e33ea49bc017298d1c3e00b870e9263005c96e4131802e04c2497c017273924b600b93249253005ca404927802e5eca492c0172865204e00b8812850b005c1424923802e520a490c0172d1923c600b88f0923f005ca6c491d802e5aaa48dc0172a9d095600b82549233005ca7c4917802e4c0a488c01726a11c5600b8714921f005ca43490d802e524a485c0172851241600b93a091ff005c9c148eb802e23aa383c0170e0d23f600b929291f7005c94a46d3802e1b4a015c0170055177600b85dc91f33c9479948f58e46191a474c28904e60142472cc952089238e09683a490ef074443b48dd86ee3582469c7a918fd22ae3cc97e29153010468f42b58bb60ad213fc5db04fd19e60208678912f1e8c9204873820a28b242dc70b25350abe2f382ae90671e8c5fa4809ad9206022b3c08d0acd023e0478cc68fc7023c6b347bb811e3742396c08f18b11c0e0478e2c8da3023c697468b811e361a310c08f1b4d186e0478d4a8c33023c68445d7811e32222e4c08f1c6513260478e0c87cf023c71143d5811e38d21dec08f1be10d4e0478e2886a3079c752434f863e3a52177c1e71e110bae19a93d2856b1b9c9f2414b865a052a141c38b0fc50a063348e8a800b1794002427f8dce0ad20e0c1e3270106f61bc92ce826f0c8cab240298f3a511a011c02305d612740c081ff03f6432c103893f154e15048b6402380460bac4ad4023802a0ddc0c081ff03f6008c55382eb127e081c09b93f1037a00a209bc1ff03f62a9c49f85db0b92175c2e888350fa60c9cab14023804604dc175818103fe07ec49f8207037b0aac8634137804600541bb818100524fc441a881f05d6254c49f8207026e0c849614023804600541bb81bd005207b49f8883911420bac4b5894307ce1eec2b68956805307fc0fe82eb128600a44a341bd804606042ed85c9037a0bac4b58953128e1e5438187a918f231fc18b88f712ca1b2c4a681eb026a1b6c35f80c32f6e0a0c1159054837b0d3424580230776089c0ff81fb037a02d47b5834b061906f61d18014804700541bb839d073e50144a3895b03da4fc43d1883911425b2c2d9401586a600543d281c10cb24c542cb80230bae501405b84332edd00560de827f03820ef436880150502) (ReplayFast.packedGroup 6 0x2e3a4efc493112d27760f78856882f07ac0398416928738e44a18f8293b31dc43c086031899275e457863508c127562588fca82df096c0b7944f0525274e2f8861c939f17b4bd649cd86b64ba2032c06500c2077a4e5c1090d6e566a255c6a1095527261b281de938f552409c84ca938b01143f249c19382271480c84db1ff9271626784d12005270680b90228eaf1c341c8875686531e6c3f592bb065126fe1d981f318f203244ba93cb290a0d8404997f504c526e61d98307060a264c04981de936f038441e49b584d243124d9c1df12521f924d8c4f71a3126be24e865d27bd1b26364899f0d4f1a9c35486930d321e324cfd7c50d91019e83c845720d9003600680668c1300343044709801a1c224cec00d2fe518be006862e932f003459f4995801a35324c9c00d19e926460068a4a84bb003412e498b801a5fc24c4c00d2d35261e00697d492eb0034ba8408b801a022a357c00d0d5d247e00697ea922f00347e4490d801a5a823e3c00d0f8d22e600692fe8d63003435848b1801a541242bc00d2a2920f60068916820f00340834831801a2432413c00d26f11f9e00692ca8fcb003495747d9801a4aaa3c6c00d0f19077e00681de8f0f00342f7869b2fa91e0e0f7891e8efb00340c592ae8eeb003403384048a371a1c28d40098012000c04f4705801a07ec399873f0ca24dbc2ee46e3912a15fa359c63504d2097c4a2940282b3056496645a980ba090ca0945a7871239da236c68324b90f1e0af8a008403193c34d41dd87320d2a0e5ca192e262cc2006d647001906a610f81a10ae500361e38cd3040206a400681a103ba596c2b98507039611b46fe41dd840207740d4800d078e363c66980fd03420fba1e3c3c71cbe0ba4689459b8b260ea21acc5f306b10f1e10081a9001a1d3c4bf81dd268a363a100c3c703ba06a400685ef040233bca8f897e84030f1c0d4800d040213ec2848dbb05c6334a100c5ef03ba0804a7882e31b1e598465743c7878e348c6e082e31cbe33840d4963700190f1e0d4800d0b4e166c67c82e9196e0f1c6dd45a580ba087a2cdc2e505ce327c0d4800d0b4e344c1e3c4fd0a79087e12094ca83bb087c16782cb1a4606a400681dd1a25087e154821f2cda087c08682a9035200344c493451315087e15481a9001a087c1e38989268a334a2b9c00f29710f1e0d4800d0342340c1e382d32772397a1e3c1a9001a06840d4800d2772344a10fc3c7043e33e21e3ccb72cc236ea100c1a9001a4e3436786ad1af1077627d937283b35fd421941d3a54e21ecaf741a9ac8e06a20e5c5a70b52100a0d4c2010eea072c0d483d90f0607641898a2b03a607740ec81cb1b55080610086070ae6090c1e38617044e1a0c34b8e5918c2344c39586270c5259d22b9c2012709146e11a872a88db31842068dda840317bc10043c7840a0f1cb2643ef808a048a10fc51b1b820b2c6ce41a987de06a412096470ad61e1c0ee846d05fe534c10f966b132511b60d4856b2c8e26542364201840215a42e285f1130d0fbeb2381a9040215a42b981a904020fbcbf445738a2e15ae30385ef2a35128617f8346835311b40d496470402133469a8ddb0bd6215c02088490fe6128410143f7893a187a0d4c1a903ea080427f850b2c0222e469a8cd31c7a37f402b803d07c203d41fb8e172c4a11046a88c91010205ec87143f7917237f42a384a107ee09146308d6d081e38ac226844b1922250472c43f78b4e16942d48b0507ee2c2a250c2291ad90eb617982bc86b318d43a682690cc906a61ac83ad094217b410085692c8e14344c380ff0b9a06a402480b7024506a60ee81cb2cf606a4072451b85a60b946bc44a1875a15a410096470a2d0f1e630840f1c550eb61ac844b08b207740e580ea86b3169c2d48359075a0fc470543ad86b20f1c10083ad094222e466085011bf9130ebfc8009137912862d385a907e2371a1d6c46d04020fac1ac856905a60eb4b23850c875b169c2d4961d07e2360a1acc46d078e1284261964707ba08042b4850d130e127cb0e869d06b217f41698d2686b317a410084cd06b2215c1698d7e86b317a40fa883f0fce0b4c1ac86270c520eb4b128d4089870f1c23684a107ba07d410084cd0ad234fc7368deb0bfa5c9c42b883f2c8e261c34e87e70c4e18a46ac44a18402128466d85011cb1128610083dd03ea1dd43be85690ea6169c2d285a90bca128428084e719c2329466687230bfa1a8426186b31845130e6668547198a58942618ca689431dd43be85690ea6397c1ee85a50b521c8c69a8cd30bfa589c71e86a109421acc4c896251aa2130e31488028943169c2d285a91846309c5ff8991091a10d4715446d8b4e150468943c7821a0f1cb0e8988878f043410085690b4e150428843ad8b4e16946c28c851c210d662d385a51b2e321472343198fe619e217dc0b9116908069b982fb0bde53c410081271316334a17dc7750efa15a418c82fb0ea50c66100831906b2306218cc5a50fb20c642b5857115ad0c662d287d915a215dc56542fb8402169418c82fb078e0eb423684a10fb215e432c8c28894316942468aca88db15ac2b8857315ae196456943ad875a15cc2d285a9157a15e460043c786320bec2d285a9078e15cc2bc848f18010f1e18c82fb0402123c1d6c5a50b522afc2b58abc85f711b41d69603078e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x10f47ed44ad9fc614048f043ad875a3f6c7c08441087e3c6c4da8fe4875b140483b91cd088210fc7ae89b523c5002e000801d048a55b40058f810a0241da005c001003a0914113956d0bd2343400583ad0a02141c8f043ad9e36115c7f1400b80020074122956d001608447f084f523b1084640784e71fbd002e00e82270bd234340fa800104860914ab684cd19e6002c4078f971fb23c6c2fe845909863f92005c01d044e17a4686800104860914ab684cd19e6002c22c8f5c801707d48e190d7049a478a000cbc3003a55b410885010a0e142c27a800b075a12b435082df24be089c92d854724c21a1c2f292ed116622ec95387f32ff2000410146a1895a0eb4005956d0422142c280801d044e1a84930850b0a021e2401c86a28f13179410187f12c261a8e7ba844d24a91a8616f800a895b0eb4005956d042213d428585070a0200741138cf30896116425682df24a912b616f8f751a1a21a42db8bf708d61f0c91c89ab24850eb600582df2ada084427a850b0a02496c005956d0422142c2808bc3003a090c11384cd249643dc2208435087e3dd492a926114c20d5434387e90fe244ac2568788801755b4108850b0a0242ec679956d0422140484d956d003a0844280800b1786090c1139031214a015c2fe8435087e42a485c86871b22594c16d82c904f2410484287fb20c5002eab6821109ea142c2838501003a090c2668cf3001642ec85b909b08b242bc85c903103ee09362fe84c2801755b410885011e5e0844126956d09ea141c280801d0486089c2668cf3137a42dc84d83df001642cc81786270bc21c8c0fb85fd11be200c459869d0d461fd483085ad01fa0eb2005c6a1217240c431385e1001526f6108824d2ada13d42838501099a33cc22590b7213642bc0418547215211ac20f886b10ce1f343dc800913790936ab6850b0a0242ea108c01d0486089cab68cf3008e09342268449089610d454c8f911f0e3de47c48f9307ba015c2fe82111f2a31a47c742118c4e07dc266872311be130c2f0880311663e3434e86a30fea3dfc108810907592a665fa8a9918d240325fac2df17ea3c846348f1e97eb34342f2890518d2407254cc2df201d21a668685b710d12996976929f2c5d12b643d87cb012e002425649b58d0e298497e88f4920b17942f49024895b16f431184ad0a8a10ca434c08319fe2fda3fdc35b2b750936ab6824d1f16404427f866f85be404a17ac8fb0a61093600e807719e655b402382f518d213cc282824d0172035c22080dd0ff6073433747fba00e082480d9015201a077c23585472d9604c45ad424daada0bd40238c6909e600745e1824319e617c44998f8f049a07f43c3c2091ed609142768a2b03e65bdc53287a72ce513b6121824506260c343b887790f02180c3739673130e24143c3424d89da089c3fd8273087e401c8068f1f15323ea47ce808304f609323fdc4f30a0a407421f866f8ac2401c806901b202a11ac2a38b5a89db089c2f28f1f2f2a3ea217ac4ed0cde0bd416f8bc3003a090c113956d099a33cc7c88f931f0e3de464d868703ee015c2fe96531ef607f43fd8f1701ae02ac22080dd0da63e2408384c31f191fee0fe82270136118c6c880972c4618fc13c86d317ea099217ac66f09da00745e18243044e33ccab68459087e0b7c7c88f871e2e3de47c4808310d21fec2d695f105ea09e47bf827b1ef618d44da82db1f0521a62358869083e151c7c784e71f192fde01c95e88cdf00741138cf31f2a402c3378459087e3c848078421807211ac041809f0f861f2c95387f1084216dc101466f803a090c7cf8cf3201617f402b8f9509da2f0c113956d204a1a1c1aa8fab1b2207f413c866f012e588cadd86d317eb12e4aa8466f99e6402c2768463201e02e42358a0f066a2d82276c01d1786090cab68cf308aa13b427c843d203a1a1c3374bc3803a0914ab6804717ea2f0c2808bf697ff02ac0154bf7a2f2450416f905297872fd47be8bc31f5d2fd6634850b1f792f5e7be8bc385be3f0a0c4c62703112c2e10085dc8cdf401c7ce901d201a407c80a85fd03ee2c2a00ed525003a0fdcab687830ae619ba584d163219a17f4584466f8cde2f0ca928cf300b628b402e8f8f1f7a401c7ce82292e6519bea928cf300b628b42a042018cde08025e4d14120ee08a486b4bc3aa4a0074ab683f70f0633cc02d8a2d0ae62f0a516d56d0be228b430e84e70c0614da5e1d52500b20fdc9fe805d00b617c430e834b0a82180c1898a2b1fc12ea6854925505a6466a5c0d2b32f0e0a525a2c2e91fdd2cfe1749202964f1ac415e4b0d891e2afa31dc63b08651c3e38785649617189c1ef85e10d424bc49764b09a2ee45c48b390cd22ea45e40fb84c2914f03ac23180c5123612e421945bfa5d2500c64244c38bc2189c1ef85470d42229c2df88650f72130a582c91b0056132c0558af5826210bc04c4ad787661ea43e34ad185c60b947e14acb9a2a0ba416891a095933a9c5c24ac395860b741628fcc95873f741689184957b3c9c83c817b1f012a8e16882dd230d296e52d914a94cb03ac499810b1235296e88491f9210a43741aa920094a703ac22b80ab0a22041c0154a4b81723daa51ac5f1146a1264a1a4a358ce65d02516d7a113a5280e771840d23e5280620792c093eb5d2c76149e390e250224f0d2b9088e) (ReplayFast.packedGroup 6 0x180c2e894e300f6089c02c92b7000233ccab6804709f201dc5c883e109161134224843501b60eb427385410a6e073447d80a301310eb62f886172ada011c1d987c7079e17342e58463218a1b2c1d644638be2185c2e684630ba21734083802b160a02640e697a088c704342f886cb0a210f861d985f10c2e13e43e383cf0016180c126800119e655b402385590a8e0f8407580c5126617442e5843d0866229c2b143e188c614141f0455980f601dc1d985f10c2e13e43e383cf096e180c2e8800119e655b402380d701561b4c08385590a8223ec29b45598ba204341d985cd0be21b2c52944f980160c5c3b796f6896f002c18b819288435f0430b424d80b2002c18b824d18f25bdc0f983d12fca1d1cbe0424d88b2112c7b5800b062e4adc12681ff061a28aa126c45908963dac0058317256e17c45158313049a180c373865687bb07240ed80ea80f7002c18b807b256e011c4e9860311da0c6a03dcc790c3d01662f8842107ba122cab6805909ce33cc52580f30a810166005800100b255ac1f04059896e55b4000810d07ba108400585f1008e01ec02c80b9096e0f742458421256e55b42f8846304e61294b1186012aa20a54add407b8916144403d80b9271e1e1a25bd56d0002002c28284f907c30b7417090ba87bb002c00083dd089a0f842e343f78ee21e0434d43e187ba1134005872500010f76210800b062e4adc000956d0be2011c1398277271e0f7421a843d2c46276404b892507ee1a8c1f043f786b653821f0c42104e60f74b11843d271e4adc000810d2ada17c402383e109e61294aa886012b760a5449b81d50e5d0f861ee84350be2108413989d92c4655b40058317008e025c95b938f124a56f421e82770002043428884b70ab612e42ac88af00561f1c41383cf14550f76210827704e6002c95b80012ada33cc3ed846307ee089c051956b139a0eb616e82e1058e41a2051d56d0fb6028c27f82dd05c2429c85f90b5214240d479983df010605ec07a805703ee5a7a051c10d2ada133428882dd058e0eb48588f2d213240bc851906102f600dc1ee805703ee020c1ad86ad01460afc3e180f10f590eb679790a5006e03d41f08083075a4274819906500ae07dc1ad86ad0f620aec3fb82f30b591f6e28284490d411e260ba81de8eef04040a144218842112c00580010b8e112c392d56d0d4713fc350c2dd05c242b22e3c2dd2151151e27385411ed614da283c925145512b67b5824d1455108632e84590896002c18b92b70be23dac1268c0d14620cd43e8424d8626180c30b4067a2f2414c16991348017002c122952500b20fdc03380eb03e60d2a033c00b048a187c005824507ee11642f8806684170ba453840678c3a180402dc8a30695002e679800b044e549402d8a2d0a82002c95b8bc880170004086800b0d76019c2208435087a10fc174955b20f2411c7938abd20f6028434387cd117623d2079c9d90a6d019e033800b0002043407982e920e241e4839844d08963c9c55e907b006e020c313958a81e7019c00592b7000255b4679820b01e60ba483840f381e60ba481440f381e611642fe81f705d2133483d907920ee130c273907481e711ac1ee810d05d240a47938abd03ee015c2fe8037010602743e1884b254e1eb41fd841f01ea03cc28c854520ea321482b406780160004ab684f900cd082e174906e80cf0ba483b400ba56e0004ab68cf30be2011c0058441086a10f421f806718d213cc126820b0842129413984ad0c2e5b2c2ee82010f4a1b2a256c6ad2ca91296b1188af2aa24c3cadd8617039e4aca210c43f086a110408690d51eb244fc8df907323aa015c2fe80370bca1c94561827b0d5a22bc882420b887e011c6348435256e1084b11914120ee435c8f1910706aa082a210c0472ada13cc2e885cd087a17c403b8131025a1b2a126d56d09e6011c21e843f08824adc67995250032016402d8b81145a274c2e58603086623b4aa895bb04e62bb45708ae715d6171c56f4067a0fa47a47b091eb003b05ec2f2979680170004ab684cd19e6011c005801d00ce31a427991d1089a112c8e690771eba020c01e824d23ba479c07a83ad82f6074cb2b424d810600f40fa85e50c4e29843f487f1254e1f2cbfc80a302f6471486c91db00ae17f42524067a0fa475c8e791e9007a11342258f6123d6020c530817b2b3d0076282844923ad002e000956d0016141422a845720fa47ac7b091cf007a151a005c0470016451463491408017011c00591cf18d24732005c0012ada133467980470016007463484f300ce41bc8e091c51eae00f407a8083013e074c3e1406788d63d744349076803b472483e84211ec1002e0008cf32ada0fac22c824d08d6007400584ff09ce41f48f591df0d0e1794532400b801655ac8f2401d80ce00748f3424da0de471c00ec03d0d0e1f6a005c46b23b2478cb178687254e41dc2f288b325d90006023956d003a0914000800b049a3f9c6348fe0849b140428591e48017000400e8243048a089cab68cf300da002c2568507075a1334226844908960934814906f1f0241e483d81f70bfa13d42619074849b093478d87771fc90936266850109ea478c0fa87771e6a3d5c7ad824d1ebd151eaf68a608a0f3f6c28091cc895b10d41d6cfdd0a02260a005c0011786007412282272ada002c1d684ad0a0e)) (q (ReplayFast.packedGroup 6 0x34bc194413f827e24b20d2d6cb1615008e113832100460d24245849b0d2e5fd45878297034a4f2c9cb8263270a1c342f78cf506ee5c441034b0f864216ac6b08b2f170a01cc20a434980460d243d2805115510d26011822707760d241908d5d2282268e479890110171e942a186592f720fdc3e393ed0e11069619081a50f462c6a404c2e91f5d008e24e822707760d240118321161e202c4d19397251a20244d085412fea181c9c29391180a5dc42f883f72ef614dc22e88bf0865268e14b83bb044e268a53dced9046a41da4d1d0eb163e268c53d4b0f80463544103480b90160c840118d47077623661d491389017089c1dd83409013089c3d793848047127401141a596362c3c50380732155008e011837703de089c40580b7039e031c0d280e8895b23644d08d8b102d008e11383bb00460eec19088092e224c2c2458569095a202c05b83a324fd202650b8b2f170e2da40f481330f2e046cb2c44ad844e4c2c2b4880b016e031c256936701d10c8619b83211411081e50b8b85165e04dc1028207272e2c6a011c023101235e2011c0231af312743c14d6f8f364dfa6b6c91f2b05359e2d58b8483db07b450b4d61942e283c24685aa9ab31dec3ac4d519d622e1a6a6c79d0f2e2e326a5ca1d071227920f6c1ed0f46284c5038955141d351e1c3838515210f0e3ce83c286f70dec1d44d41881e4232393c5410dda5c5219cc33916a60cdc50d433986721c9a214c429171d34feaa884c718c134de58d8d35965e2dcc33d8b5c9a5f5cc4506451d970e285c5c28b690a3a2a2a4c0c981154d243e5a78b53141a2d5435e8b4886e30dc412d890e9a571bac4834d2786ce512a692c1cd013223f248cc4c70a910dbe1b9816b164e0dba0a1c14303bd06969b381a491cb243448c487390e623923c3c8270f0d331e3d483472ded262e2158b8e8667262cbd085dc86570cc41958333148d04ee09d8cc69a4719d41104d1fa096457c16991309a2b0ed40ef48f1a0ba23c2689c6f70a81342604a81310865340e0f990e899ff5e8c18a4cfb91fa241a51ac001278e28d267cc34b10ad2816ba18aa693fb27f41978a048ddf180c3774cf58f4a1d52677d1491d8210448a34ce39d264134206904a99c341248a782e91f61195632686550e0e307a65bd13b227e102c89e4a2f97fa28ba350c0dd196d19bebb986a10cdd336e375831088bf251422f4cd383aa192c14a4b9581265cd2148c3b91326004400c80212fde24da131c2630522181c6024a2986b60aec2e99688943f287c19a8b94943f287c514452b8a561e32666c917048d331e25a8530856f177415b891a998b1f1c98b4ad7868e02cc0558659074e17b49c88901270a2b5c47e8c269983209ca2246fb8f321bea65ec79b0f2230d265bc0d70fb21b4a657c5e70bd65c9c8604ca98bde1cdc4c34ca78bde247c3654ca58a26152436c49e9863e27a264fc9490b2a103474049178c0e245a64dce792bf63db2617c5ed2fca5f043a3873b130d0a2614482469233031448c4acd985e15ec2b68acc992b1814bd04c918f0a075c29a4c89a47a103c7864c7f9d72444c206911a98eb46ec76e840d238d042eb42810a89574b349e184aa925b029c4964a1f863e287a626c63d1899318638b976498b3197c32886ea828700640a140c1822e0302626c36304bd076e21592a8839307240ed80e4958f1e941d44a5780a222e24f9cac713e6295a5cbcb97259130b6158891a985307bc0d34c278ef20d7c18a4a658e7a2992611c0e101b2077a60fc6eb0f193066bbb907c982f0f2c4dc4c138af63aa2607c205026d2fd62a08aca97930c1c3c646e5a5b21b925e1c4dd13812e064e084e12459294652886e90bb92b2e68a8acb282242ea5a2c5d304c52b0e9ad84649533588c2c5846694e3041c9b44a658e921e32529c59108c918263048404945b535455749d9a01240042068e8e8dd71bac37385dc93a74eacb9749bd8c6a17720a1c021028526d63a883a893570dd41d3436184f206041dc826311f60d840ef494d8e761d1c3c648f5a5a61502472c77703bd237e73a8f55081a3d5a453c0ed03b65d2a42bd7630a81200e369891b01311fee00a828506e51fdeb4297988c1f5b7cb6e42238c1e088a3edc205188e077c47e8916815f03241dc80af02ce53cc42b890f00ca23ec3bb405f80be5d0c6a747b18d2e11f23c3c14303bd1cbe8d882e91fa91c965a291fa8e2b1cfc48f44f9802a13e2351c4970801171e1748f648ab707cc075455985c2422a2a3c6072fc9141e30297e489f31c541b944ed81fa00aa105c20b11c912de9a795be895b07bc0b381a681471c1c3a9407b8cd24cea005c2dd05c24152000c24d089a028c03d805900160c5c95b8001021a55b42f8804700ee037406b8c792e4a0edcbb18541095a294c40984ec895b00544a388f72d96256c4b283772251118e2a083e1aec628aa1d6ca09140e283c33d8a12849b4adc005824d01460c5c24e8c791ed628ac1fb83128147002c18b92b70be2028c1d684ad0be2185c2e8956d008e0004086807b00ee2534a7192b717220eb405186030b9601640058317086a036c4f88a2b076e5d8c1878313124a073404c825f06ce43cc3e38b61163e2ddc5c2878f12a90eb605185f10c2e180c2e8800b062e4adc02380ab0a0d028e0058317090617c430b84b70016) (q (ReplayFast.packedGroup 6 0xde43e780e9016627843b8978906265c7430a82b50bb9054e24e820118f2070412689f10c9e054c5a78b5316aa2c4c5a38a81073a29bc061866d0af647441a196bb23a60fd46894153840231e40e0824d0c9e008c58e849d02ea098c8e8854304fe054cac3952f09d6556a0a9c201093a31e40e0824d13e2193c1318023163a09fc8df91d10a86054c145840d0f9e03a48d9845907ee43b213fc2012e8633cc1234263873a0ada0bacd4d0a820fc48e891c3073a103c0ba8262849b12741008c7903de02dc1e080e9049a01b42d488890a8615046bc97632d9615420e0c49d040231e45c789a11c424a2c20d864f065209fc5a78b5316aa2a045a681c10e02223440d43298a8210548e8427f8046080463c8e21163a18544d086050852262c24e83ff06525d8c1bc81fb01d21774059827e86532684011820118f2388458e864f2b66091c145cbbf00da0ca41458374882b1504a558ed901d2104422091b687834d8c6799426875f285c5c2833b169d0de62d4976329550ca620a8329169d0d0e5a78b252e262d4a0f6c1ed07820cec58f8b8516c20ace4aa8b768523038c06d81de84031274100422194a21e32100c221040207cc02e8241052101761028c4700ba424c03242218402090410081fb00462bb41a18af30682181c15986750ce608821a1c02315ca27e418b8ea714e607bc25694fb15cd0a460f99485040207eca098223279619d406489b905210bc65318b5284430c5c56f834315ca2b9c57680c30cda2bc4b96886f091a0de457597bb15c61bb452b420185e209141108201093a07cc40b83b30f4a185430980e90f9e5d2c32c80b307ee1a6c02889f508ae4a64b8a8b2d034a45b2100c2f1068a0884122849d0c2a184c3e78201002a249c15987810d1e23fc18a86ad19e90ace1db87a50caa1a6a100c0e90f4a18549cb950907421964100869b2cc623c2110c49d05e2088419f86150c2609149cb831700461a0c07490930f9e54241d4864f002a19c415b80ab01660ebc3b88695062a25fcb108d6b0c6e0ac415984f912361774a478623073a3b8439590828c6f193c15b80b32c4219c41d493972afe296c97485430b4a2e3c1ce87248b4b11042228514875f00541db820113c21bac2ee839d062a452402886b0856f2e1c5c288d7169d088624e82f1068a234c0f994850f5218543098245272e0c5c074909301da54241d382010166598c11082b70e2224fc4b296cb29925c4c50e8a1b0b4a0ebc1c789e485e34e5c18b802315be27e41d88347076e18dc3d2834b0cb252140f9933725720e445398ae715c6078c08b815d0b46030c178813515d62a9c97495870c0a1dd447997a28c6f008c4fc831715e60d2c31b8af08c9f193c50b46719a8e5c0c5aa464f941a287475389e48c6f52141bb8aed004624d47d386bd14e635e457445a59412287450d8bfd1415054e0a98133165e0f16592828b8ebe2cd20a9c1530fa620d41458b2516a654e45a7428b9a9a0a2c0ba83c48aa324fc47b895b1d6e251a1cec48d168e2d8c7538a8286eb2d3c5c28b2f02ea26121b8ca0f091a285a1aec3b70d2a193c32b86eb0d620c52110c2b703fe0dd20bacd51169d008e24e8022808f29ec8a04023844e05d4023837100a219d43388023076e08840fd8d0306720d2c8a088f31015088611389a30ffd05d602387a500460edc113835d008603742d287810cea0884a90978b288a23b4413970d069652141c8839d2c3e05d432c897886e325f4023435d893a0d74a4280470722089c01189bf2f163dac4be878104420c5447982be86bb12741138023008e1e947b587dd1551011e24e804706e219cc33a867100460edc11380e921261f3c1ae81f31a061dd404587ff0e4e344c75e868f2eb10d7602387cf06e20144011822710020d743058ec286bb008c02382271201011e113802306e21e0441b948503e60d74349804686bb0edca228cc12e1a06441ae83a6808f008c1b8883703e6521411397812f1654843c08675044225a43398051076e3dac49980eb062a20c448d80470d1e23cc4bf82bf071e118423386371a2616142a88fbd1e06329241bc49d06e219d411395212f02008c3c08221180a0dc411380231ed61f761a587dc86e3008c11385a5093a03a484987cf016e02cc41b97f511465ee448393cb272e5a241d48370920f127401185a5044e1f3c074883711462004bfa80ab120e5c744d095551a263af4b584907844e16940118837120333e43ff48a3844e2404bfa85ed270a34aa41bc49d01d21ea4a4296f715ae228a400c2270be24f1c9c287270fff1a44bab45a5893a241c2d4805d040a089c51a806d004620b44c488a30d360ce44f8878f270a5824a22804508ce15a42d28d13047608f440087ff114220dc9db83c9169d16962f787af0b4a2b2a4c4c9070c0e089c9c84907893a008c113978113120fdc4518b0b1026241a585c98911460fdc1138b0b00451c9639290829313089cbfa97812f16008c1db85ed0d2a4e4437587c7161e5214b7b8ad71ed60c546138988961f008c11397812fea17b43759521161e30160218cfa961f008c11397812fea1bac585cf6b120d2b5e05b8ad693bb15042a184eb2b0d14761af89888693243c985851c8643352c5064263969e285c9048b72840f0ea44ee83a28047089c6638023044e28345928b53169e) (ReplayFast.packedGroup 6 0x8dc829494da1b641f224dc49b1d412526164904492870324886493f820a0dca49ecd0f210a0b6c85d472f8e5e41aa49bc2df209124d683b91ad05ca4792493c101057d249693991388e632c9c96c80fd0a211056398841491ef28fcb488a2c817702ec47b82d105d243fa332c5d30cc924662c884669223095c01549078cd619a454a48dd91ba250a480ca9908c1227e5c1848d16bd066e0118d3b113d06460cd819103bd23fe5f3894d26d50bd608382f491a70edc08094de895b17049d3437591a63df214bc9fb11fe289c14b8a44820304041ba42018402270426f84ac91ff0a74510429f902a0a7a14cc117053123de81b9042911b09cc446827691e75b4c35688f1820a040468a82ba91db0b8c476478987660f2c1c6878891db0b44897480985d23ee2005c00b101123ae331827304ee0e54add48d5928a0e34add47d18fa2293c2468a668e27045c0a846298e2600fc01d8f18896f18a425b400b80162f5a469c2e720a922d60f78afe91470b3c172905e9013411c404914486570cac4fe832d066a2c021c9c3930685223612883a4910f008c30f486f86e20afa41bd051105b3ee4174916e86674ffc199481b9922088240bc3b7183d1c167b9817920350a663828299053a29d22aed3690a91155e2ae855708c91c46020871087ef172c2e183f690231e345c88d4282cf059c126480b96d220445b747058e0a2ada400c91b0ab51f7631f84648faf1eac973477594ca1eaa3afc4cf24b51d5e5608b0d15a51cae8bc915909b645d2332c5c50cc91c9648882948e273d0c01b8fb28e2300ec791470594ea0a5c54d429994ea0a64549469fa09a409c34f883e8de71264c0446bd8dd6070235cc4cd12311ade06c89b68d6b197c382469b8afa494a34ac1eb2e2d19d61338a288ce7179463843258f3a0c92337d561126d095624082548cdb1204475465b8f3232f232bc1e7266505be38989d4819b03340b746558272507a31bc7a70ead188e0f18cf68c2b1e64a9d46138716374a2c7c3b3132515460f496588a670ee44ba4381870236b2294c58f13310e0e1c18afc89f33fec174921e89830b8c1728fe686730ce4bb6449da4524244873921906aa444a1fbc5d313ad0c3689882d320950766337955a834b118421980c18b0a119a02dc9490b2a102caad405983c60302012c3112f1223f2011c02301720092014ccdb03f60c32012c029093a07640d28f6b00b20fdc1888025062a348c02d44b384e60dc413244ad89a62f0c91241a5804602e40d2449b84663b2a214ced7046a41ca0d2c49d03490dc6139835b04ed06960d28c7903b2009402c80231ed603a41fb83131a4616a432d93cd28322e4a0d2c1d9004a01641db802306060bfc180834b272e1ea40f99331071a0dc4349878d2d3a0a440d2437180460dc4139441597be0e2c55743ff93e2290c5f88ab517ca03045f7428b8a825a14ac34025851600920e0d7891249009601180b900b200940e043ef866a2f7218dc32f065a296202cc02301720162178d1b9238a103476d4259a36e3b6420691c280b300a418d86150c26008c0ec938f04e601642a082f12db6096424e8f6b01e509662a085432d0a12cc36982590bb90bc62a08543004609cc13b938f04864e5c30a8613171e268424d88af2b76025c29485270a425ee4499835b0da61ae4281810a80b3008c18d8273271e184c1f796db00b212741788c79145622221f7c07900ee18543098b8f1342126c4578097080e0fdc36984c105490f163578532877f29a451c8a2f14d50ebe4989714873b0e5413243798c0618142a1854111f614dc25a893c86eb04140ef431b863602e4011431b8052008c18d945686bb57a4a3892ec86370bc463c831b06b90dc67b586f30d350d7651a802303b209cc45e939705e212744d789e706ba33ccb1185850a8622221aec0232c6a2e3c4d095bb04761814bc5835b0c3a0fbc2f7820b84163eba1a1c0c504c905ae0b5890a86530ae435a82ba85e30a2c1a342b7850a09320dec1bd17890a9647d853285170914014427f80f21b4c47d81070a6d09360498264840348b45c09223138107b628781072ced00a624e802883b3197401141a5804609cc45a80c51a8501ae47d852100d505d6083899680534e2c011c20118f2054c011402584264e5a011c49d0046185430980250f4a0804014869b2572014489f91410f4a06941df8542805319640124023804a080463c802315ca27e4578879d00522b840ba848b09361a5c573826315da221cb888aeb06ee5d8c37b860727c21d6a0bac02300522b84578820118f22b943ce89f9004a1e949e2826315ce221c57586ed2ec60504969958729a24e14bbd88bf1e2217b497c928e8053008c4fc8af1040231e457281e9026600a45f688d5119a1f5c40e896082a743ccb744025840231e40118025272e20b40a982130549054e012882d272e08141008c792e4a193c1ba82f12d460f12012c49d040231e40a99725075e05d40e080ab016e02cc4f8802503b22d4c5898b47169629bc4aa41d99a9a09340f6402584c65d8c376814125a65344ac386f703f6181cb8a8ebd2d0a1adc01586570432076401241ed8a8207b48b64263ae861814bb18400849b12341b8833b16c1070624e80e91ed616a4189830d0ee21e0430183f703fe4a3c1ae4175893a26844c584290c0a)))) (q (q (ReplayFast.packedGroup 6 0x2f0e2089192977f5c7c54642ad855a15e42bb8a90903320645b54bab8dba2c92544c7410e6a21da25bccaf245d0ab65c3857d151501ee5458b4f170601ec5ae40bb9a6e02ec54482ad096e380238bc71717552ef65b4943716912eaea519550968b024c1b28b45124d16be08085ae972755e4aaa4b8faaf25d3a49ec585085e11922d7c93d0b5e2662471d55111c52e061e38b4c8347068c4ef848d18052d8e69a8ae8967f242ca56493f927a443449f42b5aa620ad22a7d3b7261622644458b4d16aa153c5404b3b97062e2450c952716612ce601084b505492cb6985890e8dcb53443724b27898e4da409c8bbc963b414c8bc806705d2522c7de4a6b85963eb2512c21329850c16535853d068a0c1429b492f8752065c49749b3944a2e12497c121125e26ca0f0c1e1034e27c2510c3a3144123b67d888ed209126664cc8b26898313045084b0f831a048a586cb2916da2dbc5fe8b3896172d24b888b68960346f4169918095ff3c3c76882d31d4110a62ce85a10b462fea11cc585297508de11b823908512bf6225826c849b112c0a1c65d04d90246132824d0122050a171c2e323f12b5e1588ad685b7342c16d4af385ae36ca3bec1d10ef92b7619a8e2e93cf279c84b472589021c9228ec76f0a39194e56e85690ca516261c794668973162425c48b5816a22d24dec39119cd13b60ff84ec92bf07f44de45d18046257a252c5ef09490de62e8837880d7003c035436186c20982057c0a7015d200e03c880295cb1d0c65447db83f61f6a261c4d109851b262f786c88efb070c3be451d8ef6147256ec3eb1701194e1f58bc2856b2e1c5bd85751515005e329898b056a086c00b4ad580d2091a567cae51439294652885c526d926e64dc8ad515ba15b45674aeb9382262a514c1cd03aa28a2571c477167505f6571817f02fa3c6a574cb130b562c6a573c92903552b965c68b352e262e1a08fc121023e00aa4dcc9b90af615bc618493f857a24fc15d4ae39faa46bc0bd8f5295c349e48de4adb8c6a1bc4a254823941a16ac50b472f964a16ac59745ad8c6a512c886893d0de1156615e82bb020a4d7a260cb691652208c5b642e784265d8a16dd20d0b5a439a16cc2e715b60b642ac8f8285b30b6c16c8f9485cf1cbc260907d05ce3e024bac9751aee0b6c16f908292eb35dc4ba907295b70b7416b82df1ff114ae278852a931f2b6c4c7942f1f1d0b8e80882e321510ede1db83030c5d2b6e7f98b3f21092b5e93e802a94a34cac0b48a5084db09b4560c245110d2ade275974c95530c0c1af878c95073fa417491f094eb4554495905093330ed415c41dba3da24ac84140cf8056033c0ed4911817e29d2136d38b1332198c329843904da52b40e482690bda2a0c40286170b9a181430196ad15522aac4c389110a852aae1e687aa9553181430f82272e92326c2568be10bd25e5463f49998cc617b454184d90c2e2b642e686050c06114c21c81c9295a5ab400a89990a861504488853704425a1427587ab009e246c17d4999ae92266417294eb17c12a6e7689191081a465254cc03300e92a5633695b29407150445f8a029507090492e44cb8a1a298c265466da79219b2068d4cd01a20354201466d8cda5d0c2e0977e94f73254bf24a75873209bcaa281f10b261dcc93f829514b129be11782291d3d24462a08537117e5a142758719009e246c4884a6b8a7a5b9c1a24a698bda12b430b4a678e661cfc4c34a63979e145a52dd14922de0b9482848ef826623ba4dcc9b9186d1abe0f385b28a571abc2954a5983564d7412649c78b9a32144e342cd859a23b48224a2d894628b247bd71111ed295e5d58c3494a34db499585cd0e1d19b69e497430cda456c1474a4f92e614f251cc44f01d128be2a9812911fa03f418a47e1adfe1bea1b4c30106060da443b81de837b1f8455581bc945b16ac55b89072881034e32d87950f3e30e2067c0cf01a511de3b9847693fb42bc26a90ba8c2318448c54553802234a2295c8410aa614ac4fe4a29813223ea1b4c1df06d2249a513c8fd0629288615d88dc94074ab42b0447b8572267415d810108f616ba4fec6af26d91d7e6ca875f09b627f23afc75f2455228e3b887790f0208821b7c36f057616bc4ce436f86e60dbc0e785af1279184645196ea859f280c51082cf0c2128868d082cb2175280e901918d05a64212478c8f1057927f62689220863f0c7c18e8335166527ee589942d168d27d6281958293c72c5c5b48a8516ae278c5b749e793ce350474d49e78816104474e432f94b20cbc51f49e1829a32da31ecb550b562e1a1b3c3670c79275e50b943714190c7e504831f1435275650b8a1b13ca4fac50a49c980764b824e0c1d51a4926fe56d8335065a2fba3bbc777139112e625c96b6937315d461546c58d8a1b1c2ee43c5992a177449883c4936f3b7c1748e82935f0b7c5f049a38be24e124d0d18120da0b4c8de4999940647ba11cc23304723a7a4b4c0bd009d25862f895728c7b18f438c493d82020af249bc44f2e1d24d64b49184924b24f449a44898c0a122224dd273124a24dc8a74047808e126c023823912c108de8288ec9046e44fa4cbc0b317fd264e3e385dc93171bac18949898a26145c2c28c84861f1bac187421d843a00aa4c2c5f124b925f60f48b7e92eb0b948d54969a3ae0b4c83949619d96) (q (ReplayFast.packedGroup 6 0x1ec4c7807b00d6183c01184d9086252b4933947d044e150cbde817503e60cfc1eb92d10ede076a0bac543099a0c5c1a286710c9e0a940ba8d6b0692231449588491f061f3408b80a0854b008c2f897c30e4d01ae03d8241062e01ac4c741db927e2372035c0b7016602aca3e8015044e008c2a18541099a5ef403588fb21260a940ed81f307ae4c24b4c877112360f043fb41db804619c4677805103b6193c5c88d6b014e2efc343828317150a962f884e70c2e078630280f28347008c5df811710bd05d678e85c71e51029605295330e0902967f98f6302f647fa045c79f171101ee011834300f607cc19f83cd01160e4405280e9295a4b44072849908f630bc26c80c5018e25e49b1843302ea112464f4175a6fa1194b8a8aca814b01ec0458391067e008c21882bb014a164461840a584820d0c03d808b0722008c26c96892dfa0f346178979067e07ccb43937d014a424c3e79699184e0f042f884252e2a068a052c023100a02cc055844d01b2126403581750a860a941f88c3481170d0c0118c2f00f60f3419f81f306860ddc18b8023011603a493396df295a4b44072848b0932136406280c7221a4d8c56780a50ad2112464f847b071e02ec0698f0716662a3cb718a1a81772a2c50b8b8525c62cba052c33f159e008c98c84d9100a0f3461483a7069a055c05285170e6217c463083c50175055e01184d9100a15042a186e1086611942f883ae811701ec1e6833f0686090418b80b701160e9a052c157055a4ebc80d408b83e60ddc113802309b2022c228845721261f3c984931f2d3244341e0955508a21f3c0f990932d32115c05b80a51d86055c9d796e120263eac8128f9f06aa3e520abc6d916da2dbc59492e31509029622b84510f9e15a405b809b099a1614bbd86d5004627544f3892b09f230343ab96392e421c7a045c02309b2201405b80b303e602940ab90930f9e4c2498f96991236443498c81a32b0a022a0d1c7311595055e06c84990b5e2b2a052c02309b2201405980ab03e6150c2a088fb0dc201ac84993092d32246c1e08433096a11742f880f280d702cc035407b8686008c617834306ee090418b8023014a03a4b6f94ad0916068c288807b19722f9c585915700a22e44053879f1806127203dc0a5068603a4b6f94ad034614440278023100a1264245837704820c5c2a1848d0b22294c2178c292d0e078404b8b9117ce055c33a878f0b3601ec61b89a915d1166e011885f177e029c08b97111701055e0ab872e8a231264245837704820c5c01185f1089210d4a71861718524df49ee8b910c0a5c5429a859b138e2fec288878f275e12747de459b8046055c5a283ac83470294074848b295a5b7c1a1837704820c5c01186850bfe1da42b4859b03462c2c59681ef22ae4f4405347699852145c0d145ff8a86166c2ff415793e201440ab8be717225c443b488ee8bff008c55585fe8d0b008c5558241089217fe6148bfa893b008c5ff885f177e046467280a7969e17fc5c140a5814e1f3c8498685016e02cc055834306ee090418b8023100a02942468cb9093a1d241a283a1163a01445548aca893b32e4b43845d1722251458e93af093a40442088e8c891b150c2a085910a2a12d4290893a814b008c05b89f10be2110422b842529c6185c42d937d1722602430297150a6a14444e380a5177e2ec42468156814f1a1405983430482008c2288805086213649be96871722598c053476d928e0a6c2e84685816e0ea41a1c02301724e2c57e82730d0a0bec968838d09b20d0a342c02327162bf41208317068a02e401184d90ff2202c1ca843104e61a14132802110de1db2342c0b9295a4e2c2458499004613643fc880b086209cc1bb822701922e4412a87810ee61deca7196870bbe0c549f68569139a150c2a48a9d18365d3c64d97912e9223dc342979714aa052c5ec480b874a0dc43b647f9acce05840628a6e853f581c13d829f0ff119d61d08aa906f516be01186752dfa16ba3b4cbab2e55161e3b4972a891b124c2468b5116be4c2c9a5964e8787124c5464349950641fa176c31505da07f440941a38692243c156880a82af2cbc5c28bed169d029601180a50e5e216c2c3884d0fa230340ab952916b10296011872f0eae213460683c32d7220d441c88d11142068c0528b2e948f0bfc47848ef97a22e6c5f78bb3148e2fa455c80c307621e7c4774b4595d22d8c0f5943716a22d1c5a5879f12a91f861808b4503bd1db65538bf48e5f2ba43978be70cd630dc3b686dd0fc130de6b38b5296b30f0c0f495fd10722c64adb8b58986b008c2d78c9e96432c845aa829b171530c62a18aca8e1f216cbe0870e80d7113407080d908a2145c28a810700d52cde228875a86ff19c45df935f06fe0e1459b4bbf977e2a0252bca5717e1022e04583a708ba10cc69f84bf2aa101ae06c80ab005601ac2a04bff80462ffa613c1f3079a022cb4c863b08b9029e1a280a7039a33fa053cc23060223f4053837a983f149453843678d620d9c3c6485f8046217a602c5910c76294a601c59718512ffe0288b4916d62e4414d8b168c7725e431d875297f70d141d083a9184e1d4a5f3c02314322e0c5c4912916a129be45a941c8eab1dcc3bd875493fb27f4848495d94de25725f2c55b018a240a5ebc5e5280e29825e7c0b926252f1633188eb08c9) (ReplayFast.packedGroup 6 0x37c402824300ee01e457581d1185e5c94573829f0a861504514853725b213a427588dc853f47848d691411eba05fc5df413180465f943018439089e221c06d85ed093233cc07180df100a10c426c824300ee01e41228663053e0b5c2a18ced041204c4744834304de2bac4398a2b19d21f94565434384d22492098c0e301b6221c03b8079026215942b0876f14e25bdc1f042d7853e008cbf286030872113c24c8cf30002036c06f8805110e01dc03c8227099a0f8c49583431406118c13482d723dd0d0e24c8001110e198c011844f01b627fc2f680e301be136403c8245078a126400084cd110e089c1f1892b053e198c21c844f01b627fc2f6864101c6037c2458023100a13641218079048a01b4575847b06860f6450f8a310f1e19ac20c43e3853e198c01197e50c0610e4227888701b627fc2f68641093233cc00080e301be122c402843109b2090c03b8079048a0f8c1378aeb03a2118c23d8541068628a448883d9071a0ebc14897a3143e28c43c7866b0d12231c4508487066a27a435783be890f26e4709447b900a10c41aa8a2914f5118e57a8a7700550f8e3318023089e221c06d89ff0bda126400080e301be136403c8245078b09a452c848307c60d0e14f888704860914231429f8cc6008cbf286030872113c44380db13fe17b424c8cf30002038c06f8805086213641228227053e09a452c84830f560f14266847b07e215041a18cf1130e09fc12b8718868724ac1a1447b899a280c1f8d1b7125641da1f1c2090fca40fa1e2c54319da049c1e24343804646a45348af2853f008cbf286030872113c24c8cf30002038c06d80df100a221c03c8245044e074414f81cd1452200c2a08107236e41dc1a1892a853f221c011880501be126467984392fca180c0e8866315b2000407180db08621364121807700f209141138291026224a4142871910ee1eac1dd83af0fca0f142a184cd053e24ac1f191bc853f41bc8239039053e40a21f1c92b0bd24404bca8f54878b4794975907683a307440eb82090fee200a1e0c9e1090d0ebeb4793b2853f17f402b829e872744ec8239143228a136c495415782ae2d1a1c8d3b314410dee2f7899e86ab4ecc2654349a2be24ac82a4343a50a478217fc7731ab1087e3498d6c8353181451b412b958245648298209025619e449597470fda1334ba792df0c0a06a48bc872b09aa45c410f8209099a06a48bc84d522e203fcae99177086228cc8b386c32d81087e34c86930a5506a6be486a72b0504ae3ff856b025645e482982e500ce06a48a5412ba2f2414c10482e500ce452c10f82ff139603f495e800f00ca14340cb812a85db133c68242db8f1a0c0c4ce42cf8b2e06b209dc13b17050a96a61867f1791055e5a58b130cf62c9209dd71116a1013e027802302ae03a49c587cf016e04ec2f6845b088e11640938573167a298c1528ae330124d8c013802309b2150449887f6854b04ec0ab938b004630ba09dc15701d202dc02780490f9e424c59e962102760a940f983d72d321dc41e087f7059d0a9602480b72c4209041a28aa70a820b3a09dc1570f9e424c12080e92716013c05b81270092588416d81f32d324c7c984833f167a03fc266810d062e008c26c83c1221a0bb409d9555054a110422b8c890ac22c2457f8687081e5ad45be42ed83e65a641e080492c422cf49dc880f0fee309c3bc89aa85b702dc1d483a1068a1644386937d05d9055e0278023086213640ab845315fa113c21c844b185e5f944a896df10b6554c3029335024e0d1455b94d10995055e0118431100a1264245804f021a089c18b834301325b7ca56815702ee0ab448689610a864d8c25b82db2aa616342cb88410a620d245b48a1116ca034c4c6434993fa5e5c41542db8a860ddc0d082db067e4cdc2c48acf161a1b0c5f042db862e0d1458594d126da1d7a0abc04f013252b41a183490046136421884990916043411383171882049c2b9826126c6055cbde82db03e60cfc1eb8af90ee20a9477282ce85b7049c1a28671156e3d8c8849201240642142f0979482af013c04c802309b20d0c1a48c4104c212642b99363024e52b4b6f9319100a122c120810d044e0c5c16d833f079a055c15283c50a62255c2f884f129dd0a9601183ad1a6e54a41f1808b8f36022a0abc4990ae64d8c0938c412772203c0ab82a485b7049c266834506f60bcc55b9621009a0b6a04cc049016e02621a4c0230862201424c824101922e44b7e8725217a1dcc3bd8051024e15cc9f686b726c652b4968892f068a19c455b914a8687008c26c84310932090411380b928fa09cc1a1835518820d24481834486ab0e4cb33434985e652b401184d9100a31040938573096613349b18315156e1bac2f882dbaf22326cba48a6112560b6a1a1c0b901924b440b08b9104a21c9409387730ef64fb41d242ada95a5b7c0f788e52ccd0a9660283a682eb13f428084648133036407087e480f70e6413b406b8cd63bca027c07b002a090418b802300d619042f6817501d2183cb6f94ad0916126457e844f0872112c38784d92ba62b6402789510c0a2e4499a89f103b6029c5df80a5091a031404c81a315b6349c4ec89870ade1e3c5a683850b35076e2518a2d156a2b4c48386f482eb090405c80ab0166114c22c87cf002a008c26c97e512a21814246955480d7))) (q (ReplayFast.packedGroup 6 0x29a00bc091012a008c40284d9110e01dc03c802b003e150c2a088fb0262005c06580d70349005e0118805110e01e403b802b0122025400f854111f604c412182452ec65a142a18017086213640608cf3034a03cc3fb80dd0ee21de43c296f727da077c35082850721030644382450046024404a880500f201dc0158017003e150c3c182430a825d8c47d813129865ffc060809b0bde1334b42822702161a842d29809029a002a085c20d12560b0a060d48f0a861334b428541044e008c49983dd0182119c23089190ab615a4b83841b2ffa1eac51589f10782042c1898527014e1e3406993410a9e0d7c1bf4095804600042f8950e803f005c011888700f201dc048843104860914113801f126602540da80c91a9e0b5a0dac02309b209841e281b503822bec0a941b584c20c7c1e240958412008c40284d90bda5f9456c8c2f12a21af43018b9109062654b929553053d007e104801700462014443807900ee00ac0488243048a035c06e86a111a6008c218801f0bde185c30288892e4a064c9d9401f841204045654017812202e41ee8933110e01e45258023100a01dc01584d90486091400b8655003e094404a947d17ca12cc1ca83630f5628ac4c387af0be2042cb838466812b005c0118805110e01e403b802b003e094404880b907ba292c12297e515b2317433181310c061814a1a84830a8200043d592e706ce49b4049c0230fa23034426833b1019007e44382450486195404880b91266292c113806d004609cc137954b2fca2b64098838d0c0a50d42a08a2b000202544c14017812202e41ee888700f2292c011880500ee00ac21884d9048a089c036801f0126099413985ed2fca2b643318605268650d409880170c061e3400085410f5602541d782bb175104c601197e502065a1464a40938122008c26c88870486530c0648001086627fc230401f910e01e40488a4b0172008c4028077005613641218093097e040c139826501922e446a7801e8207201426c85ed2fca24c4c0040938172024401184d9110e0914113806d0a8252ac049826504e62b6433194350002025490c90a91ede5ca4892409580461f44606865b05d60cd41f84093817202440118431110e090c12280c90e4a4ce49da87af111e28aa048c023100a1364443824300ee01e412280df01b6038c24c8131012a09cc04984371a12025cb1195bd052200ac47d88fd020615040e895510121024e44380df02620254139947d0932000407180db0046201421884d9048601dc03c824508ca06d42a0820904ae0084049878704fe0684620427f90de0c3c2f78aca84af150410482730046201421884d90056234c37781d12632240c3ba881083a3008c2188b910e4a1dcc0e841b5910e037c098809504e6126467980e301b6008c40284d9048601dc03c81b5005623ec12b87f70f021e145c882b70521095e10482f4836b221c12182452ec61264000813101be119404a827328fa036c03c80230042094c12b9319036a573c2a18209004610c4160880509b209fc532837b159509fe3b8893103a35bdcaf041b58042221c12182452ec6008c21880df01b6025412b82c1093204c41398253263201f4000846519e6201426c8a530b26161438c81b5188207442f783af0f56206a0e8c2c1159506d626680df110e089c8409707096e16544958ccf11f10256098849919e600040118805110e090c12281d10a825d8c2a184cd0932038c06d80df0916221c03683430766064c1ec878f0ee21dcc13f8b91127a594404a812f063e008c59d81b51636285c5bd8b2f170a2e1c1d8866b0e021fac36e963a836b102450d8a071412283c50a8a1d076219ac36e81b50e0222b204ac0df05225dec04a84648687089c011972516760c4c0288b91014e217c3cf90ab10410c4e89d892b208d074624c8cf30002036c06f80230862221c12182d7068612640008023100a10c426c8887048609140e885ef0f5e0c4c86283e302a50c4e07180db01be221c03b807902a60f643b88313099a0c7c5179763164e1522189c3d90ee2064c24c848b063e5d8c21688d306262c1415f89c1071e106c21b850d13c50746011849926320d0c1bb82090262000407180db01be122c4028431110e090c03b8079048a089c30b860306aa1c6c0c98a6515ca07442329725128a5d8c4698b050a1a1d7c5ff8bbc86ab008c1a184990262000406f84d9110e0914113835520ee0fc41e284cd218a0dec4bb4355910e091412180df09320004098820906860f8401184d906aa43141f1c42d063d0d560718887048a01e403b824301be126400080db063e1264011880508621364bb188d30d7a2bac5828af5086e0d541bd875f16ae2d9458b8b6d16d62da43348eae87c3008c11387ab130e31340a983c5a3c641dc8db8f5d220e178cbca4343893233cc098800101b6037c0118431110e090c122822700da120c16b815323c641dc1f891b7235a45047ae81d1014e217c39085e328ee5e5a16bc22704f22e4439280510bbe4564866905322c61c4490541d1a3c641dc8db8f5d0bc62f5cbca8627220e25148e6413181c6036c06f8023086213644438243048a27fc227813112a2064c0e8825f2b224d8461782d702a60a7a16bd5910a825d8c2d641d1910e091401184d9026225440c997e50c0610e422780db13fe17b424c8cf301c6) (q (ReplayFast.packedGroup 6 0x136cabb8e4886ab089c443434f901e08221a1c2d31ab50cf67038208866f55dc71f4315944e0c5405894ac81d717cc0758a66864f17b4210431b89ca150a151c6e5098d0346068950681f703ec5874231809e0d2a107cedf05a63b3a0fad02d197104d63588134822300e4adf410f83c60794506409d8ee20c0c4cc4069914614ba029c5f709fe109201ed03d004600f48618053221e01a4120898480d301a47d282dd220501a68818053221e013416282df21fa448c285948a80a7014c88e841100d1014e0299117081a01a600b8eb480a700f45d790c2807b005c75a8069013a440c0299123007a443c011840d222e0356302847e807b03543f887c1046200f47d240d58456043a04eceb5013a0352087c44d1e7629842259120813b008c2f786170c0a445c206809c81ab008c6a4804f0c3d0276887911f09fe150a034ceb5223a008c208840f221e445c2f897c280a70b7c881403dac5a447a00ec0171da603548ce8bc3063603548ce820f099a0074769956d232620bc8d08cc90816465a00ec0d5233a2f0c03490d300a641a41158fd3003a466401e91a508ae043c7a8403d9fa600748cc83df00d2434c02990690456083c266803d03ea56147a8808302f602743e187c50f5a1ef40888a98803b01a48699069045610fc220801c841f083c89b401d887a3d448d3801d2349083e03490d320d208a4107892b2325083e7e9801700d2434c834822901aa46747698053041e46640878f5108b2469c313851a821f0f7c01e81f501062fdc3e187c50f5a1ef4087420f80d2434c7699069045211047a8843f234e17943df81172f2d035606a913683231814a2d85c50c2d035603490d320d206448c988a90fe21f2c10791a708a610e406a4223808a4a5a107d06900d2434c0c8919311521fb496f87f10f961fa43fa92a5045224ac0208223087610dc7a891a5105243fc151864717ae1a0c2dd832702fe15e48c7809f000e083c13c88d5128a2f1452b432791521fc43e580a0854715f40504223a0d201a48698191232622a43f692df0fd24a9c114892b23325b041118451234a1374394857d0ae23f4c8c795a7033a43fc13380d6844741a403490d311521fc43e580d4832301a4869906904521134225843508923d448d39199234a01d653085e50c4e020c0da87e917ae4a9ca8e4069a26e01a47a8832f00ea3b4a06acf51064e41a2034c3370546366419e919700d25d0c06a864b0482088cb8e928d0cee182c14981912d7a159c133858f054a2b1c30f40d5867a465c0348607080e5d0c15190691b32462496995b3152a035413382dd1fa620f40f99724867b10342079193089a467219bced3065f090c44342a3910e09049384075a0d208d403a91a70546464c33c84110fe246743e58439064f2fdc8cc42a380ea469c151832706363f4a193d18905ba41a2151c5ed2fd101d68348235006617944a08a792f2e46643f887ed02ee1f043e58847102a027c0038075065e4624120832704f20a8c3419616865f41a401981471fa6049c26688c50636464a193d71d232e10342079193086a467218dc9610a024682189c23f110d0c3e0bd81b485eb4ba4ac3832885d73384568837485af18d49a9911885ab18d44a842858bde13ec14284ba859f020cb60947128c10a7e197831b07dd02fe05f829f292e557a160c01729b50ade3b88490853f0e7c16742858e821cd448f899284ff307c0ef425790860fb20e8cd1f12de1c444ed96cc827f005409f92808383098cac341b5807256b4b674005800a19ca0d2d58928e231c20a7c923110d04d61b488f0826317142e08ee881e706b405280d681d71e942f787330c9a1a3c38a899280c7530c03140dd92ba4c6a06bc9e51516033c548879500462a34249972f113a23449f78a8e819f008c5468a8f151607ac0678a730f3e035c65888a5107603cc540889d0fa60c9c53e807311322094468841707ea0cf406e972b0c2a1be4bef9479150e1d9432086bb03720b5437b89bd0eb629fc1bb835681bb033c539833d151607ac0758b70819f2a2c06b80cf15021e9c5458a8f0f365cec44e88d10fd61bf453e40cf9516035c547832d15161e8c0f588970b565c4444e8131150e033c1dd80dd0dda25b445c8649177d04c644b889d2e221e8c0f581350db6053a08ac133063a1a52079c29d066e0f22075c0d7151503764f28a8b00462a343cf80510cce0f0c99e972e81af008c1e140cf869e29f2060c4eb2aed025606c877d1845024e24985d480ef221c1d980450046013c03b8091895a11fa03bc3b300462b9499a405b84d2590a00fc2d924e25884a4585932aa5005e443807700f2008c21888050122025400b80210156007c067842b123a118200fc017018a024405580eb03de221c03c8023100a0084400807d012a090c122822719e6007c2a18125012648648548f6f21e248cc80883db0bd624acbcb8057022a1ed200fc091110e01e40118805002e02ac0108801012a090c1228227099a007c02d8461012e09cc0a983f080b73dac011880509b217b44c58a2b07e1007e6798017012202ac7b5888700f2008c4028021100202542188243048a01b42a09763003e040c27484eb057a28ac02d401f8a825d8c26680c5015603ac0f78f6b044e008c2338461123215a4bbd80970daa5bf413997250686193c1898c0d2c72) (ReplayFast.packedGroup 6 0x47fb89451fda250478e824b2cc50b5e7d8827d1fde00047fb8017089a3a1478e84351fda25047c1427d9f620b5c01180510916034c2209809047d0006000827d089e3fba13ec27d1fd20b64000845b1e3a09f47f48fb108863fb42058feb19e60cdc11d42d785ae3fa213ec455000309f4199827d08b2000424580e88003116478e843f146a00047f68337844e11a44348f828667112c7f7427d8046042c7f48ff51f62190400c8fa30666114c21c8f1d035a3fb401d95bf0f861f3495292a7109203bcad382af04f609f42a2860d02223e6435586b5067a0ad44f7829b04da120c3ea97a686673fa400b8fef05b3104474242d78822005c7424293809a5882071c37701c505ae1288293051e08543bd946f02d60dca104c20907160e145da420995420e1c55241d790124142085c0230412042c0eb87850be2185c30297148393091451a410b821631b404d81c88217042c0e4c01703910b562798d1a859b1a643498ca6847b01cc11e42958d5a07fc2f787090d950a3626695a31d8909862ee87070c5e1d62057c1ef015d096e0268df88133042c04c421d80262ce20fec10b107902763c0809c83b71dfc28e4019804600620e8c3b50eed06c61cc878882fb07bc49640af83f602ba0b3c37705990596380856d0a95058e245878282bf109c37941038af61e7c0af8701078e1a1c61940e38172036e0118277003209ba03ec9232dbd016e02684f5275100a65138346803f197c4c34019802e016c00f8635128600a4071959106c607f406d81c503de081c4da865f0e761d1c03e935304c21acc07480110032008424c844b03ea182419984c50ebe20645c740e383e6036a014c02900fb01f4443408d809e0d02014c01f0c6a09840108943011a00a456d843105790236014865f003e016c1b1863501b6070c0f7808d01d2113c57180e304c2310407940e3852a084c443408d83fa316432f801f2b220d8c9a98859011a02cc75688ff0562087206dc28d01c900a616a801f80b60d8c31a826904d6198400b80db2dbe52b424c844b089e10e412683fd003e098ca6880290b7e143409382d8803f09a400b80db049a113c13596df07fa112c02d8363003e25a4093850d25b249c200fd6df003d036e13580e880b7005c06d807d00b5036e2a3805b26ca2e4203ec3b906c6013c0b2405b8c6a01f44a8861f020609a402d83630c6a036c1328c4105b1036e081816304d2016c1b183b502ca036c07189c505b105962f697c682c74d4c069410384da4d4c22580d3802e03a203ec663002e4d4c07480d306c601f4a2586370c6a44344a2959126a6016c22582d7038a122c2a0854313e219042f68c2f2fca187c08183370c0a013c275972503b62efc0be82f081a7512c1b1807d0c6e56440699617009e33e2069c4310bda257c303885680fb198c59185912b2218d4130875100b60d8c9bb807d132a0144175407d8e8a18d40fe87810dd20d3a02dc05b0cc601f49b0944a80fb016c1b1807d01a607bc0fe8859015e0e5c23b8b9081a707bc00b93d080fb165c02dc3630c6a19040b3816304d2016c5ca86650bbe17d403e844f08e101f606480b72cce03241dc80b7185222c408681ef03be04bc1bb817703fa01b4413883126ce01f412d93390916059426683a3124e52c406983bf159e0c7c77c8b8481a7034c18f81d113a62cec0d88a091212282a0b2c3b911625b0a0b1c16703de18d40b180b702ca164c2a1416381920ee40f781fd04d6536c12988870da61f640b1416783de18d49a9801702ce28e452c416782ce005c9a981ef0c6a07f41348c5d18ca44340088019126e26444a541678c6a059c9a985cf04d2005c886966686c729a40fe86632b2203aa1afca2706890d5e0648724869f197c3838220847f1b5c44f41b5988213b20cdc4cd0ab9062613b839d04e5044680f811106ce404a088cf950336403c0c49003002e3a4401a8111204a008c206900b0c0a06d47908451204608fc113861e847f189c2f1820312561fa43f692a725be5b0410085710a4210742348400836b044481280170369066e00b8e910312400c206900b0c0a297423a8f9f080208ac21b8521033504460c4900306be005c748802303120444136823f1f2a400c80f840d2016273c123885d089e066e329892a8223005c2f681111f86008c19386170c0e091c0c9819a82230444443423f9f2a3f0c11a834e82233f0c028818920063e542f5804119ba089c10187f10f96013c11f83571722404c06f8f211f2a04445fb836286cf06241ab900283133e541b48435201e1124811844b204a11347908367120a06221b4d013002e3a442f880230c2e1814207900a86cf005c74885f10046089c115925d1f3d06d674889411f8506260418a610312189c0da857517ad0d8e7d58945201d0d7e809835788220d3e00b8e90858b0b1400e4343835a035a19ecacd2f390cdeb9f84890c2d0b0e1618ae123d10b0e16191db09aa46e2161d27909a246d2106c049039e1df2085c20902165ebc0859151069e083404d82c306aa1e2c19e8337068600741658dbe868713544954337869e026c161878b067a39241698d888217026c1a7878b067a0b0c08583431ae1042e19e83571cca026c1a78355041a012408584cd09aa0cda1abc34f041a0d5404d82c3067a311c45487f1108e012408582ed099a))))) (q (q (q (ReplayFast.packedGroup 6 0x5c6214255925631ca124c13700ae09243dd844f026e015c1248c81099a377c26f84d1197609546ea42698fe633f4119c5e904665b3a12ac0ff0f7610e46e580830eba21ac3e692f52d86314a124c4db09aa09240c88e510e06324c720803b0872386412a8d5304d2345c1728dbc84ab168c04095b910d61f34ad292f502ee088c6314249849209bc12a844f05ca1862137c269089e186a124c4e104920954227808f2f5e0d4a12ac44f0c550926124837704dd093602b87e319d6093416f8d5e826f015c09b8254851f167c2ce90e5182909ae2cf859d0afd0956229844708b6116430d84c90f761c0c04384db254e20fc115cd050c31064626d84e119a904de229935304d6168c2cf8447090a2d6c42c845b2805015e69080571cd60f5409b8c6b089637a421c8e1f08a632643ae92a7107e1a5c2068e09089e399c4f682ed0496392c0c88e5c826f015c73583d5089637a409b8d210456387c22784531cce32643ae92a7107e27b4176824b1c9635a472e422b80ae39ac21c83d4826f382402b8e6b07aa168c2d084530872326470f875d10c61ecc2f6869708fa17ec69e40579a42015c12a8de9026e10347044137826e326402b80330b465be402b82551bd2181472e83d508ea297421b84011a7a399c290822b1256133c7254289846a080a12ac255193211341ea425580ae0f5421a8e1f128235ca02bcc6b026e326401c85e507aa1d9c2d181bb036e1d8c12a8de900ae10dc70f95e5254221ac95387cd107e569430996cc80af09546f481370c820f542328b111c120d5402b4255826e32641ea8435089228d470f8e67044e01d209bc3d5026e11346f4413787aa04dc21d8e1e826f168c2cf8627083a21ac3f983550cf1015e2d185a1065e34f402b85fd07f60c6442a403d8102020c01e40cf802e4f441d840cd9d324252006c00d26c5017e02f88868153295408b8ac480bf033c054805e815f05f4b3340a9804602a4144821708fd02a6011824129ee2e4202fc18100be033c05480cd077627c40578023002e09541098b6b16d204dc1584255809e0a2209bcb2906462842066c0c9002e42f205ac04f048d02be1bb80af016a04da057c3bb2eea038c1bb80cd015e04de1c38b6e815f07bc06480af29e6599c08086d281c70e1406b40a981c602a205ac0c917220a3c00c87548153033c064805f0776008c0c0829f04aa07bc05480b500fa4d5c16c82531852122c2b48e770512081409b425580be033c12a82f4826f04dc52a42558776084c1a2829f2e020eec1098345024e0a7c06482550a863f8483b8aa305d21ab48f242f5819e0bd417d85ef05cd0bee5c880232e7d0bd6067828981922e44144828e826f2ee409b8c1c8563060c41c88a113bd033e02f802317461e8451183bb065a033c5d084930b560ac440c94f5152d033e511805f174e546441c88a100462e8c4ef8ba080bf28fc02f80cf174a0cd4443801705ea2e9c35f8ba1210e2c5c2458bce85eb005c01181932f92013a067c05f03e6032406782d9871a011402480e4819f017c51f82d9019e0bd4366833707be150c17d831317220144b0d917885f7032417d855a87bf02dc9d743378d9a0b9c0f9931d05f7122cb7b87731722081426094b1110d0bd6b479337275d033e16c80cf062e064c17d40cf80462dac06482fb03264cd499b82f500a2033c5b693f317220cdc60b8b2885f71b34b0d811085eb150c7de42e78046005c027861e85b3032400b82fa80bf008c5cc83df155e049cb4897c907c228fc0f18b4900462f6c5ee8799053e3b9c19b8bd5175a314444380c905b2289417382f500be013a1f0cbdd0d9a2f7c35f811087bf0b045a443dd83d60cca039c07306621c4a075c74d002a03aa1edc5e5280e080a1eccc1907b20444168801c87b30b4c4bd41458bca178483e410b828a051c1f4408d8216023200fc10b003d09860858260859b042c166429582160a521e4c10b1d6508c6085823081d7042c075409582160252142c10b050901a60858068827f042c09f404f8216013a16dc10b05b50f1e08587e0826b042c09a42a582160a92156c10b0559087e085821e878b042c666436f82160dba1e1c10b19890f0608589268203042c080417d821605f21dfc10b14e107b608581ec8523042c1484221821608821dcc10b14c90ed60858ae48767042c65343b18216245a1d7c10b18450e8e0858c2e80cb042c032439d821627121ccc10b0d910036085800c8723042c384438d8216264212ec10b04b90dfe085898686f7042cb4c437582161f1a083c10b020d0da608587e686cf042c3f2436382161f621a7c10b0f19077e08581de84ff042c13f4343a9da12c4bbc41858af6079ca0493230309092e26e824a86830b7c088433dad122b0a19bc6dd066e4aec37d433783c6529a199d3e30926161a160c0c9058102a608584810192536ca0c807912462bf41a28291015223f2144c01705110b661ca816b819212040b5425381921204a4f821311a6094c5c886d305110b5e2bd85a68563045c1c2970508265c440dc806d09164994775427d80260ac4012427b89460d0a125c4db0221000600080b901b60006085802300023fdc13e8fef05ae3fa47d880511f06005c7428235125619e420684cd0fda3fac96f8605175e3e645c8824b1f4619cc13d871b15be1b2402782468497) (q (ReplayFast.packedGroup 6 0x1c0c02d81710f7606640cac895108a08aa0b8c0390bae1c0c02d80070b92015c2208c3f0991016e02b84db09be1eec1a9880f011d00e6003805702e2172401c87030c32016c174808e80b71c8c11987bb101e0d4a01cc17100ae001c2e4819507ce0d4c272861900721eec02d84c914da0b4c345405b8bc2168c1898254807310f426485a32bca21ac3e6819507ce00e417495a500b6023a0cac22d0f760654264852d087a1c0a0cac5a32bca219c3dc8313032908b601d887482e3015c13485e102e208b401d887507da095442288950332093c70784371c81093e0b8822d00ae09a42f082550b3e16842ce82b1049e10dc66184f11c2a3054608858d0a42088c1ef424f807617841f68845112a066441f92a51a2e0b941698dbd1b264ba44e6834d049e354a158c05704d205c4116803b0bc20fb41748845112a066415884371a2d0ac62f082e904aa341a116c057056208b421a8319021a0ec218cc2b1045a112421a8e19071a330c27a83191c290ec668382e919850e3611682b102e209a402b838d1c1e065443f88930332112470c438d886a08b21aac5a30b3a10a42588bf8845b0ac46e5817104d2015c67e83551baa14b41164355886e377c0cc8895116e0b94ae182d31b6a35144e68d7c856305c402b82690b46579443587cd05622fdc67e42b18892168caf28867112a06643dc81951c82345c2d195e510d61f3401c82e92b4a335402dc17700b505c613480570b460d540b882b11a3a377c21a83131c310ac60b8826900ae0ac4224838d086e372a1c6c5a30627178466842b18b4600ec21b97e11c2905c602b82690bc20ec41ea831302e2168c21b92a11b9505c61ea831300ae09a42f085a3007621d4270838d086e05c4158438d8b4610dc1c6418f8b4616842fd417187aa0c4c0b884cd0a76148429283e10446063c1e443e184d210dc02b85e10b464a841efcc57081a37b20b8c5a30b3e16740b88c0a86270ec41aa84cd00ae09a46ef8191007621d472080ff062600ec2d1840d1bfe0b64bf08e1887ab1b0c02b43b180ae1b0c13480570bc20d542d18449086a4a8470c4355899a015c13485e10b461c8c26d84d109be0d5418c8dd5086a0e369508e0e86ab136c39185e10b46376421a92a11c290c6613480570e4615a42f0809b0b460c641aa838d086a0ac21c6c5a3086a55cc2e2945b254237b21aac0071b8a0b6423243198e46178418c8cbb19fa1c8c01c8d632b02314c53c885300ab168c2d08055046a0fec2dd83da863310d42d1896105634a846614269800e015c1348de5056213342248e6109be258466c42f58106168c2cf8d5705e90ac600382691bca10d470e85f10106001c1348de500ae168c2cf841f10ce1ee444a81951c8a366c66c82f508923982134c0071cae015c2f3800704d2380c1588e450a420b6470e8da304a90b66290847508510ac600380570bce135412a81951c3a1ee421b8845055e3982135cd75032909a6003840d002e319a116c4371bbd04de21c875d1b95001e16c80070f76015c1588319026e32041358cbb089e377c3ae886710c61ee43d9822d1baa13440ca422d845a371413495d30f7509a62d185a10bf20fec02a801718a508b627595a2800f0c64158826900ae179c0038255099a135426d822d0322390407f83551bfe516c29085cd0bb6101c52892b486ab1034189d6c318c508b6135822d089e023a116c5a30b3e0ac40038083083e21ac3e680570bce095426a803b0632113c1f382492b4a1cb40bb8222800f0c64158826b045a04dc02b85d718de001c26d844f1925001e2ce8007192613f45b440078bae168c2cf85a10b3a0cdc41f884510964a9c43d8895083e10740ca857f000e16ec645871b07f60c4c641431985620b6409b8057063237642f38d1d04aa323a19bcd0518e50c662278352856309ac16c8269045a04dc02b8c870992372c66182b1089e3862158c59f0b3a0abc26d883f108a21ec44a81950b02383c0bb83191bda103462b822305610c6611984db055e20fc43d81951c1e1c6c2648e150627516c29085cd0d461992135c057026e08b413482d904d50bd62cf859d2c9109ae17a83190626320464385ed0d2e113c9668c93107e21149538895010e09ac63b871b2c850c4e18c859f0b3a0c4c6e5844f259a386417dc2fb10890c6627084df089e377a189c3130bce0952189c59f0b3a113c3ae8d111bbd0bee0bd862c85eb175c26487bb0bce138412a42d984d204dc02b844b0bea175c26482d908aa1c0a16cc59f0b3a1d7443387b9112a0b6404784df2c910b66ab984f5099a06541f34269845a04dc02b84390bae09a421f87ba84d318cc134802312a109a638d823308861c0a119c59f0b3a0abc26d8fba845b04dc02b822d0896175c21f84c904660936396824981061d7496292f4846717d42cf859d07e61154266875d0e06219c3dc8895032a16041f3817b09ea023a116c24d0492050c11987bb0c4217b4134865d044e08b492e86d084d324ac30c42558eba2184b66423384aa050c12680570466368421c8dcb0eba09a4435423384aa050c124824d0466015a158c5e700760fb441f92a70eba3852119c5e7007610e41f6883f254e1d746d2803b0bce10e41f6883f10924a9c3f9875d0466341a12ac13704921a5c64082b1139e089c12a42b1826e3204641840d04df) (ReplayFast.packedGroup 6 0xe402a859f0b3a1c0c26e817b012b06542c040878072015426b8db110fe1ee44328893108a07e42e4859f0b3a1d7426484432c921c0a040c59f0b3a386466197fb1c1d01560038055010210fc2fb9497007210d421e808f0e0605ec04386170c0a181c1de86d1031e21543e680a0810f10d42e4843d0e061a0c00385f70b3e167404385810b061334269871b2b3a0f9a043c0070bee224444a887b116e04fc32383e70e360eaa040c0550072025404084c91aca021c2258e1c810f001ca4b8cc30992112470c817b010e315c05087cb0fe229e46834087800e525c66181c91a0e0b746d24081800e525c043808f0892112c0408cd8810f001c2d180970892030426684f305ea39046d8887f10ca57940438e611aa61a5c1ac40c1800e1124a4b9571089602041248c66812f001c04b95710499025e00384cd0a0a0bd43814095800e0154a4b8039012a023c26480970c55025602a84490896001c02a9497035a00e404a8cc31c3205ec13b80d6812b001c02a94970072025466a8dbd012f00dc0bc80e0812b001c02a949700721d744338895012e336404a8cb4812f00e43ae886b0f9a00dc0bd95a48103001c2d1859f0b3a57940948867193a345c44a817b05ea160c02bc4cd0e360e6202ac0c10072015402b8d2d1ac61eec21c8de5012e314c67e8d2d1ac608bc3dd84391bca29e42f287e90fe25e5442587cb0102351204bc7bb162237140c788550fe633f41148a6080af0154696803901821eec6e5875d10c611943d98697031e141c6e240558072030402b87b91ac6001c2f78ddf0f7601546e5824918a61ec423240558c0e001c2f7861d000e1eec21c8de514ba37141218c5319fa00bc04b8dd90fd2064442583990e36015202bcd63000e17bc3e487ef10a2219c3ae8dcb00ae35140408607115e1aa409281371bc9049600385ef0f76025c629824302e211f204bca7919f9020631f8097000e17bc6ef87bb1a5a063c6e281a90c0a11d4007801b115e10cc35595f511c212940928cba80af219c3ae8dcb100e358c3dd80811a5a20a402b408181021f2419792f518a50646003850309d232ec09f8dd483171dbc1a1413f89a636c209bc1370f7503063dd813f018105c62f7869906ea187209fc03902e204fc67e4171886e1eea09fcdcb0253168c4e840f789d2150a070c75d258a5692060c44f1bc902562cf859d02fe1ca42c140578872379201cc007007231bc02b94971901016e35280f71335015e6478007007231bc28185d707321c6c02d8c730b3e16740208d0500ae21143718c9280b7025464b80c10bae001c2cf85a10d3a1aac3568c8b18f6133c07b8c93095e10dc43f805b190d030601c8c6f13ea001a04ac03918de001c2f9809501821d2c399874d0e7e324c00a84cf1916571c355852306ea098204ac095018300e463780070a060e642eb4095812a030401c8c6f000e571c2908c830a060a3c111840d1885030621c85d6812b001c2f9803918de140c2cf8c8b066e20fc43d8cb329e231ea01cc5d7000e168c2cf8039099a0254640803f0182325c21c8c87191e13a46458db110fe1ee44328845083a16dc1f640c1812a320401f8039099a001c462883f10f636c464584e9191d025601c84cd000e13cc6458db110fe219404a8c870bae337c2258c96812b10d42eb40398bae001c01c8c9307321c6c0758c97012a320421a8c73190e179432186832f9102562cf859d09ba00fc2f1937a80b7219466f40398bae00e42248c80807300e42eb800709ae322c64786ab0bde0e6439a87410e9e14e41ba80150a460e4201cc039190200fc02bc5d7086e321c227822b192d00e622485d6800f00e402d80950182001c2248c92800f00e406080e118de001c64b809500b6015c26f8c3f086a321a070c0c1007203846458007192e025402d8057089214b464940e18072030463980390182025402d84f5009a001c64b80570b3e167421a8449190e324c66f872310ce2254169858318f605dcb344095812a030401c826e8183016c2d1859d093202e45ae4095833205c402d8039000e015c2d0806d018232046f28ddf1976038406c872300920d8c094836726020254a6d97bf027e2de2060c03900ae062c116823309b613540c88c931c8201240604233806a016c02b824f045608cc21d8e188467179c119422d806a016c02b8d1d049e08ac21d8e148317001c66c8e57000e016c01c8c9700ae398426d804901b20384036859f0b4208b4722929709d6062ca6d827f16ce12f45b2422d80ae001c73084db006a179c135419980ae0b84116817103320b9c6d041998062015c08681910bce001c2cf83ed107e21ec20689c30332395c7018e450a4215020ccc0570bce0fb4422889500b608ac0cc8e411c3237fc16c8e50845b04340b8805b000e015c1168191007e093c06f8c67045610ec62b424f80ae179c01c8007192e324c119c257033108b602d80391902037c629422bac66337a0b8c05b0072001c02b8451086e325c6408c870c4e337c953883f11664b346378039191e00e40038c9700ae2204bd78c7c80b700e402b85d700b605c411583e7045a1eec2709151011d08b601c85d708ae016a115c4d5045505c602d80390bae05c4115c4570f7505c602d8057000e17242f080390bae186402083ed107e4a9c66f84450991016e02b80070b92))) (q (ReplayFast.packedGroup 6 0x5cb3380cb019249fc1cf808f0e8e1cec1ba97e4811f0ddc01184650836023c58d8a1717062d3c5ae81e90b6a4fda047d43716262d445068b470f3e21c4b9740878b2e30a400b96de810301a44ad85ab128d01a63b6818080b70eb44a7815680ab02dc069403f90da5c62003c5ef0011000e0018007007b17bc01cc6050013008c30b4003800634040018009077a00f40018dfb000e17bc01c8bf31be900e60018dfb077a00242268dc5000e17bc176883f10f600e402d8cbf1b02140ca78403d88a237fa001c003007e3764004806908760154001803d109e219472b8cdf1c2900f6001840d031e00f2034c00306a50156001800908a60d4a001c00701ee01a401f80030012001c6ea840d18b60154af98e451a62063c427886519be10ec7074069800e000c07b83e6807f000c00385f70012109422684f307cd000e0048003007e11341a9403f8012000c0258c69000d000e00180071bb201a465d8503007d01a603480031b6221f43d9818f1a5a001c2f797e91b420b7467e4069899a00fe00185431bb1000e0048003099e00fc1a984511ca100fe00184cf09ae133401f805b10fa1ecc034403f881a0204004803f0012010c043948b0d15021e06f800881030024396845118c500fe047845119a9000e001883f109621ec206818f1b620202001c59f0b4200fc25484a7000616e41f6403f90fa1ecc206818f007e020601e8069831e001c03495f31c0e328a034c40d012e311201fc87d0f66063c2068007007e312c2f797e9189e0b74624403f90fa1ecc0c78007007e57cc368403f807e21f43d9818f065e01544628d3880ab114c004403d98be0cbc699403989ae36c2004c59f0b3a00242d1809518010026004858b0b0a0302004c0090d060284034808700aa00e42d1859f0b42167424b8abf16ba1974070803d010207e44e4883f0b7a21ec2538ccb02f63902040c03d0b4616740508009010e125c55f8b5d0cba0384078868300d2015400386bb0ece06ec0db87630102302c77f857d09ae3902040d551000e1c6c323836b11660474656887b00b6332a01ec0090b46021c24b859d0852001c1aa84b1007a302c3d2821e807b168c2ce80a1157e1d9c0dd81b70ec6184a004c0a1010e00e402a803b07d6168c0df87630b3a126455f8c0716ba2934078803d01c211942f1842f0012302ca39968f179a02041aa81190aa102062d1859d01422afc4dd87672aa204b45e3816d119e0a74b6f86d3160d00262d1859d01422afc07880690072015401d80070d761d9c2cf81bb0ec61684311835503f2554441f8849178e21ec3e68c09001256fc1c184a902f6332a01ec5a30b3a02840438499157e03c45268b5d00d200e402a803b000e1aec3b381bb0ec610e400c8663007a302c04f86230f860d54953875d010103c6034803902f205fc66a40e180d200e466c817b1cc102860438499014103060438399000d0286050859f0b3a168c600816900d2021c00386bb0ed606dc21b81ad034e0ddc52681f1179a302419d8caa8143167c2ce85a3180205a4214805507d6001c872858d0ac211942588d1880d301a404ac499010d01a6060800701c201a402a83eb0b46167460580951362119204ac59d0142168c5fc80950ece06ec0db87630b1a184c55f40c1800e0384355809500d201541f5870b0b1611942f980c10e7e194400a83750bb903860348095014201541f5800701c257ac2af84650d5233b2070c0950b16001c0508399010d028604a8069010e001c28484f70a06157c2b08779039a53b424c8428812b167c2ce85a11842001c94880690072025c9648e151c764a0c04a40979c0e001a04acd8d0eba4a8c02d406980d216742d18095176e168c2ce8a4d021a16742d18c09000e1aec0db87632c1502560708007012a381ca68409581c201a404a8a0480d3038404380070b3e167423a8069084e4a44ac38bba80d3001c0348427252101a60438475012e038408680a100d2150a050c0070d76167c0db87630b3a14bc2988779039a158c0504069812e043404380070d76167c0db87630b3a13dc28180e1259201a423a852f0a621de40e6856317760286615960b14bd01a604b800709ee140c07092c90b46167c2ce8bb7180226ecaa8816f178e028403489310316021c00384f70a06008c08680e10b4616744dd8c070b3e30049648bb714ba2a740788bcd2dee07cc1eb807701f618c2078c5a30b3a293419180f105362e445cf40f1837e1762070cc3d257d028600385a30b3a1b1c6048bfd1815025e21b8086812b021c21b80950142001a04ac0072c824a0c2cf85a10b3a13dc0704087800e021c04780950a12025c34580a18d5a560a04bc095000e021c0478c8d0c560b2c30c4095810e023c02a80070b3e16842ce80970b92028404a862b0e9a030430c83e71a0a20fc43d84a7095232cc34e80f10d1633b4941961f01c3140c964955118410256050870300aa00e42cf859d02fe0252060c4f70d56254a050c70300aa133c1f38353010e023c00386ab28b60ef426680ff081a5b0c396409780aa0faca0640878072015401d859f0b3a025c2e480870e06137417d88c4810f001c04383e709de00e402a80970b92178c355803b0bde567438d87350e821d3c1ba80150c5617740bc81a5059e186c31f84c8812f001c04383e70d56025c27795c8812f) (q (ReplayFast.packedGroup 6 0x3b520a2c411237a0ba48364137899a5c0409b84cd0082004c94c975b021304241ec413f8a3e28045b841018c0e002207cc0f90612181c0e281d502020af42e2800881f304dc44382430c96181c09f92d707b203e461290672e4504fe3258887048604e41ec80f90c0e04fc96b8c2520ce268420691c8827f192c44382430272181c169813f2306419c96b413f87b21034580880f25ad04e61078e96826f181c0034135824e00fc366412d831a065c0ef41298b96170c0044125ab82094a08fc1eb16e104769a1837482175f4430f40f5828e4782060d48b0c2102c60f7894a81430b7c162407f82722cfa03ad49d048d010e021827680af10448db4053889a112421a80a0806f41d402080f520f23c9c55e9071006e02c2018c0311dbe112c8f58041089247a40a2907d023e014a018d07d008200c422491e9089a17c47b0817b086a473cad287cd1176112c8f5814500ea4bb4113846d1299014e21a91cf089a0c3c7b040418082014c7ee805708923f5a02bc12d07d604a2020c0531fba01047f2844b002e04a47414041802e3a0c7d78f8100823c6c0298fdd1282042c21a8fda8083014c7ee845300fe3f8c7f28faf1f023f5c02080531fba10ec7ed862702163a0c1978f97045224ac060805707b501fe029844d1fb9014e08e8fd70be201fc78d8425023a3f5c02982111fc1014e03f8f1b023a3f5c092811100a63f82092c11d1fae17c403f8f1b08b23f94004807f1e3604747eb85f90c0e04940fb8f968147579c051407f80fe04b600b8e8280ff3e047d7811d1fae08d403f85e90bca04447f2843f1fb621a4235803d1fb101fe7d78235005e04747eb8289081e34343f887ed1fb61f2c43c881525be10fc7f2868725ea5b443228647054e01fc31281e507123a9c4658473092904a67c0810b1f5d047608e84111d0504767d783eb023a102c113823b1fb1049622b84411fc6130c7ed411f844e28d208ecfd708163f847ec86051992001c7c08af71255042e7eb823512563f842068fd90c0a001c26695a315ed0156245805481f716442a1403b892632c201ac03b006a010473840f181e202944db40f19d2e5acc73e40df866a2f4200cc01927e502fe06f96e501e202fc00b80b5110d03c605f80f100465d143b9801705ce187cb7b93ad1456084cb9c40df817e03c43008773002e008ca5682e70c3e5cfcbf296f7048e502c07d87812e8a089c94e80df14565dec1c940fb91d2053207bcca112b103ce05b82ac81e3008ca7140c7874a0dc41d440c1849624aa058c1d30f865692052c2dd06810256a7b84d908620a12025c5ef01821ab40ff804b038607140e38095014a1cd438687072c820afcb2e801300420d5ca2e80b1075e0a4413a837901e502c60608095014a1ab4386965d06ae0afc010945d002659040ff87070096071c0118271002e0de4bff80f0814b030499a834b048a025c3b880a5012a012c0e280b10d5a1b3c274829503c21502058c04b038e00fc05280e91e7a030499a80970d5a49d41ab83450ee202540e2802303fe1364bff83910c0a5ab407881ff18aa09c40588ad704c9029605280c70096070c0e2829101824cd401186ad03fe0f0cac18375068a03843628639069d031e02581c3038a0ebc04a80c1266a008c3568741068a49d4367835701b6251406a952f0a8203cc285810a814b012c0e181c5075e0254060803f00461ab42ac837304ea0c0c06b9641057e035404b87410fee029204ac04b0386030435681ff0e7e1ccc00c83730129012e06080230d5a03ec025873f0e66006407b836f06060edc340834e80971ab406080c711e60f04180870d03be0d9402587fb110d012e06080c711e60c040ef96df01da401401f80c7020223cc18081df2dbe2cf435683c102e60c0c025802315121b3c06a952f0a8207b2063c0c70172031c06080da82334d8c3fb40c78d5a073c060811926be0afc97496410ab2032c063804b0d9e164428793630515046602586ad01f6030499a8945068a0464059810b8d5a294c367404b8d5a012c07dc3570192291a025c0c1266a0d1408580fb009602e408cc30103fe097461683c681f700fc14980c101b603ec06b410b8d5a030401f8293004609c4085845708820bfc379844d0d9e13fc078410b807e030413880d7052603ee06086ad0d9e141427f80a481ef07fc49080cb026903c611f82e281c30c0c185824681bf0d14af040c180460ed205fc02329ed028683b91e123c63d7403a91cc812b247416d40038006042a047c7430e6e0d3a043c8ed02ce29ac7be402589da0092034c1a913b9019e8fc90a905ca495202dd2e91d8900fe05b8597007e07bc00b96672dbe031c06281a700b6047c4b0405b802e599c06380c503de5b7c0d3803f009a13b405f9337004e01a4612825b00cd00fe2cb81ef007e005493f81ab029e599a01fce21011e0e7c028839706ee01542458023266e0254232841b26b64fcc053885f03d6016c3c785b302a62264b88803e80b7023c011839f266e0e5c02a848b012a11949ad805127e6029c034808706ee016c39b863b018a005cb33405b88ca008c3a9834f00b6170c1bf409780460dfa02dc05b0dda24c40a983450d8e5c0202dc05b0a521bac21986c70aa50256034805106ee008c00c87470e76194432f93f3102e088402d80a6811f01542458023266e) (ReplayFast.packedGroup 6 0x13c0038345095a012caa4407980f2221c0228135009d01e62a1803702a601be443804500ee091c01186072fca01dc241806f00ee013402480790a825c1c2a184eb156e119c2328475038101e6022888700ee091c303800700f20f3c0268049001e00dca5696df06f64d8c03ec9af2e9101e603b96f680df003c022888700ee091c3038019044900d60508934805f00d4aa68e9b005e3caa036c5d9169d014e2a08036807300c43ca803b00a60a0c06b806d00aa5cbc44e87fd028a00dc2a09763040a00e411e80fc80730514376978903e255bc01e83d100720e3c05780cb127101b601d80530506035c3ca8145006e01bcb97889d11a21bfc2a19547166601b487a406f80a60a0c02a80d680a70c7c19a8053092601660118b8880a700ec18b83350662014c3ca81eb00b2035c0a78b1f071e38845b089390565016619a838b0f2a5cbc44d932112c6259c0374053a9622bc201dc1eb006200ec19c831d065a2c9402384932db2199c3358649162500ee14180d70076014c0188493186d014e35f83351f4e051c06b803b8076011e0118b5080770e1c33e804700762f9a023c02316d500ee2e88162806300ec19a86bf0f221c6c02380d703c63e9c08b8059013602ecae6815516f607cc0a2814f16e600c499488bf02820dec0e04047804600ec19a888703de014c5c185d103d60154b9d811f00f227dc4528b750daa20ec0a0951916a205140a7838f2ec655bc02382f91272086c0578479114d014e01d83350d7e235c0a38b4f028a053c1c780371366150471089388077221c4b1896700462e240298b8509261e4cb97889b264201f4599833f0dfa053c3b883772ade01bc06b838f00762d0c1c08b6c80df07ac08b933f0af60bbcb3f811300e201bc0ad961080772e144b2803a80fb2e145c484932e5e22743e98965022a0c74b718b6d01a2035a029c71b00462e245a980532e6d00ee0f5803b113a1f4c03e806d80da03ca03ec8870f0602dc156807d0b2602dc0f794390162510c14840d1910e1e0c05b80390559026e0118053014d01e65c181cb171100664438051172209040288b91110e19240298193002e085c10a93f30032008c1139725000e5f4c09485f12e02133403c97230b225ef419e892b06b6268203cc1932e4a10142c897bd067a12641ad81391342104449a405382e201445c8820527e6032444386490046026c02981f3028a053cb7b878f0266122c09b823f01a601e495480d1011218fc1b04133863e04ccb89953480a7221c00b8053009e1aec04d80510c92564c0b88b91042a081406480230902055c5c48b8d16a62e144ef8ea7113a035c40f80af2a862dda029c0170136014444386492b2605c45c88215040a03242408023006e150405780d700a636bc5c68ac916a5026e00b817114361b740118a19143a1e4c44380511722085410293f3019219242408179013605fc98f848b063e2ff4505817d01ae0e2c6098a1682fb07cc0be81d1147505fe50e8179013605c450d86dd0046286402888871722085410280c90c921204b92817f02fa284caa1881d119a22aa0bfca0d143a035c190979f106a20e440f87df05fa06e4a9e8a1682f3032402888870c924b44b3380e92e4a283406b848b05ae285a0b8c051110e19245998051110e19245c8821527e603240b881f3002e4b440fe8145063e28240208117016e035a0b8c051110e19245048b2503d257440118b3102e25bbc41c88a113be2cba0b8c88700a21924460803f070e2cd20b7c88700a22d2c5ba838505362c643248b91181e2caa0b6c79d0f322d420b3c4ad000d055ea9b881d119a36bc1928b50829f051424141478926421a0a2c02308620b9c9d983b5266904de011848b284208fa099cb851666022cb9781332dc6227406b881f05ee0aa41558a3b168504beb70961a81fb008c57689f915e20f74577403d807a45b204ec5ef2fa500f604e916f026e02748b7803d0bee0b5204ec1d7101e00f427580170a7e1484761403d828a02748b7850309fe3ee401e812e813b0514828809d0a02202204ec6bb028a20dc27e905105be44fc35d897114b603f461d81db013a119c1b4826d074505160a29051105a05144b8916b028a45bc407915509aa005c0a38a75044e128411b4147a2de203c8aa84d5002e03744078a74828b05147038fb8828b17bc82882d129e244ca09bc017007a3b0a097cec320a22b0416e913e821717b4004401f8cb21d1439c801e8213049cb48804080af19c446c405397062d447538b8a808f07cc491838f06f624e201cc06d287651e409781170522248c06b40378062005c76c4031a0ee00dc8db803923c610448e8803100da011c33c87ed25be1fa495383f108761144443840d239a478412391c30c4e5b04ba1857108d2107201cc0310072114c8e8403980ae00de8a08031089a47442208459239a478c313851b20ed00c6018802300da042cbf240318f5e00c4443822700a647442078039238500c68f19141236e41dc7ae806d1282104420691cd110e47448e18ad50351006e09b8145003600dc084803123ad04261748040806f41cc22684350892042401b401b803622f4020814720fa41dcb91906d293a55ec28c84ab20e9051e00d97ef044e04dc02082e9125646f20a2c13700365fbc1138607117a05142f88008828b01040a28e971256)))) (q (q (ReplayFast.packedGroup 6 0xbc011802b01e217bc0358007002a008423380b30156059ca3a804b24ba00a2025c015266a0432017c04b12fd00ae27f97c88043008c06a85ef09f63c4c36781af0d564cd4182401b8d0e0162002c60700120014051839b1359001605185f10bda07ec38d812d110e089c121802104f2084c10a802f04ce19b405e80ad0056006c07f812b18ea5c8c2288005058624ac880402f8042221c2f682430be200bc08285c504260aec10a8227025a177c01b80fb00ee237c75d972305e2080c3f88847055e01ba010c061110e04142f685c5025601f400e80210575018609680f9014604142f685c50c0e58fc098937d06220894030808a826353d42e185ed026231040c4413188a204aa096c12b0bda04b4443821300fa008610985ed0b8a170c01088f4825b028c1cd8a2a820b0e54051c5ed0eb624540954021861204cc15f8021020a0ebc0c4407d820216a40fd86070256028ca7a807d04825c74a0981312e922a6c2b982d12e1501f61e985a903f6181c09580a3025a01f4a4e92d3172e04ce1ca8b3706e101f603e8258825b56cc5158258814717c422480a28257221c121938a8243049c4f9804081e3221c00b80eb009d00c601880ba819b52b429b40a5862e03c405280cd05c23e1c2068f84823f03149e74075a95601d2075c02301d6024208bc65711061a6a018c0311641039e0118299052d022e0968572809328ac01b40459712286419a8b8317121e6c0228b75143207ac09f4045943201145c18039023d01165c1804500722e2a022c133008a035c5c18b6b1ade2e22022c0451706035c08b8b51065a038c02485690ade2df438586e109620e845c48563000244a40e181cf041a0e7424580e680b32e0c50c805916a20cb409040598256016406b803f1716022c44385d126aa07c49c48b8906ee0e3c3b8876f15ba2d042b68bfd16fa2cc49948239097255bca1c802a80b30164095c317024205145a84059943204ac02c848303260ddc9838b8a82670cd45c4412b826a2d42045cb6b0256221c5c4808b02660c5c0248b51067e286459886c102360f92099cb8902662d445b5812b1432120c0c9837715ba2e2a09acb8902675ec4090c01900920eec09980d70ade2df42b480510176057c5af973d06ee239c09041338ad200fc5c5856d16fa05a402a955306ee04ea095c5790aee047c06b4049a6160124b76412187765c245a0803f06fa2e2a08fc03f17150126985803f01c500d649a80352d4d00761ec801d05be0122047c49f0d35001e00384ad0c061804047410f911a504a086c24106bd021e043897f05d5042e01582150cdd01ae035802305ce02561da809080d7008c1738431012a01ac9d9409581d60c9a035c2e7012a01ac094801904be012c378409580d610c4b0b80150252042c2f78e07012a09ec1ab966282175ef42a1406b80d6585c30f8ac1028a013c02589730a8101ae30f848b062e01ac086810b2f6a2d42085c48b0215043630f8ac1021901ae30f8ac100d6043602881450f560ecc027406bac2e122c18b806b171a1e4cb7e8b1f0cd61a34464883b028a2d4c4be8a1a80d7585cb7e848b028a0c5c574863d0d7e01aa085c5ab1705040e1c5836c81fb00cc14440d1804209f205dc01910bd009e013821c814316440fa409783ce040a03dc1730e2d01be0508b0080d300640d1404985920b847bf401d8222007416383d8808b05140c9402d8ae6003c0da4013828a5bda008c5e90bca495a007c04d00c6012405d806f01a2025c9a3802d0026003c03482270482008c218886f00220d1452782f3154e1334abc8349061a0fb4495869e802302ec024801300de09dc0348023086221bc1208227012e04a4026806301a25ebc0228011001e01ec48186df29860d249b1830d1256338a034c06f0252012405d827701a20044007834b0c3e0d1c0ee83cd1206049c3db806902e903460378063009a04aa05dc0fd00dd025e037804d0286059c0248277007e1cdc3a181270d8e025a037c0d1008a221c12380490176004c0088371057221bc109806e81a3011444382470c0e018c00380ae817717b402280232fa502be4b580a11292415203bc46703521192031c0bb0092011403194ad01360d2a037c5d30965018e05d8077067e187c05d8077067e0eec068806f008a0134024802d002600443418555024e02bc13b8273295e0b3434997f5096e240c13c810d00c62adc348810a821b334c1e587a9060e0a1c1a785330aae06c2085c2a12e9102be05780ba81fb01340a140d1809a02ec0378143008a012405d807700de0134008800f04ee09cc23383f72f5e0684068833f079a240c3db861e81a309cc13b80d106e2094407e8b9304822a9a07ec981172503461fb8467074a0994480873d0e920a9205dc887008a091c05d80cb8c0e042a05dc04500ee091c109860700de01340248011000e04a425992d3293a014c2a080b181425d22057c04d028601ba03bc0af00ee0d12057c88700de01140268049001e091c303822501d20b049688a2b021602bc5d78258815f01bc0248273024e0114b6f80db01d2013427e84eb11c6119403cc4992c4501be443802300f201bc00c8045009203a4245885f295a048406b810f001e043404d82470c0e0894057815316a605b401b8ee709d605bc24c81c0815f006442f832d070a5c44053409b8482) (q (ReplayFast.packedGroup 6 0xde0258037010645a4174904e806f335c04f815922f900c60258067002e39fc7d98f191f823edc0418cd7081a00841468fb4805b003c7de800f00ce0044314804b002a15a424591671e8e45dc8ac80832fc2178c66b802986ba01b401440279ce63b34b7a8ec6801f00540938509001a003c09193b9004e15cc620802d0056012c008938f002e001424c8031006e0234027810f062900c62018067002e02c200ac0110096019c23280150096003400880170062536c0b0811e80630044002800d0056012c01180db04e602fc1d287d700f10056025800d0022019c3ee8272802302e40064005801a00140118042800b005c006803100560cac18b871d002a0044002803f0096019c2c897bd00724df428a83951df50056018802b14550016018802b1456012c00282b7002a00c401f8127062e00340158067002e0cac14f80110622011c01d92e8808f150c2a44005806200fc0938317001a00ac0258067002e0e541958a2b053e1c74008800526fa3bec1004005806200ac0068a2b062e0cac09280170e3a004414f8395007e049c03380470dce1bb429e819b0d720014a6f404787720c440a6805a80631264018403baade034403e40318046187c01d800d002e013ca7a80310056012c033848b004602e452984650242049c08485690082236c14d805f2eb60c6c01b403b801a005c02780230076588c38580b9086e014cb6f856309625c04be3403b8096011c9f9803a808f10dcb43403b801a02e44754031801a00ac0258067002e008c01f80310076126405c85912f7a294c0299687072a24e419480390082355465c820b09621484b1188df05e24fcc0bd95108073005c00680b9295a012c2c8937d00ce12642b9800f0246046405040318056005c1184011827a01fa006c00d007e00e401880110916011c2b480e327cd011e006803900620044025848b008e50dc1bb80210eb5011e0068039006200440258067002e122c011943706ee1d6c06a974e8073008c01c80448077049c0208029015100e6008802b091626fc01c89f100dd00c60158b4f00220034015848b004600c45228499147a19a401f89f12db100e601f800c806300c40158046806312640f5848b002200ac01c803101bd00e60f5848b002200ac1998bd1006319a4b6c4011804601640158019014e1e7c006803f177e02ec0f5848b2e5e229441d8011070a0cb40c14011804601640158019014e1e7c05d848b2e5e2264436889d0fa6003401f8499162a01a444382270e36019c00b8b1313f611bc1fa82810c4e054c0a8807107b6001cb91400d8056003400c8030801b00ac008800d143a0e1c045400d801a0cb4008c02b169e283401d8b54801b1264006802b09160044411863d00720e1c5a7400d802e0194b6f802b00ce003402b4011891600ac0408023008a005c03294ad00d60ea410380f301922ef457488230c7a046c335803900222d3c0d986f480d701ac8a540658056026405b83a9010d00369d681ef001900ae011861f03e6012c0338017000e5bdc0c980950ee2170c2e282470bde01942a184992e86026c297802b01ca4b4404980c517c212cc097402badee1dbc0c98067002e02e404c8451087602dc6528e7b0055026e00b80072dee1dc438e81f30546024c06c80b301561d841df4093800e52b4b6f8311019d019604d8017000e02542f782472dee1dc40f9806709325d0c032831b08a213c4a5696df0a6a033c4c4831080cb005c0038095048e1c7404d85ef0b8a170424196f70ee607cc03280d9013202cc055810702161f6cbd1801c80cb005c0038095048e126438e80f3013617bc2e196f70ee207cc0258067295a5b7c072846500ca033c0628433062222fc84f89890126588204dc017000e02542f782472dee1dc403384992e86026c28685150a820264066409b802e001c04a824709325d0c38e80f30bde5bdc3b881f300ce1144a5696df019e14dcbbd806506222e3c28980632c41001e003804e812b005c01181452f8d024e0318b8e8117122c05d89d680db19a407b4067910e00cc017404d800e0b9a015c2b50056406a008c023008a208c049806c80070044001804d292e019c28080c080cf525c033407d802a242c06d40338be20402008c003006600440698c3b033a244c01a4011901e01340788007215200445d49621187605dcbcb8f6e8067000c1138a3513460372001c0170005007e849931d0789000e9c5807d007a221c847804b243a179412091b304863bb404d87ed25be007c8888c710fe21f2c3f492a7254a00cc6e680d3016e56fc06b808b088a4854adc80ef2bbe4d24061815d030a285c0a480028117486c391808b243d012e065807c803f027401180950bda590c00f804a812b02744a2845d013a25142308095033e4ee490c4095910e01f48478241012a46ca04ec88700fa09048d98213063d026e07e82df0bca487c075921c812b0b747fd408b8042486203ec887005f005c01780b480ef124c01e4031804600c2037cc3706662d3c5bf88c3186d018601193f480974d4c22f400b801630ec0574043800e02441e983b501d617bc00486070252201401080372fa6315402186bd145500be0038246805703d478540298236449a003cac1000e0054011861f028a026c1a28813295900860108023002e0272010c02301e2008404a947c8043) (ReplayFast.packedGroup 5 0x5c05c80e90003000430187810ee20014006802b0096019c00b83b30462221c00485410dda149c12380112dbe036c06781ef111a031c1128573193d002600b802b00021e040028771076608c4004805300021dc400b802b0f0200141d98231110e002403a8067145603840584009802e00ac0008781000a1dc41d982310dda0122000c0bf000200542c6800d000a00741a7800f116a04749a08008803b001401580230f55003e00080150022003402581a104ed000600a8437005200140138023005600c4007801d000200b452b87972a22018400a8569029500c6014802b000a003c00e8001004e004424c80150ad2005ca56848b004600b40189743153e39dc18b8247065500c603380172ef65c2a016c03b001900a601589f1091600542b48005004600c441985b111364c8444c886d113a1f4c013800f003a00b42c2802900021264006803717d62aec5e994312dc601cc1bb8209160605ac5ce8955285a2f8c1fa86f6806f0054007801d00ce0044025803100560014016858513e2122c2b48023106616c444c888b099a00dc01c8ab3093e1394380854d02ca3c7c80e8fff010a335a01cc02b13e2122c00a8569000a008c01888330b622264436800f003a00040088499002e52b40068037155a00e4549803b817e509201cc955285a3cdc5584037802a003c013801d005200c401589f1091615a40028023106616c444d9321005a16140818fa717d100c600a802d0b0a00ac00283fe805b0054007801d00560014000859900f600b45ec8bf10d86044435584ba805b00ac4f8848b002a15a40028023106616c444d9321113221b40078027003a00a424c802d00be10545578bcb134e26945ef942d06a2061c08982ef07f2056c038960f25e900b600a800f004e0074014802b0ad200142cc800100f6127c24c802b13e2122c0028023106616c444e88850fa604547cd8abb00e600b2000c3a5037a0002016c0050056019c00b811709c62c0c5da86bb009e010413180a4805300ac4f88569000a122c011946d149227ac5228a4300021e4c2d88097074a227452088850b0a50ac0478a3e803b009c00e8011001a0014015804b111a039a00ec02b000a00440078029074a00140118091001a012c00b800704e60d6c00e40298022036c0064027801e005400880050096019c314802d0062009c8a98f4322ba020c31395e90f864a9c21185450b3213ec8af82e92095009e24580150ad20044007802d0062019c314804b002e00dc7398ecd258e3b1c01380292fc100de008800f005a103401880670c52008401c8f4522ca138401b4039804200c40338629051a00dc7a582e91e45))) (q (ReplayFast.packedGroup 3 0x2c24d401188223afa007d1bb003644ea006c0010006008c4df80772de1001e000803d0007000c0028018800700040698001004602e44438051008a003405d8017000e003ca1a8b15091e0044aaa8bc107d6000a008c0b90046011400680510002003ca1a8b15091e005c4438007004200d40ec8c3b12e9003e443802f004602e4022800d0002005c0538493110e001c05d80512e8656cc10c949d01121bb4008800f178100460318024801f008405c800d0046000400b80a7008a124c443800703b1003600b800103e6424c0a280b9110e1c7407680130ee2064c0a780b3016e246c1d380d10789002600080d2800b) (q (ReplayFast.packedGroup 1 0xbc00f805d0ee2265c06883a68007003400140098006120c0064003802e221c12380330006002400580eb000a001c011800f000e000c00b80108017) (ReplayFast.packedGroup 0 0x4d0012221c0028007002e000400181f303265bdc074871d00aa)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39227 : (runProg 6 (evenMask 217) (s39227,get4 s39227 0) p39227).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1.H2 := by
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
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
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
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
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
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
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
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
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
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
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
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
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
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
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
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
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
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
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
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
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
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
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
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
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
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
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
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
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
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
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
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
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
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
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
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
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
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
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
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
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
  have Z2647 := (m.sepC 51 (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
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
  have Z2718 := (m.upC 52 0 [48, 60, 20] (by decide))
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
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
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
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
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
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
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
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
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
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3192 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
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
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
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
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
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
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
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
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4271 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4305 := (m.poolC true [21, 59] [16] 0 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4307 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4525 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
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
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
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
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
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
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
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
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5935 := (m.poolC false [43] [30, 46] 1 0 (by decide))
  have Z5951 := (m.poolC false [57] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5967 := (m.poolC false [3, 18] [46] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5983 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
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
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6179 := (m.poolC false [17, 23] [46] 0 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6189 := (m.poolC false [17, 29] [30] 0 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6191 := (m.poolC false [17, 29] [46] 0 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6267 := (m.poolC false [18, 39] [46] 0 0 (by decide))
  have Z6271 := (m.poolC false [18, 40] [46] 0 0 (by decide))
  have Z6275 := (m.poolC false [18, 43] [46] 0 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6331 := (m.poolC false [20, 43] [46] 0 0 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6335 := (m.poolC false [20, 45] [46] 0 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6355 := (m.poolC false [23, 27] [46] 0 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6371 := (m.poolC false [23, 36] [46] 0 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6379 := (m.poolC false [23, 40] [46] 0 0 (by decide))
  have Z6382 := (m.poolC false [23, 43] [30] 1 0 (by decide))
  have Z6384 := (m.poolC false [23, 43] [46] 0 1 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6415 := (m.poolC false [24, 34] [46] 0 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6431 := (m.poolC false [24, 43] [46] 0 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6435 := (m.poolC false [24, 45] [46] 0 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6447 := (m.poolC false [24, 57] [46] 0 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6463 := (m.poolC false [27, 36] [46] 0 0 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6491 := (m.poolC false [27, 57] [46] 0 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6541 := (m.poolC false [33, 39] [30] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 43] [30] 1 0 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6634 := (m.poolC false [39, 43] [30] 1 0 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6645 := (m.poolC false [39, 53] [30] 0 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 24, 43] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 24, 45] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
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
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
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
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [23, 24, 43] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [23, 40, 43] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [24, 34, 43] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [27, 34, 40] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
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
  have Z7771 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 40, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  intro h22 h26 h36 h44 h72 h76 h82 h88 h90 h100 h102 h112 h116 h124
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u15 := Z724
  have u79 := Z725
  have u38 := (R u102 Z1924 102)
  have u49 := Z2507
  have u113 := Z2508
  have u52 := (R u116 Z2647 116)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s39227 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3514,Z7133,(R u1 Z4 1)⟩,⟨(R u26 Z878 26),(R (R Z4933 u76 76) u112 112),(R Z7725 u44 44),(R u26 Z878 26)⟩,⟨(R Z1812 u100 100),(R Z5828 u112 112),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u116 (R u113 Z2621 113) 116),Z6588,(R u116 (R u113 Z2621 113) 116),(R u116 (R u113 Z2621 113) 116)⟩⟩,⟨⟨(R u1 Z200 1),Z3703,(R Z7240 u82 82),(R u1 Z200 1)⟩,⟨Z1142,(R Z5077 u22 22),Z1142,Z1142⟩,⟨Z2024,Z6063,Z2024,Z2024⟩,⟨Z2855,Z6735,Z2855,Z2855⟩⟩,⟨⟨(R u65 Z446 65),(R Z4076 u76 76),Z7424,(R u65 Z446 65)⟩,⟨Z1370,(R Z5266 u124 124),Z1370,Z1370⟩,⟨Z2177,(R Z6199 u82 82),Z2177,Z2177⟩,⟨(R u63 Z3127 63),(R Z6864 u44 44),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z692,(R Z4354 u112 112),Z7568,Z692⟩,⟨(R u26 Z1507 26),(R Z5411 u22 22),(R u26 Z1507 26),(R u26 Z1507 26)⟩,⟨(R Z2370 u38 38),Z6415,(R Z2370 u38 38),(R Z2370 u38 38)⟩,⟨(R u127 Z3257 127),(R Z7041 u82 82),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3578,Z7168,(R u65 Z28 65)⟩,⟨Z966,(R Z4955 u76 76),(R Z7754 u44 44),Z966⟩,⟨(R Z1894 u38 38),(R Z5853 u112 112),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R (R u116 (R Z2699 u100 100) 116) u124 124),Z6628,(R (R u116 (R Z2699 u100 100) 116) u124 124),(R (R u116 (R Z2699 u100 100) 116) u124 124)⟩⟩,⟨⟨(R (R (R Z271 u8 8) u22 22) u38 38),Z3762,(R Z7264 u82 82),(R (R (R Z271 u8 8) u22 22) u38 38)⟩,⟨(R Z1204 u22 22),Z5116,(R Z1204 u22 22),(R Z1204 u22 22)⟩,⟨Z2084,Z6106,Z2084,Z2084⟩,⟨(R u49 Z2920 49),(R (R Z6759 u44 44) u82 82),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨Z503,Z4132,Z7466,Z503⟩,⟨Z1399,(R Z5326 u22 22),Z1399,Z1399⟩,⟨Z2217,(R Z6231 u82 82),Z2217,Z2217⟩,⟨Z3192,Z6900,Z3192,Z3192⟩⟩,⟨⟨Z716,Z4510,(R Z7626 u44 44),Z716⟩,⟨(R Z1547 u90 90),(R Z5490 u112 112),(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6455,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u63 Z3273 63),Z7069,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3633,(R (R Z7197 u44 44) u82 82),(R u1 Z45 1)⟩,⟨(R u116 Z1005 116),(R Z5007 u76 76),Z7792,(R u116 Z1005 116)⟩,⟨(R u102 Z1957 102),Z5954,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨Z2753,Z6659,Z2753,Z2753⟩⟩,⟨⟨Z300,Z3828,(R Z7292 u82 82),Z300⟩,⟨Z1287,Z5169,Z1287,Z1287⟩,⟨Z2125,Z6136,Z2125,Z2125⟩,⟨(R u26 Z2981 26),(R Z6795 u88 88),(R u26 Z2981 26),(R u26 Z2981 26)⟩⟩,⟨⟨(R u79 Z557 79),(R Z4264 u22 22),(R (R Z7507 u44 44) u88 88),(R u79 Z557 79)⟩,⟨(R (R Z1441 u76 76) u90 90),(R Z5360 u22 22),(R (R Z1441 u76 76) u90 90),(R (R Z1441 u76 76) u90 90)⟩,⟨(R (R (R (R Z2293 u76 76) u100 100) u112 112) u124 124),Z6300,(R (R (R (R Z2293 u76 76) u100 100) u112 112) u124 124),(R (R (R (R Z2293 u76 76) u100 100) u112 112) u124 124)⟩,⟨Z3215,(R Z6948 u88 88),Z3215,Z3215⟩⟩,⟨⟨(R u15 Z741 15),Z4656,Z7654,(R u15 Z741 15)⟩,⟨Z1623,Z5651,Z1623,Z1623⟩,⟨(R u113 Z2525 113),Z6532,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3357,(R Z7093 u88 88),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3661,(R Z7221 u82 82),(R u65 Z126 65)⟩,⟨Z1072,(R Z5048 u76 76),(R Z7848 u44 44),Z1072⟩,⟨(R u102 Z1973 102),(R Z6012 u44 44),(R u102 Z1973 102),(R u102 Z1973 102)⟩,⟨(R u102 Z2798 102),Z6695,(R u102 Z2798 102),(R u102 Z2798 102)⟩⟩,⟨⟨(R u72 Z394 72),Z3875,Z7353,(R u72 Z394 72)⟩,⟨(R u26 Z1304 26),(R Z5195 u22 22),(R u26 Z1304 26),(R u26 Z1304 26)⟩,⟨Z2156,Z6168,Z2156,Z2156⟩,⟨(R u63 Z3036 63),Z6832,(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u15 Z634 15),(R Z4304 u22 22),(R Z7532 u88 88),(R u15 Z634 15)⟩,⟨Z1481,(R (R Z5395 u22 22) u124 124),Z1481,Z1481⟩,⟨Z2343,(R Z6362 u88 88),Z2343,Z2343⟩,⟨(R u63 Z3233 63),Z6981,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨Z758,Z4728,(R Z7678 u44 44),Z758⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5739 u112 112),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2546 49),Z6556,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3458,(R Z7113 u44 44),Z3458,Z3458⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3524,Z7141,(R u1 Z12 1)⟩,⟨Z936,(R (R Z4939 u22 22) u76 76),Z7733,Z936⟩,⟨Z1817,(R (R Z5833 u112 112) u124 124),Z1817,Z1817⟩,⟨(R u113 Z2632 113),Z6599,(R u113 Z2632 113),(R u113 Z2632 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3719,(R Z7246 u82 82),(R u65 Z221 65)⟩,⟨Z1168,(R Z5083 u22 22),Z1168,Z1168⟩,⟨Z2029,Z6075,Z2029,Z2029⟩,⟨(R Z2880 u52 52),Z6740,(R Z2880 u52 52),(R Z2880 u52 52)⟩⟩,⟨⟨(R u65 Z452 65),(R Z4096 u76 76),(R Z7439 u44 44),(R u65 Z452 65)⟩,⟨Z1381,(R Z5294 u112 112),Z1381,Z1381⟩,⟨Z2181,(R Z6207 u82 82),Z2181,Z2181⟩,⟨(R u127 Z3152 127),Z6870,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z697,(R Z4362 u124 124),Z7577,Z697⟩,⟨Z1516,(R (R Z5415 u22 22) u124 124),Z1516,Z1516⟩,⟨Z2381,Z6426,Z2381,Z2381⟩,⟨(R u127 Z3261 127),(R Z7045 u82 82),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3593,(R Z7176 u82 82),(R u65 Z32 65)⟩,⟨Z971,(R (R Z4964 u76 76) u124 124),(R Z7761 u44 44),Z971⟩,⟨(R u102 Z1900 102),(R Z5863 u112 112),(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R u49 Z2707 49),(R Z6635 u44 44),(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R u72 Z276 72),Z3769,(R (R Z7273 u44 44) u82 82),(R u72 Z276 72)⟩,⟨Z1235,(R Z5136 u124 124),Z1235,Z1235⟩,⟨Z2105,(R Z6114 u88 88),Z2105,Z2105⟩,⟨(R u113 Z2943 113),Z6772,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R (R Z509 u76 76) u90 90),Z4148,Z7473,(R (R Z509 u76 76) u90 90)⟩,⟨Z1404,(R Z5345 u22 22),Z1404,Z1404⟩,⟨Z2224,Z6246,Z2224,Z2224⟩,⟨Z3197,(R Z6906 u82 82),Z3197,Z3197⟩⟩,⟨⟨Z720,Z4528,Z7633,Z720⟩,⟨(R Z1552 u90 90),(R (R Z5504 u112 112) u124 124),(R Z1552 u90 90),(R Z1552 u90 90)⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6472,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3299 127),(R Z7077 u44 44),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3641,(R (R Z7204 u82 82) u88 88),(R u65 Z66 65)⟩,⟨Z1023,(R Z5011 u76 76),(R Z7808 u44 44),Z1023⟩,⟨(R u102 Z1961 102),(R Z5963 u82 82),(R u102 Z1961 102),(R u102 Z1961 102)⟩,⟨(R (R Z2778 u22 22) u38 38),Z6670,(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩⟩,⟨⟨(R u79 (R u72 Z334 72) 79),Z3832,(R Z7309 u88 88),(R u79 (R u72 Z334 72) 79)⟩,⟨(R u26 Z1292 26),Z5177,(R u26 Z1292 26),(R u26 Z1292 26)⟩,⟨Z2134,Z6146,Z2134,Z2134⟩,⟨(R Z3012 u124 124),(R Z6799 u88 88),(R Z3012 u124 124),(R Z3012 u124 124)⟩⟩,⟨⟨Z582,(R Z4271 u22 22),(R Z7515 u88 88),Z582⟩,⟨(R (R Z1445 u76 76) u124 124),(R Z5366 u22 22),(R (R Z1445 u76 76) u124 124),(R (R Z1445 u76 76) u124 124)⟩,⟨Z2313,Z6318,Z2313,Z2313⟩,⟨Z3219,(R Z6955 u88 88),Z3219,Z3219⟩⟩,⟨⟨(R u79 Z745 79),Z4672,Z7659,(R u79 Z745 79)⟩,⟨Z1631,(R Z5689 u112 112),Z1631,Z1631⟩,⟨(R u113 Z2529 113),Z6538,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3376,Z7097,Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3668,(R Z7226 u82 82),(R u65 Z130 65)⟩,⟨Z1111,(R (R (R Z5052 u76 76) u112 112) u124 124),Z1111,Z1111⟩,⟨Z1977,Z6026,Z1977,Z1977⟩,⟨(R u63 Z2814 63),Z6700,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R (R u72 Z402 72) u88 88),Z3880,Z7358,(R (R u72 Z402 72) u88 88)⟩,⟨(R u26 Z1308 26),(R Z5201 u22 22),(R u26 Z1308 26),(R u26 Z1308 26)⟩,⟨Z2165,(R (R Z6178 u82 82) u88 88),Z2165,Z2165⟩,⟨(R u127 Z3061 127),Z6838,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u79 Z648 79),(R (R Z4308 u22 22) u124 124),(R Z7545 u88 88),(R u79 Z648 79)⟩,⟨Z1492,(R (R Z5399 u22 22) u112 112),Z1492,Z1492⟩,⟨Z2348,(R Z6379 u88 88),Z2348,Z2348⟩,⟨(R u63 Z3241 63),(R Z6996 u44 44),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u15 Z764 15),(R Z4908 u76 76),Z7684,(R u15 Z764 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5745 u124 124),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2550 49),Z6567,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3488,Z7118,Z3488,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3545,(R Z7153 u44 44),(R u65 Z20 65)⟩,⟨Z941,(R (R Z4945 u22 22) u76 76),Z7739,Z941⟩,⟨(R u36 Z1831 36),(R Z5839 u112 112),(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨(R u113 Z2636 113),Z6608,(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3742,(R (R Z7252 u44 44) u82 82),(R u65 Z232 65)⟩,⟨(R Z1177 u88 88),(R Z5087 u22 22),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2038,(R Z6084 u44 44),Z2038,Z2038⟩,⟨Z2888,Z6747,Z2888,Z2888⟩⟩,⟨⟨Z463,(R (R Z4108 u76 76) u112 112),Z7446,Z463⟩,⟨Z1390,(R Z5315 u22 22),Z1390,Z1390⟩,⟨Z2185,(R (R Z6215 u44 44) u82 82),Z2185,Z2185⟩,⟨(R u127 Z3163 127),Z6879,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z705,Z4452,(R Z7592 u44 44),Z705⟩,⟨Z1530,Z5432,Z1530,Z1530⟩,⟨(R u102 Z2391 102),Z6434,(R u102 Z2391 102),(R u102 Z2391 102)⟩,⟨(R u63 Z3265 63),(R Z7049 u82 82),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3614,(R (R Z7183 u44 44) u82 82),(R u1 Z37 1)⟩,⟨Z978,(R Z4988 u76 76),(R Z7771 u44 44),Z978⟩,⟨Z1911,(R Z5868 u124 124),Z1911,Z1911⟩,⟨(R u113 Z2731 113),Z6645,(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨(R u72 Z285 72),Z3787,(R Z7279 u82 82),(R u72 Z285 72)⟩,⟨Z1273,Z5142,Z1273,Z1273⟩,⟨Z2110,Z6122,Z2110,Z2110⟩,⟨(R u113 Z2953 113),Z6778,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u15 Z513 15),(R Z4184 u124 124),(R Z7491 u88 88),(R u15 Z513 15)⟩,⟨(R u26 Z1408 26),(R Z5349 u22 22),(R u26 Z1408 26),(R u26 Z1408 26)⟩,⟨Z2237,Z6271,Z2237,Z2237⟩,⟨Z3201,(R Z6913 u82 82),Z3201,Z3201⟩⟩,⟨⟨(R u15 Z726 15),Z4544,Z7642,(R u15 Z726 15)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5605,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2478,Z6491,Z2478,Z2478⟩,⟨Z3319,(R Z7084 u88 88),Z3319,Z3319⟩⟩⟩,⟨⟨⟨Z88,Z3647,(R (R Z7208 u82 82) u88 88),Z88⟩,⟨Z1051,(R (R Z5034 u76 76) u124 124),(R Z7823 u44 44),Z1051⟩,⟨(R u102 Z1965 102),Z5990,(R u102 Z1965 102),(R u102 Z1965 102)⟩,⟨(R u102 Z2787 102),(R Z6675 u44 44),(R u102 Z2787 102),(R u102 Z2787 102)⟩⟩,⟨⟨(R u79 Z343 79),Z3860,Z7321,(R u79 Z343 79)⟩,⟨(R u26 Z1296 26),Z5186,(R u26 Z1296 26),(R u26 Z1296 26)⟩,⟨Z2142,(R Z6151 u44 44),Z2142,Z2142⟩,⟨(R Z3016 u90 90),(R Z6813 u44 44),(R Z3016 u90 90),(R Z3016 u90 90)⟩⟩,⟨⟨(R Z589 u44 44),(R Z4288 u22 22),(R Z7522 u88 88),(R Z589 u44 44)⟩,⟨Z1465,(R Z5370 u22 22),Z1465,Z1465⟩,⟨Z2326,(R Z6332 u44 44),Z2326,Z2326⟩,⟨Z3223,Z6970,Z3223,Z3223⟩⟩,⟨⟨(R u79 Z749 79),(R Z4694 u112 112),(R Z7668 u44 44),(R u79 Z749 79)⟩,⟨(R Z1653 u88 88),(R Z5730 u124 124),(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨(R u113 Z2533 113),Z6543,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3433,(R Z7102 u44 44),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u36 Z156 36),Z3684,(R Z7230 u82 82),(R u36 Z156 36)⟩,⟨(R (R Z1124 u82 82) u88 88),(R (R Z5056 u76 76) u124 124),(R (R Z1124 u82 82) u88 88),(R (R Z1124 u82 82) u88 88)⟩,⟨Z2002,(R Z6034 u82 82),Z2002,Z2002⟩,⟨(R u127 Z2837 127),(R Z6714 u82 82),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨Z406,Z3885,(R Z7378 u44 44),Z406⟩,⟨(R u26 Z1314 26),(R (R Z5206 u22 22) u124 124),(R u26 Z1314 26),(R u26 Z1314 26)⟩,⟨Z2169,(R Z6186 u82 82),Z2169,Z2169⟩,⟨Z3075,Z6844,Z3075,Z3075⟩⟩,⟨⟨(R u79 Z659 79),Z4320,(R (R Z7552 u44 44) u88 88),(R u79 Z659 79)⟩,⟨Z1496,(R Z5403 u22 22),Z1496,Z1496⟩,⟨Z2354,(R Z6398 u88 88),Z2354,Z2354⟩,⟨(R u127 Z3249 127),(R Z7022 u44 44),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u79 Z787 79),(R (R Z4917 u76 76) u112 112),Z7696,(R u79 Z787 79)⟩,⟨(R u102 Z1756 102),(R Z5749 u112 112),(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨(R u116 (R u113 Z2570 113) 116),Z6575,(R u116 (R u113 Z2570 113) 116),(R u116 (R u113 Z2570 113) 116)⟩,⟨Z3495,Z7122,Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3564,Z7162,(R u65 Z24 65)⟩,⟨Z951,(R (R Z4949 u22 22) u76 76),(R Z7749 u44 44),Z951⟩,⟨(R (R (R u36 Z1844 36) u44 44) u52 52),Z5846,(R (R (R u36 Z1844 36) u44 44) u52 52),(R (R (R u36 Z1844 36) u44 44) u52 52)⟩,⟨(R (R u116 Z2695 116) u124 124),Z6615,(R (R u116 Z2695 116) u124 124),(R (R u116 Z2695 116) u124 124)⟩⟩,⟨⟨Z244,Z3758,(R Z7259 u82 82),Z244⟩,⟨Z1189,(R Z5098 u112 112),Z1189,Z1189⟩,⟨(R u102 (R u72 Z2060 72) 102),Z6099,(R u102 (R u72 Z2060 72) 102),(R u102 (R u72 Z2060 72) 102)⟩,⟨(R u116 Z2902 116),(R Z6753 u82 82),(R u116 Z2902 116),(R u116 Z2902 116)⟩⟩,⟨⟨Z472,(R Z4120 u76 76),Z7454,Z472⟩,⟨(R u26 Z1395 26),(R Z5321 u22 22),(R u26 Z1395 26),(R u26 Z1395 26)⟩,⟨Z2189,(R Z6220 u82 82),Z2189,Z2189⟩,⟨Z3175,(R Z6887 u88 88),Z3175,Z3175⟩⟩,⟨⟨Z710,Z4470,Z7611,Z710⟩,⟨Z1540,Z5457,Z1540,Z1540⟩,⟨(R Z2397 u112 112),Z6446,(R Z2397 u112 112),(R Z2397 u112 112)⟩,⟨(R u63 Z3269 63),Z7057,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3618,(R Z7190 u82 82),(R u1 Z41 1)⟩,⟨Z987,(R (R Z4998 u76 76) u112 112),Z7786,Z987⟩,⟨(R u102 Z1953 102),(R Z5872 u124 124),(R u102 Z1953 102),(R u102 Z1953 102)⟩,⟨(R u113 Z2739 113),(R Z6654 u44 44),(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u102 (R u72 Z289 72) 102),Z3816,(R (R Z7285 u44 44) u82 82),(R u102 (R u72 Z289 72) 102)⟩,⟨(R Z1282 u90 90),(R Z5146 u124 124),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2116,Z6130,Z2116,Z2116⟩,⟨Z2961,(R Z6788 u44 44),Z2961,Z2961⟩⟩,⟨⟨(R u79 Z550 79),Z4232,(R Z7501 u88 88),(R u79 Z550 79)⟩,⟨Z1412,(R Z5356 u22 22),Z1412,Z1412⟩,⟨(R (R (R Z2289 u100 100) u112 112) u124 124),Z6287,(R (R (R Z2289 u100 100) u112 112) u124 124),(R (R (R Z2289 u100 100) u112 112) u124 124)⟩,⟨Z3211,(R Z6927 u44 44),Z3211,Z3211⟩⟩,⟨⟨(R u15 Z731 15),Z4552,Z7648,(R u15 Z731 15)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5634 u112 112),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2511 49),(R Z6514 u44 44),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3324,(R Z7088 u88 88),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3654,(R Z7216 u82 82),(R u65 Z115 65)⟩,⟨Z1059,(R (R Z5040 u76 76) u124 124),(R Z7833 u44 44),Z1059⟩,⟨(R u102 Z1969 102),Z6003,(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R u102 Z2793 102),(R Z6684 u44 44),(R u102 Z2793 102),(R u102 Z2793 102)⟩⟩,⟨⟨(R u72 Z383 72),Z3866,Z7339,(R u72 Z383 72)⟩,⟨(R u26 Z1300 26),(R Z5190 u124 124),(R u26 Z1300 26),(R u26 Z1300 26)⟩,⟨Z2146,Z6163,Z2146,Z2146⟩,⟨(R u63 Z3023 63),(R Z6824 u44 44),(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R u15 Z619 15),(R Z4296 u22 22),(R (R Z7526 u44 44) u88 88),(R u15 Z619 15)⟩,⟨Z1471,(R Z5391 u22 22),Z1471,Z1471⟩,⟨Z2338,Z6348,Z2338,Z2338⟩,⟨Z3227,Z6975,Z3227,Z3227⟩⟩,⟨⟨(R u79 Z753 79),(R (R Z4716 u112 112) u124 124),(R Z7673 u44 44),(R u79 Z753 79)⟩,⟨(R Z1657 u88 88),(R Z5734 u112 112),(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R u113 Z2537 113),(R Z6551 u44 44),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3451,Z7109,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u72 Z179 72),Z3694,(R Z7234 u82 82),(R u72 Z179 72)⟩,⟨Z1129,Z5070,Z1129,Z1129⟩,⟨Z2010,Z6050,Z2010,Z2010⟩,⟨(R u127 Z2847 127),(R Z6726 u44 44),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4060 u22 22) u76 76),(R Z7404 u88 88),(R u65 Z434 65)⟩,⟨Z1363,Z5236,Z1363,Z1363⟩,⟨Z2173,(R Z6192 u82 82),Z2173,Z2173⟩,⟨(R (R Z3095 u44 44) u52 52),(R Z6851 u44 44),(R (R Z3095 u44 44) u52 52),(R (R Z3095 u44 44) u52 52)⟩⟩,⟨⟨Z688,Z4338,(R (R Z7560 u44 44) u88 88),Z688⟩,⟨(R u26 Z1501 26),(R Z5407 u22 22),(R u26 Z1501 26),(R u26 Z1501 26)⟩,⟨Z2361,Z6408,Z2361,Z2361⟩,⟨(R u127 Z3253 127),(R Z7037 u82 82),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R (R Z4921 u22 22) u76 76),(R Z7713 u44 44),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u36 Z1772 36),(R Z5819 u112 112),(R u36 Z1772 36),(R u36 Z1772 36)⟩,⟨Z2594,(R Z6582 u44 44),Z2594,Z2594⟩,⟨Z3501,Z7127,Z3501,Z3501⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3517,Z7136,(R u1 Z5 1)⟩,⟨(R Z887 u22 22),(R Z4934 u76 76),(R Z7726 u44 44),(R Z887 u22 22)⟩,⟨(R Z1813 u100 100),Z5829,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u116 (R u113 Z2622 113) 116),Z6595,(R u116 (R u113 Z2622 113) 116),(R u116 (R u113 Z2622 113) 116)⟩⟩,⟨⟨(R u1 Z201 1),Z3708,(R Z7241 u82 82),(R u1 Z201 1)⟩,⟨Z1154,(R Z5080 u22 22),Z1154,Z1154⟩,⟨Z2025,Z6067,Z2025,Z2025⟩,⟨Z2859,Z6736,Z2859,Z2859⟩⟩,⟨⟨(R u65 Z447 65),(R Z4080 u76 76),Z7426,(R u65 Z447 65)⟩,⟨Z1371,Z5267,Z1371,Z1371⟩,⟨Z2178,(R Z6200 u82 82),Z2178,Z2178⟩,⟨(R u63 Z3128 63),Z6867,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z694,(R Z4356 u112 112),Z7569,Z694⟩,⟨Z1510,(R (R Z5412 u22 22) u112 112),Z1510,Z1510⟩,⟨(R Z2372 u38 38),Z6416,(R Z2372 u38 38),(R Z2372 u38 38)⟩,⟨(R u127 Z3258 127),(R Z7042 u82 82),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3579,Z7169,(R u65 Z29 65)⟩,⟨Z967,(R Z4959 u76 76),Z7755,Z967⟩,⟨(R Z1896 u38 38),Z5856,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨Z2700,Z6631,Z2700,Z2700⟩⟩,⟨⟨(R (R Z272 u22 22) u38 38),Z3763,(R Z7266 u82 82),(R (R Z272 u22 22) u38 38)⟩,⟨(R (R Z1205 u8 8) u22 22),Z5124,(R (R Z1205 u8 8) u22 22),(R (R Z1205 u8 8) u22 22)⟩,⟨Z2099,Z6107,Z2099,Z2099⟩,⟨(R u49 Z2921 49),(R Z6762 u82 82),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R (R Z506 u76 76) u90 90),Z4140,Z7467,(R (R Z506 u76 76) u90 90)⟩,⟨Z1400,(R Z5340 u22 22),Z1400,Z1400⟩,⟨Z2218,(R Z6232 u82 82),Z2218,Z2218⟩,⟨Z3194,(R (R Z6903 u82 82) u88 88),Z3194,Z3194⟩⟩,⟨⟨Z717,Z4524,Z7628,Z717⟩,⟨(R Z1548 u90 90),Z5491,(R Z1548 u90 90),(R Z1548 u90 90)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6460,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u63 Z3274 63),Z7071,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3635,(R Z7201 u82 82),(R u65 Z62 65)⟩,⟨(R u116 Z1006 116),(R (R Z5008 u76 76) u112 112),Z7793,(R u116 Z1006 116)⟩,⟨(R u102 Z1958 102),Z5955,(R u102 Z1958 102),(R u102 Z1958 102)⟩,⟨(R Z2774 u38 38),Z6660,(R Z2774 u38 38),(R Z2774 u38 38)⟩⟩,⟨⟨(R u15 Z320 15),Z3829,Z7299,(R u15 Z320 15)⟩,⟨(R u26 Z1289 26),Z5173,(R u26 Z1289 26),(R u26 Z1289 26)⟩,⟨Z2130,Z6139,Z2130,Z2130⟩,⟨(R u26 Z2984 26),(R Z6796 u88 88),(R u26 Z2984 26),(R u26 Z2984 26)⟩⟩,⟨⟨(R Z562 u76 76),(R Z4266 u22 22),(R Z7508 u88 88),(R Z562 u76 76)⟩,⟨(R (R Z1442 u90 90) u124 124),(R (R Z5361 u22 22) u124 124),(R (R Z1442 u90 90) u124 124),(R (R Z1442 u90 90) u124 124)⟩,⟨(R (R (R (R Z2294 u76 76) u100 100) u112 112) u124 124),Z6310,(R (R (R (R Z2294 u76 76) u100 100) u112 112) u124 124),(R (R (R (R Z2294 u76 76) u100 100) u112 112) u124 124)⟩,⟨Z3216,(R Z6949 u88 88),Z3216,Z3216⟩⟩,⟨⟨(R u79 Z742 79),(R Z4658 u112 112),(R Z7655 u44 44),(R u79 Z742 79)⟩,⟨Z1628,(R Z5659 u112 112),Z1628,Z1628⟩,⟨(R u113 Z2526 113),Z6534,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3372,(R Z7094 u88 88),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3663,(R (R Z7222 u44 44) u82 82),(R u65 Z127 65)⟩,⟨Z1074,(R (R Z5049 u76 76) u124 124),Z7851,Z1074⟩,⟨(R u102 Z1974 102),Z6015,(R u102 Z1974 102),(R u102 Z1974 102)⟩,⟨(R u102 Z2799 102),Z6696,(R u102 Z2799 102),(R u102 Z2799 102)⟩⟩,⟨⟨(R u72 Z397 72),Z3876,Z7354,(R u72 Z397 72)⟩,⟨(R u26 Z1305 26),(R Z5196 u22 22),(R u26 Z1305 26),(R u26 Z1305 26)⟩,⟨(R Z2159 u44 44),(R Z6170 u82 82),(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R u63 Z3037 63),(R Z6834 u44 44),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u79 Z645 79),(R (R Z4305 u22 22) u124 124),(R (R Z7534 u44 44) u88 88),(R u79 Z645 79)⟩,⟨Z1482,(R Z5396 u22 22),Z1482,Z1482⟩,⟨Z2344,(R Z6363 u88 88),Z2344,Z2344⟩,⟨(R u63 Z3235 63),(R Z6987 u44 44),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u15 Z759 15),(R Z4732 u124 124),(R Z7680 u44 44),(R u15 Z759 15)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5742,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2547 49),Z6562,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3460,Z7114,Z3460,Z3460⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3525,Z7144,(R u1 Z15 1)⟩,⟨Z937,(R (R Z4940 u22 22) u76 76),Z7734,Z937⟩,⟨(R u36 Z1819 36),(R Z5834 u112 112),(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨(R u113 Z2633 113),Z6600,(R u113 Z2633 113),(R u113 Z2633 113)⟩⟩,⟨⟨(R u65 Z225 65),Z3733,(R Z7247 u82 82),(R u65 Z225 65)⟩,⟨Z1171,(R (R Z5084 u22 22) u112 112),Z1171,Z1171⟩,⟨Z2030,Z6079,Z2030,Z2030⟩,⟨Z2883,Z6741,Z2883,Z2883⟩⟩,⟨⟨Z455,(R Z4098 u76 76),Z7443,Z455⟩,⟨Z1382,Z5298,Z1382,Z1382⟩,⟨Z2182,(R Z6210 u82 82),Z2182,Z2182⟩,⟨(R u127 Z3153 127),(R Z6874 u44 44),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z702,(R Z4364 u124 124),Z7581,Z702⟩,⟨(R u26 Z1519 26),(R Z5416 u22 22),(R u26 Z1519 26),(R u26 Z1519 26)⟩,⟨(R u102 Z2382 102),(R Z6430 u44 44),(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨(R u127 Z3262 127),(R Z7046 u82 82),(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3595,(R Z7177 u82 82),(R u65 Z34 65)⟩,⟨Z973,(R Z4980 u76 76),(R Z7762 u44 44),Z973⟩,⟨(R u102 Z1901 102),(R (R Z5864 u112 112) u124 124),(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨(R u49 Z2718 49),(R Z6636 u44 44),(R u49 Z2718 49),(R u49 Z2718 49)⟩⟩,⟨⟨(R u102 (R u72 Z277 72) 102),Z3771,(R Z7276 u82 82),(R u102 (R u72 Z277 72) 102)⟩,⟨(R u26 Z1236 26),Z5137,(R u26 Z1236 26),(R u26 Z1236 26)⟩,⟨Z2107,Z6118,Z2107,Z2107⟩,⟨(R u113 Z2946 113),(R Z6774 u44 44),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R Z510 u90 90),Z4164,(R Z7482 u44 44),(R Z510 u90 90)⟩,⟨(R u26 Z1405 26),(R Z5346 u22 22),(R u26 Z1405 26),(R u26 Z1405 26)⟩,⟨Z2229,Z6248,Z2229,Z2229⟩,⟨Z3198,(R Z6907 u82 82),Z3198,Z3198⟩⟩,⟨⟨Z721,Z4532,Z7636,Z721⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5505 u112 112),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R Z2475 u44 44),(R Z6474 u44 44),(R Z2475 u44 44),(R Z2475 u44 44)⟩,⟨(R (R Z3316 u112 112) u124 124),Z7081,(R (R Z3316 u112 112) u124 124),(R (R Z3316 u112 112) u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3642,(R (R Z7205 u82 82) u88 88),(R u65 Z68 65)⟩,⟨(R Z1045 u22 22),(R Z5029 u76 76),(R Z7811 u44 44),(R Z1045 u22 22)⟩,⟨(R u102 Z1962 102),Z5967,(R u102 Z1962 102),(R u102 Z1962 102)⟩,⟨(R (R Z2779 u22 22) u38 38),Z6671,(R (R Z2779 u22 22) u38 38),(R (R Z2779 u22 22) u38 38)⟩⟩,⟨⟨(R u79 (R u72 Z335 72) 79),Z3854,(R Z7313 u88 88),(R u79 (R u72 Z335 72) 79)⟩,⟨(R u26 Z1293 26),(R Z5183 u112 112),(R u26 Z1293 26),(R u26 Z1293 26)⟩,⟨Z2135,Z6147,Z2135,Z2135⟩,⟨(R (R Z3013 u90 90) u124 124),(R (R Z6801 u44 44) u88 88),(R (R Z3013 u90 90) u124 124),(R (R Z3013 u90 90) u124 124)⟩⟩,⟨⟨Z586,(R Z4272 u22 22),(R (R Z7517 u44 44) u88 88),Z586⟩,⟨(R (R (R Z1446 u76 76) u90 90) u124 124),(R Z5367 u22 22),(R (R (R Z1446 u76 76) u90 90) u124 124),(R (R (R Z1446 u76 76) u90 90) u124 124)⟩,⟨Z2316,Z6323,Z2316,Z2316⟩,⟨Z3220,(R Z6958 u88 88),Z3220,Z3220⟩⟩,⟨⟨(R u79 Z746 79),Z4676,Z7660,(R u79 Z746 79)⟩,⟨Z1644,Z5725,Z1644,Z1644⟩,⟨(R u113 Z2530 113),Z6539,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3378,Z7098,Z3378,Z3378⟩⟩⟩,⟨⟨⟨Z139,Z3670,(R Z7227 u82 82),Z139⟩,⟨Z1112,(R (R Z5053 u76 76) u112 112),Z1112,Z1112⟩,⟨Z1978,Z6027,Z1978,Z1978⟩,⟨(R u63 Z2815 63),Z6711,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R (R u72 Z403 72) u88 88),Z3881,Z7360,(R (R u72 Z403 72) u88 88)⟩,⟨(R u26 Z1309 26),(R Z5202 u22 22),(R u26 Z1309 26),(R u26 Z1309 26)⟩,⟨Z2166,(R (R Z6179 u82 82) u88 88),Z2166,Z2166⟩,⟨(R u127 Z3062 127),Z6839,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u79 Z656 79),(R Z4310 u22 22),(R Z7546 u88 88),(R u79 Z656 79)⟩,⟨Z1493,(R Z5400 u22 22),Z1493,Z1493⟩,⟨Z2349,(R (R Z6382 u44 44) u88 88),Z2349,Z2349⟩,⟨(R u63 Z3242 63),Z6999,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R u15 Z765 15),(R Z4910 u76 76),Z7687,(R u15 Z765 15)⟩,⟨Z1712,Z5746,Z1712,Z1712⟩,⟨(R u49 Z2551 49),Z6568,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3489,Z7119,Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3546,Z7157,(R u65 Z21 65)⟩,⟨Z948,(R (R Z4946 u22 22) u76 76),Z7740,Z948⟩,⟨(R (R (R u36 Z1839 36) u44 44) u52 52),Z5842,(R (R (R u36 Z1839 36) u44 44) u52 52),(R (R (R u36 Z1839 36) u44 44) u52 52)⟩,⟨(R u116 Z2680 116),(R Z6610 u44 44),(R u116 Z2680 116),(R u116 Z2680 116)⟩⟩,⟨⟨(R u65 Z237 65),Z3745,(R Z7255 u82 82),(R u65 Z237 65)⟩,⟨(R Z1179 u88 88),Z5091,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R u36 Z2047 36),Z6087,(R u36 Z2047 36),(R u36 Z2047 36)⟩,⟨(R u116 Z2891 116),(R (R Z6750 u82 82) u88 88),(R u116 Z2891 116),(R u116 Z2891 116)⟩⟩,⟨⟨(R u26 Z465 26),(R (R Z4114 u76 76) u124 124),(R Z7448 u44 44),(R u26 Z465 26)⟩,⟨Z1392,(R Z5316 u22 22),Z1392,Z1392⟩,⟨Z2186,(R (R Z6216 u44 44) u82 82),Z2186,Z2186⟩,⟨(R u127 Z3164 127),Z6880,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z707,(R Z4456 u112 112),Z7596,Z707⟩,⟨Z1534,(R Z5439 u112 112),Z1534,Z1534⟩,⟨(R u102 Z2392 102),Z6435,(R u102 Z2392 102),(R u102 Z2392 102)⟩,⟨(R u63 Z3266 63),(R Z7051 u82 82),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3615,(R Z7184 u82 82),(R u1 Z38 1)⟩,⟨Z981,(R (R Z4989 u76 76) u124 124),(R Z7777 u44 44),Z981⟩,⟨Z1923,(R (R Z5869 u112 112) u124 124),Z1923,Z1923⟩,⟨(R u113 Z2732 113),Z6647,(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨(R u102 (R u72 Z286 72) 102),Z3810,(R Z7281 u82 82),(R u102 (R u72 Z286 72) 102)⟩,⟨Z1274,Z5143,Z1274,Z1274⟩,⟨Z2112,Z6126,Z2112,Z2112⟩,⟨(R u113 Z2955 113),Z6783,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u15 Z518 15),Z4186,(R Z7494 u88 88),(R u15 Z518 15)⟩,⟨(R u26 Z1409 26),(R (R Z5350 u22 22) u124 124),(R u26 Z1409 26),(R u26 Z1409 26)⟩,⟨Z2238,(R Z6275 u44 44),Z2238,Z2238⟩,⟨Z3208,(R Z6916 u82 82),Z3208,Z3208⟩⟩,⟨⟨(R u15 Z727 15),(R Z4546 u124 124),Z7645,(R u15 Z727 15)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z5606 u124 124),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R Z2479 u44 44),Z6494,(R Z2479 u44 44),(R Z2479 u44 44)⟩,⟨Z3320,(R Z7085 u88 88),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3649,(R (R (R Z7210 u44 44) u82 82) u88 88),(R u1 Z91 1)⟩,⟨Z1052,(R Z5037 u76 76),(R Z7825 u44 44),Z1052⟩,⟨(R u102 Z1966 102),Z5991,(R u102 Z1966 102),(R u102 Z1966 102)⟩,⟨(R u102 Z2789 102),(R Z6676 u44 44),(R u102 Z2789 102),(R u102 Z2789 102)⟩⟩,⟨⟨(R u79 Z344 79),Z3861,Z7331,(R u79 Z344 79)⟩,⟨(R u26 Z1297 26),(R Z5187 u112 112),(R u26 Z1297 26),(R u26 Z1297 26)⟩,⟨Z2143,(R Z6152 u44 44),Z2143,Z2143⟩,⟨(R (R Z3017 u90 90) u124 124),Z6817,(R (R Z3017 u90 90) u124 124),(R (R Z3017 u90 90) u124 124)⟩⟩,⟨⟨(R Z590 u44 44),(R Z4290 u22 22),(R Z7523 u88 88),(R Z590 u44 44)⟩,⟨Z1468,(R (R Z5371 u22 22) u124 124),Z1468,Z1468⟩,⟨Z2327,Z6335,Z2327,Z2327⟩,⟨Z3224,Z6971,Z3224,Z3224⟩⟩,⟨⟨(R u79 Z750 79),(R Z4696 u112 112),Z7669,(R u79 Z750 79)⟩,⟨(R Z1654 u88 88),Z5731,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u113 Z2534 113),Z6546,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3434,Z7106,Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u36 Z161 36),Z3686,(R Z7231 u82 82),(R u36 Z161 36)⟩,⟨(R (R Z1125 u82 82) u88 88),(R Z5057 u22 22),(R (R Z1125 u82 82) u88 88),(R (R Z1125 u82 82) u88 88)⟩,⟨Z2003,(R Z6035 u82 82),Z2003,Z2003⟩,⟨(R u127 Z2840 127),(R Z6717 u88 88),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u1 Z414 1),Z3886,Z7381,(R u1 Z414 1)⟩,⟨Z1341,(R Z5207 u22 22),Z1341,Z1341⟩,⟨Z2170,(R Z6189 u82 82),Z2170,Z2170⟩,⟨(R (R Z3092 u44 44) u52 52),Z6846,(R (R Z3092 u44 44) u52 52),(R (R Z3092 u44 44) u52 52)⟩⟩,⟨⟨(R u79 Z660 79),Z4322,(R Z7556 u88 88),(R u79 Z660 79)⟩,⟨Z1497,(R (R Z5404 u22 22) u112 112),Z1497,Z1497⟩,⟨Z2355,(R Z6399 u88 88),Z2355,Z2355⟩,⟨(R u127 Z3250 127),(R Z7027 u44 44),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u79 (R u72 Z792 72) 79),(R Z4918 u76 76),(R Z7700 u44 44),(R u79 (R u72 Z792 72) 79)⟩,⟨(R Z1762 u100 100),(R Z5750 u124 124),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u113 Z2572 113),Z6576,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3496,(R Z7123 u44 44),Z3496,Z3496⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3566,(R Z7163 u44 44),(R u65 Z25 65)⟩,⟨Z952,(R (R (R Z4950 u22 22) u76 76) u124 124),Z7750,Z952⟩,⟨Z1871,(R Z5847 u112 112),Z1871,Z1871⟩,⟨(R u116 (R Z2696 u100 100) 116),Z6616,(R u116 (R Z2696 u100 100) 116),(R u116 (R Z2696 u100 100) 116)⟩⟩,⟨⟨Z247,Z3759,(R (R Z7260 u44 44) u82 82),Z247⟩,⟨Z1191,Z5099,Z1191,Z1191⟩,⟨(R u72 Z2066 72),(R Z6102 u82 82),(R u72 Z2066 72),(R u72 Z2066 72)⟩,⟨(R Z2909 u88 88),(R Z6754 u82 82),(R Z2909 u88 88),(R Z2909 u88 88)⟩⟩,⟨⟨(R u26 Z475 26),(R Z4126 u22 22),(R Z7456 u44 44),(R u26 Z475 26)⟩,⟨(R u26 Z1396 26),(R (R Z5323 u22 22) u112 112),(R u26 Z1396 26),(R u26 Z1396 26)⟩,⟨Z2203,(R Z6226 u82 82),Z2203,Z2203⟩,⟨Z3177,Z6889,Z3177,Z3177⟩⟩,⟨⟨Z711,Z4472,(R Z7613 u44 44),Z711⟩,⟨Z1541,(R Z5462 u124 124),Z1541,Z1541⟩,⟨Z2401,Z6447,Z2401,Z2401⟩,⟨(R u63 Z3270 63),Z7061,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3619,(R Z7191 u82 82),(R u1 Z42 1)⟩,⟨(R Z994 u52 52),(R (R Z5000 u76 76) u124 124),(R Z7787 u44 44),(R Z994 u52 52)⟩,⟨(R u102 Z1954 102),Z5915,(R u102 Z1954 102),(R u102 Z1954 102)⟩,⟨(R u113 Z2743 113),(R Z6655 u44 44),(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u102 Z291 102),Z3817,(R (R Z7286 u44 44) u82 82),(R u102 Z291 102)⟩,⟨(R Z1283 u90 90),Z5147,(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2119,Z6131,Z2119,Z2119⟩,⟨Z2965,Z6791,Z2965,Z2965⟩⟩,⟨⟨(R u79 Z551 79),(R Z4254 u22 22),(R Z7502 u88 88),(R u79 Z551 79)⟩,⟨Z1413,(R Z5357 u22 22),Z1413,Z1413⟩,⟨(R (R (R Z2290 u76 76) u100 100) u112 112),Z6290,(R (R (R Z2290 u76 76) u100 100) u112 112),(R (R (R Z2290 u76 76) u100 100) u112 112)⟩,⟨Z3212,Z6938,Z3212,Z3212⟩⟩,⟨⟨(R u15 Z734 15),(R Z4634 u112 112),Z7650,(R u15 Z734 15)⟩,⟨Z1606,(R Z5643 u112 112),Z1606,Z1606⟩,⟨(R u49 Z2514 49),(R Z6516 u44 44),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3325,(R Z7089 u88 88),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3656,(R Z7217 u82 82),(R u65 Z116 65)⟩,⟨Z1063,(R Z5041 u76 76),(R Z7836 u44 44),Z1063⟩,⟨(R u102 Z1970 102),Z6007,(R u102 Z1970 102),(R u102 Z1970 102)⟩,⟨Z2794,(R Z6686 u44 44),Z2794,Z2794⟩⟩,⟨⟨(R u72 Z386 72),Z3868,Z7342,(R u72 Z386 72)⟩,⟨(R u26 Z1301 26),Z5191,(R u26 Z1301 26),(R u26 Z1301 26)⟩,⟨Z2153,Z6164,Z2153,Z2153⟩,⟨(R u63 Z3024 63),Z6825,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u15 Z620 15),(R (R Z4298 u22 22) u112 112),(R Z7527 u88 88),(R u15 Z620 15)⟩,⟨Z1478,(R Z5392 u22 22),Z1478,Z1478⟩,⟨Z2339,(R Z6350 u88 88),Z2339,Z2339⟩,⟨Z3228,Z6976,Z3228,Z3228⟩⟩,⟨⟨(R u79 Z754 79),(R Z4718 u112 112),Z7674,(R u79 Z754 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5735,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2538 113),(R Z6552 u44 44),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3452,Z7110,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u100 100),Z3697,(R Z7236 u82 82),(R (R Z191 u76 76) u100 100)⟩,⟨Z1130,(R Z5073 u22 22),Z1130,Z1130⟩,⟨Z2013,Z6051,Z2013,Z2013⟩,⟨(R u127 Z2849 127),Z6730,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u65 Z437 65),(R Z4062 u76 76),Z7412,(R u65 Z437 65)⟩,⟨Z1364,(R Z5243 u112 112),Z1364,Z1364⟩,⟨Z2174,(R Z6194 u82 82),Z2174,Z2174⟩,⟨(R (R Z3096 u44 44) u52 52),Z6854,(R (R Z3096 u44 44) u52 52),(R (R Z3096 u44 44) u52 52)⟩⟩,⟨⟨Z689,Z4346,(R Z7563 u88 88),Z689⟩,⟨Z1503,(R (R Z5408 u22 22) u112 112),Z1503,Z1503⟩,⟨Z2364,Z6410,Z2364,Z2364⟩,⟨(R u127 Z3254 127),(R Z7038 u82 82),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R Z4922 u76 76),Z7717,(R u113 (R u65 Z853 65) 113)⟩,⟨Z1791,(R Z5824 u112 112),Z1791,Z1791⟩,⟨(R u49 Z2609 49),(R Z6583 u44 44),(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3505,Z7130,Z3505,Z3505⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3519,Z7138,(R u1 Z6 1)⟩,⟨Z917,(R (R Z4935 u76 76) u124 124),Z7729,Z917⟩,⟨(R Z1814 u100 100),Z5831,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u116 (R u113 Z2623 113) 116),Z6596,(R u116 (R u113 Z2623 113) 116),(R u116 (R u113 Z2623 113) 116)⟩⟩,⟨⟨(R u1 Z212 1),Z3710,(R (R Z7243 u44 44) u82 82),(R u1 Z212 1)⟩,⟨Z1155,(R Z5081 u22 22),Z1155,Z1155⟩,⟨Z2027,Z6068,Z2027,Z2027⟩,⟨Z2874,Z6737,Z2874,Z2874⟩⟩,⟨⟨(R u65 Z449 65),(R Z4092 u76 76),Z7427,(R u65 Z449 65)⟩,⟨Z1375,Z5287,Z1375,Z1375⟩,⟨Z2179,(R Z6202 u82 82),Z2179,Z2179⟩,⟨(R u63 Z3140 63),Z6868,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z695,Z4358,Z7571,Z695⟩,⟨(R u26 Z1512 26),(R (R (R Z5413 u22 22) u112 112) u124 124),(R u26 Z1512 26),(R u26 Z1512 26)⟩,⟨(R u102 Z2379 102),Z6420,(R u102 Z2379 102),(R u102 Z2379 102)⟩,⟨(R u127 Z3259 127),(R Z7043 u82 82),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3589,Z7172,(R u65 Z30 65)⟩,⟨Z969,(R (R Z4962 u76 76) u112 112),Z7758,Z969⟩,⟨Z1897,(R Z5857 u112 112),Z1897,Z1897⟩,⟨(R u49 Z2701 49),Z6632,(R u49 Z2701 49),(R u49 Z2701 49)⟩⟩,⟨⟨(R (R (R Z273 u8 8) u22 22) u38 38),Z3764,(R (R Z7267 u44 44) u82 82),(R (R (R Z273 u8 8) u22 22) u38 38)⟩,⟨(R (R Z1206 u8 8) u22 22),Z5126,(R (R Z1206 u8 8) u22 22),(R (R Z1206 u8 8) u22 22)⟩,⟨Z2102,Z6108,Z2102,Z2102⟩,⟨(R u49 Z2932 49),(R Z6763 u82 82),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R Z507 u76 76),Z4142,(R Z7469 u44 44),(R Z507 u76 76)⟩,⟨Z1401,(R Z5341 u22 22),Z1401,Z1401⟩,⟨Z2219,Z6242,Z2219,Z2219⟩,⟨Z3195,(R Z6904 u82 82),Z3195,Z3195⟩⟩,⟨⟨Z718,Z4525,Z7629,Z718⟩,⟨(R Z1549 u90 90),(R Z5492 u124 124),(R Z1549 u90 90),(R Z1549 u90 90)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6463,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3292 127),Z7074,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3637,(R (R Z7202 u82 82) u88 88),(R u65 Z63 65)⟩,⟨(R u116 Z1016 116),(R Z5009 u76 76),Z7796,(R u116 Z1016 116)⟩,⟨(R u102 Z1959 102),Z5959,(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨(R (R Z2776 u22 22) u38 38),Z6667,(R (R Z2776 u22 22) u38 38),(R (R Z2776 u22 22) u38 38)⟩⟩,⟨⟨(R u79 (R u72 Z328 72) 79),Z3830,Z7300,(R u79 (R u72 Z328 72) 79)⟩,⟨(R u26 Z1290 26),(R Z5174 u112 112),(R u26 Z1290 26),(R u26 Z1290 26)⟩,⟨Z2131,Z6140,Z2131,Z2131⟩,⟨Z2997,(R Z6797 u88 88),Z2997,Z2997⟩⟩,⟨⟨Z573,(R Z4268 u22 22),(R Z7511 u88 88),Z573⟩,⟨(R (R (R Z1443 u76 76) u90 90) u124 124),(R Z5362 u22 22),(R (R (R Z1443 u76 76) u90 90) u124 124),(R (R (R Z1443 u76 76) u90 90) u124 124)⟩,⟨Z2295,Z6311,Z2295,Z2295⟩,⟨Z3217,(R Z6950 u88 88),Z3217,Z3217⟩⟩,⟨⟨(R u79 Z743 79),(R Z4660 u112 112),Z7656,(R u79 Z743 79)⟩,⟨Z1629,Z5662,Z1629,Z1629⟩,⟨(R u113 Z2527 113),Z6535,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3373,Z7095,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3665,(R Z7223 u82 82),(R u65 Z128 65)⟩,⟨Z1075,(R Z5050 u76 76),Z1075,Z1075⟩,⟨(R u102 Z1975 102),Z6016,(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨Z2801,Z6698,Z2801,Z2801⟩⟩,⟨⟨(R (R u72 Z400 72) u88 88),Z3878,Z7355,(R (R u72 Z400 72) u88 88)⟩,⟨(R u26 Z1306 26),(R Z5197 u22 22),(R u26 Z1306 26),(R u26 Z1306 26)⟩,⟨Z2163,(R Z6172 u82 82),Z2163,Z2163⟩,⟨(R u127 Z3056 127),Z6835,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u79 Z646 79),(R (R Z4306 u22 22) u124 124),(R Z7538 u88 88),(R u79 Z646 79)⟩,⟨Z1490,(R Z5397 u22 22),Z1490,Z1490⟩,⟨Z2345,(R Z6371 u88 88),Z2345,Z2345⟩,⟨(R u63 Z3237 63),Z6991,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u15 Z761 15),(R (R Z4905 u22 22) u76 76),(R Z7681 u44 44),(R u15 Z761 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5743 u112 112),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2548 49),Z6563,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3463,Z7116,Z3463,Z3463⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3536,(R Z7147 u44 44),(R u1 Z18 1)⟩,⟨Z938,(R (R Z4941 u22 22) u76 76),(R Z7736 u44 44),Z938⟩,⟨(R u36 Z1822 36),(R Z5835 u124 124),(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R u113 Z2634 113),Z6603,(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3735,(R Z7248 u82 82),(R u65 Z226 65)⟩,⟨Z1174,(R Z5085 u22 22),Z1174,Z1174⟩,⟨(R u36 Z2035 36),(R Z6082 u44 44),(R u36 Z2035 36),(R u36 Z2035 36)⟩,⟨(R Z2884 u52 52),(R Z6743 u44 44),(R Z2884 u52 52),(R Z2884 u52 52)⟩⟩,⟨⟨Z459,(R Z4100 u76 76),Z7444,Z459⟩,⟨Z1388,(R (R Z5308 u112 112) u124 124),Z1388,Z1388⟩,⟨Z2183,(R Z6211 u82 82),Z2183,Z2183⟩,⟨(R u127 Z3154 127),(R Z6876 u44 44),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z703,Z4366,(R Z7583 u44 44),Z703⟩,⟨Z1528,(R (R Z5417 u22 22) u124 124),Z1528,Z1528⟩,⟨(R u102 Z2383 102),(R Z6431 u44 44),(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨(R u127 Z3263 127),(R Z7047 u82 82),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩⟩,⟨⟨⟨Z35,Z3596,(R Z7181 u82 82),Z35⟩,⟨Z975,(R Z4984 u76 76),Z7765,Z975⟩,⟨(R u102 Z1905 102),(R Z5865 u112 112),(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u49 Z2719 49),Z6639,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u102 Z283 102),Z3773,(R Z7277 u82 82),(R u102 Z283 102)⟩,⟨(R u26 Z1241 26),Z5140,(R u26 Z1241 26),(R u26 Z1241 26)⟩,⟨Z2108,Z6119,Z2108,Z2108⟩,⟨(R u113 Z2947 113),Z6775,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R (R Z511 u76 76) u90 90),Z4168,(R Z7489 u88 88),(R (R Z511 u76 76) u90 90)⟩,⟨(R u26 Z1406 26),(R Z5347 u22 22),(R u26 Z1406 26),(R u26 Z1406 26)⟩,⟨Z2230,Z6255,Z2230,Z2230⟩,⟨Z3199,(R Z6911 u82 82),Z3199,Z3199⟩⟩,⟨⟨Z722,Z4536,(R Z7638 u44 44),Z722⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5601,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R Z2476 u44 44),(R Z6476 u44 44),(R Z2476 u44 44),(R Z2476 u44 44)⟩,⟨Z3317,(R Z7082 u88 88),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3644,(R (R Z7206 u82 82) u88 88),(R u65 Z70 65)⟩,⟨(R Z1046 u22 22),(R (R Z5032 u76 76) u112 112),(R Z7818 u44 44),(R Z1046 u22 22)⟩,⟨(R u102 Z1963 102),Z5982,(R u102 Z1963 102),(R u102 Z1963 102)⟩,⟨Z2781,Z6672,Z2781,Z2781⟩⟩,⟨⟨(R u79 Z340 79),Z3858,(R (R Z7315 u44 44) u88 88),(R u79 Z340 79)⟩,⟨(R u26 Z1294 26),Z5184,(R u26 Z1294 26),(R u26 Z1294 26)⟩,⟨Z2136,Z6148,Z2136,Z2136⟩,⟨(R (R Z3014 u90 90) u124 124),(R Z6804 u88 88),(R (R Z3014 u90 90) u124 124),(R (R Z3014 u90 90) u124 124)⟩⟩,⟨⟨(R Z587 u44 44),(R Z4282 u22 22),(R Z7518 u88 88),(R Z587 u44 44)⟩,⟨Z1447,(R Z5368 u22 22),Z1447,Z1447⟩,⟨Z2318,(R Z6330 u44 44),Z2318,Z2318⟩,⟨Z3221,(R Z6966 u44 44),Z3221,Z3221⟩⟩,⟨⟨(R u79 Z747 79),(R Z4678 u112 112),(R Z7662 u44 44),(R u79 Z747 79)⟩,⟨Z1645,(R Z5728 u112 112),Z1645,Z1645⟩,⟨(R u113 Z2531 113),Z6541,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3380,Z7100,Z3380,Z3380⟩⟩⟩,⟨⟨⟨Z141,Z3680,(R Z7228 u82 82),Z141⟩,⟨Z1122,(R (R Z5054 u76 76) u124 124),Z1122,Z1122⟩,⟨Z1983,Z6030,Z1983,Z1983⟩,⟨(R u63 Z2826 63),Z6712,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R (R u72 Z404 72) u88 88),Z3882,Z7361,(R (R u72 Z404 72) u88 88)⟩,⟨(R u26 Z1310 26),(R (R Z5204 u22 22) u112 112),(R u26 Z1310 26),(R u26 Z1310 26)⟩,⟨Z2167,(R Z6182 u82 82),Z2167,Z2167⟩,⟨(R u127 Z3063 127),Z6841,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u79 Z657 79),(R Z4312 u22 22),(R (R Z7547 u44 44) u88 88),(R u79 Z657 79)⟩,⟨Z1494,(R (R Z5401 u22 22) u124 124),Z1494,Z1494⟩,⟨Z2351,(R (R Z6384 u44 44) u88 88),Z2351,Z2351⟩,⟨(R u63 Z3247 63),(R Z7004 u44 44),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u15 Z768 15),(R Z4914 u76 76),Z7690,(R u15 Z768 15)⟩,⟨(R Z1737 u38 38),(R Z5747 u112 112),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u116 (R u113 Z2568 113) 116),Z6571,(R u116 (R u113 Z2568 113) 116),(R u116 (R u113 Z2568 113) 116)⟩,⟨Z3491,Z7120,Z3491,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3547,(R Z7158 u44 44),(R u65 Z22 65)⟩,⟨Z949,(R (R Z4947 u22 22) u76 76),Z7741,Z949⟩,⟨(R (R u36 Z1841 36) u52 52),(R Z5843 u112 112),(R (R u36 Z1841 36) u52 52),(R (R u36 Z1841 36) u52 52)⟩,⟨(R u116 Z2686 116),(R Z6611 u44 44),(R u116 Z2686 116),(R u116 Z2686 116)⟩⟩,⟨⟨(R u65 Z238 65),Z3746,(R Z7256 u82 82),(R u65 Z238 65)⟩,⟨(R Z1180 u88 88),Z5094,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R (R Z2054 u8 8) u38 38),Z6088,(R (R Z2054 u8 8) u38 38),(R (R Z2054 u8 8) u38 38)⟩,⟨(R u116 Z2896 116),(R Z6751 u82 82),(R u116 Z2896 116),(R u116 Z2896 116)⟩⟩,⟨⟨Z466,(R (R Z4115 u76 76) u124 124),Z7451,Z466⟩,⟨Z1393,(R Z5319 u22 22),Z1393,Z1393⟩,⟨Z2187,(R Z6218 u82 82),Z2187,Z2187⟩,⟨(R u127 Z3165 127),Z6883,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z708,(R Z4464 u124 124),(R Z7600 u44 44),Z708⟩,⟨Z1535,(R Z5441 u124 124),Z1535,Z1535⟩,⟨Z2393,Z6436,Z2393,Z2393⟩,⟨(R u63 Z3267 63),(R Z7052 u82 82),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3616,(R Z7187 u82 82),(R u1 Z39 1)⟩,⟨Z982,(R Z4991 u76 76),Z7780,Z982⟩,⟨(R u102 Z1951 102),(R Z5870 u112 112),(R u102 Z1951 102),(R u102 Z1951 102)⟩,⟨(R u113 Z2733 113),Z6651,(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨(R u72 Z287 72),Z3813,(R Z7282 u82 82),(R u72 Z287 72)⟩,⟨Z1277,(R Z5144 u112 112),Z1277,Z1277⟩,⟨Z2113,Z6127,Z2113,Z2113⟩,⟨(R u113 Z2956 113),Z6785,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u15 Z519 15),(R Z4190 u22 22),(R (R Z7496 u44 44) u88 88),(R u15 Z519 15)⟩,⟨(R u26 Z1410 26),(R Z5351 u22 22),(R u26 Z1410 26),(R u26 Z1410 26)⟩,⟨Z2240,(R Z6276 u44 44),Z2240,Z2240⟩,⟨Z3209,Z6920,Z3209,Z3209⟩⟩,⟨⟨(R u15 Z728 15),(R Z4548 u124 124),Z7646,(R u15 Z728 15)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5607,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2509 49),Z6495,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3321,(R Z7086 u88 88),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3651,(R (R Z7214 u82 82) u88 88),(R u1 Z92 1)⟩,⟨Z1053,(R (R Z5038 u76 76) u112 112),(R Z7826 u44 44),Z1053⟩,⟨(R u102 Z1967 102),Z5995,(R u102 Z1967 102),(R u102 Z1967 102)⟩,⟨Z2790,(R Z6682 u44 44),Z2790,Z2790⟩⟩,⟨⟨(R u79 Z346 79),Z3863,Z7336,(R u79 Z346 79)⟩,⟨(R u26 Z1298 26),(R (R Z5188 u112 112) u124 124),(R u26 Z1298 26),(R u26 Z1298 26)⟩,⟨Z2144,Z6155,Z2144,Z2144⟩,⟨Z3018,Z6819,Z3018,Z3018⟩⟩,⟨⟨(R Z591 u44 44),(R Z4292 u22 22),(R Z7524 u88 88),(R Z591 u44 44)⟩,⟨Z1469,(R Z5372 u22 22),Z1469,Z1469⟩,⟨Z2328,Z6336,Z2328,Z2328⟩,⟨Z3225,Z6972,Z3225,Z3225⟩⟩,⟨⟨(R u79 Z751 79),(R Z4704 u124 124),Z7671,(R u79 Z751 79)⟩,⟨Z1655,Z5732,Z1655,Z1655⟩,⟨(R u113 Z2535 113),Z6547,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3436,Z7107,Z3436,Z3436⟩⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3690,(R Z7232 u82 82),(R Z162 u8 8)⟩,⟨(R Z1126 u88 88),Z5058,(R Z1126 u88 88),(R Z1126 u88 88)⟩,⟨Z2004,Z6040,Z2004,Z2004⟩,⟨(R u127 Z2841 127),Z6719,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u1 Z415 1),(R Z4052 u76 76),Z7382,(R u1 Z415 1)⟩,⟨Z1343,Z5209,Z1343,Z1343⟩,⟨Z2171,(R Z6190 u82 82),Z2171,Z2171⟩,⟨(R Z3093 u52 52),Z6847,(R Z3093 u52 52),(R Z3093 u52 52)⟩⟩,⟨⟨Z669,Z4326,(R (R Z7557 u44 44) u88 88),Z669⟩,⟨Z1499,(R Z5405 u22 22),Z1499,Z1499⟩,⟨Z2358,Z6402,Z2358,Z2358⟩,⟨(R u127 Z3251 127),(R Z7030 u44 44),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R (R Z4919 u76 76) u124 124),(R Z7707 u44 44),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1765,Z5751,Z1765,Z1765⟩,⟨(R u113 Z2573 113),Z6579,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3498,Z7124,Z3498,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3572,(R Z7165 u44 44),(R u65 Z26 65)⟩,⟨Z960,(R (R Z4951 u22 22) u76 76),Z7752,Z960⟩,⟨(R Z1892 u38 38),(R (R Z5848 u112 112) u124 124),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R (R u116 (R Z2697 u100 100) 116) u124 124),Z6623,(R (R u116 (R Z2697 u100 100) 116) u124 124),(R (R u116 (R Z2697 u100 100) 116) u124 124)⟩⟩,⟨⟨(R (R Z269 u8 8) u38 38),Z3760,(R Z7261 u82 82),(R (R Z269 u8 8) u38 38)⟩,⟨Z1200,(R Z5100 u124 124),Z1200,Z1200⟩,⟨(R u102 (R u72 Z2072 72) 102),(R Z6103 u82 82),(R u102 (R u72 Z2072 72) 102),(R u102 (R u72 Z2072 72) 102)⟩,⟨Z2912,(R Z6755 u82 82),Z2912,Z2912⟩⟩,⟨⟨(R u26 Z478 26),(R Z4128 u22 22),Z7461,(R u26 Z478 26)⟩,⟨(R u26 Z1397 26),(R Z5324 u22 22),(R u26 Z1397 26),(R u26 Z1397 26)⟩,⟨(R Z2212 u44 44),(R Z6227 u82 82),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3182,Z6890,Z3182,Z3182⟩⟩,⟨⟨Z714,Z4496,Z7617,Z714⟩,⟨Z1542,Z5463,Z1542,Z1542⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6448,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u63 Z3271 63),(R Z7063 u44 44),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3620,(R Z7194 u82 82),(R u1 Z43 1)⟩,⟨(R Z995 u52 52),(R Z5004 u76 76),(R Z7789 u44 44),(R Z995 u52 52)⟩,⟨(R u102 Z1955 102),(R Z5935 u44 44),(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨(R u113 Z2744 113),(R Z6656 u44 44),(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u102 Z292 102),Z3823,(R Z7288 u82 82),(R u102 Z292 102)⟩,⟨(R Z1285 u90 90),Z5167,(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2121,Z6132,Z2121,Z2121⟩,⟨Z2977,Z6792,Z2977,Z2977⟩⟩,⟨⟨(R u79 Z555 79),(R Z4256 u22 22),(R Z7503 u88 88),(R u79 Z555 79)⟩,⟨Z1414,(R Z5358 u22 22),Z1414,Z1414⟩,⟨(R (R (R Z2291 u76 76) u112 112) u124 124),Z6291,(R (R (R Z2291 u76 76) u112 112) u124 124),(R (R (R Z2291 u76 76) u112 112) u124 124)⟩,⟨Z3213,(R Z6941 u44 44),Z3213,Z3213⟩⟩,⟨⟨(R u15 Z735 15),(R Z4636 u112 112),Z7651,(R u15 Z735 15)⟩,⟨Z1617,(R Z5647 u112 112),Z1617,Z1617⟩,⟨(R u49 Z2518 49),Z6519,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3326,(R (R Z7090 u44 44) u88 88),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3658,(R Z7218 u82 82),(R u65 Z117 65)⟩,⟨Z1070,(R (R Z5045 u76 76) u124 124),Z7839,Z1070⟩,⟨(R u102 Z1971 102),(R Z6010 u44 44),(R u102 Z1971 102),(R u102 Z1971 102)⟩,⟨(R u102 Z2795 102),(R Z6687 u44 44),(R u102 Z2795 102),(R u102 Z2795 102)⟩⟩,⟨⟨(R u72 Z390 72),Z3873,(R Z7348 u44 44),(R u72 Z390 72)⟩,⟨(R u26 Z1302 26),(R Z5192 u124 124),(R u26 Z1302 26),(R u26 Z1302 26)⟩,⟨Z2154,Z6166,Z2154,Z2154⟩,⟨(R u63 Z3025 63),Z6827,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u15 Z621 15),(R (R Z4300 u22 22) u112 112),(R Z7529 u88 88),(R u15 Z621 15)⟩,⟨Z1479,(R (R Z5393 u22 22) u112 112),Z1479,Z1479⟩,⟨Z2341,(R Z6354 u88 88),Z2341,Z2341⟩,⟨Z3229,(R Z6977 u44 44),Z3229,Z3229⟩⟩,⟨⟨(R u79 Z755 79),(R Z4720 u112 112),Z7676,(R u79 Z755 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5736 u124 124),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2540 113),Z6554,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3454,Z7111,Z3454,Z3454⟩⟩⟩,⟨⟨⟨Z194,Z3699,(R Z7237 u82 82),Z194⟩,⟨Z1133,(R Z5075 u22 22),Z1133,Z1133⟩,⟨Z2015,Z6059,Z2015,Z2015⟩,⟨(R u127 Z2850 127),(R Z6731 u82 82),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4064 u76 76),Z7415,(R u65 Z440 65)⟩,⟨Z1366,(R Z5245 u124 124),Z1366,Z1366⟩,⟨Z2175,(R Z6195 u82 82),Z2175,Z2175⟩,⟨(R (R Z3097 u44 44) u52 52),(R Z6858 u44 44),(R (R Z3097 u44 44) u52 52),(R (R Z3097 u44 44) u52 52)⟩⟩,⟨⟨Z690,Z4348,(R Z7566 u88 88),Z690⟩,⟨Z1504,(R Z5409 u22 22),Z1504,Z1504⟩,⟨Z2367,Z6411,Z2367,Z2367⟩,⟨(R u127 Z3255 127),(R (R Z7039 u82 82) u88 88),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R Z4926 u76 76),Z7722,(R u113 (R u65 Z856 65) 113)⟩,⟨Z1808,Z5825,Z1808,Z1808⟩,⟨(R u49 Z2610 49),(R Z6584 u44 44),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3510,Z7131,Z3510,Z3510⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3522,(R Z7140 u44 44),(R u1 Z8 1)⟩,⟨Z922,(R (R Z4937 u22 22) u76 76),Z7732,Z922⟩,⟨(R Z1815 u100 100),(R Z5832 u112 112),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u116 (R u113 Z2624 113) 116),Z6598,(R u116 (R u113 Z2624 113) 116),(R u116 (R u113 Z2624 113) 116)⟩⟩,⟨⟨(R u1 Z213 1),Z3716,(R Z7244 u82 82),(R u1 Z213 1)⟩,⟨Z1167,(R Z5082 u22 22),Z1167,Z1167⟩,⟨Z2028,Z6071,Z2028,Z2028⟩,⟨Z2875,Z6738,Z2875,Z2875⟩⟩,⟨⟨(R u65 Z450 65),(R Z4094 u76 76),(R Z7429 u44 44),(R u65 Z450 65)⟩,⟨Z1376,(R Z5288 u112 112),Z1376,Z1376⟩,⟨Z2180,(R Z6203 u82 82),Z2180,Z2180⟩,⟨(R u127 Z3151 127),(R Z6869 u44 44),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z696,Z4360,(R Z7573 u44 44),Z696⟩,⟨(R u26 Z1513 26),(R (R Z5414 u22 22) u112 112),(R u26 Z1513 26),(R u26 Z1513 26)⟩,⟨Z2380,Z6423,Z2380,Z2380⟩,⟨(R u127 Z3260 127),(R Z7044 u82 82),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3591,(R (R Z7174 u82 82) u88 88),(R u65 Z31 65)⟩,⟨Z970,(R Z4963 u76 76),(R Z7759 u44 44),Z970⟩,⟨(R u102 Z1899 102),(R Z5859 u112 112),(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u49 Z2706 49),(R Z6634 u44 44),(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R u72 Z275 72),Z3765,(R Z7271 u82 82),(R u72 Z275 72)⟩,⟨(R (R Z1208 u8 8) u22 22),Z5127,(R (R Z1208 u8 8) u22 22),(R (R Z1208 u8 8) u22 22)⟩,⟨Z2104,Z6112,Z2104,Z2104⟩,⟨(R u113 Z2940 113),Z6769,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R (R Z508 u76 76) u90 90),Z4146,Z7472,(R (R Z508 u76 76) u90 90)⟩,⟨Z1402,(R Z5344 u22 22),Z1402,Z1402⟩,⟨Z2223,Z6244,Z2223,Z2223⟩,⟨Z3196,(R Z6905 u82 82),Z3196,Z3196⟩⟩,⟨⟨Z719,Z4527,Z7632,Z719⟩,⟨(R Z1551 u90 90),Z5493,(R Z1551 u90 90),(R Z1551 u90 90)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6467,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3294 127),Z7075,(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3639,(R (R Z7203 u82 82) u88 88),(R u65 Z65 65)⟩,⟨(R (R Z1017 u82 82) u88 88),(R (R Z5010 u76 76) u124 124),(R Z7803 u44 44),(R (R Z1017 u82 82) u88 88)⟩,⟨(R u102 Z1960 102),(R Z5962 u82 82),(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨(R (R Z2777 u22 22) u38 38),Z6668,(R (R Z2777 u22 22) u38 38),(R (R Z2777 u22 22) u38 38)⟩⟩,⟨⟨(R u79 (R u72 Z331 72) 79),Z3831,(R Z7307 u88 88),(R u79 (R u72 Z331 72) 79)⟩,⟨(R u26 Z1291 26),Z5175,(R u26 Z1291 26),(R u26 Z1291 26)⟩,⟨Z2133,Z6143,Z2133,Z2133⟩,⟨Z3008,(R Z6798 u88 88),Z3008,Z3008⟩⟩,⟨⟨Z579,(R Z4270 u22 22),(R Z7512 u88 88),Z579⟩,⟨(R (R (R Z1444 u76 76) u90 90) u124 124),(R Z5365 u22 22),(R (R (R Z1444 u76 76) u90 90) u124 124),(R (R (R Z1444 u76 76) u90 90) u124 124)⟩,⟨Z2300,Z6316,Z2300,Z2300⟩,⟨Z3218,(R (R Z6954 u44 44) u88 88),Z3218,Z3218⟩⟩,⟨⟨(R u79 Z744 79),(R Z4668 u124 124),Z7658,(R u79 Z744 79)⟩,⟨Z1630,(R Z5683 u112 112),Z1630,Z1630⟩,⟨(R u113 Z2528 113),Z6536,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3375,Z7096,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3666,(R Z7225 u82 82),(R u65 Z129 65)⟩,⟨Z1110,(R (R Z5051 u76 76) u112 112),Z1110,Z1110⟩,⟨(R u102 Z1976 102),Z6023,(R u102 Z1976 102),(R u102 Z1976 102)⟩,⟨Z2806,Z6699,Z2806,Z2806⟩⟩,⟨⟨(R u72 Z401 72),Z3879,(R Z7357 u44 44),(R u72 Z401 72)⟩,⟨(R u26 Z1307 26),(R Z5200 u22 22),(R u26 Z1307 26),(R u26 Z1307 26)⟩,⟨Z2164,(R Z6174 u82 82),Z2164,Z2164⟩,⟨(R u127 Z3057 127),Z6837,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u79 Z647 79),(R (R Z4307 u22 22) u124 124),(R (R Z7541 u44 44) u88 88),(R u79 Z647 79)⟩,⟨Z1491,(R Z5398 u22 22),Z1491,Z1491⟩,⟨Z2347,(R Z6375 u88 88),Z2347,Z2347⟩,⟨(R u63 Z3239 63),Z6992,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u15 Z762 15),(R Z4906 u76 76),Z7683,(R u15 Z762 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5744,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2549 49),Z6566,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3465,Z7117,Z3465,Z3465⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3543,Z7151,(R u65 Z19 65)⟩,⟨Z940,(R (R Z4944 u22 22) u76 76),Z7737,Z940⟩,⟨(R u36 Z1825 36),Z5838,(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨(R u113 Z2635 113),Z6607,(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3739,(R Z7250 u82 82),(R u65 Z227 65)⟩,⟨(R Z1176 u88 88),(R (R Z5086 u22 22) u124 124),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨(R u36 Z2036 36),(R Z6083 u44 44),(R u36 Z2036 36),(R u36 Z2036 36)⟩,⟨(R u116 Z2886 116),Z6744,(R u116 Z2886 116),(R u116 Z2886 116)⟩⟩,⟨⟨(R u26 Z462 26),(R Z4104 u76 76),Z7445,(R u26 Z462 26)⟩,⟨Z1389,(R Z5314 u22 22),Z1389,Z1389⟩,⟨Z2184,(R (R Z6214 u44 44) u82 82),Z2184,Z2184⟩,⟨(R u127 Z3162 127),(R Z6877 u44 44),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z704,Z4428,Z7587,Z704⟩,⟨Z1529,Z5431,Z1529,Z1529⟩,⟨Z2384,(R Z6432 u44 44),Z2384,Z2384⟩,⟨Z3264,(R (R Z7048 u44 44) u82 82),Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3613,(R Z7182 u82 82),(R u1 Z36 1)⟩,⟨Z976,(R (R Z4987 u76 76) u112 112),Z7768,Z976⟩,⟨(R u102 Z1906 102),Z5867,(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R u113 Z2727 113),Z6640,(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨(R u72 Z284 72),Z3774,(R (R Z7278 u44 44) u82 82),(R u72 Z284 72)⟩,⟨(R u26 Z1242 26),Z5141,(R u26 Z1242 26),(R u26 Z1242 26)⟩,⟨Z2109,Z6120,Z2109,Z2109⟩,⟨(R u113 Z2952 113),Z6777,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z512,(R Z4176 u112 112),(R Z7490 u88 88),Z512⟩,⟨(R u26 Z1407 26),(R (R Z5348 u22 22) u112 112),(R u26 Z1407 26),(R u26 Z1407 26)⟩,⟨Z2236,Z6267,Z2236,Z2236⟩,⟨Z3200,(R (R Z6912 u44 44) u82 82),Z3200,Z3200⟩⟩,⟨⟨Z723,(R Z4540 u112 112),Z7639,Z723⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5604 u112 112),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R Z2477 u44 44),Z6490,(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨Z3318,(R Z7083 u88 88),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),Z3645,(R (R Z7207 u82 82) u88 88),(R Z87 u82 82)⟩,⟨(R Z1048 u22 22),(R Z5033 u76 76),Z7821,(R Z1048 u22 22)⟩,⟨(R u102 Z1964 102),Z5983,(R u102 Z1964 102),(R u102 Z1964 102)⟩,⟨(R u102 Z2782 102),(R Z6674 u44 44),(R u102 Z2782 102),(R u102 Z2782 102)⟩⟩,⟨⟨(R u79 Z341 79),Z3859,(R Z7319 u88 88),(R u79 Z341 79)⟩,⟨(R u26 Z1295 26),(R Z5185 u124 124),(R u26 Z1295 26),(R u26 Z1295 26)⟩,⟨Z2141,(R Z6150 u44 44),Z2141,Z2141⟩,⟨(R (R Z3015 u90 90) u124 124),Z6806,(R (R Z3015 u90 90) u124 124),(R (R Z3015 u90 90) u124 124)⟩⟩,⟨⟨(R Z588 u44 44),(R Z4286 u22 22),(R Z7521 u88 88),(R Z588 u44 44)⟩,⟨Z1452,(R (R Z5369 u22 22) u112 112),Z1452,Z1452⟩,⟨Z2319,(R Z6331 u44 44),Z2319,Z2319⟩,⟨Z3222,Z6967,Z3222,Z3222⟩⟩,⟨⟨(R u79 Z748 79),(R Z4680 u112 112),Z7666,(R u79 Z748 79)⟩,⟨Z1648,Z5729,Z1648,Z1648⟩,⟨(R u113 Z2532 113),Z6542,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3432,Z7101,Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u36 Z150 36),Z3683,(R Z7229 u82 82),(R u36 Z150 36)⟩,⟨(R (R Z1123 u82 82) u88 88),(R Z5055 u76 76),(R (R Z1123 u82 82) u88 88),(R (R Z1123 u82 82) u88 88)⟩,⟨Z2001,Z6031,Z2001,Z2001⟩,⟨(R u127 Z2834 127),Z6713,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R (R u72 Z405 72) u88 88),Z3883,(R Z7365 u44 44),(R (R u72 Z405 72) u88 88)⟩,⟨(R u26 Z1311 26),(R Z5205 u22 22),(R u26 Z1311 26),(R u26 Z1311 26)⟩,⟨Z2168,(R Z6184 u82 82),Z2168,Z2168⟩,⟨(R Z3068 u124 124),(R Z6843 u44 44),(R Z3068 u124 124),(R Z3068 u124 124)⟩⟩,⟨⟨(R u79 Z658 79),Z4318,(R Z7551 u88 88),(R u79 Z658 79)⟩,⟨Z1495,(R Z5402 u22 22),Z1495,Z1495⟩,⟨Z2352,(R Z6388 u88 88),Z2352,Z2352⟩,⟨(R u127 Z3248 127),(R Z7017 u44 44),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u79 (R u72 Z786 72) 79),(R Z4916 u76 76),(R Z7692 u44 44),(R u79 (R u72 Z786 72) 79)⟩,⟨(R u102 Z1755 102),(R (R Z5748 u112 112) u124 124),(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨(R u116 (R u113 Z2569 113) 116),Z6572,(R u116 (R u113 Z2569 113) 116),(R u116 (R u113 Z2569 113) 116)⟩,⟨Z3493,Z7121,Z3493,Z3493⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3551,Z7159,(R u65 Z23 65)⟩,⟨Z950,(R (R (R Z4948 u22 22) u76 76) u112 112),(R Z7743 u44 44),Z950⟩,⟨(R (R (R u36 Z1843 36) u44 44) u52 52),Z5844,(R (R (R u36 Z1843 36) u44 44) u52 52),(R (R (R u36 Z1843 36) u44 44) u52 52)⟩,⟨(R (R u116 (R Z2694 u100 100) 116) u124 124),(R Z6612 u44 44),(R (R u116 (R Z2694 u100 100) 116) u124 124),(R (R u116 (R Z2694 u100 100) 116) u124 124)⟩⟩,⟨⟨(R u65 Z239 65),Z3756,(R Z7258 u82 82),(R u65 Z239 65)⟩,⟨Z1187,Z5095,Z1187,Z1187⟩,⟨(R u102 Z2059 102),Z6095,(R u102 Z2059 102),(R u102 Z2059 102)⟩,⟨(R u116 Z2897 116),(R Z6752 u82 82),(R u116 Z2897 116),(R u116 Z2897 116)⟩⟩,⟨⟨(R u26 Z471 26),(R (R Z4116 u76 76) u124 124),Z7453,(R u26 Z471 26)⟩,⟨Z1394,(R Z5320 u22 22),Z1394,Z1394⟩,⟨Z2188,(R Z6219 u82 82),Z2188,Z2188⟩,⟨(R u127 Z3166 127),(R Z6884 u82 82),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z709,Z4468,Z7604,Z709⟩,⟨Z1536,Z5442,Z1536,Z1536⟩,⟨(R u102 Z2394 102),Z6444,(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨(R u63 Z3268 63),Z7056,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3617,(R Z7189 u82 82),(R u1 Z40 1)⟩,⟨Z984,(R Z4995 u76 76),(R Z7782 u44 44),Z984⟩,⟨(R u102 Z1952 102),(R (R Z5871 u112 112) u124 124),(R u102 Z1952 102),(R u102 Z1952 102)⟩,⟨(R u113 Z2738 113),Z6652,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u102 (R u72 Z288 72) 102),Z3814,(R (R Z7283 u44 44) u82 82),(R u102 (R u72 Z288 72) 102)⟩,⟨Z1280,Z5145,Z1280,Z1280⟩,⟨Z2115,Z6128,Z2115,Z2115⟩,⟨(R u113 Z2958 113),Z6786,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u15 Z531 15),Z4204,(R Z7500 u88 88),(R u15 Z531 15)⟩,⟨Z1411,(R Z5352 u22 22),Z1411,Z1411⟩,⟨Z2241,Z6280,Z2241,Z2241⟩,⟨Z3210,Z6922,Z3210,Z3210⟩⟩,⟨⟨(R u15 Z730 15),Z4550,(R Z7647 u44 44),(R u15 Z730 15)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5628 u112 112),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2510 49),Z6507,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3322,(R Z7087 u88 88),Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3652,(R Z7215 u82 82),(R u1 Z104 1)⟩,⟨Z1057,(R Z5039 u76 76),Z7832,Z1057⟩,⟨(R u102 Z1968 102),Z5999,(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨(R u102 Z2791 102),(R Z6683 u44 44),(R u102 Z2791 102),(R u102 Z2791 102)⟩⟩,⟨⟨(R u72 Z380 72),Z3864,(R Z7338 u44 44),(R u72 Z380 72)⟩,⟨(R u26 Z1299 26),(R Z5189 u112 112),(R u26 Z1299 26),(R u26 Z1299 26)⟩,⟨Z2145,Z6156,Z2145,Z2145⟩,⟨(R u63 Z3019 63),Z6822,(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨Z618,(R Z4294 u22 22),(R Z7525 u88 88),Z618⟩,⟨Z1470,(R Z5390 u22 22),Z1470,Z1470⟩,⟨Z2331,Z6347,Z2331,Z2331⟩,⟨Z3226,Z6973,Z3226,Z3226⟩⟩,⟨⟨(R u79 Z752 79),(R Z4712 u112 112),Z7672,(R u79 Z752 79)⟩,⟨(R Z1656 u88 88),Z5733,(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R u113 Z2536 113),Z6548,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3437,Z7108,Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u72 Z173 72),Z3692,(R (R Z7233 u44 44) u82 82),(R u72 Z173 72)⟩,⟨(R (R Z1128 u82 82) u88 88),Z5062,(R (R Z1128 u82 82) u88 88),(R (R Z1128 u82 82) u88 88)⟩,⟨Z2009,Z6043,Z2009,Z2009⟩,⟨(R u127 Z2846 127),Z6721,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u1 Z426 1),(R (R Z4058 u22 22) u76 76),(R Z7391 u44 44),(R u1 Z426 1)⟩,⟨Z1362,Z5210,Z1362,Z1362⟩,⟨Z2172,(R Z6191 u82 82),Z2172,Z2172⟩,⟨(R Z3094 u44 44),Z6849,(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨Z671,Z4328,(R (R Z7559 u44 44) u88 88),Z671⟩,⟨Z1500,(R (R Z5406 u22 22) u124 124),Z1500,Z1500⟩,⟨Z2360,Z6406,Z2360,Z2360⟩,⟨(R u127 Z3252 127),Z7033,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z4920 u76 76),Z7711,(R u49 (R u1 Z827 1) 49)⟩,⟨(R u36 Z1770 36),Z5818,(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨(R u113 Z2575 113),Z6580,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3500,Z7126,Z3500,Z3500⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3575,(R Z7166 u44 44),(R u65 Z27 65)⟩,⟨Z965,(R Z4953 u76 76),Z7753,Z965⟩,⟨(R Z1893 u38 38),(R Z5849 u112 112),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R (R u116 (R Z2698 u100 100) 116) u124 124),Z6627,(R (R u116 (R Z2698 u100 100) 116) u124 124),(R (R u116 (R Z2698 u100 100) 116) u124 124)⟩⟩,⟨⟨(R (R (R Z270 u8 8) u22 22) u38 38),Z3761,(R Z7263 u82 82),(R (R (R Z270 u8 8) u22 22) u38 38)⟩,⟨(R (R Z1203 u8 8) u22 22),Z5101,(R (R Z1203 u8 8) u22 22),(R (R Z1203 u8 8) u22 22)⟩,⟨Z2083,(R Z6104 u82 82),Z2083,Z2083⟩,⟨(R u49 Z2917 49),(R Z6757 u82 82),(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨Z492,Z4130,(R Z7463 u44 44),Z492⟩,⟨(R u26 Z1398 26),(R (R Z5325 u22 22) u124 124),(R u26 Z1398 26),(R u26 Z1398 26)⟩,⟨(R Z2214 u44 44),(R Z6230 u82 82),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3188,(R Z6896 u44 44),Z3188,Z3188⟩⟩,⟨⟨Z715,(R Z4508 u124 124),Z7622,Z715⟩,⟨Z1546,(R Z5484 u112 112),Z1546,Z1546⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6454,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u63 Z3272 63),Z7067,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3632,(R Z7195 u82 82),(R u1 Z44 1)⟩,⟨Z1004,(R Z5005 u76 76),(R Z7790 u44 44),Z1004⟩,⟨(R u102 Z1956 102),Z5951,(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨(R u113 Z2745 113),Z6658,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u102 Z293 102),Z3826,(R Z7289 u82 82),(R u102 Z293 102)⟩,⟨(R Z1286 u90 90),(R Z5168 u112 112),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2122,Z6135,Z2122,Z2122⟩,⟨(R u26 Z2978 26),(R Z6794 u88 88),(R u26 Z2978 26),(R u26 Z2978 26)⟩⟩,⟨⟨(R u79 Z556 79),(R Z4262 u22 22),(R Z7505 u88 88),(R u79 Z556 79)⟩,⟨Z1425,(R (R Z5359 u22 22) u112 112),Z1425,Z1425⟩,⟨(R (R (R Z2292 u76 76) u100 100) u124 124),Z6292,(R (R (R Z2292 u76 76) u100 100) u124 124),(R (R (R Z2292 u76 76) u100 100) u124 124)⟩,⟨Z3214,(R Z6946 u88 88),Z3214,Z3214⟩⟩,⟨⟨(R u15 Z737 15),Z4648,Z7653,(R u15 Z737 15)⟩,⟨Z1620,(R Z5650 u124 124),Z1620,Z1620⟩,⟨(R u49 Z2524 49),Z6530,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3352,(R Z7091 u88 88),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3660,(R Z7220 u82 82),(R u65 Z118 65)⟩,⟨Z1071,(R (R Z5047 u76 76) u112 112),(R Z7845 u44 44),Z1071⟩,⟨(R u102 Z1972 102),(R Z6011 u44 44),(R u102 Z1972 102),(R u102 Z1972 102)⟩,⟨(R u102 Z2796 102),(R Z6688 u44 44),(R u102 Z2796 102),(R u102 Z2796 102)⟩⟩,⟨⟨(R u72 Z392 72),Z3874,Z7352,(R u72 Z392 72)⟩,⟨(R u26 Z1303 26),(R Z5193 u22 22),(R u26 Z1303 26),(R u26 Z1303 26)⟩,⟨Z2155,Z6167,Z2155,Z2155⟩,⟨(R u63 Z3031 63),Z6828,(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R u15 Z622 15),(R Z4302 u22 22),(R Z7530 u88 88),(R u15 Z622 15)⟩,⟨Z1480,(R Z5394 u22 22),Z1480,Z1480⟩,⟨Z2342,(R Z6355 u88 88),Z2342,Z2342⟩,⟨(R u63 Z3232 63),Z6978,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u79 Z757 79),(R Z4724 u124 124),Z7677,(R u79 Z757 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5737,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2541,Z6555,Z2541,Z2541⟩,⟨Z3456,Z7112,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3701,(R Z7238 u82 82),(R u1 Z195 1)⟩,⟨Z1141,(R Z5076 u22 22),Z1141,Z1141⟩,⟨Z2016,Z6062,Z2016,Z2016⟩,⟨(R u127 Z2852 127),(R Z6734 u88 88),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4072 u76 76),Z7422,(R u65 Z441 65)⟩,⟨Z1369,(R Z5264 u112 112),Z1369,Z1369⟩,⟨Z2176,(R Z6198 u82 82),Z2176,Z2176⟩,⟨Z3124,Z6862,Z3124,Z3124⟩⟩,⟨⟨Z691,Z4350,Z7567,Z691⟩,⟨(R u26 Z1506 26),(R (R Z5410 u22 22) u124 124),(R u26 Z1506 26),(R u26 Z1506 26)⟩,⟨(R Z2369 u38 38),Z6412,(R Z2369 u38 38),(R Z2369 u38 38)⟩,⟨(R u127 Z3256 127),(R Z7040 u82 82),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R Z4930 u76 76),(R Z7723 u44 44),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1809,Z5827,Z1809,Z1809⟩,⟨(R Z2619 u52 52),Z6587,(R Z2619 u52 52),(R Z2619 u52 52)⟩,⟨Z3512,(R Z7132 u44 44),Z3512,Z3512⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39227 ok39227)
