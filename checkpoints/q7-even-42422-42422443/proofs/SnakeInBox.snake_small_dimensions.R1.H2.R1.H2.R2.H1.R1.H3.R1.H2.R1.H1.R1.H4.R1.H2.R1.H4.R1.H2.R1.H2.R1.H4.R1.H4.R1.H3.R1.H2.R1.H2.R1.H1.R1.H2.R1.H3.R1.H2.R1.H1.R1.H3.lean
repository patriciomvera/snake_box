import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1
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
private def s27355 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 136352529055796) (lf 90117) (lf 90117)) (node (lf 31338833174537) (lf 131953609588780) (lf 31338833174537) (lf 31338833174537)) (node (lf 63228026200147) (lf 1004403883919212594) (lf 63228026200147) (lf 63228026200147)) (node (lf 8121147447) (lf 8117414150532183326740) (lf 8121147447) (lf 8121147447))) (node (node (lf 5033517067) (lf 864786795630952494) (lf 5033517067) (lf 5033517067)) (node (lf 133603213631667) (lf 1135009369000722484) (lf 133603213631667) (lf 133603213631667)) (node (lf 118211661586583) (lf 118760813355082) (lf 118211661586583) (lf 118211661586583)) (node (lf 139105067180221) (lf 8560181056392919564330) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 83418980840614172431630340) (lf 102258474057752) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 33539064487979) (lf 105012487651336) (lf 33539064487979) (lf 33539064487979)) (node (lf 7047258181) (lf 8560036922513145774088) (lf 7047258181) (lf 7047258181)) (node (lf 3309867) (lf 8707746011679214305340) (lf 3309867) (lf 3309867))) (node (node (lf 8117414157133615939724) (lf 927841589265874972) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 565315) (lf 122610043224084) (lf 565315) (lf 565315)) (node (lf 139104396091627) (lf 8560036924712169029644) (lf 139104396091627) (lf 139104396091627)) (lf 3309923))) (node (node (node (lf 873778601320824964) (lf 95667175669784) (lf 873778601320824964) (lf 873778601320824964)) (node (lf 128105521160329) (lf 138552290541612) (lf 128105521160329) (lf 128105521160329)) (node (lf 8929206032956583854226) (lf 891817741928415288) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 13872528070710259417144) (lf 972892978165727252) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 9731940491) (lf 954863186225037366) (lf 9731940491) (lf 9731940491)) (node (lf 64325524299797) (lf 138554572242996) (lf 64325524299797) (lf 64325524299797)) (node (lf 121510733439179) (lf 129756869156972) (lf 121510733439179) (lf 121510733439179)) (node (lf 2056431) (lf 990895278289027120) (lf 2056431) (lf 2056431))) (node (node (lf 12282159239) (lf 16106553368) (lf 12282159239) (lf 12282159239)) (node (lf 35738222026805) (lf 118760074706952) (lf 35738222026805) (lf 35738222026805)) (node (lf 7047274535) (lf 945830694041813000) (lf 7047274535) (lf 7047274535)) (node (lf 3408183) (lf 990910678431400004) (lf 3408183) (lf 3408183))) (node (node (lf 1237135) (lf 1080983767806066716) (lf 1237135) (lf 1237135)) (node (lf 963883583311200390) (lf 1004410480183771174) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 16040911023) (lf 7305739392490930634764) (lf 16040911023) (lf 16040911023)) (lf 3506553))) (node (node (node (lf 13221666949) (lf 113260167823388) (lf 13221666949) (lf 13221666949)) (node (lf 59926672416811) (lf 131953072701486) (lf 59926672416811) (lf 59926672416811)) (node (lf 134704738771155) (lf 1004413780195098684) (lf 134704738771155) (lf 134704738771155)) (node (lf 2056315) (lf 945847186716229670) (lf 2056315) (lf 2056315))) (node (node (lf 13892968591) (lf 119860593033306) (lf 13892968591) (lf 13892968591)) (node (lf 9076653869361651826838) (lf 8043735284817523802176) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 14832853205) (lf 630578717843881992) (lf 14832853205) (lf 14832853205)) (node (lf 3195139) (lf 1099005860212703280) (lf 3195139) (lf 3195139))) (node (node (lf 14698127515) (lf 1117009263874179096) (lf 14698127515) (lf 14698127515)) (node (lf 68723570810925) (lf 122604942131212) (lf 68723570810925) (lf 68723570810925)) (node (lf 136904835915945) (lf 7231970428395444469768) (lf 136904835915945) (lf 136904835915945)) (lf 3178821)) (node (node (lf 105563922071696) (lf 1116985074618105896) (lf 105563922071696) (lf 105563922071696)) (node (lf 1486237360089219082) (lf 882810541734133802) (lf 1486237360089219082) (lf 1486237360089219082)) (node (lf 16443662547) (lf 9002902897670079692812) (lf 16443662547) (lf 16443662547)) (lf 13087408172))) (node (node (node (lf 1122313) (lf 1134999474738790440) (lf 1122313) (lf 1122313)) (node (lf 1071961176664260774) (lf 1080983769014026286) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 134704470204565) (lf 1004423676336767044) (lf 134704470204565) (lf 134704470204565)) (node (lf 2072701) (lf 1044928579018031146) (lf 2072701) (lf 2072701))) (node (node (lf 12013707411) (lf 113260166873112) (lf 12013707411) (lf 12013707411)) (node (lf 66524279119913) (lf 1080981572540874836) (lf 66524279119913) (lf 66524279119913)) (node (lf 876645) (lf 7305577260705321746440) (lf 876645) (lf 876645)) (node (lf 3424537) (lf 8560172056890246201400) (lf 3424537) (lf 3424537))) (node (node (lf 85837127663781805736280084) (lf 954848888547016732) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 516151) (lf 1098983321835044876) (lf 516151) (lf 516151)) (node (lf 7181262891) (lf 8560181037701221892104) (lf 7181262891) (lf 7181262891)) (lf 3490135)) (node (node (lf 88859811120682653817520134) (lf 864786790262095916) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 15906414733) (lf 107764957872176) (lf 15906414733) (lf 15906414733)) (node (lf 112434676543674628493180980) (lf 990873288056373268) (lf 112434676543674628493180980) (lf 112434676543674628493180980)) (lf 107214597963820)))) (node (node (node (node (lf 155659) (lf 981891933633462330) (lf 155659) (lf 155659)) (node (lf 57728186064937) (lf 954865381221548076) (lf 57728186064937) (lf 57728186064937)) (node (lf 102158438020455122562727954) (lf 1004410480989077554) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 16712130775) (lf 7305793440084505690132) (lf 16712130775) (lf 16712130775))) (node (node (lf 13624254603) (lf 131953073455150) (lf 13624254603) (lf 13624254603)) (node (lf 133053122240658) (lf 1116998268757737524) (lf 133053122240658) (lf 133053122240658)) (node (lf 9076798001593970114710) (lf 1062972121162809418) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 139104664395965) (lf 1044932977064558640) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 85771907383428) (lf 16106487832) (lf 85771907383428) (lf 85771907383428)) (node (lf 94905178124558541550665754) (lf 828737102455177224) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 15906709733) (lf 6789167505832317108232) (lf 15906709733) (lf 15906709733)) (node (lf 3211569) (lf 1044953873423073340) (lf 3211569) (lf 3211569))) (node (node (lf 270359) (lf 927843788289163292) (lf 270359) (lf 270359)) (node (lf 1614019) (lf 1098983322371915796) (lf 1614019) (lf 1614019)) (node (lf 16175177957) (lf 7231889365801174908940) (lf 16175177957) (lf 16175177957)) (lf 3260781))) (node (node (node (lf 4630585349) (lf 105562780467224) (lf 4630585349) (lf 4630585349)) (node (lf 90067113590792198824411146) (lf 981902372551442476) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 64327672045651) (lf 118760075100216) (lf 64327672045651) (lf 64327672045651)) (node (lf 136905775456473) (lf 1062968269248233492) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 10537279629) (lf 1135007171320184886) (lf 10537279629) (lf 10537279629)) (node (lf 11363716799950966136852) (lf 1080969475899523126) (lf 11363716799950966136852) (lf 11363716799950966136852)) (node (lf 9224371956933029609626) (lf 1044956072647655516) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 2023647) (lf 118760409694256) (lf 2023647) (lf 2023647))) (node (node (lf 31337759285257) (lf 954863182198259736) (lf 31337759285257) (lf 31337759285257)) (node (lf 33539064504365) (lf 1044940126038065160) (lf 33539064504365) (lf 33539064504365)) (node (lf 16577798375) (lf 1098953083654111240) (lf 16577798375) (lf 16577798375)) (node (lf 3359035) (lf 9003002007648207601732) (lf 3359035) (lf 3359035))) (node (node (lf 1826959) (lf 819747494782402600) (lf 1826959) (lf 1826959)) (node (lf 581701) (lf 1004423674323501094) (lf 581701) (lf 581701)) (node (lf 132507124990184) (lf 9002839847275296391180) (lf 132507124990184) (lf 132507124990184)) (lf 3375485))) (node (node (node (lf 4764803079) (lf 1116978479159509020) (lf 4764803079) (lf 4764803079)) (node (lf 33538393350157) (lf 7084369475098456277038) (lf 33538393350157) (lf 33538393350157)) (node (lf 134704470319301) (lf 1004423675799896124) (lf 134704470319301) (lf 134704470319301)) (node (lf 8389615675) (lf 8560090982201348735014) (lf 8389615675) (lf 8389615675))) (node (node (lf 720655664502898824) (lf 131955623592020) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 31339772813353) (lf 1080981571198697536) (lf 31339772813353) (lf 31339772813353)) (node (lf 14832853149) (lf 7305541231908302716936) (lf 14832853149) (lf 14832853149)) (node (lf 3178765) (lf 9002839868166017318962) (lf 3178765) (lf 3178765))) (node (node (lf 14698111115) (lf 1135026961187029016) (lf 14698111115) (lf 14698111115)) (node (lf 139101174472891) (lf 1004406080392364044) (lf 139101174472891) (lf 139101174472891)) (node (lf 136905372803241) (lf 972880882732335112) (lf 136905372803241) (lf 136905372803241)) (lf 3342661)) (node (node (lf 15369314437) (lf 1080969474959999016) (lf 15369314437) (lf 15369314437)) (node (lf 15772278987) (lf 118760074985514) (lf 15772278987) (lf 15772278987)) (node (lf 16846315731) (lf 747678905225494548) (lf 16846315731) (lf 16846315731)) (lf 107214867136570))) (node (node (node (lf 756683911430455428) (lf 102264245534764) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 35737416622125) (lf 837769590141796404) (lf 35737416622125) (lf 35737416622125)) (node (lf 9002984002601856041108) (lf 1062972120760156228) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 70926889558125) (lf 7305739408983605051434) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 12013756563) (lf 1116978477548142616) (lf 12013756563) (lf 12013756563)) (node (lf 66524816023577) (lf 1135039061720793172) (lf 66524816023577) (lf 66524816023577)) (node (lf 1892581) (lf 8559955857719852957704) (lf 1892581) (lf 1892581)) (node (lf 3490077) (lf 8707755016679445807160) (lf 3490077) (lf 3490077))) (node (node (lf 86322065875085) (lf 1134992876326191132) (lf 86322065875085) (lf 86322065875085)) (node (lf 1564855) (lf 1004396185324437524) (lf 1564855) (lf 1564855)) (node (lf 15906726059) (lf 1044953869933412360) (lf 15906726059) (lf 15906726059)) (lf 3490139)) (node (node (lf 100616656707719) (lf 100059182432300) (lf 100616656707719) (lf 100616656707719)) (node (lf 129755929673868) (lf 115461539381296) (lf 129755929673868) (lf 129755929673868)) (node (lf 139104933028069) (lf 6936777493816350752788) (lf 139104933028069) (lf 139104933028069)) (lf 116561319460908)))) (node (node (node (node (lf 1204357) (lf 131955757334563) (lf 1204357) (lf 1204357)) (node (lf 11342766217) (lf 954868679756480556) (lf 11342766217) (lf 11342766217)) (node (lf 133605361361107) (lf 122610043469874) (lf 133605361361107) (lf 133605361361107)) (node (lf 16577781975) (lf 8560172037099036901396) (lf 16577781975) (lf 16577781975))) (node (node (lf 1155085) (lf 105562780467252) (lf 1155085) (lf 1155085)) (node (lf 31339638579221) (lf 16107814964) (lf 31339638579221) (lf 31339638579221)) (node (lf 136354006221012) (lf 1004423677276291154) (lf 136354006221012) (lf 136354006221012)) (node (lf 1139548161054572732) (lf 945857082320945200) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 954848892909928580) (lf 131953072652312) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 138001394393267) (lf 860290892048072712) (lf 138001394393267) (lf 138001394393267)) (node (lf 16443613413) (lf 972870987127537672) (lf 16443613413) (lf 16443613413)) (node (lf 3195187) (lf 9003056046445689634876) (lf 3195187) (lf 3195187))) (node (node (lf 1319063) (lf 9298023790048298139676) (lf 1319063) (lf 1319063)) (node (lf 1613893) (lf 122606686961702) (lf 1613893) (lf 1613893)) (node (lf 1957999) (lf 828739301008605196) (lf 1957999) (lf 1957999)) (lf 3178869))) (node (node (node (lf 9463472261) (lf 138548129792024) (lf 9463472261) (lf 9463472261)) (node (lf 129205167055019) (lf 1135026961187029036) (lf 129205167055019) (lf 129205167055019)) (node (lf 64327135158293) (lf 1044940129259290680) (lf 64327135158293) (lf 64327135158293)) (node (lf 136905641238713) (lf 8707908119275567382548) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 9731956875) (lf 131953878761530) (lf 9731956875) (lf 9731956875)) (node (lf 93696104730989123407757334) (lf 9150539923744552026166) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 8389369947) (lf 1062977068226936936) (lf 8389369947) (lf 8389369947)) (node (lf 1126035162746568894) (lf 118760543928368) (lf 1126035162746568894) (lf 1126035162746568894))) (node (node (lf 10330428900450345582600) (lf 131954280759320) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 68723570860061) (lf 1099000913752653832) (lf 68723570860061) (lf 68723570860061)) (node (lf 16040911015) (lf 6936804508817045258248) (lf 16040911015) (lf 16040911015)) (node (lf 3522875) (lf 8707908146763358076998) (lf 3522875) (lf 3522875))) (node (node (lf 4362346525) (lf 1134999473395957800) (lf 4362346525) (lf 4362346525)) (node (lf 581641) (lf 1098983323579875366) (lf 581641) (lf 581641)) (node (lf 16175169768) (lf 8707709956493916209164) (lf 16175169768) (lf 16175169768)) (lf 3383707))) (node (node (node (lf 10134560903) (lf 92368640835624) (lf 10134560903) (lf 10134560903)) (node (lf 11068532865973856059404) (lf 7084387489496965791790) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 134705007239381) (lf 1099000917242314812) (lf 134705007239381) (lf 134705007239381)) (node (lf 16980599003) (lf 9002893904764476096550) (lf 16980599003) (lf 16980599003))) (node (node (lf 87970662170760) (lf 131956026245210) (lf 87970662170760) (lf 87970662170760)) (node (lf 35737953558553) (lf 981901280824475732) (lf 35737953558553) (lf 35737953558553)) (node (lf 139103053717661) (lf 8707493781512778776584) (lf 139103053717661) (lf 139103053717661)) (node (lf 3293453) (lf 972880885953560632) (lf 3293453) (lf 3293453))) (node (node (lf 51129237069837) (lf 756690502795198492) (lf 51129237069837) (lf 51129237069837)) (node (lf 138551351550138) (lf 1004413776973873164) (lf 138551351550138) (lf 138551351550138)) (node (lf 1117020816129425576) (lf 9002857859474782650376) (lf 1117020816129425576) (lf 1117020816129425576)) (lf 3342667)) (node (node (lf 15302197380) (lf 1080981569588084776) (lf 15302197380) (lf 15302197380)) (node (lf 14832722117) (lf 1098983323848310826) (lf 14832722117) (lf 14832722117)) (node (lf 2007157) (lf 7231889370199221420052) (lf 2007157) (lf 2007157)) (lf 13086588952))) (node (node (node (lf 92368641532036) (lf 117657408553004) (lf 92368641532036) (lf 92368641532036)) (node (lf 1369129474381430824) (lf 963870381587218484) (lf 1369129474381430824) (lf 1369129474381430824)) (node (lf 65426781003799) (lf 118760544919622) (lf 65426781003799) (lf 65426781003799)) (node (lf 68726792364093) (lf 9002839863767970807850) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 1220629) (lf 819747494782369816) (lf 1220629) (lf 1220629)) (node (lf 136901614297257) (lf 860264503768612872) (lf 136901614297257) (lf 136901614297257)) (node (lf 1925351) (lf 747672308155727880) (lf 1925351) (lf 1925351)) (node (lf 3490079) (lf 1098997068683182136) (lf 3490079) (lf 3490079))) (node (node (lf 121508719763613) (lf 819740897712701468) (lf 121508719763613) (lf 121508719763613)) (node (lf 96718788228421268288241696) (lf 1004403881905946644) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 16846250155) (lf 6789068428839538032652) (lf 16846250155) (lf 16846250155)) (lf 3408225)) (node (node (lf 1035927981531660455) (lf 116553870114860) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 131405532717255) (lf 120959097602096) (lf 131405532717255) (lf 131405532717255)) (node (lf 9298276040563618513108) (lf 8560117993903508357140) (lf 9298276040563618513108) (lf 9298276040563618513108)) (lf 138551552344108)))) (node (node (node (node (lf 1597575) (lf 138554572824700) (lf 1597575) (lf 1597575)) (node (lf 128104447402121) (lf 116562057658412) (lf 128104447402121) (lf 128104447402121)) (node (lf 120410953375891) (lf 860290895269298232) (lf 120410953375891) (lf 120410953375891)) (node (lf 2039929) (lf 8117459186528457113620) (lf 2039929) (lf 2039929))) (node (node (lf 1206988891270258698) (lf 16107307060) (lf 1206988891270258698) (lf 1206988891270258698)) (node (lf 64324987412501) (lf 131955623100468) (lf 64324987412501) (lf 64324987412501)) (node (lf 51133398278219) (lf 120960776134748) (lf 51133398278219) (lf 51133398278219)) (node (lf 1056887) (lf 1062950674377408560) (lf 1056887) (lf 1056887))) (node (node (lf 5838675991) (lf 13824851992) (lf 5838675991) (lf 5838675991)) (node (lf 9224227824150620029082) (lf 891817738707189768) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 2007269) (lf 846751500763267080) (lf 2007269) (lf 2007269)) (node (lf 3375413) (lf 8707755023276515573828) (lf 3375413) (lf 3375413))) (node (node (lf 1269911) (lf 8043735265026314502172) (lf 1269911) (lf 1269911)) (node (lf 1026937276495052932) (lf 1004403883113906214) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 16175194287) (lf 1062926485121531916) (lf 16175194287) (lf 16175194287)) (lf 3375481))) (node (node (node (lf 10000375941) (lf 85771571068956) (lf 10000375941) (lf 10000375941)) (node (lf 128655344099466) (lf 837765192095268910) (lf 128655344099466) (lf 128655344099466)) (node (lf 64327135043605) (lf 1099000916973879352) (lf 64327135043605) (lf 64327135043605)) (node (lf 1121531563521933496) (lf 801731996492890150) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 11745222795) (lf 981890281547448384) (lf 11745222795) (lf 11745222795)) (node (lf 135801968418983) (lf 1135039059707527222) (lf 135801968418983) (lf 135801968418983)) (node (lf 8389369941) (lf 1099008066416705644) (lf 8389369941) (lf 8389369941)) (node (lf 1056889) (lf 127557845188656) (lf 1056889) (lf 1056889))) (node (node (lf 6107389979) (lf 16107814936) (lf 6107389979) (lf 6107389979)) (node (lf 35738221912093) (lf 1004393985764278284) (lf 35738221912093) (lf 35738221912093)) (node (lf 1908841) (lf 8117396129536604045320) (lf 1908841) (lf 1908841)) (node (lf 3440961) (lf 9003056058540317540434) (lf 3440961) (lf 3440961))) (node (node (lf 532513) (lf 864783491727261736) (lf 532513) (lf 532513)) (node (lf 7046995977) (lf 860285396771553322) (lf 7046995977) (lf 7046995977)) (node (lf 8255332403) (lf 8707745985290935238668) (lf 8255332403) (lf 8255332403)) (lf 3539327))) (node (node (node (lf 13355835527) (lf 954855489643642920) (lf 13355835527) (lf 13355835527)) (node (lf 96218744414351) (lf 954876382377836590) (lf 96218744414351) (lf 96218744414351)) (node (lf 134704738771093) (lf 1004413780731969604) (lf 134704738771093) (lf 134704738771093)) (node (lf 16846250203) (lf 8707908129171172032550) (lf 16846250203) (lf 16846250203))) (node (node (lf 5570207763) (lf 138554572406908) (lf 5570207763) (lf 5570207763)) (node (lf 66524279136281) (lf 1117012568180719706) (lf 66524279136281) (lf 66524279136281)) (node (lf 1827031) (lf 666607514862911496) (lf 1827031) (lf 1827031)) (node (lf 3293461) (lf 9002857885863061717048) (lf 3293461) (lf 3293461))) (node (node (lf 51131384569877) (lf 819740897712635932) (lf 51131384569877) (lf 51131384569877)) (node (lf 138551351550108) (lf 1004423672578670604) (lf 138551351550108) (lf 138551351550108)) (node (lf 7449976939) (lf 8560172030501967134728) (lf 7449976939) (lf 7449976939)) (lf 3424597)) (node (node (lf 56628540203047) (lf 1135039058768003112) (lf 56628540203047) (lf 56628540203047)) (node (lf 14832722061) (lf 105015708942384) (lf 14832722061) (lf 14832722061)) (node (lf 66528305913909) (lf 828743699055116308) (lf 66528305913909) (lf 66528305913909)) (lf 107213658423336))) (node (node (node (lf 2885787659) (lf 138548129792044) (lf 2885787659) (lf 2885787659)) (node (lf 63225878470707) (lf 1135007169977434164) (lf 63225878470707) (lf 63225878470707)) (node (lf 135804250415315) (lf 1044957722384859206) (lf 135804250415315) (lf 135804250415315)) (node (lf 139105067245805) (lf 7305793452179133595690) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 46732801155093) (lf 131952669949976) (lf 46732801155093) (lf 46732801155093)) (node (lf 136352328261814) (lf 860278797419986952) (lf 136352328261814) (lf 136352328261814)) (node (lf 1089999768121016514) (lf 7231871349203642138632) (lf 1089999768121016514) (lf 1089999768121016514)) (node (lf 3227943) (lf 9003074058645175894072) (lf 3227943) (lf 3227943))) (node (node (lf 121508719730829) (lf 954848888547082268) (lf 121508719730829) (lf 121508719730829)) (node (lf 869299194305118368) (lf 1004411578487455764) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 1639370194860933164) (lf 8559955859918876213260) (lf 1639370194860933164) (lf 1639370194860933164)) (lf 3539297)) (node (node (lf 1384489) (lf 837769590141796396) (lf 1384489) (lf 1384489)) (node (lf 1071978770998050958) (lf 129757338239024) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 1135041812513980628) (lf 7305757411287486660628) (lf 1135041812513980628) (lf 1135041812513980628)) (lf 13826023476))))) (node (node (node (node (node (lf 155653) (lf 878304194132918326) (lf 155653) (lf 155653)) (node (lf 57728185999399) (lf 1116992771199516716) (lf 57728185999399) (lf 57728185999399)) (node (lf 63228026216531) (lf 860290894866645042) (lf 63228026216531) (lf 63228026216531)) (node (lf 7986667575) (lf 8560136008302017871892) (lf 7986667575) (lf 7986667575))) (node (node (lf 9597722763) (lf 113261375782958) (lf 9597722763) (lf 9597722763)) (node (lf 133602945163411) (lf 954868679756480564) (lf 133602945163411) (lf 133602945163411)) (node (lf 9076798002144061571270) (lf 122610043666506) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 139105067049149) (lf 1098997067743658026) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 83418980840616371454885892) (lf 105557411594264) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 67623924949035) (lf 122604673695752) (lf 67623924949035) (lf 67623924949035)) (node (lf 7852630117) (lf 8707610875103090622472) (lf 7852630117) (lf 7852630117)) (node (lf 3326251) (lf 972886383780216892) (lf 3326251) (lf 3326251))) (node (node (lf 8117414155484147122316) (lf 7822239228152575868956) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 581699) (lf 1004423673115541524) (lf 581699) (lf 581699)) (node (lf 16175177963) (lf 765688905688498188) (lf 16175177963) (lf 16175177963)) (lf 3342691))) (node (node (node (lf 1089541) (lf 9664102424) (lf 1089541) (lf 1089541)) (node (lf 1044936279962468488) (lf 131955623100460) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 8929206034056095482002) (lf 1004411580903374904) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 13872528070710125199416) (lf 8117513229723985657876) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 10537246859) (lf 981884783989309494) (lf 10537246859) (lf 10537246859)) (node (lf 11363464596172608782356) (lf 1135043453861691444) (lf 11363464596172608782356) (lf 11363464596172608782356)) (node (lf 9224371956933029675210) (lf 129757339123820) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 2056415) (lf 1044938474622779440) (lf 2056415) (lf 2056415))) (node (node (lf 14429642887) (lf 136347495333912) (lf 14429642887) (lf 14429642887)) (node (lf 35738222026797) (lf 122610043125768) (lf 35738222026797) (lf 35738222026797)) (node (lf 7449927719) (lf 118756382998536) (lf 7449927719) (lf 7449927719)) (node (lf 3424567) (lf 1044953873959944260) (lf 3424567) (lf 3424567))) (node (node (lf 1564823) (lf 9298140883638609985564) (lf 1564823) (lf 1564823)) (node (lf 1035941177349128326) (lf 1004411579695415334) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 16040714415) (lf 972878683977482252) (lf 16040714415) (lf 16040714415)) (lf 3539321))) (node (node (node (lf 1613957) (lf 954848892573876252) (lf 1613957) (lf 1613957)) (node (lf 33538124898317) (lf 1116988373152989230) (lf 33538124898317) (lf 33538124898317)) (node (lf 119311307530389) (lf 1004418178241675324) (lf 119311307530389) (lf 119311307530389)) (node (lf 8389615731) (lf 118758396264486) (lf 8389615731) (lf 8389615731))) (node (node (lf 7600842263877932630150) (lf 16107815056) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 9076653868811560468630) (lf 1080980471687053376) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 139103053766869) (lf 6789032397843495747592) (lf 139103053766869) (lf 139103053766869)) (node (lf 3285391) (lf 6936804531906789441586) (lf 3285391) (lf 3285391))) (node (node (lf 12550627475) (lf 1135023662652096536) (lf 12550627475) (lf 12550627475)) (node (lf 68723570810909) (lf 1004400582834143244) (lf 68723570810909) (lf 68723570810909)) (node (lf 136905372803301) (lf 7305757404690416893960) (lf 136905372803301) (lf 136905372803301)) (lf 3227973)) (node (node (lf 319523) (lf 1134999473396023336) (lf 319523) (lf 319523)) (node (lf 1486246156182241290) (lf 1004410480452206634) (lf 1486246156182241290) (lf 1486246156182241290)) (node (lf 16443662515) (lf 1044953870201847820) (lf 16443662515) (lf 16443662515)) (lf 107214061830190))) (node (node (node (lf 2751668233) (lf 95667175669804) (lf 2751668233) (lf 2751668233)) (node (lf 1071961176664260750) (lf 9298140893534214635566) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 9003002018649834406084) (lf 1044942878508122180) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 68727732084845) (lf 6936777505910978658346) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 14161191059) (lf 954848888546885656) (lf 14161191059) (lf 14161191059)) (node (lf 66524279119897) (lf 1080983771564163156) (lf 66524279119897) (lf 66524279119897)) (node (lf 942183) (lf 7748299118475156291592) (lf 942183) (lf 942183)) (node (lf 3490073) (lf 8707746009480191049784) (lf 3490073) (lf 3490073))) (node (node (lf 85837127663781805736280076) (lf 963856087935975452) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 516143) (lf 1099000914021089292) (lf 516143) (lf 516143)) (node (lf 16040960235) (lf 8707754990291166740488) (lf 16040960235) (lf 16040960235)) (lf 3359067)) (node (node (lf 100617059377319) (lf 954858784151683116) (lf 100617059377319) (lf 100617059377319)) (node (lf 15906611341) (lf 122608700391472) (lf 15906611341) (lf 15906611341)) (node (lf 139104933028083) (lf 1044916484390125588) (lf 139104933028083) (lf 139104933028083)) (lf 107214866432044)))) (node (node (node (node (lf 77978150488493595035746308) (lf 138552291123324) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 57727649128457) (lf 131953878057004) (lf 57727649128457) (lf 57727649128457)) (node (lf 120410953392339) (lf 1004411580500721714) (lf 120410953392339) (lf 120410953392339)) (node (lf 16712130743) (lf 7748515297854340235284) (lf 16712130743) (lf 16712130743))) (node (node (lf 11476787339) (lf 1116988374764159022) (lf 11476787339) (lf 11476787339)) (node (lf 133053390676114) (lf 1135012667535654964) (lf 133053390676114) (lf 133053390676114)) (node (lf 136903762043093) (lf 1099000918181838922) (lf 136903762043093) (lf 136903762043093)) (node (lf 139104127525053) (lf 846777889042399280) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 954848892909928580) (lf 136347495268376) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 94905178124558541550600218) (lf 860288693024784392) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 16443580645) (lf 6936741458422261956616) (lf 16443580645) (lf 16443580645)) (node (lf 3244337) (lf 1098997068951617596) (lf 3244337) (lf 3244337))) (node (node (lf 221207) (lf 1080966175619760156) (lf 221207) (lf 221207)) (node (lf 1630403) (lf 1099000914557960212) (lf 1630403) (lf 1630403)) (node (lf 16980517101) (lf 7305676342096147333132) (lf 16980517101) (lf 16980517101)) (lf 3309933))) (node (node (node (lf 1409392645) (lf 116557896908824) (lf 1409392645) (lf 1409392645)) (node (lf 90068884478223274941366282) (lf 131955757334572) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 51132995624981) (lf 122610043519032) (lf 51132995624981) (lf 51132995624981)) (node (lf 136905775456441) (lf 1098997066267262996) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 10537246853) (lf 864793392700719162) (lf 10537246853) (lf 10537246853)) (node (lf 1499191) (lf 9150449851752004452406) (lf 1499191) (lf 1499191)) (node (lf 9224371956382669815962) (lf 1044957723861254236) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 2023615) (lf 990899676335603760) (lf 2023615) (lf 2023615))) (node (node (lf 10330428900450345598996) (lf 131953609588760) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 33539064504349) (lf 1044957718224109576) (lf 33539064504349) (lf 33539064504349)) (node (lf 15638257863) (lf 6789203534629336137736) (lf 15638257863) (lf 15638257863)) (node (lf 3391803) (lf 8707908145663846449220) (lf 3391803) (lf 3391803))) (node (node (lf 8191210140627507527822) (lf 864783491727196200) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 7047012421) (lf 1044940128051331110) (lf 7047012421) (lf 7047012421)) (node (lf 132507124990184) (lf 7231970430594467725324) (lf 132507124990184) (lf 132507124990184)) (lf 3391869))) (node (node (node (lf 2617368583) (lf 1134992877669023772) (lf 2617368583) (lf 2617368583)) (node (lf 59927477755949) (lf 7822239238048180518958) (lf 59927477755949) (lf 59927477755949)) (node (lf 117112149942421) (lf 1044940129527726140) (lf 117112149942421) (lf 117112149942421)) (node (lf 8255135803) (lf 8560118003799113007142) (lf 8255135803) (lf 8255135803))) (node (node (lf 720655664502898824) (lf 1117009265485086804) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 31339772813337) (lf 1080983770221985856) (lf 31339772813337) (lf 31339772813337)) (node (lf 139103053766813) (lf 972854494452875272) (lf 139103053766813) (lf 139103053766813)) (node (lf 3195149) (lf 8707709977384637136946) (lf 3195149) (lf 3195149))) (node (node (lf 14698373275) (lf 136355548954648) (lf 14698373275) (lf 14698373275)) (node (lf 139100906021021) (lf 882810539720867852) (lf 139100906021021) (lf 139100906021021)) (node (lf 1117024664621465828) (lf 8117414143935113560072) (lf 1117024664621465828) (lf 1117024664621465828)) (lf 3162443)) (node (node (lf 1376388) (lf 8043735271623384268840) (lf 1376388) (lf 1376388)) (node (lf 14698504331) (lf 122610043404330) (lf 14698504331) (lf 14698504331)) (node (lf 16846315699) (lf 8560036929110215540756) (lf 16846315699) (lf 16846315699)) (lf 107215269789760))) (node (node (node (lf 79174032212100) (lf 105562780467244) (lf 79174032212100) (lf 79174032212100)) (node (lf 35737416622121) (lf 864791188308672564) (lf 35737416622121) (lf 35737416622121)) (node (lf 9003002017000365523092) (lf 1098986074036666436) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 68727329366109) (lf 972878685990748202) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 14161240211) (lf 1134992876326060056) (lf 14161240211) (lf 14161240211)) (node (lf 66524279021593) (lf 1135039062123446362) (lf 66524279021593) (lf 66524279021593)) (node (lf 1925349) (lf 8707529810309797806088) (lf 1925349) (lf 1925349)) (node (lf 3522845) (lf 9002956965054864048184) (lf 3522845) (lf 3522845))) (node (node (lf 103914386186381) (lf 927837191219298332) (lf 103914386186381) (lf 103914386186381)) (node (lf 1564847) (lf 105013292957716) (lf 1564847) (lf 1564847)) (node (lf 16040943819) (lf 8707908112678497615880) (lf 16040943819) (lf 16040943819)) (lf 3539291)) (node (node (lf 127005875314855) (lf 102258474123308) (lf 127005875314855) (lf 127005875314855)) (node (lf 129757137682572) (lf 122609640030256) (lf 129757137682572) (lf 129757137682572)) (node (lf 139104933028053) (lf 6936804515414115024916) (lf 139104933028053) (lf 139104933028053)) (lf 117660831105068)))) (node (node (node (node (lf 1597573) (lf 1135024762163740707) (lf 1597573) (lf 1597573)) (node (lf 15637749927) (lf 131954280759340) (lf 15637749927) (lf 15637749927)) (node (lf 120410819158163) (lf 1044940128856637490) (lf 120410819158163) (lf 120410819158163)) (node (lf 16577781943) (lf 8707745989688981749780) (lf 16577781943) (lf 16577781943))) (node (node (lf 9887652997285959254020) (lf 13825605684) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 64325255864371) (lf 136353267253300) (lf 64325255864371) (lf 64325255864371)) (node (lf 16644776150) (lf 1044957723190165586) (lf 16644776150) (lf 16644776150)) (node (lf 1139548160517701820) (lf 118759604289584) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 116558702747780) (lf 100059182432280) (lf 116558702747780) (lf 116558702747780)) (node (lf 103916399583387) (lf 1004406080123928584) (lf 103916399583387) (lf 103916399583387)) (node (lf 15906676933) (lf 8560054936911655288840) (lf 15906676933) (lf 15906676933)) (node (lf 3277107) (lf 9003074060844199149628) (lf 3277107) (lf 3277107))) (node (node (lf 1319055) (lf 981897978934149148) (lf 1319055) (lf 1319055)) (node (lf 11953940565910645915652) (lf 860285396503117862) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 16175194347) (lf 846753699786522636) (lf 16175194347) (lf 16175194347)) (lf 3277173))) (node (node (node (lf 10000343173) (lf 756690508969213980) (lf 10000343173) (lf 10000343173)) (node (lf 102266259726474) (lf 136355548954668) (lf 102266259726474) (lf 102266259726474)) (node (lf 64327672045637) (lf 1044957721445335096) (lf 64327672045637) (lf 64327672045637)) (node (lf 136905641107641) (lf 9003056024455457079316) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 9731956871) (lf 1135009370343440442) (lf 9731956871) (lf 9731956871)) (node (lf 101717107957927) (lf 1080981570527608886) (lf 101717107957927) (lf 101717107957927)) (node (lf 6241869853) (lf 1062977070374420584) (lf 6241869853) (lf 6241869853)) (node (lf 8658067577) (lf 1044943972181000240) (lf 8658067577) (lf 8658067577))) (node (node (lf 1269787) (lf 1116998268757737496) (lf 1269787) (lf 1269787)) (node (lf 35738221977645) (lf 860268902083624972) (lf 35738221977645) (lf 35738221977645)) (node (lf 16577781959) (lf 7231952413996934955016) (lf 16577781959) (lf 16577781959)) (node (lf 3350935) (lf 1062968273408983122) (lf 3350935) (lf 3350935))) (node (node (lf 270365) (lf 783718697629237288) (lf 270365) (lf 270365)) (node (lf 7047012361) (lf 1099000915765919782) (lf 7047012361) (lf 7047012361)) (node (lf 1990771) (lf 7305793435686459179020) (lf 1990771) (lf 1990771)) (lf 3408255))) (node (node (node (lf 11208302727) (lf 819747500822282280) (lf 11208302727) (lf 11208302727)) (node (lf 1433647) (lf 1080966176827719726) (lf 1433647) (lf 1433647)) (node (lf 121510599237781) (lf 891820491177246788) (lf 121510599237781) (lf 121510599237781)) (node (lf 16980598971) (lf 8560199068592405823526) (lf 16980598971) (lf 16980598971))) (node (node (lf 87970662154376) (lf 1117012564019970138) (lf 87970662154376) (lf 87970662154376)) (node (lf 66524816023607) (lf 131955624099924) (lf 66524816023607) (lf 66524816023607)) (node (lf 16980353181) (lf 9002641686692668473352) (lf 16980353181) (lf 16980353181)) (node (lf 3326221) (lf 8117414170323392626744) (lf 3326221) (lf 3326221))) (node (node (lf 18143888187405) (lf 7822176177757792567324) (lf 18143888187405) (lf 18143888187405)) (node (lf 1135012671898730652) (lf 1004418175020449804) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 1117024664621465768) (lf 7305793433487435923464) (lf 1117024664621465768) (lf 1117024664621465768)) (lf 3162451)) (node (node (lf 1867908) (lf 1080983768611373096) (lf 1867908) (lf 1867908)) (node (lf 15906463941) (lf 1099000916034355242) (lf 15906463941) (lf 15906463941)) (node (lf 68727597867109) (lf 972870987932844052) (lf 68727597867109) (lf 68727597867109)) (lf 878294296783290396))) (node (node (node (lf 1138699) (lf 119856431841324) (lf 1138699) (lf 1138699)) (node (lf 1369129474381414440) (lf 981884780365135924) (lf 1369129474381414440) (lf 1369129474381414440)) (node (lf 1540295949585891350) (lf 122610043633734) (lf 1540295949585891350) (lf 1540295949585891350)) (node (lf 114852675792889672658288700) (lf 7231970447087142141994) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 15944596496403) (lf 864783491727163416) (lf 15944596496403) (lf 15944596496403)) (node (lf 136902151184553) (lf 1004379691844468744) (lf 136902151184553) (lf 136902151184553)) (node (lf 1990887) (lf 6567788562548890320904) (lf 1990887) (lf 1990887)) (node (lf 3522847) (lf 8707854095871248138296) (lf 3522847) (lf 3522847))) (node (node (lf 103914386137229) (lf 837755296490618908) (lf 103914386137229) (lf 103914386137229)) (node (lf 96718788228421268288176160) (lf 1004406080929234964) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 15772246187) (lf 6936642381429482881036) (lf 15772246187) (lf 15772246187)) (lf 3440993)) (node (node (lf 1035923583082487942) (lf 16106553388) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 113813078204559) (lf 127556167467056) (lf 113813078204559) (lf 113813078204559)) (node (lf 1135043461982863588) (lf 8707691946493453205524) (lf 1135043461982863588) (lf 1135043461982863588)) (lf 107214061076526)))) (node (node (node (node (lf 1204363) (lf 85771570872344) (lf 1204363) (lf 1204363)) (node (lf 12416524425) (lf 117661569302572) (lf 12416524425) (lf 12416524425)) (node (lf 8929206034056162730178) (lf 1004406083345154104) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 66528306077753) (lf 8560181044298291658772) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 9887652997285959254020) (lf 136349106503732) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 33538930286613) (lf 131956025802804) (lf 33538930286613) (lf 33538930286613)) (node (lf 50033349713947) (lf 122610312216668) (lf 50033349713947) (lf 50033349713947)) (node (lf 1007735) (lf 1098979471933243440) (lf 1007735) (lf 1007735))) (node (node (lf 5838921751) (lf 116553870114840) (lf 5838921751) (lf 5838921751)) (node (lf 9224227824150619963546) (lf 1004411577682149384) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1876165) (lf 882780298319101960) (lf 1876165) (lf 1876165)) (node (lf 3391797) (lf 972892981386952772) (lf 3391797) (lf 3391797))) (node (node (lf 1269903) (lf 1080980469271134236) (lf 1269903) (lf 1269903)) (node (lf 1630279) (lf 860290894061338662) (lf 1630279) (lf 1630279)) (node (lf 16040943823) (lf 6789203536828359393292) (lf 16040943823) (lf 16040943823)) (lf 3408249))) (node (node (node (lf 1155205) (lf 819740903752515612) (lf 1155205) (lf 1155205)) (node (lf 1053944579064422538) (lf 864786790262145070) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 12544308438262509764628) (lf 882810542942093372) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 1121531563521802424) (lf 828753594659766310) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 13892706443) (lf 131954281414720) (lf 13892706443) (lf 13892706443)) (node (lf 7010591510958326464662) (lf 1080969476167958586) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 6241820701) (lf 5460866824533992112136) (lf 6241820701) (lf 6241820701)) (node (lf 8658034753) (lf 134154915053616) (lf 8658034753) (lf 8658034753))) (node (node (lf 10537361555) (lf 138552290541592) (lf 10537361555) (lf 10537361555)) (node (lf 68723839311917) (lf 860280996711710732) (lf 68723839311917) (lf 68723839311917)) (node (lf 8121032745) (lf 8560117987306438590472) (lf 8121032745) (lf 8121032745)) (node (lf 3506497) (lf 1098999269853921372) (lf 3506497) (lf 3506497))) (node (node (lf 10805813393) (lf 954855485616848936) (lf 10805813393) (lf 10805813393)) (node (lf 860169) (lf 860288695306485802) (lf 860169) (lf 860169)) (node (lf 7718199347) (lf 9002893890470824935436) (lf 7718199347) (lf 7718199347)) (lf 13087408152))) (node (node (node (lf 11208417415) (lf 981877087407915048) (lf 11208417415) (lf 11208417415)) (node (lf 131403384971431) (lf 1080980470479093806) (lf 131403384971431) (lf 131403384971431)) (node (lf 134705007206597) (lf 945863686705791044) (lf 134705007206597) (lf 134705007206597)) (node (lf 16846250171) (lf 9003056034351061729318) (lf 16846250171) (lf 16846250171))) (node (node (lf 5570453523) (lf 1135043455203901560) (lf 5570453523) (lf 5570453523)) (node (lf 35737953542169) (lf 1135026966690234458) (lf 35737953542169) (lf 35737953542169)) (node (lf 1827023) (lf 6789068426640514777096) (lf 1827023) (lf 1827023)) (node (lf 3326229) (lf 7305793459875714990136) (lf 3326229) (lf 3326229))) (node (node (lf 51131384569869) (lf 837755296490553372) (lf 51131384569869) (lf 51131384569869)) (node (lf 1564735) (lf 1044940126306500620) (lf 1564735) (lf 1564735)) (node (lf 8255283307) (lf 8707745983091911983112) (lf 8255283307) (lf 8255283307)) (lf 3359063)) (node (node (lf 56628003266567) (lf 95661001654316) (lf 56628003266567) (lf 56628003266567)) (node (lf 15906463885) (lf 122607894986800) (lf 15906463885) (lf 15906463885)) (node (lf 68727329169461) (lf 846758097833033748) (lf 68727329169461) (lf 68727329169461)) (lf 1135014319756378152))) (node (node (node (lf 5033271307) (lf 95667175718958) (lf 5033271307) (lf 5033271307)) (node (lf 92487031301390908245950482) (lf 113262180384820) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 119311441748119) (lf 1062972120894373958) (lf 119311441748119) (lf 119311441748119)) (node (lf 139105067245789) (lf 8560172049193664806954) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 29139004465157) (lf 1116985074618007576) (lf 29139004465157) (lf 29139004465157)) (node (lf 136351858475176) (lf 1004393985495842824) (lf 136351858475176) (lf 136351858475176)) (node (lf 1876069) (lf 7453232278088559411208) (lf 1876069) (lf 1876069)) (node (lf 3309863) (lf 7305793462074738245692) (lf 3309863) (lf 3309863))) (node (node (lf 6936696433977169445004) (lf 131951864741916) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 106115624304824) (lf 1004413777510744084) (lf 106115624304824) (lf 106115624304824)) (node (lf 1639378441399517228) (lf 8707529812508821061644) (lf 1639378441399517228) (lf 1639378441399517228)) (lf 3162467)) (node (node (lf 31339370061863) (lf 864791188308672556) (lf 31339370061863) (lf 31339370061863)) (node (lf 1071978770998018190) (lf 134153237332016) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 1135043461982748884) (lf 7453331363877431509012) (lf 1135043461982748884) (lf 1135043461982748884)) (lf 16106553379))))) (node (node (node (node (node (lf 286725) (lf 981891933365026870) (lf 286725) (lf 286725)) (node (lf 57727112241161) (lf 1135007169977434156) (lf 57727112241161) (lf 57727112241161)) (node (lf 102158438020456222141603906) (lf 1004406082942500914) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 16712130803) (lf 8707709960891962720276) (lf 16712130803) (lf 16712130803))) (node (node (lf 10403029131) (lf 954858788178526254) (lf 10403029131) (lf 10403029131)) (node (lf 102266796662930) (lf 981890277923356724) (lf 102266796662930) (lf 102266796662930)) (node (lf 9076798002144061571222) (lf 1044946177043005514) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 139104664527069) (lf 8707908131370195288106) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 117108525670547) (lf 13824786456) (lf 117108525670547) (lf 117108525670547)) (node (lf 94902964506261946789871642) (lf 860285394489851912) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 7315693637) (lf 9002758780282980319240) (lf 7315693637) (lf 7315693637)) (node (lf 3440941) (lf 8707755018878469062716) (lf 3440941) (lf 3440941))) (node (node (lf 8117414157133615890572) (lf 8043600157037493141532) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 614467) (lf 1044957719029415956) (lf 614467) (lf 614467)) (node (lf 16980484331) (lf 6789167508031340363788) (lf 16980484331) (lf 16980484331)) (lf 3178861))) (node (node (node (lf 872488965) (lf 100065222246424) (lf 872488965) (lf 872488965)) (node (lf 1400875) (lf 1117009263874179116) (lf 1400875) (lf 1400875)) (node (lf 1744981) (lf 1004413779926663224) (lf 1744981) (lf 1744981)) (node (lf 136905775554793) (lf 9002956945263654748180) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 86321394720901) (lf 131953610326070) (lf 86321394720901) (lf 86321394720901)) (node (lf 11363716799950966136882) (lf 7822257256844736544822) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 8191345281055680184474) (lf 134154915668084) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 2056383) (lf 1098981670956531760) (lf 2056383) (lf 2056383))) (node (node (lf 14429905047) (lf 138546787024920) (lf 14429905047) (lf 14429905047)) (node (lf 35738222026781) (lf 990896930509520904) (lf 35738222026781) (lf 35738222026781)) (node (lf 6912794663) (lf 1044909887320358920) (lf 6912794663) (lf 6912794663)) (node (lf 3506487) (lf 1062968272469459012) (lf 3506487) (lf 3506487))) (node (node (lf 1826967) (lf 1135039057962696732) (lf 1826967) (lf 1826967)) (node (lf 1035945575395639430) (lf 1004418176765280294) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 8855513644349823500462) (lf 8560117989505461846028) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3187075))) (node (node (node (lf 1105927) (lf 981870490338148380) (lf 1105927) (lf 1105927)) (node (lf 59927477723179) (lf 1135002771930906670) (lf 59927477723179) (lf 59927477723179)) (node (lf 134705007206611) (lf 118760075132988) (lf 134705007206611) (lf 134705007206611)) (node (lf 8389615723) (lf 1044926379994775590) (lf 8389615723) (lf 8389615723))) (node (node (lf 79724190736521) (lf 136353267449976) (lf 79724190736521) (lf 79724190736521)) (node (lf 1515577) (lf 9150539929242110165056) (lf 1515577) (lf 1515577)) (node (lf 121510733455517) (lf 6936606350433440595976) (lf 121510733455517) (lf 121510733455517)) (node (lf 3293443) (lf 8117396152626348228658) (lf 3293443) (lf 3293443))) (node (node (lf 14698111123) (lf 131955757334552) (lf 14698111123) (lf 14698111123)) (node (lf 68723570745373) (lf 860288693293219852) (lf 68723570745373) (lf 68723570745373)) (node (lf 132506789388457) (lf 7453331357280361742344) (lf 132506789388457) (lf 132506789388457)) (lf 3260741)) (node (node (lf 352291) (lf 9150404808059149271080) (lf 352291) (lf 352291)) (node (lf 12175328519691862294538) (lf 1004411579963850794) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 16577880275) (lf 1098997065730392076) (lf 16577880275) (lf 16577880275)) (lf 13087408180))) (node (node (node (lf 92918464454791) (lf 9664102444) (lf 92918464454791) (lf 92918464454791)) (node (lf 1071961176664227982) (lf 1117024660661141550) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 8117540287063797563540) (lf 1044957722250641476) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 68727732019293) (lf 9002812842170206535722) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 12013723795) (lf 981870486713761816) (lf 12013723795) (lf 12013723795)) (node (lf 35737953443865) (lf 9298140914424935563348) (lf 35737953443865) (lf 35737953443865)) (node (lf 942187) (lf 972858892499451912) (lf 942187) (lf 942187)) (node (lf 3391773) (lf 9002893914660080746552) (lf 3391773) (lf 3391773))) (node (node (lf 85837127663780156267462668) (lf 981870486713892892) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 1581247) (lf 860278798225293332) (lf 1581247) (lf 1581247)) (node (lf 16846266603) (lf 8560235080896750436360) (lf 16846266603) (lf 16846266603)) (lf 3391835)) (node (node (lf 96218610196615) (lf 131953072652332) (lf 96218610196615) (lf 96218610196615)) (node (lf 129757137682628) (lf 111063492804656) (lf 129757137682628) (lf 129757137682628)) (node (lf 136905641320661) (lf 1098959680723877908) (lf 136905641320661) (lf 136905641320661)) (lf 107215269134380)))) (node (node (node (node (lf 1106053) (lf 131955623100451) (lf 1106053) (lf 1106053)) (node (lf 57728185999369) (lf 1135009369000722476) (lf 57728185999369) (lf 57728185999369)) (node (lf 133605092925651) (lf 1004418177570586674) (lf 133605092925651) (lf 133605092925651)) (node (lf 16577880279) (lf 972885281584218132) (lf 16577880279) (lf 16577880279))) (node (node (lf 11476885643) (lf 1135002773273673774) (lf 11476885643) (lf 11476885643)) (node (lf 1089973376620322962) (lf 116562057658420) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 136354006221012) (lf 118761350226002) (lf 136354006221012) (lf 136354006221012)) (node (lf 1139548161054703836) (lf 882806686598234160) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 116558702747794) (lf 138546786959384) (lf 116558702747794) (lf 116558702747794)) (node (lf 103916399648939) (lf 1004403881100640264) (lf 103916399648939) (lf 103916399648939)) (node (lf 15638241477) (lf 7231889363602151653384) (lf 15638241477) (lf 15638241477)) (node (lf 3326257) (lf 8560280145480326545468) (lf 3326257) (lf 3326257))) (node (node (lf 10551816850932691550222) (lf 7822284264148849655836) (lf 10551816850932691550222) (lf 10551816850932691550222)) (node (lf 1663171) (lf 860280998456541222) (lf 1663171) (lf 1663171)) (node (lf 16980484325) (lf 8560054939110678544396) (lf 16980484325) (lf 16980484325)) (lf 3342701))) (node (node (node (lf 4630618117) (lf 16107307032) (lf 4630618117) (lf 4630618117)) (node (lf 90068884532266470469812234) (lf 131956025802796) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 64327135158341) (lf 990896933730746424) (lf 64327135158341) (lf 64327135158341)) (node (lf 136905775325369) (lf 8560280123490093989908) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 702640716170477700) (lf 954865385248292922) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 31339772796967) (lf 131955221250102) (lf 31339772796967) (lf 31339772796967)) (node (lf 1810525) (lf 1062972122370768988) (lf 1810525) (lf 1810525)) (node (lf 1958111) (lf 1044942872669356080) (lf 1958111) (lf 1958111))) (node (node (lf 10330428896601853558792) (lf 1116992771199516696) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 68723570860085) (lf 1062972116733624328) (lf 68723570860085) (lf 68723570860085)) (node (lf 15638257831) (lf 6936777487219280986120) (lf 15638257831) (lf 15638257831)) (node (lf 3440955) (lf 9003056050843736145988) (lf 3440955) (lf 3440955))) (node (node (lf 1318945) (lf 131952669982760) (lf 1318945) (lf 1318945)) (node (lf 4765294601) (lf 1044957720237375526) (lf 4765294601) (lf 4765294601)) (node (lf 16175186156) (lf 7305757406889440149516) (lf 16175186156) (lf 16175186156)) (lf 3416479))) (node (node (node (lf 4765048839) (lf 92368640770088) (lf 4765048839) (lf 4765048839)) (node (lf 59926672416781) (lf 1080963977804431406) (lf 59926672416781) (lf 59926672416781)) (node (lf 134704470319253) (lf 1044957721713770556) (lf 134704470319253) (lf 134704470319253)) (node (lf 16980599027) (lf 8560136018197622521894) (lf 16980599027) (lf 16980599027))) (node (node (lf 79724123619464) (lf 1135023663994601556) (lf 79724123619464) (lf 79724123619464)) (node (lf 66524279136309) (lf 1117024661869101120) (lf 66524279136309) (lf 66524279136309)) (node (lf 16980353237) (lf 8117197971152999383048) (lf 16980353237) (lf 16980353237)) (node (lf 3244301) (lf 9002857882564526833714) (lf 3244301) (lf 3244301))) (node (node (lf 1286173) (lf 1135043453861691416) (lf 1286173) (lf 1286173)) (node (lf 139101174472861) (lf 1004410478438940684) (lf 139101174472861) (lf 139101174472861)) (node (lf 9150666052579048063144) (lf 8560136001704948105224) (lf 9150666052579048063144) (lf 9150666052579048063144)) (lf 3244363)) (node (node (lf 1867944) (lf 1080980470076440616) (lf 1867944) (lf 1867944)) (node (lf 129206509461643) (lf 1044940128319766570) (lf 129206509461643) (lf 129206509461643)) (node (lf 16309182643) (lf 9002758786880050085908) (lf 16309182643) (lf 16309182643)) (lf 119859854835802))) (node (node (node (lf 92368171745412) (lf 13825605676) (lf 92368171745412) (lf 92368171745412)) (node (lf 35737416605737) (lf 113261911916596) (lf 35737416605737) (lf 35737416605737)) (node (lf 9003002018649834291348) (lf 1099000917779185732) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 68727329366077) (lf 8560118005998136262698) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 14161436819) (lf 92361929850904) (lf 14161436819) (lf 14161436819)) (node (lf 106115288719529) (lf 1135043461646352504) (lf 106115288719529) (lf 106115288719529)) (node (lf 1990885) (lf 9002677715489687502856) (lf 1990885) (lf 1990885)) (node (lf 3359007) (lf 1044953873154637880) (lf 3359007) (lf 3359007))) (node (node (lf 103914654638229) (lf 1080959578549895196) (lf 103914654638229) (lf 103914654638229)) (node (lf 1581121) (lf 122605479002132) (lf 1581121) (lf 1581121)) (node (lf 16040943787) (lf 9003056017858387312648) (lf 16040943787) (lf 16040943787)) (lf 3318163)) (node (node (lf 100617059360903) (lf 105557411659820) (lf 100617059360903) (lf 100617059360903)) (node (lf 1062970471896088716) (lf 14497079344) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 136905641205973) (lf 7231952420594004721684) (lf 136905641205973) (lf 136905641205973)) (lf 119859854393388)))) (node (node (node (node (lf 1138823) (lf 1135026961187029027) (lf 1138823) (lf 1138823)) (node (lf 101716168335497) (lf 1116998268757737516) (lf 101716168335497) (lf 101716168335497)) (node (lf 133604958691475) (lf 1044957721042681906) (lf 133604958691475) (lf 133604958691475)) (node (lf 16577650871) (lf 9002893894868871446548) (lf 16577650871) (lf 16577650871))) (node (node (lf 1206980094170578948) (lf 116557896908852) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 33538661834773) (lf 138552290541620) (lf 33538661834773) (lf 33538661834773)) (node (lf 16644776148) (lf 1062972121699680338) (lf 16644776148) (lf 16644776148)) (node (lf 1139544861982818492) (lf 990893079265738800) (lf 1139544861982818492) (lf 1139544861982818492))) (node (node (lf 1237015) (lf 102258474123288) (lf 1237015) (lf 1237015)) (node (lf 138001394393259) (lf 882810539452432392) (lf 138001394393259) (lf 138001394393259)) (node (lf 1941733) (lf 801715503818473480) (lf 1941733) (lf 1941733)) (node (lf 3309875) (lf 972886384317087812) (lf 3309875) (lf 3309875))) (node (node (lf 1564833) (lf 131955221037084) (lf 1564833) (lf 1564833)) (node (lf 15369674949) (lf 1004400584578973734) (lf 15369674949) (lf 15369674949)) (node (lf 16175194343) (lf 990868890009862156) (lf 16175194343) (lf 16175194343)) (lf 3309941))) (node (node (node (lf 1122437) (lf 85771571003420) (lf 1122437) (lf 1122437)) (node (lf 128655344124075) (lf 138554572242988) (lf 128655344124075) (lf 128655344124075)) (node (lf 51132995510293) (lf 1062954527768805432) (lf 51132995510293) (lf 51132995510293)) (node (lf 136904835801273) (lf 9003074038853966594068) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 11745239183) (lf 954868683783176256) (lf 11745239183) (lf 11745239183)) (node (lf 135802102669491) (lf 1080983769550897206) (lf 135802102669491) (lf 135802102669491)) (node (lf 51133398294557) (lf 1099005867393450088) (lf 51133398294557) (lf 51133398294557)) (node (lf 1056893) (lf 1044950569250865200) (lf 1056893) (lf 1056893))) (node (node (lf 3959660571) (lf 1135012667535654936) (lf 3959660571) (lf 3959660571)) (node (lf 35738221977629) (lf 1004384090159480844) (lf 35738221977629) (lf 35738221977629)) (node (lf 16577781927) (lf 7748461248061741924360) (lf 16577781927) (lf 16577781927)) (node (lf 3375425) (lf 1098997070428012626) (lf 3375425) (lf 3375425))) (node (node (lf 4362346521) (lf 1080959579355201576) (lf 4362346521) (lf 4362346521)) (node (lf 860229) (lf 105014769352746) (lf 860229) (lf 860229)) (node (lf 7852679251) (lf 972885281047347212) (lf 7852679251) (lf 7852679251)) (lf 3441023))) (node (node (node (lf 13355786375) (lf 837761899331797032) (lf 13355786375) (lf 13355786375)) (node (lf 26941189349415) (lf 9297996778346138517550) (lf 26941189349415) (lf 26941189349415)) (node (lf 134704738771141) (lf 1004411581708681284) (lf 134704738771141) (lf 134704738771141)) (node (lf 16846315739) (lf 8560235097389424853030) (lf 16846315739) (lf 16846315739))) (node (node (lf 1204243) (lf 1135026962529484890) (lf 1204243) (lf 1204243)) (node (lf 31339772715033) (lf 1135023668155351124) (lf 31339772715033) (lf 31339772715033)) (node (lf 1135028616763703452) (lf 6124985639985762959368) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 3178773) (lf 8560136028093227171896) (lf 3178773) (lf 3178773))) (node (node (lf 33537050976269) (lf 1080956280014962716) (lf 33537050976269) (lf 33537050976269)) (node (lf 1135012671898730652) (lf 118760074739724) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 1117024664621449384) (lf 7748515291257270468616) (lf 1117024664621449384) (lf 1117024664621449384)) (lf 3227987)) (node (node (lf 1368103) (lf 9298140890235679752232) (lf 1368103) (lf 1368103)) (node (lf 13624713357) (lf 105015306240048) (lf 13624713357) (lf 13624713357)) (node (lf 68727597867093) (lf 8560054943508725055508) (lf 68727597867093) (lf 68727597867093)) (lf 107212853051420))) (node (node (node (lf 1006739467) (lf 16107307052) (lf 1006739467) (lf 1006739467)) (node (lf 1466419) (lf 131953609588788) (lf 1466419) (lf 1466419)) (node (lf 1540295949585793046) (lf 1004423676470984774) (lf 1540295949585793046) (lf 1540295949585793046)) (node (lf 114852675792889672121417788) (lf 8560136020396645777450) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 29139004497941) (lf 113260972277784) (lf 29139004497941) (lf 29139004497941)) (node (lf 105565532897448) (lf 860268901815189512) (lf 105565532897448) (lf 105565532897448)) (node (lf 1990891) (lf 6789149491433807593480) (lf 1990891) (lf 1990891)) (node (lf 3162407) (lf 8707908139066776682552) (lf 3162407) (lf 3162407))) (node (node (lf 121506572181645) (lf 864776894657495068) (lf 121506572181645) (lf 121506572181645)) (node (lf 96718788228421268019740704) (lf 882810540257738772) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 1941613) (lf 7231790286609372577804) (lf 1941613) (lf 1941613)) (lf 3490145)) (node (node (lf 1035927981128999046) (lf 136347495333932) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 1071978770998051014) (lf 127558314950704) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 1135043461982863572) (lf 9002839851673342902292) (lf 1135043461982863572) (lf 1135043461982863572)) (lf 981891932828155950)))) (node (node (node (node (lf 1597579) (lf 92368640737304) (lf 1597579) (lf 1597579)) (node (lf 15637881001) (lf 16107814956) (lf 15637881001) (lf 15637881001)) (node (lf 8043744303020015894674) (lf 882810542673657912) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 13872528070710259515448) (lf 9002902902068126203924) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 1206988891270258692) (lf 138548129792052) (lf 1206988891270258692) (lf 1206988891270258692)) (node (lf 64325524332597) (lf 1117012562409111604) (lf 64325524332597) (lf 64325524332597)) (node (lf 12765696388745191374874) (lf 127557845901416) (lf 12765696388745191374874) (lf 12765696388745191374874)) (node (lf 14093889000144529899582) (lf 882808885621522480) (lf 14093889000144529899582) (lf 14093889000144529899582))) (node (node (lf 12282159251) (lf 117653515960344) (lf 12282159251) (lf 12282159251)) (node (lf 9224227823600260169882) (lf 1004413776705437704) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1892455) (lf 891787497708060680) (lf 1892455) (lf 1892455)) (node (lf 3424565) (lf 8560235113882099269700) (lf 3424565) (lf 3424565))) (node (node (lf 1564827) (lf 9298113862040845713436) (lf 1564827) (lf 1564827)) (node (lf 127008023109831) (lf 1004406082137194534) (lf 127008023109831) (lf 127008023109831)) (node (lf 16040943791) (lf 6936804511016068513804) (lf 16040943791) (lf 16040943791)) (lf 3424633))) (node (node (node (lf 13221601413) (lf 837755302262030364) (lf 13221601413) (lf 13221601413)) (node (lf 33538393350187) (lf 954858784151732270) (lf 33538393350187) (lf 33538393350187)) (node (lf 121510599237843) (lf 1004410481660166204) (lf 121510599237843) (lf 121510599237843)) (node (lf 1121531562716496056) (lf 846767993437683750) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 11745222791) (lf 1116998270368809024) (lf 11745222791) (lf 11745222791)) (node (lf 9076653869361651925158) (lf 1080980471284400186) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 8389369885) (lf 6124949611188743929864) (lf 8389369885) (lf 8389369885)) (node (lf 1056833) (lf 1098999263142838320) (lf 1056833) (lf 1056833))) (node (node (lf 10537361547) (lf 981901273039798296) (lf 10537361547) (lf 10537361547)) (node (lf 68723839311901) (lf 1004396184787566604) (lf 68723839311901) (lf 68723839311901)) (node (lf 136905372803303) (lf 8707691939896383438856) (lf 136905372803303) (lf 136905372803303)) (node (lf 3522881) (lf 1099005866923688040) (lf 3522881) (lf 3522881))) (node (node (lf 12953329821) (lf 963862685005807656) (lf 12953329821) (lf 12953329821)) (node (lf 1663051) (lf 1004403883382341674) (lf 1663051) (lf 1663051)) (node (lf 16577896691) (lf 8560181039900245147660) (lf 16577896691) (lf 16577896691)) (lf 107212853870620))) (node (node (node (lf 13355901063) (lf 131952670801960) (lf 13355901063) (lf 13355901063)) (node (lf 131403384971407) (lf 9150539919346505515054) (lf 131403384971407) (lf 131403384971407)) (node (lf 121510330671253) (lf 1004418178778546244) (lf 121510330671253) (lf 121510330671253)) (node (lf 16846119099) (lf 828755793683021866) (lf 16846119099) (lf 16846119099))) (node (node (lf 10134659219) (lf 85764859985944) (lf 10134659219) (lf 10134659219)) (node (lf 66524816023605) (lf 136355549659256) (lf 66524816023605) (lf 66524816023605)) (node (lf 193522637176864) (lf 6936642379230459625480) (lf 193522637176864) (lf 193522637176864)) (node (lf 3375385) (lf 7748515317645549535288) (lf 3375385) (lf 3375385))) (node (node (lf 85835946946058649289785356) (lf 864776894657429532) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 532543) (lf 1044957718492545036) (lf 532543) (lf 532543)) (node (lf 7315742795) (lf 9002893888271801679880) (lf 7315742795) (lf 7315742795)) (lf 3408215)) (node (node (lf 56628540137479) (lf 819750793317302316) (lf 56628540137479) (lf 56628540137479)) (node (lf 15906611397) (lf 105015977410608) (lf 15906611397) (lf 15906611397)) (node (lf 112434676557187077582389332) (lf 882786895388868628) (lf 112434676557187077582389332) (lf 112434676557187077582389332)) (lf 107214061027372))) (node (node (node (lf 2885804043) (lf 819750799357165614) (lf 2885804043) (lf 2885804043)) (node (lf 92487031319405306755432466) (lf 131953878057012) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 135804250415303) (lf 1099000917913403462) (lf 135804250415303) (lf 135804250415303)) (node (lf 139105067245757) (lf 8707746001783609655338) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 46732801187861) (lf 3490021400) (lf 46732801187861) (lf 46732801187861)) (node (lf 136352328261800) (lf 860280996443275272) (lf 136352328261800) (lf 136352328261800)) (node (lf 7315726437) (lf 7748380183268449107976) (lf 7315726437) (lf 7315726437)) (node (lf 3162411) (lf 972885284268572732) (lf 3162411) (lf 3162411))) (node (node (lf 8117288054694580748428) (lf 1116978477548339228) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 106115624304800) (lf 1004418175557320724) (lf 106115624304800) (lf 106115624304800)) (node (lf 13429788191944845590572) (lf 9002677717688710758412) (lf 13429788191944845590572) (lf 13429788191944845590572)) (lf 3228003)) (node (node (lf 26940786663433) (lf 113261911916588) (lf 26940786663433) (lf 26940786663433)) (node (lf 1728595) (lf 134155384815664) (lf 1728595) (lf 1728595)) (node (lf 2023543) (lf 7748479269057321205780) (lf 2023543) (lf 2023543)) (lf 16106676276))))) (node (node (node (node (node (lf 548869) (lf 131954483052598) (lf 548869) (lf 548869)) (node (lf 31339370061833) (lf 864793387331960876) (lf 31339370061833) (lf 31339370061833)) (node (lf 102158438002440724053245970) (lf 882810542271004722) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16712130791) (lf 9002857866071852417044) (lf 16712130791) (lf 16712130791))) (node (node (lf 11476770955) (lf 981880385942798382) (lf 11476770955) (lf 11476770955)) (node (lf 133053390700723) (lf 131954280759348) (lf 133053390700723) (lf 133053390700723)) (node (lf 9076798002144061472918) (lf 1044957722653294666) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 139104664527037) (lf 828760191729549360) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 117108525670533) (lf 116553870049304) (lf 117108525670533) (lf 117108525670533)) (node (lf 94905178124558541550665770) (lf 1004400582565707784) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 7852564549) (lf 765686706665242632) (lf 7852564549) (lf 7852564549)) (node (lf 3178801) (lf 8560199080687033729084) (lf 3178801) (lf 3178801))) (node (node (lf 270363) (lf 1080963976596471836) (lf 270363) (lf 270363)) (node (lf 680003) (lf 1062972117538930708) (lf 680003) (lf 680003)) (node (lf 139104396091621) (lf 6936741460621285212172) (lf 139104396091621) (lf 139104396091621)) (lf 3244397))) (node (node (node (lf 1409359877) (lf 102264245534744) (lf 1409359877) (lf 1409359877)) (node (lf 32438747504683) (lf 1135023662652096556) (lf 32438747504683) (lf 32438747504683)) (node (lf 51132995625029) (lf 1004418177973239864) (lf 51132995625029) (lf 51132995625029)) (node (lf 136905775554745) (lf 990910675210174484) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 9731940485) (lf 1116992772810670134) (lf 9731940485) (lf 9731940485)) (node (lf 93091568025198314593337364) (lf 1080966177364590646) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 9224371956933029675162) (lf 134155385634932) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 2023663) (lf 891820483057057840) (lf 2023663) (lf 2023663))) (node (node (lf 963870385950048390) (lf 864791188308672536) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 68723839311931) (lf 1004423672310235144) (lf 68723839311931) (lf 68723839311931)) (node (lf 16040927463) (lf 1062924286098276360) (lf 16040927463) (lf 16040927463)) (node (lf 3522871) (lf 1098997069488488516) (lf 3522871) (lf 3522871))) (node (node (lf 1564815) (lf 92362466754600) (lf 1564815) (lf 1564815)) (node (lf 8486466157489704943750) (lf 122610043371558) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 132507192107241) (lf 8707691942095406694412) (lf 132507192107241) (lf 132507192107241)) (lf 3219847))) (node (node (node (lf 2617319431) (lf 131951865495580) (lf 2617319431) (lf 2617319431)) (node (lf 59926403964941) (lf 6863008546213539004462) (lf 59926403964941) (lf 59926403964941)) (node (lf 121510330785941) (lf 122610043551804) (lf 121510330785941) (lf 121510330785941)) (node (lf 8389615707) (lf 1098969576328527910) (lf 8389615707) (lf 8389615707))) (node (node (lf 88520417976457) (lf 981901276663726164) (lf 88520417976457) (lf 88520417976457)) (node (lf 35737953558581) (lf 9298113881832055013440) (lf 35737953558581) (lf 35737953558581)) (node (lf 16980353243) (lf 7231754255613330292744) (lf 16980353243) (lf 16980353243)) (node (lf 3326211) (lf 8707691962986127622194) (lf 3326211) (lf 3326211))) (node (node (lf 12550627467) (lf 1117012562409111576) (lf 12550627467) (lf 12550627467)) (node (lf 106115557187741) (lf 1004403881369075724) (lf 106115557187741) (lf 106115557187741)) (node (lf 136904835899561) (lf 7748479262460251439112) (lf 136904835899561) (lf 136904835899561)) (lf 3293509)) (node (node (lf 417827) (lf 1080966176425066536) (lf 417827) (lf 417827)) (node (lf 14698537163) (lf 1004418177033715754) (lf 14698537163) (lf 14698537163)) (node (lf 16577880243) (lf 8707908114877520871436) (lf 16577880243) (lf 16577880243)) (lf 107214598701110))) (node (node (node (lf 92918464454789) (lf 100065222246444) (lf 92918464454789) (lf 92918464454789)) (node (lf 26941189365801) (lf 1135039059170656302) (lf 26941189365801) (lf 26941189365801)) (node (lf 9003002018649834406036) (lf 1062957277017636932) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 68727731888189) (lf 7231952432688632627242) (lf 68727731888189) (lf 68727731888189))) (node (node (lf 14161207443) (lf 131951864545304) (lf 14161207443) (lf 14161207443)) (node (lf 66524816023593) (lf 1117024663211278420) (lf 66524816023593) (lf 66524816023593)) (node (lf 106994141370981130044981282) (lf 8117233999950018412552) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3440925) (lf 8560181064089500958776) (lf 3440925) (lf 3440925))) (node (node (lf 85837127663781805736230924) (lf 131951864676380) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 1564859) (lf 1004393986301149204) (lf 1564859) (lf 1564859)) (node (lf 15906726091) (lf 9002956938666584981512) (lf 15906726091) (lf 15906726091)) (lf 3440987)) (node (node (lf 127005338443943) (lf 1135002771930857516) (lf 127005338443943) (lf 127005338443943)) (node (lf 120959836651660) (lf 122609103093808) (lf 120959836651660) (lf 120959836651660)) (node (lf 139104664576213) (lf 6789203541226405904404) (lf 139104664576213) (lf 139104664576213)) (lf 13826023468)))) (node (node (node (node (lf 1138821) (lf 1135023662652096547) (lf 1138821) (lf 1138821)) (node (lf 12416524455) (lf 113262583087148) (lf 12416524455) (lf 12416524455)) (node (lf 118211795902611) (lf 118760075051058) (lf 118211795902611) (lf 118211795902611)) (node (lf 16577880247) (lf 8117450179329202356244) (lf 16577880247) (lf 16577880247))) (node (node (lf 13624500363) (lf 100065222246452) (lf 13624500363) (lf 13624500363)) (node (lf 33538930286643) (lf 119860592590900) (lf 33538930286643) (lf 33538930286643)) (node (lf 14564376788) (lf 122610043732050) (lf 14564376788) (lf 14564376788)) (node (lf 1139548161054703804) (lf 891813885987192880) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 116558232961156) (lf 95661001654296) (lf 116558232961156) (lf 116558232961156)) (node (lf 103916399648923) (lf 846751500964691976) (lf 103916399648923) (lf 103916399648923)) (node (lf 1908965) (lf 7305676339897124077576) (lf 1908965) (lf 1908965)) (node (lf 3162419) (lf 8707908141265799938108) (lf 3162419) (lf 3162419))) (node (node (lf 1319067) (lf 1080969474154692636) (lf 1319067) (lf 1319067)) (node (lf 1728707) (lf 105014500917286) (lf 1728707) (lf 1728707)) (node (lf 1135039063399416036) (lf 8707628891700623392780) (lf 1135039063399416036) (lf 1135039063399416036)) (lf 3285391))) (node (node (node (lf 4630683653) (lf 136349106503704) (lf 4630683653) (lf 4630683653)) (node (lf 102816082649227) (lf 1117012562409111596) (lf 102816082649227) (lf 102816082649227)) (node (lf 46734814781461) (lf 1004423675531460664) (lf 46734814781461) (lf 46734814781461)) (node (lf 136905641238745) (lf 9003001981259928535060) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 1171471) (lf 981886983012565050) (lf 1171471) (lf 1171471)) (node (lf 93696104730989123407855638) (lf 1080980471015964726) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 6241869909) (lf 1099000919389798492) (lf 6241869909) (lf 6241869909)) (node (lf 1958079) (lf 1098986069003108400) (lf 1958079) (lf 1958079))) (node (node (lf 10330428900450345598984) (lf 954868679756480536) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 33539064438813) (lf 1098983321566609416) (lf 33539064438813) (lf 33539064438813)) (node (lf 16040911047) (lf 8560090965708674318344) (lf 16040911047) (lf 16040911047)) (node (lf 3506491) (lf 1044953874094161990) (lf 3506491) (lf 3506491))) (node (node (lf 2214830105) (lf 1116985074618040360) (lf 2214830105) (lf 2214830105)) (node (lf 860231) (lf 1062954526560845862) (lf 860231) (lf 860231)) (node (lf 16175186152) (lf 8560136003903971360780) (lf 16175186152) (lf 16175186152)) (lf 3359103))) (node (node (node (lf 9597689991) (lf 783718703803252776) (lf 9597689991) (lf 9597689991)) (node (lf 59927477723149) (lf 9297978763947629002798) (lf 59927477723149) (lf 59927477723149)) (node (lf 121510599237829) (lf 1062972120223285308) (lf 121510599237829) (lf 121510599237829)) (node (lf 16980599019) (lf 8560172046994641551398) (lf 16980599019) (lf 16980599019))) (node (node (lf 87970662170764) (lf 131955757809750) (lf 87970662170764) (lf 87970662170764)) (node (lf 35737953558569) (lf 1135039060378615872) (lf 35737953558569) (lf 35737953558569)) (node (lf 14832803997) (lf 8559919828922833928200) (lf 14832803997) (lf 14832803997)) (node (lf 3260685) (lf 7231970454783723536440) (lf 3260685) (lf 3260685))) (node (node (lf 15944730714125) (lf 756690502258327580) (lf 15944730714125) (lf 15944730714125)) (node (lf 105565801365660) (lf 1004411577950584844) (lf 105565801365660) (lf 105565801365660)) (node (lf 1080992019110461608) (lf 8707709954294892953608) (lf 1080992019110461608) (lf 1080992019110461608)) (lf 3260747)) (node (node (lf 15302197380) (lf 9298113868637915480104) (lf 15302197380) (lf 15302197380)) (node (lf 8634058124478159274122) (lf 1044957720505810986) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 9224480056519836713138) (lf 6789167512429386874900) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 138551552508028))) (node (node (node (lf 92368641532038) (lf 116557896908844) (lf 92368641532038) (lf 92368641532038)) (node (lf 1369121227842879528) (lf 954863182198259764) (lf 1369121227842879528) (lf 1369121227842879528)) (node (lf 1761367) (lf 1004418178912763974) (lf 1761367) (lf 1761367)) (node (lf 68727329235005) (lf 8707691958588081111082) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 7748434236364146507923) (lf 92362466721816) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 136902151184567) (lf 127558314950719) (lf 136902151184567) (lf 136902151184567)) (node (lf 1876163) (lf 6272640657369000624136) (lf 1876163) (lf 1876163)) (node (lf 3440927) (lf 1062968271664152632) (lf 3440927) (lf 3440927))) (node (node (lf 103914654638221) (lf 9297942725255005323292) (lf 103914654638221) (lf 103914654638221)) (node (lf 35738222010417) (lf 1004400583371014164) (lf 35738222010417) (lf 35738222010417)) (node (lf 16846250187) (lf 666609713886167052) (lf 16846250187) (lf 16846250187)) (lf 3375457)) (node (node (lf 819750800968704134) (lf 13824852012) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 129757137633420) (lf 14967046192) (lf 129757137633420) (lf 129757137633420)) (node (lf 139104664461525) (lf 7748461254658811691028) (lf 139104664461525) (lf 139104664461525)) (lf 16107724844)))) (node (node (node (node (lf 1204359) (lf 1135026965952036954) (lf 1204359) (lf 1204359)) (node (lf 128105521160359) (lf 1135012667535654956) (lf 128105521160359) (lf 128105521160359)) (node (lf 133605361377491) (lf 1099000916571226162) (lf 133605361377491) (lf 133605361377491)) (node (lf 9150697582724241866934) (lf 972886381095862292) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 1206988890263601156) (lf 119856431841332) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 64325524299827) (lf 981901273039798324) (lf 64325524299827) (lf 64325524299827)) (node (lf 1794139) (lf 1099000918718709842) (lf 1794139) (lf 1794139)) (node (lf 1056891) (lf 1044936275599491120) (lf 1056891) (lf 1056891))) (node (node (lf 3691192343) (lf 105557411659800) (lf 3691192343) (lf 3691192343)) (node (lf 9224227824150620029098) (lf 1004410478170505224) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 16443547845) (lf 828737101985349640) (lf 16443547845) (lf 16443547845)) (node (lf 3326259) (lf 8560181070686570725444) (lf 3326259) (lf 3326259))) (node (node (lf 1826977) (lf 1135020366265024540) (lf 1826977) (lf 1826977)) (node (lf 14295801989) (lf 860288695038050342) (lf 14295801989) (lf 14295801989)) (node (lf 16175194319) (lf 1044912086343614476) (lf 16175194319) (lf 16175194319)) (lf 3252619))) (node (node (node (lf 13221568645) (lf 783712106733486108) (lf 13221568645) (lf 13221568645)) (node (lf 128654538793098) (lf 819750793317351470) (lf 128654538793098) (lf 128654538793098)) (node (lf 64327672045589) (lf 1062972119954849848) (lf 64327672045589) (lf 64327672045589)) (node (lf 1121531563521933528) (lf 8560054953404329705510) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 13892722831) (lf 963875883037933632) (lf 13892722831) (lf 13892722831)) (node (lf 135802102669479) (lf 1117024661198012470) (lf 135802102669479) (lf 135802102669479)) (node (lf 68725718605853) (lf 1099008064269221996) (lf 68725718605853) (lf 68725718605853)) (node (lf 8658067521) (lf 120960775323696) (lf 8658067521) (lf 8658067521))) (node (node (lf 6107144219) (lf 116562057658392) (lf 6107144219) (lf 6107144219)) (node (lf 68723839311925) (lf 860278797688422412) (lf 68723839311925) (lf 68723839311925)) (node (lf 15503777959) (lf 972878683709046792) (lf 15503777959) (lf 15503777959)) (node (lf 3408193) (lf 9003002015344788996178) (lf 3408193) (lf 3408193))) (node (node (lf 270361) (lf 819747494782468136) (lf 270361) (lf 270361)) (node (lf 565257) (lf 122606955397162) (lf 565257) (lf 565257)) (node (lf 7852679219) (lf 8560172032700990390284) (lf 7852679219) (lf 7852679219)) (lf 3506559))) (node (node (node (lf 11208351879) (lf 864783497096069160) (lf 11208351879) (lf 11208351879)) (node (lf 26941189316623) (lf 1080969475362652206) (lf 26941189316623) (lf 26941189316623)) (node (lf 119311307415701) (lf 909834889686761540) (lf 119311307415701) (lf 119311307415701)) (node (lf 16846315707) (lf 1044953871946678310) (lf 16846315707) (lf 16846315707))) (node (node (lf 3422724115) (lf 136355549151352) (lf 3422724115) (lf 3422724115)) (node (lf 66524279136297) (lf 131955758317654) (lf 66524279136297) (lf 66524279136297)) (node (lf 1827035) (lf 6272559592575707807752) (lf 1827035) (lf 1827035)) (node (lf 3277077) (lf 8707709980683172020280) (lf 3277077) (lf 3277077))) (node (node (lf 51129237020685) (lf 85765396987932) (lf 51129237020685) (lf 51129237020685)) (node (lf 138551150198940) (lf 122610043158540) (lf 138551150198940) (lf 138551150198940)) (node (lf 1925227) (lf 972885280778911752) (lf 1925227) (lf 1925227)) (lf 3277139)) (node (node (lf 30239724216359) (lf 1117024660258488360) (lf 30239724216359) (lf 30239724216359)) (node (lf 15906611403) (lf 122607492284464) (lf 15906611403) (lf 15906611403)) (node (lf 68727597867061) (lf 9002776801278559600660) (lf 68727597867061) (lf 68727597867061)) (lf 878301993364799516))) (node (node (node (lf 1812045835) (lf 136349106503724) (lf 1812045835) (lf 1812045835)) (node (lf 32439284441139) (lf 1116992771199516724) (lf 32439284441139) (lf 32439284441139)) (node (lf 119311441748167) (lf 1044943978019749958) (lf 119311441748167) (lf 119311441748167)) (node (lf 114852675792886373586534460) (lf 8707709972986590625834) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 46731190542357) (lf 981877083783626776) (lf 46731190542357) (lf 46731190542357)) (node (lf 1116998273120780456) (lf 1004384089891045384) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 1990851) (lf 6936723444023752441864) (lf 1990851) (lf 1990851)) (node (lf 3211559) (lf 9003056044246666379320) (lf 3211559) (lf 3211559))) (node (node (lf 121508719730837) (lf 113260167069724) (lf 121508719730837) (lf 121508719730837)) (node (lf 106115557171361) (lf 1004410478975811604) (lf 106115557171361) (lf 106115557171361)) (node (lf 1639378441399517284) (lf 972858892767887372) (lf 1639378441399517284) (lf 1639378441399517284)) (lf 3514795)) (node (node (lf 1035927981531652230) (lf 138546787024940) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 999912930287337614) (lf 129755190755376) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 1117027414004498644) (lf 7231970434992514236436) (lf 1117027414004498644) (lf 1117027414004498644)) (lf 1135014320159031342)))) (node (node (node (node (lf 1597587) (lf 9664036888) (lf 1597587) (lf 1597587)) (node (lf 15637749897) (lf 136353267253292) (lf 15637749897) (lf 15637749897)) (node (lf 8929188018558074372242) (lf 1004410481391730744) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 13872496543863466164280) (lf 9002920916466635718676) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 86321394720907) (lf 864791193677463606) (lf 86321394720907) (lf 86321394720907)) (node (lf 64325255864341) (lf 136355548954676) (lf 64325255864341) (lf 64325255864341)) (node (lf 12765696388745191309338) (lf 127558315868264) (lf 12765696388745191309338) (lf 12765696388745191309338)) (node (lf 2056439) (lf 891816085010481200) (lf 2056439) (lf 2056439))) (node (node (lf 14429642899) (lf 119852807651352) (lf 14429642899) (lf 14429642899)) (node (lf 1548349) (lf 1004418174752014344) (lf 1548349) (lf 1548349)) (node (lf 7047274567) (lf 909801896485978120) (lf 7047274567) (lf 7047274567)) (node (lf 3359031) (lf 9002956971651933814852) (lf 3359031) (lf 3359031))) (node (node (lf 1826971) (lf 1080981568782778396) (lf 1826971) (lf 1826971)) (node (lf 1035945575865442498) (lf 882810541465698342) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 16040911055) (lf 7231952416195958210572) (lf 16040911055) (lf 16040911055)) (lf 3449251))) (node (node (node (lf 1220741) (lf 864776900026302492) (lf 1220741) (lf 1220741)) (node (lf 26941055131661) (lf 963865983540690990) (lf 26941055131661) (lf 26941055131661)) (node (lf 119311307530437) (lf 1004411581171810364) (lf 119311307530437) (lf 119311307530437)) (node (lf 1121530463204868280) (lf 882796790993518630) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 13892706439) (lf 1135012668878323776) (lf 13892706439) (lf 13892706439)) (node (lf 9076653869361651925142) (lf 131955221332032) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 68725718556701) (lf 6272523563778688778248) (lf 68725718556701) (lf 68725718556701)) (node (lf 3162371) (lf 1062977062656868400) (lf 3162371) (lf 3162371))) (node (node (lf 12550643867) (lf 131955623100440) (lf 12550643867) (lf 12550643867)) (node (lf 33538661785629) (lf 105012756086796) (lf 33538661785629) (lf 33538661785629)) (node (lf 132506789404841) (lf 9002839845076273135624) (lf 132506789404841) (lf 132506789404841)) (lf 3547567)) (node (node (lf 12953329809) (lf 131952670048296) (lf 12953329809) (lf 12953329809)) (node (lf 1486246157188948034) (lf 1004406082405629994) (lf 1486246157188948034) (lf 1486246157188948034)) (node (lf 16846332147) (lf 8707754992490189996044) (lf 16846332147) (lf 16846332147)) (lf 107213659177000))) (node (node (node (lf 13356032135) (lf 1116985076229275688) (lf 13356032135) (lf 13356032135)) (node (lf 855780147877691534) (lf 9298113871936450363438) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 134705007206549) (lf 122610043617348) (lf 134705007206549) (lf 134705007206549)) (node (lf 9298289549712696230074) (lf 990885382684278826) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 10403094675) (lf 864776894657298456) (lf 10403094675) (lf 10403094675)) (node (lf 31339638497305) (lf 138554572914812) (lf 31339638497305) (lf 31339638497305)) (node (lf 843877) (lf 7231790284410349322248) (lf 843877) (lf 843877)) (node (lf 3408153) (lf 972885284000137272) (lf 3408153) (lf 3408153))) (node (node (lf 85837127537679366701088780) (lf 113260167004188) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 516155) (lf 1062972117002059788) (lf 516155) (lf 516155)) (node (lf 7315742763) (lf 972886380290555912) (lf 7315742763) (lf 7315742763)) (lf 3424599)) (node (node (lf 88859811084653856798556166) (lf 837765192095219756) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 14832672909) (lf 122608163455024) (lf 14832672909) (lf 14832672909)) (node (lf 112434528969722038816768052) (lf 118757188304916) (lf 112434528969722038816768052) (lf 112434528969722038816768052)) (lf 13086654508))) (node (node (node (lf 5033287691) (lf 837765197866680366) (lf 5033287691) (lf 5033287691)) (node (lf 102816619585683) (lf 1116994970222805044) (lf 102816619585683) (lf 102816619585683)) (node (lf 119311441649815) (lf 1004418179181199434) (lf 119311441649815) (lf 119311441649815)) (node (lf 139105067180253) (lf 9002893906963499352106) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 83418980732527781374738436) (lf 100059182366744) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 1531963) (lf 1004396184519131144) (lf 1531963) (lf 1531963)) (node (lf 7852597349) (lf 972868788104249352) (lf 7852597349) (lf 7852597349)) (node (lf 3195179) (lf 8560172059089269456956) (lf 3195179) (lf 3195179))) (node (node (lf 8117414157133615939732) (lf 1134992876326256668) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 106115624272032) (lf 118760074805268) (lf 106115624272032) (lf 106115624272032)) (node (lf 1639378441399468076) (lf 747674507178983436) (lf 1639378441399468076) (lf 1639378441399468076)) (lf 3260771)) (node (node (lf 57727649128487) (lf 954863182198259756) (lf 57727649128487) (lf 57727649128487)) (node (lf 50033618231379) (lf 860288695843356722) (lf 50033618231379) (lf 50033618231379)) (node (lf 8121147479) (lf 972880883537641492) (lf 8121147479) (lf 8121147479)) (lf 16107724852))))))
set_option maxRecDepth 524288 in
private def p27355 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xf3e1c683ce87ef136c1fb43f589b60fd21fdc4db07f50af61b482bc85830da416042c386d20b0a20dc38f08350c761b3831c862f0d9c18b4423871e108a20ec38f08390e961c583a489131364244448789b2121a242c4d909090aee1b482ba857f0da415f4aab86ce2aaa1d3c38b074d0e8e1c583a2873f0e2c1cf43a187160e82210c38f0841120e26c848286f70d941bd437986ca0de2830c5971e9512ae26b84aa894f135c25344a589ae1292254c4d7095141261c59048a0bf14547e6501b871e406a82ec5191fad3f9e0de8fe69efb13647be4f8f86d23e3a82dc0d100ae07ca82cc12b20af1dcc370c79f0dc14156071811080d302d403447618eee1d82391c79f0e45414e2cc85aaa0a31d1c3ca504f837a0df2826c6d90f29412e29a852d0c71412602f8537074d411e05e80b9004141167e3902ea07b1af426e4d959bc23a840aa8d949e371af425d80f7205e3f1c81e4e219c4210c42168e0c9c43388421c8f1a883f0e3c20f504389764092820c4e9039d40fe2968fd1001a07d281ec1b1064a04d40b04f1d887210c478e503b8a1215423bcc6b9097640bc0d986eb8ef2058439f86eaa04b06e481250398272192c81bc3ff09390e6601b8398a06b14b42a850338b2a164c27c50318ee61e763cf879ca05f06cc25d84dc9e6f3cdc561502d9a9a333c0aa8ce89e6f2b241ff8aca999b3cdc666815902b632ea666cce702aa3332815c52d0a993cde66e8cc502ae352a794ce2f1e5210bc79b50298d3e1a3220fc5cd083d409e5c58c97085e31b220fc0ed083d3ec67d8901909f1409635e84dd1f720dca811c38d0ae613e218cc36706311c0e3998702a043038c210501f89b2124280ec05303e9406e26b84d90835406629a85310d6109ee0e3827aa02f194c18c50158abe07141228f9ca0270e2c29583a2a02314b40f8500f83760d2c2698f4086370d9c18d500d86ce194c18d4f41827e06026d8c573011e08e26ccc6b30bae19ca132c36b04c9363e1b281bd06f1361e28c81d29b07360c6c78d87048236c26c7cf41047a363a6c1cd831b2609146cc4e77849239da114c1c500f208a2805c5a10b3a13e2804c1c500f208b2803d0071e460ecc78a46fd848e1bf2803c3b9075a3cba802cda3025235da53bc20f057e07da491c9271246401453582e914ed401616882d91511248e493892312260b4c48b5003807e04226c0c20b03fa3602800cd031a4e07fc6b54e3f9c7e08147564fff86ce16fc2e1831c9ffb00b47fdc50507251bf6282855f0702071403c802d045a1bf41c947478eda1d1a7f6c51b1fd93fe628c85f28db31db436c4ff78076072a7fac03b03a53fce34484510be93fc61c081571f063eac7f7c7490db71ccc36d4fed8086073a32fc4f109e6197a7a6c5371e993fae07e81609fd302d40674fe7869a0df27f2c6b706e13f8e0df837c9fc301e47d04f5f8a063d7a7efc0d30da93f767e286b09fb70e2c26d84d9074d3f6631586b08e1f020411540d38f4a1c3a066c0d3032603327ebc03f03a13f5605b80ca9fa703b421142af86c20aba7e8c50f039d3ede1ae8fb69f9f0e2c02c80c1074d0a0e0108f5105060afa7e6c03b039d3f2e26c8f53004204ec0d54fc9832a069c0654fc78ee21b963d686e49f8b193c32684f89f8706fc05a80d09f8315ac2d2437f86ca0bbc1bf4fbf86ca0dfa7dec137093d0fe626d80c107f13eee32a8411094d3ee639d87758eee1dd27dbc1b906e93ed6325813906113ece1b3865b1f63164c3584faf8bd61a427d6c5cd01da0a220c2c0b5037e03220c1c183031e06127cec4e71f3a15f27d5c2990872035c0814fa98b3216b27d3c6530d613e963ad87b10db93e8e335857c9f43009404b4f898a363e227cfc4e71f3b1e143d2877a9f3719ac21b85e09f3315742bc4f978cda15ea7cac03500d53e4e18981aa9f231d0c3c3c7970f0d3e1e0b780c701591bf67c386fc9f133e2476f4f8f8c2a049415f4f8d89da0c341454f8b80e6025a7c4c50f076a3bb27c3c7a50e813e1600a800f00d53e0e283802f08720e4a7c0c5a70d613dfe21880d902053df630a812509091b5e3c786d68e971d2c3d286c89ef718943584f7982ae02727bbc1190bfe04bc3108f758dc61ddc3d04f7388b204327b8c5970b593dbe0c9819104ca1a9c1604f6d8b3209927b5c361022e180415886210e3e1ec43cc4f698ca2129a089c50f039904360898011021901c604380ac80df01c4006806e8aff18a4358457b8afe13842bd4f6781ba042206fc55d0af9037606f80dd03553d9610781ca87f3168c1fc426386d6098a7b1c4db07f13d667ac86fc9ebb1e943a54003800a000c14b8f5c9ec31e9437e4f5f8cda15f23abc0ad00360422361c6c30ead3d7618085b704f91c4e36187129eb7146c0e94f598f4a1e1237bc7a70ded097e1b5825e9eaf115c7aa46f58f4a1bd27aac38907313d4e08f812300413d46090811d00410df61b2837c9e9f19440a084a69e9b017c0fa4f4b89ae0f1c1fc4aab868e06f41be47a98e521ec43d4437386ba0dca499c0e1051117ee0328067004117d62fd84ed0be9249e7a5893305c60b3449349339e962aac16589329e970b7416382db125939de126823f1ced3d260708f478b860a227a2c3ab0772357a02dc05700b606aa7a1c03902213d06127824b048a360a79fc1b906e1) (q (ReplayFast.packedGroup 6 0x41a682382649fcb0e3c1c684a49fab03041324ed38c060aba551c3f91b6220021e5c3cb029212a254fc01702112a762ed8e2a952741dc0ae4a898952066c7b14a7f85da3efa521c039015927d60cd84a89383078c130825f0d4e0684160497d8a6e017c1d2489b88160e92400c0c120e11cce04b86418da61d22052c0a50c82226c8569068814b0294320d0831545029644d80a512fa06ec32080a91fc902963998aa3014a43d454f4733897a0296320889b032642b454f8fe31512029439980c713ea09a41368a4313823db40f182f9124634c476983df076e3b3a399c89b032642b454f8fe31512029406689f504d209b452189c104223db2320c89b215a2a7c7f18a89014a19044fa826904da290c4e080b51eda03440f18219042a248c2d883e31da51906855889a814b42b4400864121461ccc44d81bb1fc62a2454984db016e27d419d8323154629fc1b380a48e6719048518a9f215a226c54987331546165c0dd80a90b163f540c186950b520fbc019850b22011cce44d8a93016e2a7c2cb8f63077a190485190ad1fc62a240dc908b0e761ccc0dd80a920c206047f28a9d02664262865c0a91fa9428e32090ad09a62a8c882889b20d33f8c544833b13e93a861b390dc8c833a84551910712fa428c54481b1215a190404889f50672422c39d86e9153e162c34990cd0ca6433c53f4641a1462a244be90cb1d422a8c883897d21462a240d890ad21161cec3998a9f0b161a4c1f590cd0c8219448344ea1a1462a24883897d215a3a82884c19b01a1441e8518a8912fa432c882c4ad2146409454451038dc21ce41ba50978ca2425a880c4611ea943fe070810ea16308dc1198573216143f62758236a1f7143c7fa50f9806a43de28a81d2a1eb162c86650f38dd21cea878c4eb1fe943be28a858ea1db165c2d750e78bce40ca7a0c50f043a3f5a052c13f1e82194c0d5831902fe027c05290e70d213f2e0528fcaa16f04d485b50eb827604f401050b7866242da750c4bd067a3a82874c13f2019439e7a88f48a1cb1b4c3c650e38b161a4a870c21320b9437e30686b0a1bb195c18c90db8b8e1ac286cc03f1b0d435e28c804103a5435601f81d2a1a700b404d50d180aa01aa7f2d0ad095a12c47f28180a19f04d41928162a19b42b425684b30d26194454e50cb867227d2864c135216f192418550ada16e42b444d50c78ad208d2862c21b0199430e83083c7017e02ec2528413004143060a09096a17f02ac083817ca17b0b0449150b7a10642da85dc25f04ca167411c50b986e241d409750b786b2428e54f889b037e428a85ac65d095542ce7d6831ca163052c25450af816e0342856c1bb015242ae06780b7152542a613f82baa14f014c0f950a5846e0c72851ca9307b7165c05b8f71019e0f6c7b150a18dca059a84fc119025d427628a81cca137050425450998c8e127a84bc3c70951423e05481bb211d425605480cea1270f1c848c14b0cba12a2847c0b7019d423605a8262a1171af41b95089806a0742843c58d0bde1a32842cfc702c5420e54f8a930b163dc2840c0b520e541fe2c681cca0fb142c2a8507b826a058a83cc0351fa141de37286dea0eb1b8c39d50738b32098a838c5a304c541be28c81cca0db00d4036506b8d861d12834ca9d077a3ef2833c7930ee14196054817c8de31d1c3784ffb8e061bca7f8c77f0edd3f960a08a9c9fc3114c0864fab837a3efa028c04f00a206aa2a6c5090a991e0e0c687829f4700d40e54f9b8d6a12f426e4f879b2e3afc1238e609ef301c405680b904bd3dbe2cc82609ed703b42e6828a9e7f02440664a7794ee07ca141c36905051ee67108f268f6f1ae426e47b580563de23d9c5031f351ec62818fa28f5b0b647b547ab84da22ea3d3c35d1fc91e961c08ffa8f3f00bc7f8470f8ac21c3a3cbc2471fc11dde0ca8f6e8edb00c47c34769805e3eaa1bac35d06e908b60e2822c8457071411542b186c20ac20f0c1c303c1077e0e181de87870e141e1430786be0c1a13ec1c704f91cfe1ae8f3e86e30d741b8439387020e4a203c387080d10161c384048ddf1cfc377473d8e7e1cf2398c73f0e611c9e39f8726831b1ddc0c646e98eee1ba2399c7770ed11b8e3bb86e280171ccc005470d8e661c32369c7330da51c5e39987168d8b1db436246d18eda1b423acc79f0eb11c763cf871c8ebf1e7c3af47938f5a1eaa3b2c7ad0ec91cae3d6872a8e371eb438d477f8f621dfa363c7b10d8d1d8e3d887628eb71ec43ad47298f621ca238fc7b10e3d1e3e3c787928e9b1e5c3a6470b8f2e1c2a366c7970d991c263d387088ef71e943bd46bf8f4a1afa3a9c7a50ea51a763dc869c8f5f1ecc34e47838f6e1a723c0c7b50d391dfe3d7869c89cf1dfc273477d8efa139a3bdc77b09cd1bce3c184e68de31e04273418d8de20632377c6f303191bb6377818c8d8f1bb40c6400b8d8e002a362c6c500151b06360800a8d7f1afc005430586be0c12184c35f06110c2e1af830a87830e141e043c5870a0f121dfc385077d10261c38408a07b06e481e503f842640fa1ccc38907313da626b8f68a02f0d9c80b500f8152403a810c38f20413ede35e8fb6a0c706fc7f44fd38b9a3f4a7c1c3811f053ed61af8fb49f77135c7dd4f6d86d63db27abc50d1ead3d3e2658f4e9ecb00fc7b2426186d60982251c4d70945) (ReplayFast.packedGroup 6 0x140c5a5916118cd45fe1b3836922fe14148a58b6122c232da8c8c393231f3e442bc518d885a0e4a3a3c7471f0546061b38369229545fe13a917ea2e30d9c1b49066a27f186c2ef4c77885e0e4a629c55f0f612c6603d849907892c5600d828c8617110431e42cf84d20c2a0f7d18d059e2c640f78c7718a62c546314c53859e44fc8c686af034e06541f085a901a2314a8b7cbe107c22fda629c20f06d20d9445d88a52302314c44c82c717fd31de167913f034e0654064918d22de45c20f7c1ef059d2c66167913f231a0b3c8b78b19231a0b3c8b783b9075a31da8c6c2cf06d20dac1099010a31718bc2a54c5386ce0da444c88b104ee229258ad16f18a644fc58a504185b20ba44fd41ef86d20dac0f7800d06d20dac82081f0962b0ecc58a513f842244fa085c177021546267ba812aa30f1e3c2ef51858c3602928c1c4f50be52ca635f86c901252c6659483ab16310bde1b4836505ed46061b3836906d60a1c14284f3002e07da8bfc36706d231ac8a58c06a2fb01e404b517b86ce0dac8bcc573011e08ea8bbc55f0ef545d61078fd6a2e720941698828a2e31abc2d781a707f6230a8b7c36906d645b629b805f03ed45ae00a81f6a2d301541d251678e8e0e4a8b2c7250dc604aa8a3c3e102f93d5e1b38369175f03b42e6828c973701047ab4b97959a0b645544b9386ce0dac8a34b8f80862e3628d8f5496cb28541688a02966f0d9c1b590c695f30b4c1688a81820241342ef432382e60d3a167c6af15022d941918baf166e2e6c5c68b8f04960b3c2d589f2859f2e3c5408b65166e2e6c5c682cf043a087c5cb8af906ca0dbc0948916966f2a041919149166e1a941b383651fea0d3c28c81790d192cde5c78323175e2d9416786af034e065459b824d22ca2e4c5cb821b043a03242d58874a2cb0c8c8b28b97059e1abc1b4836522ce087c2d58a75150e0b444905167864645945cb8b65034e065457c80c90252208a8b2c2cf0d5e069c0ca821b043a458e06485ab113145261b3836506a12ec627e857897270d9c1b48291053e2e4a191c36706ca0c8c1a8832322c22cdc5b28367032a06741b28b9b02f605548a48b8d86ce0da45d8432396ca0d9c1b48b8d17360c8c5d8c2a1052a2e4e5d88b932297170c1434323a2c22cdc5b28b8d173605540ca819d02f60d941918974971b45841b38195033a0d94345914a864745841b38195033a2e6c5c6817b12e60c8c4ab51618a2a3fd25c6c367064a0ce44f54a81807e2a0487b8bae95032e3486c8bb106d20d9c8338b930d4a0d942ba916117361a3c14b866d151625fc1928a80a2c32e341b38365069d2e3686c836906ce419c5c9803f0d4a0dac1b281d309d6145411a8baf171a45840bb868d06a145862ba8bb10d4a0d9c5cd868f052e19b48afc3011501457603c809aa2b70c042af9008a2b314347aa514d8a1617da7a1c1751e85452e0be834ea29325d44b9832712fd451e043823284f309e43bd51458a560e925d5c0e3021d2e7e48f84b112491c5628b845507310bd6330814d06a50b3e167836906d60d948a2914117263fb45cf82f5059e0da41b28bb117562d948a5802f0872452453585b704f61c5406986d90f2204042ef82e9228d45268a0829917252eae5d8836706d20d94833803f17562e4c0e882930a1e2e5c17bd14d05ed0bd68a48bb10a0e0bd28abc0411ea94526167836906d60d948a2d14914d626dc8a28a3685eb3fb45cf42cf86d20d9417a82cea2ab145c1cc51538b6e177a8a5c36706d2035406b828517250b3e8a58365059e2e5a8a8c50d073126e62e09020859f26e416782d5122d26e647782d11371453e1b4836505e92eae5d8836906ca00fc0e8850f1756453405282f70c362e5a8a6c3690d560d9417a8638a2970da41b29141172645245d88293228d45268a08b9306d20d9482e8b650522451e17a8b96a28b09ac5c75143806a14640e8514186ce0da4143828509da00440e8513f86d20dac02981ee8f4f0cdc3d3435f86be19243bf47358e3e1cd286dc5490b55172e2e590da8ceb192433a513d8d4e16aa89dc14b0cba129a339c6b50ce544e605880b3004144de301811b056144d60df913385e63efa898caab217544be1a28227219144b61a283311415058e25e8162a25704642ff8472a2531cac3d751279d660eb47565085836604dc259908509b9449616c81170c020ac2891c4b1097a2592890c1250911447e25888eaa23b06dc09740eb8bfe1872073c0eb01ce06aa88dc03700d944662a285b0a22f06d419b86b705b60dc288ac367027e06aa889c13f0635006600b8019002a06ec05485fb0166032a4a3c94d0962251a888c4cf217e04ec010510f81520332845c5a301820fea769d0510bb91cde08d8ed282db05b406e430b844e0c8c325813921160c2c3958736a21b021c885c569046d441e11b808b010e033a874c34b21d115562e185f68aa7154c2748554a20b13ac28a800f079e0fb2856d0ad028a0a12880c04703c13f562d18fd4a15b3eb48568286a1eb15c411c50dd81ea06bc0b050cf8c8e19d2866c6e30e4942b62e584a6a157097c1178f50a1470144035509984fe411a09dc13b020a05f27dac2771f69420e13b8308a0ef12e40db8672a0e31c6c154506781c20a12393c125090d19ce26e90670ce51a76393869c83db09940f281ed05f5))) (q (q (ReplayFast.packedGroup 6 0xe3c7e98c150b6e17842ee88eb0c3217ba202ccb50a0e0e4c3a2878f0e821d4c2da8405081203645c291a91956478c8ee85dd0c3247828f1c6a9058a18e48f0cc9f23bf114c80f51dd81f604640db86b523b7416426e51a9996a141c1c987450f1e0ff42da91a91966141c1c987410ea616d420480d9234a2e128d4c4ad0a0e0e4435184d909ae15d4335868d15ca17748d48462a3b315743aa86c30e9a1d141e280010f49475e27582389fb701547ed4919887210b448c8b84877f157424c83bea3ab112480d51d389b2136c8d151d18c72407a8e7c4f30511112e225841ca37b010c0e95121887e0e62629c24718a53fbe89087489da7135c4ce84b315c931e600a8a76929b135c26d8943811e15cc1e748e38d121352141c5c3051503ee14184ad01f6327c8e0842508a6113c21e845111c62e146328c93196a03642da8f830e821d4c20486471286321c7de83d707b21d8c6598b5d0ede19a40a984dc92870a0c64f91c108a62e142288cb5087a324c06c844f18ca00bc2128f830e921b6c080829f18661d04267894312930ea463c4943835213640cb84db20922eb44a18b5d1fea00ec7fb84e904363f6c0688945802a02b24a1c1c3077a31941c0809100f60fa435f909d008e086c595493589b2123a48cc41d192523ae26c84d71fa6111c60a82991709238e2128453089e10f42288b8518ca324c65a802f1f0603647f740fb8506136c4a18b8501f623a426988e311c203f448c48e389b624da07dc28301f6114464f40fb8506133426788eb0366135c4a4842512862e144718cb3128a1aa465a8503129a186431b844f087a24d46328c9301f61e942018ed2929b0a0c2568945129a17fc35c8c9f09ba24d43b9829f0f3a18824a1c2831286114c64f4943928a135c20e8c93237a25241ff8942a37b46f414148e38506238c47484cd237b134c08648e391c62e1249ac425089e10f46328c93005e141c06c85b51269238e14183dd07c631945ae88e9099a134c34591bd189a055447148e989b624ea472d1cb02f90a0e4728cab09ae0a0c474911ea39b065c0cf91a522c205f28e5c5191fe92e7e00781d291cb32ac65a88e5170a2e7c826c66b234a32ca5cfcb9f11ca2e148d28cb31956135c141911f02e62d745fa824d12192e7e6558283196a135c88f8197033e31340c0866f22c232cc486824b17e923960cb8cab09ae0a0c88f819f01e205f465a843711ca0a6460a91611fea4724659851b0cd611ac4a148e589ae2e7a141c28319561a8c0d48197033e41345c288e50d1a42748b0821b16ba05f47b9c0c902ae206a472d04d170a32ac26c8197033e135c28c8ff516ba05f40ab88e5095e3dcc49ec4d71279472626c84d72355471e26c84d709b60e7c1d084f1002a0f3a8e1c2c305f1413635191a5128f436434649358202249682685e085070a0c4928cb5186624d414f91c3170924d626d8918924b1aa41418639196a32ac26b8947124a12c42eb891e924b30cc0cb892505ba3efc49a42838506471a88fd11f096612f44a4493d927a12cc47151c79956136426b891f096212bc492891b1ee717ac1a6c493193d0a0e655834d050623a628c91c6850730cc0cb86a909ae447c28c8ff516ba055c5c28f73200600fc31e801b003e005c7fc82830d273efc493434d99560d34619819709ae14647fa8b5d21b22e140ab88e5095e238c2f588e905ba3efc46f434d8d46065c0cf834d03024584349434d869a47242f491c7a1b2471a8e4c4d90bdf124464f434d869a0d2c61981a50d5217ac2f785e71246471c15f81050515471e0cb819f1fea05f28e2c6390925470e35185d1234a1a328e0c4d9091e327a7f7cfef01fd46fe8858255179d46f621c842f196a406c64951bb8c9644a47da494589b225148dcc6ad0b5d46de64f83bb164546d68d08b5ca367014c03651b189b2135c2d985b516a646be0718422883b136426b841ca35b0384801501b8b82406a20ec0e3083946ae1c78fd2a353186424951a7969e412459c51a58a2a43528d1c0550741468626c84db07562d3c1dc83a100aa2bca33bc6b50ced26662588998a33f15748c8c505232116e62dc864904f9467625c85d50f6e40c430e511fa23e23927efc0d70b6e0a640808fdf04f9466e17f8238a333153c2a885971fb11ed631a85508f631ec43c586d10f693e7e7cf8578812f01ec04b519780f615741e150098abe091c8045195856607d28bfc6f70d81448636d81008e17185489046f983be09bc38586f896c30d9c1b2817716c1459e12a8bec8e7b1cf430e4ff38c663fca8a0c50b0b8218bc2fb4b3b81b62cea5b0c68906a52cee2dd8408966714442fc4af997262f02578c00904f929e62af857c8f4718cc2fb473d8e7a1e8a3c4c1ef03861a941b4836b0ba219b43478a451f3a076453c47178f1e1e22379c27d0e2e1bca535c10314771b5c3a2839280fb459c3ca404b838601f4025800a92e30d9c1b4836514d229ac19289708e8f1d1c3c5857c84770d9c1b49181050e13b411d8ff516c108ee1b38369050a0a1c27684f506d6006c11d85b301aa45c48bf81ef15e22ccc7fa8b4b16762cfc12a8439005e0a7c1b4836b06ca28dc57c8a3a96673fd45994af186ce0da414384ed22822bc47fa8b4a95e33fd45788b44a3272c441dc8c4a95e3086c10e8af107722d6a8bfd17f0a0e) (ReplayFast.packedGroup 6 0x18dc35685ab0352065c06788d6974f16d41c3855f048e071427e8c4d193645d43358ba70a423e722bcc07f0af200122bec1f91fd915e65c391c718f60eac6518bf518d1112660a83ab16f1100e2af8f610ef640242dd85b505fe30243b38c6c880312cc575402398d22f0c2af8578800f03840844005889219042be91a500fe1ab42d58025005a008c20e8cab000a2c7c8e983af18dd001665a84fd005a001c000800509b231645f18bcf0aba09342bc87851eba1dec1e285b508061004636845f15c132d622e8023171932ce26c84d7196532ae634845d171915f622486410afa20346518c9388a624d2406d1a50c8115f6320844900fe1ab42ba85ab0afa2034212845d08be322c5fe8c6d049a467a406c80d007e324c6c38bfc9927157427e824d0af21e1463fcf5d232d203620e8091035213640cb84d718fe2f9c64588e320ba0df46208f3706de309410d80c9196515f635685750b561124320841d196a32ac2be8c7f012206a426c819709ae033c659457d80fe13f420e857d101a20460208b8c901b157403d83850ba21ab42ba85ab00fe13f426c8c9318ba2f3c2da85790f0a3d743bd83c5101a0ffc408457d8aba01ec26b87490e861b4c2be4cab996a1904224824d049e2f7c0bb8caa996b11243208453209a32d41268beea09b15746414cb58892190422e842500fe13f420e8cb518fe31647e9c387231e3ff265ac4490c82114c22e8425233e317a2bec787013615f40a6866109a932ce46488d107fe233a471c17709ae117c4714cab821a190264fc56904711076223841c992713643548c93091e18da649c393084a407c649437583721af41ba8fb92079324e62f8ca7231a323a619c3af00fd1126224864095b32ddc56c8b79182b474c1dc8af695b30eac5bb4a3189b2136c290851f16ce41245bc464180fe0ebc5bc91d307762bda224c4491462190460a8c3317ea112c354863709ae136c647849915b130ce3208c3300fe46dc643d1d318cb0ebc6394c4d994e186c6154c338c32115c80f4c1599062fd622b8934979f136426d85210a3e2ea65d0904918a92e1626c84db174e41246394b6f89b2136c5d9904918f92c6626c84d7235d28c65188b190c812d761dc8b26965713642494b1988ae326a577cb2723a631d2518c9351935259602089198a263d52270c4d909b6148428f8ba9209231d2224c44921b213823d8c427126a317a3aac5690b1d1d3628b915689c324d45c04449812201fc0cb819f084a1ec45c18b7b02fa01ec48c8b8709c21d342248b770a0200b41c987410e921b4c04d815b16562dca3a6cb830122065c0cf817d16fa126426b896502b6448c5b98687146113863d88b8316f624645c38b5d0e822e0c0488197033e05f448c8b87170a1a1c288842506ae2bbc5be84e116de0c345b4823f16d9138624c8b3b0eaa1d3458c84e103a6008c021839316ed2d765ae8b8596e609245b64b5d8122065c0cf817d16f62e0c595c6870ea63d74212835715de2df424c8b19167615845b7830d16d12bbe2208b809233136426b891916fa170421189498022361a48cc55d070a109458c8f5d0e823ff45bb851723791ec62308641a34a19023b3c5c30e630384145470d8ce2093c06f464181220fb22dcc519069b00d40e940fb848e457432087a480ff0d3463291c100fe03ec26c8c9f08b22e142498633186604a459585b900aa25222dcc4d9069a319426d83a1129112de3ce8780869b470403f8455193d04e6269817e80ff32d435686a309ae01fc6328139193e0f7c65591c1087e324c1ea83e1190e32cc34685a9093219ac5754139996a01fc6328c9f16ba13640cb819f09ae136c247844f087e115c6558c93170a05f40ab8139069a321a09cc4d9091e115c5c2844f027232aa202c4d709b60d3624c8992827325341e98bcf1966091c2af87b080ff32d403f8425123101fe03f834d027230ca1a6cc9f09b21aa416291c4827300a4595802d16ba086c7fb409586fa0bf203fccb50a0e03ec1c987490e8a1c343c78405096e16d42dc80d9069a17742ef829f01ea0a84619809500fe1ab40d486b70cd232cc28a909d03a607e4107800f175a2fd413291bf04e102562588caa80ff3134323866101f60e4c3a08753080e04643a486d315de135c256813909aa02540bc807f16b904e62568c9f189a191c33084d9032e133c04a813916ba3fdc24dc3592266124a09cc0fb02321b4c577807e812b126c09c8c87129a0f5c1ec8bcf19661bf45ae407f836e13743b787630d8e127c03f80948bdf06dc35c84dd206218822dcc5b9069b186426c834c8b732e1465a84b70b6a141c1c987450f1e1d2436985dd209a32ac2dc8cb30cda31340bb85ee8b732e1465585b9029a17be7f08c9e8b730f8c1eb8b5d190e01ec04a44b7880a32d428383930e8a1e3c3a080d30e9203ec57784d909ae324c1c78fd3182a12dc5c280e3084613b486a44b78b6e1b6c283838105321da406b85e10bbe06bc09b85b904fa09ec25b849d0662045c3b3876b0e461cc4377912500964322202ccb50a0e0e4c3a2878f0e921b6c26c84d7080a324c1c78fd3182a16dc2f78cab193e23ac5c282990ed212f42f048eb888610722f7ccb50e8a1e3c3a486db0a0e17bc33088eb087a327a475c4d909ae0e3c7e98c15083a13545c2814d0ed117be65a84d909ae)) (q (ReplayFast.packedGroup 6 0xacc1448287002e0c3413181f6897f136426d84be8d9b147c2908b850d9a0ee45e746cd8a3e148426c86cd0c8220345b78455091d203622c8539053e008a366c51d0d9a147c290880e88b3148428f8459101a2f3c28e86cd101f2e8c1078fec901b147c29084590a3a136426d83b9073e1df42eecba309c7086c270c0352365137e8e98ba3042a014c8ca44bf981641245ca4459897e148428f864109b220348e484590efa137c01384e101b2138a270c4d909b62e948248c6e89bf14e4011445989b21aa429c91c5101a11645188539102a2f3c8e4851f23a631bc409880f01b2148428f84d90926123c2f6845109c2137c08181571fea177226fc4df1475205622a86a922aa4742409c51f0a4210942178431179e45545b7480f8a42147c8e98ba30a72008c108802f1fda2f3a406c5210a3e14740d286a9057e1164518880d1746203c01388131635203e290851f101a2e8c0d286a9057e1474407881384224072407c4591462147c2908641101a302c06b84d90efa138e24781290a3e148426f84e3084a0ee40808bcf0db211543ca913f16dd203628e86cc8efb136426d8b1b20922bea22cc4d90efa1164247477d8a72136435491c48d9b136426d839e8c83136426d8c2320922e622eec4d909b6469a2d4c215203911760438236883b46d45a640238c820016011800502ea0434011845d00fe10742d483b518a916a626c84db073e13a486a441d8046114c22e807f02230eac62f40058046001403f8b35101a436403f8111169e147c3be8b5f09fa10740bb810c883b2d7c5b18933236210745a983870d46136426b8b490d1e405459e894d16a215742d48f9d102a204c1ff880e8b53092c5a0411182221df45af841d16a601fc35681a9032e20342ee8b6320ba086c2d445dd89b613648248b39101a13f420e8b53070e00fc8d889470d9a1e4449985dd0c32477c5ab493389ae198433684d502ee2d22366c521038613f4558411180fe06943548b470d9a0b0459c89330c722d8c30d880d02212ac63bd84010aba2cf44a68b50822324cc5b1841d16a600fc4a38ab1055a2d0c0708111014a05dc14e8b48928f10b45c68b4c926710745a984d909ae117c4718f4916922d0c14782ad14e629c41ff8a6e901b11748d08b4c8d9b136c26c9049169e2d1c3be807f0d5a1aa45a082090b561b34108905d0c722d8c30d89d68efb46d41ee8b4c8803071427e917680471a8c4068023128e1002366c3b315e51006011880d000a10043be8aed126600fc0cb8d8715b20df436649338d5a1a8c0d4819f02e63fd47fb8f6504ca0d641ab84eb09da0bb4801893300364292576cb5916be19ac86c8b6295b332e4657867118a11df686c877d032e2d8c65c8caf0ce231440b98fbf06b11df60cb8fbf0d9b1df4335866f16be1b34627477d96b232b43368c490d9b05cc1ac44018046203400284008af304ac27dd07506e1100635685ab007e01fc3548d87080218e42bc8bfd09f62f6a2bcc6cd032e3efc35681a909ae28d45758aed159e23ac2578c4d04d22ba422b8a670af2253413146cd995e30bc27dc61b15d9100601f8d871eca43540e584fb09d613b428d821b163210045ae8c608803135c2008bfd15d61b34475440189ae1df420048eb896626923c5cbe307722c0a3bec1a90d5a09943668b4117f22f8c5c88beb02e6028c1c085210b6a2f7c11b9015176d1b3626b84db0af225341e7808916be2cf41208a348af30fb405488d88893322424c8c9480472e0c4068b8700462e2c33586a30d1a001459a8449096615e405486ad0b5623622bcc6ad0b562692224c6ad09ae16ac575440188022692011c00523962cd2002c07f000a008c1e991a515b1008e002807f00461b340118b81000a25345b4857900fe2e0c3be8449171620446298b770f16146c1cc86d10f2e2bda224c07f0af2008c002894d16d22e043be80910d5a06a40cb901b16fa11245bb91550b5316a40658cb28efb2e0c2af8247146213f4212877d1716110422a8b7d1fa62dda3bec55f048e0714408866b16ee10fc5be8387174d1b361e88ad88897111480d402380fe15e4002844b00461074366877d1926323a3bec5b521b2324c65346cd883a13f44a686cd17862f3c62e81c5048e157c1c38f9e8d9b25343be8bcb0d9a114c30c901e8efb0e0420e84fd038a157c6498c8f21b2329c2168ffd0e8212fc3bd46cd89fa2f2c22986cd21b22f4a366c41d178e0e0426b842d1ffa1d143c785dd0cc219b426a8177177d008e225894d00462f0c4a6807f0756471c5e244038cd61772011c44b00fe008c20185b316322fd46538c5f0b662c6464785bb18221d9c64d842705fe1bf2201c023089601fc62f8403097f148428f8b84880713f425f8c9a8047091c0e2844b00fe13f44a688eb17ea1b343be8c5d070e100c3c280228efb01fc22588eb17ea1b3427e8c15097e16cc86c8c97084e16ec37e8c1705fe1cc2366c07f0a42147c86c8b6e897f00b41c0855f048e07143be877b1f3a1b343a0915d097e3ff260ad0d9195d2fd62af81c509fa2fd41c0881109c2324421685b50de23ff25fac55f048e071427e8c5d179e31841c3866b174f16d47ce4811870210cc6298f911ff9112e86b881108ae329c4088457129a2f2c86b881108ba115c28d844b012201fc5fa8ba7191d2fd635490d708ae) (ReplayFast.packedGroup 6 0x27c451385d714491d5e0b9875699d713343464cb386a20d6404f816f222a3d4417c4acf99d60ee470949b189da13ac35786a106a20d6409f816f16ae027c11b89b106391cc6054835881d3082c80040e181c232cc074873104960dec35086a70a32143c34786391e223b5485f8ace8e63038465980e906f61a8435385190a1e1a3c31c8a13146a28cc398836f0cda3bda398c5190e613b3e4f682e3120503a628c80e89c5b03e44b04cb589d613a43578f9f01922d5c05a85a4929f18cc24a409d8c02188204cc09d0002026234ec6010d3903a6350868f0a36143c074821b129e092c77f83b71a99253e350868f1e6e03a42878f11129e0bcc51a89f30bae28ca4a7c50f1e2228d450989f30cd219ac4849117036a3ee426e40e98a1e03a4126824b1fee36ba074cf650a1e146c27580e91426421c7888eff1c0600bc21c8a35135a467c511866b04d63c1c78689e50b460f646d789b90e9213043698f8b079d03a62878e2d129e32d407481cb006a396c3368a349cb7396c0fe8d6c9c5b143c788850f0a363bfc1be81bf1d9e39d47168e4d039600d46a681fd10993b3e7b28e031f061d24369802f1fee45f46d74cb38a3203847678cb29f3b02d412f4ecf8d421a3c7ce4ecb866e27ca659c50f1e1d038628c80e119663b2c29c86a70c720dec76790a5a14a42fe85f82dd05b6252a85fc0a505d22482852cacd150e0b8c4984ecf8a363b3a567cacf159a175c54350979392275c17488f89d9f092c1da8ece9d971464765508793e6400e19b8a349e2727cc16d89089d970dec50985390d421a9c3478639146a28cc79b873193e6175c16e8ed881c314648438cb30d421a3c80185390d4e18e41bd84ef09da1a847898ed70c3608244eb81c9014a0a4c14f8ecb1c0a03843988289170600840a3831b045e2b341348a64a10f32cc29c86a70a3218e41bd8f37210d0cc61988a0da12e0cdc1908a0ca12f281c1968a16a10f3c4c76b861b142b285405282db121541e605a904d837603427cfc18f033603224d8c0e505110cc64fb89eb064e0cc44f6904f12ad26ae1d58dac929f26c44d38337068626ac827894e996732cc7cf851b043641e4125904ca0f3086c28d8f37209b0ed41dd8d409f4f01541d14f9f8d42146c28c821b0d1e3e9c7ced0031e6d32ce7ce86a10a321a3c826824b135a32cc51a81ff041603a47cf504da0ea093428d8ff71f46413283acff71f46033443a4f9d8d421464347907520063e7283bcdb107d13e7635085190d1e26b465981ff041603a47ce4d5f8b6e0ace06b827c81d313b427586a11c5a357c18d82b301d20a2283ac51b076a3c02826cdab0772331280acdb920130ee46685003a0060d0419d834512f6413c543500395420cfc19989a5209e2b3a7fec5a317213cde35085190d1e3cda7edc66b14693f4e1dc8daa9f4f3c041dc8d4e9c5b13ac2748e2c9f3f19b47d18d049f3b3e8c6814f65807e072a7adc3b91b713d3e0dd80c89e93035c5184f37946a32cc4f983370686284c55589669e2f1e6430e4cb3946a282c6598327209e284a716c25b03e6358600a82369abf1a8418b831904b6354e04682369973096c11a4cb5a09e32ce4b3912d146907b605e81ec995f13fc89f470d8a0a1c32201c503080531de0178c76995b1acc8ce41638366058a655c6b520ed2e8e2938ba2922f06cc48b4ca386ce3e9a64dc02d0725037e28280de992709148ad4c91899e42fa644c4cd210d2f4e1238bd2970704845c14c7b898e425a630c4c9218126e61c08ffc8e1f0714387473f8d7a1cfa002c0f10009113622689b8989f135c7a74bad8d9a2eb2624c18f0336033a617c351182b0d6409f831c97f3004c8194bf58a363fd25e9c0790abe08aa085c03f02151c9e30a8726979f149c29486b0979718041574bc78a1e088a5e2c0870106098a5dfc141094d0b5603182d522392e9632a8ba4976f01741d04ba997520edc1d88f149753357c1d48d56974f06640c8817c974b050420b84c9094d15ae2b583ce9747158c28484f8972b133c2648420972314bc1d14b8d8d5e1a9c26c8123090e2e1602c81aa970707a41604b6f837602cc0d54b5f886610e47164b5d96be2dbc5ae83af1ab12dbe5b78b5f876e2d7a5b7cb5d1aa52d7e1dd83b11e2d2d761da83a91ac12d6610f907885ef41747eb850f05ed2d5e26d80b703552d460da812a87170e2c29b8fc4922f12cc26e48df91be245c54180f5125d245e07e80f7122d237e46f897501f226325a7c3ff096a388a153c277054d2d068b085b0967b166c27c4b39810e08e257dc6a10d192bb60dd90ca95b31ae40754ab1991625345e94a3b841e4272518c5b704f5251e26c84d71267170421148158b8617ca409c455126912de25b80ea901b03ac3adc75b0f311e8e35c90848efb0c341ab46cd875e014a320c5190f4517762158c8e80a7014c26fc0431eb5014e029877d0772137a28fc6331655137e26c84db1751014e8e98ba300a613a425fc2112111014e35485391fb62e8c02984bf09be1904011881316de18e428ec29f2309014e7ed8ba300a6069435482750a3a0afc10881f48a3b3f6c2ee44598a721474290851f0d9a1df47ed80230a42147c366877d08b214745d182112112204c2768b6f053e0a8414c8641101a12fa409c2112285203e00b8288901b1ab40d48ba3187e)))) (q (q (q (ReplayFast.packedGroup 6 0x18e48c28899210a235a0b5c899217e4632072cc7914ee06b4070803109de13ac27485190a1e08448518065018a031c83a85a501ca05ac042834f1363050c2fd40e589de13a435786ad035603940928f51074a02241fb40e589d6117427686a11362039452b5075818a031c01886a70c7213bc35786ad061e3e740d59075010e248c7a984931f11448e0bc8358a0eb13bc275913f138131e67d18a77835a03ac0708a7720ea3efc76a81912246143c5e386a70a3218e463c8d85105a226417188d6997332e48c78823059a20928c7c2d905c6223a65cc8a7014a0b2c4174c7989d613a435786a704b631e465c51238a1e41d4274851b1daa072c006912293af275c17189be98f30c3463c8236a31b2b341668aa89b0b36146d3823f1cdd46166d4824d1df145d6709824d22b7330c6d283b91b3d361612682411b0941d606687ab178e146c287917494ef06b4070915b1fee143c7df81bd1daa00ec056801b002a1d5c35385190c722f1c0c884ed09d21abc83a8a7705160d24416889911b2235c42382e30bae03d46fa50759f7e06f476a803b015a146c00a84e920e945de8bb80a514ea0b644905177a2ee0b8c166892aa2ef2adc165894aa2b706b40758ff70a1e1a9c28c86390a362f1c275917703c61174776915b230a09a416e8a64a30b24c41718acca2ef1a9c31c84eb124645dc22e915aa2ef1a9c31c892304b6456a8bacb5d00be2e442d18cb29597263c3d18aca9c970bac4984cf59c9634ec0ff8cf49c97082c0fe8e4aa2b7384c1208e6d1a120ee47334e139c263bd20d6d12d035944fe5c68b389e6f3cdc06750b9836a42e27c5c0851f15428e7c280311f163e1435786ad00621db4851413d827a051c1ab406d816a0ddc8d9806ca25b086c7d150ab898e1a32850c14b063926d689689c904d226d284cc05f03e5421635085d90bae232464488d8a00302e480047358d7606d439a4ab38232045c5594f459c6a09346be4f119ad23d146ab430f83360c3c12f4ef7829605041ab4cb590ba099c4444b8d971a06848554b8d8d5e1ab435381ab21320b0a52bc31d0dcf1a340bc834e835b0384075851b0a1e44fc1078b8d035a0ddc77b41ad81c203ac28d85190a1e44fc1078b8d019a0c7c27584e90d4232d42d2845d016e03440d6818f03760d641a7868d063a12b4776827509d613a42d28091058a1a8463d8c890dce09a452b46e7931e237c0b382a30e3a1b9a52bca5712da298435e90849ddb2a1c1348a40996b033404882c5063e1a842d180b51e2232d406882f106b206b434684ad12722a444ca80f502ce1b9c37286e10ee204ac81e8117155132ce45d826911112e3618f84eb09d2456c1bb82f31132235c4168b5d0d7206dc5c685a507e20f941f484ad012205e426e88470ee203d48504b8d971a32cc776515b917609a446185a3111144fe287851b09d2072c7fb800d019a448a896c26d04ce295a891c85d04ce41d444447ab8f56217288ac6e10e461e7488a4eed8b461abc35683a71f9e00547765115979604ac14c861ca1af09dc5e54b8d8b462e32659c5a30d5e1ab423f8b91002a02f46594b5f9c222d7c7194cb5837602a465a50cb8bb60aa283ac5a307462d72157c6010dba1b8c38f87a1055e09dc5058349146a1acc2eb861c8f071acc30081170f05251600689449fe304741454f9385c6269a7c5c16b01591d5e01c87569def13ac2748f8a9ddb0174659d0bb1f26097a5c6cb91073e005405e8b8d21760c4c12f406d80da1abc356801500a23e7418990ba8e6b449439a837096a30b4c47f430f8626023485d40eb81c21a9c28c850f01d60c3c4f98b510c723efc51981bd1212259c17180f51dee3bb46f885d71fc22bec51a4b5189d613a41bb8b5104363e2c43a4b5186ee072c7fb8035196a21d2187c0eb0a1e146435086a7142627cc187863914660b747f88ef6861f03845098519063e0c3c17e820f043607246598908861f0b144f9907504360bc45008909022e21d439f87390dc203345a880f50152259a072c6af0d5a0a24143830f01ca06aa800c08704bd39fe267846c9ca305e423646f986920a2a075c0e1063e1be472889090a32143c3538639146627cc80080eb2196400435086a70d7606d41b887390dc21c743ce8e7f1a7e0a941088275057a2804300861c81d701845e381d5121203ac865ca1321933b5443a40eb8d421aec0da83710e721cec38e87230f3a1dd48928a0101d6175c51a868d218312b426e40eb854a09d40758f8f1455394628785190d4e18e4519853b13591be628c851b01c21a844f9907503f2083c10d8e5106ee0bcc5198875196a1be47f883b51ab91be64f986a11fe213ac1dc86f89ca32424070831f0a3241d410d8a131ca207241078cb390ea0334162831f142628cc35d81b506e21cec37489f309de13ac27486a10d5a024478885a5016e32cc34684ad02f2259c07a81669cff17642eb8131144628d407a868d09a2259a728c2c505e228044848117036a1cfc39c86e1077604ba37cce510a42011c37c825304aa117473f500185c624227f8c5d90bae288c6448a349e2313ac3538f10996b32d47dcc1a101913e2e7e180d11e6f02dc2d24f1987660ee478c4f11816a3e740688b39061a06448e14f0da07a3ee439f4f078e721cfa76ac1bf1f7d384e77183b91a79192e3258ff0944b) (ReplayFast.packedGroup 6 0x3b3c2ca859711ba0c7c1a8813f1202445c1409107063924066558a1891bb007450684951e15213e50485f5021a38b43e8c4951c550d7e5098a3514460ba47658caa8033480407081bf06fa0c7c00c89090fa2242c819835f1fce0d2447e88dd120204d463c89070fd7179c3f1c6a119d50d7e00c9201121a482448588ff0c021ae476a82c511fa175c8ff861d0f320d7c46e401980321f865198597143d1bae35a80f5097a058225bc1a101a10abe89f81cc813b049420682c321321c2a00cd201037e0df476a91ef01c2482415785970d7206dc76a82c505f600647f3858b0b6214e44f789fd12be045c04e80f5231100662cb81bf06fa0c7c76a82c50d4e1bac4f787e1015200640678b91096e04ec0d0838f09111f862cb8ed5058a288435c81b723ee257a375c6b90b221bac4b047dd8fc240ca375caab109d0abe16287ef063e06fc157813b0dd512de5558fe70d7206fc76a82c5096e13dc09dc0a9099e03340678c49027605f40199138896f16542c98591222e40cc2eb87dd0fc61fac1b186490bfe12da8d8c1a1019d33ae2c58ceaa12b1a843538281212a0b0a3f6c38f071a128c3f646c78ba22bea057c6dd01221b1c05780ce9f831a84205870b094614bc1e38fc08dd71ae45118cab0dd646c2904d201240b44fc8da51178fe213e239ec2e9222e175c39e51df87fa477a900d20510e9444e508920113f500762c986a1027e444c18c82370502007481952078b161a32902c59710d9480e5118a012403045c82c51ff8d6606cc8fb4feb826a0cac7f551db836e03e425c91daa12b066418e505b816e4252512c411078e128a504d05b144a27da502c649096219ca4ffc5630b1d213e0db884f144e28148fe89f6909f416c65589ff109e28228fec1170c02479a4b0c961144e1bac4b44961836e32ac4b091f713e140c6818861ea3f71a848fcc4cd0d2147de1a191f682c306bc26e87730ee21b843728161025547de25e85d71b33366426e51f58a4e152a89fc2ed1da91bae0db913f20b212ec817818b0dd52cf62cf8b3ca3e7123c31d51f1895a1a428f7c5990b462872241c6a70905385e4b3833d146933967068e17075a33928f6c2db0af147ae1a1895ca3d310445df435f8b222aac7f3890106be24322bcc1b50af11f7e3ef84f8a3cf03e42ec8856a3cb019c0e944838916120a009c01303a515e607a83350af1478e20885cea3c302d40f18ff503a60324007819121760a0416151df8ba2173a8eec1e305e2088a7f8cff113f6410616589ec89071034091c4850906048c1d14b65a0822d928e8cff50199470e1c785cd09f147061768a7f237f078c3bb47e9801a074a3f3c7e709f1188e3f484f88237180c08d86a10d4e1d7c3918622a37b04bc1058620a0b306dc07b9059205d059e0c781bb12ce3c6c25d8a0b1e1a0a040b351bb8b9a11a28dac0e1039946ce71688fd120e03f446e462388e61cdc1fe82750b9d187e31186990c3d46c651a8fe712cd1f063e084f8a35f16242d840c3818606aa183c277060d46a638f8bca909f18044274a258bb228926ccc7730ee21e743c9861d0d3636628d3c08b046d429e08b82d494bb429c52e91a18bb60292853c5d70baa28f2379c3371e1907660ec86f29d9f3b3c17482dd11f9416e2eb85d513e103868d091a701c132b6853905a995706dc65685d50d3632aa78bc82104d220a2265c4cb2135399611382771cc9215e8c4861c909f0d7c78b426d909e215c13682671101215e435826b10c5213e426884f04d2215a8d3c50f0b6146862c480e0a33b2144133887aa32b046c239518fa00242ea8c6d18f231a25ea8c7c0f501ee2a628c6c0f9133538b689f8e2d12ad44fe07a80f713e144a608b86e10f3a04bc105809ca1af0d848dd50bf85de18e285ec8a51162045c86b42af93e628cc5008967022e0abc0d780f5025542e635382f30c71428e0dd9094a10b1ad425c84dca0f70ffc2394ab785d20b4455b4307a2520c1a7d2cfa5025d41d651a8967209312f419e8f0ca00f045c5e5432f83660cbc83d49e981ea27a2549c5ff08e927a60d78a93025525664f4833512b13c468038f10936b32cc43a416582ca26d4509826b13c9038628a80e0922324c413489109ffb029c7a844fb836a03d419a84fb02593fc616d82d113d13fa635e90b89eeb1ae40978f750c393d6e09282c09b1732fc6c583b31b193cde7b08bd29b7f0eb46df4f3199a23d6c6e34d859b8e36146dc4f2b84ee21a2718c37b1f7e06f41ab41899ad63cac1d68f30830f175c4484167863e0c620b2c9b5135904c60b2818702cd04b60988189025936161d58dbe98f303f43bc416183160582567cacf1c6129de3918bca94af32d443a41ad8f5621d2075d0491f9e097a072d09900be3ff2070c0e101d606b453b8c7914ae0392255c4ab09a9295e7df81911daa1a9c28d85190a1e084431c82c114ae32e46c284eb1fe2461435386390b46235c8428a90971b0ed46cf4a579daa428a072cc7914ee06b407580e101ca146c28c850f0422295c03286a70c723cdc0c890bd17193cde27584e91fd23cda5c6cd850d4e18e427586a1032206ec1ac868d171a168c7f8c237011e0fa25c6c4e907463e2424a8493087a122252bc50f0d4e146431c8211006a32cc1878b8d02d6295a5c6c4ef09da1a9c3bb82c1171a3fc415e4a578d4e)) (q (ReplayFast.packedGroup 6 0x15e43c0484f911a47fc43d47598eb224140db801901c220dc0de8aab209e3efc18f82ed233a223435085d70f8621fc8198649098a19cc25888868eb3213c0d7814d00320384353890705da3efc1bd819106ae0afc1408758920f1ae48ce91f71119213e53391ff11311fc60368019109e1fc44428837209e0c7c35c87e08fe3057c3f8484f80da00644278885120e0bb47df837b037a0c7c655896e920f467408d888c920b25b452b8901837a29fa427c06d029a1fc407b806d021a17d48da82ed1bea29742ec8a448fe306bc3f7ca5f0d7247dc51e47ed94b6057e35c815e8fcf09046c646df84ee1b7a3f2c56d04691f860db8cab149e47f4522477980c2443a0afc1b709761de407b902f20b209243b8818b0dca057a3efc015017a42ea3eec1190bfe0b8c8f347d585c6224239fc34111211b7e07a8117035e04ac36f871b05451c86208913a854f045c39f87d5107a210c5e585d901f21c8438d82a68fab1cfc13b883c8e7f06bc08b860101ea479c09588ad0dba09dc8d4435d89823eea036c06d0b32168c49c42158986104485685ce80db16642d18add0b32168c00c806d042a2afc556873f152108568da85990faa03848fa86a70fba0d7410d91e080db1f5405a86b9036e16642ce85a30d5e1ab40df8ed506fa0b147e1906300c200c403682151f3a0c3c8008239035644c41a48115132a4474370877309ba12f456f47dd83c6479411147d58b32168c46147d1807601c23e0ce771b051dde12d87768ef341640c58778898b13148f4477981ee1de239fc2d9036e1ae42bc83331e0d199e45282d901ea007445281170ba2175c46c8fe723f60d2442390bd01ea45922bcc1170c024452241c4bb02c10d7607082d58026402a0b3c0e103a5046e0db86b5097213743b9871d068203e4865401981c200640b391b50af215242ca85970b261a9c08d86390bca1f9a08dd1ef02ce16542cb91b5003215e407082d5058a0bc43ac84830bca283c4fe87e30d7a0d742c88a1b0c06046c3c087390ee61cfc81e866714411d665fc81d28af303848f7801902ce46d42cb89050b26165c2ca87590a921a9c31e848f0f820b5450c8ff10af11f063538b831f1e04945c891c309111d6616a82c50b2e28642bcc5790a92165c4f785b10de6162c51045798b2e283a16ac5490b2a165c2c9913521720b542f287c085ab0bcc1bd86a70c7a44cc0de8191031e42e489a848f0f821a9c2f185c106ae12247ff8d610745075e35a91da82cf47bc00c890910ea059c50e91351426075c50082d10d7a423c3e841d7a26a284c35e81d713e60b6c82d857883af1af40dd89f305b615e20b3c87502ce24243f791ef13ca006407086af0d421ab43538165135a3b5416282ef1402045c0eb8a1d0b3e166c8cc84f90bca18dc2458a2b05aa433489b4167921221d43ac8a1302ce287450082d10d7a480c847896682cf21d43ac8a1323de059400c80e105e2288c48487ef0d4e059c247863b0c7a149c50e859b09f2178c4f98a3505b61bca0b3c2f114461fbc35786a10d5a1a9c7ad8f8f203228742cd80b709f2170c4f9863905b608640b380d08eb30064070913503990dc60d8833506e11bce25c86f288c31fac819401d822e180442b4019803224242cb890480331f84900801d00321d643ea84d1037602a42c587e307de3124230817c8fab480400e80190eb202a4269858b0b620fbc8a880cc8eb306ec82d8a1c88771dcc37087590f3a04b421d83b90c3d105e20b8c4e8c473f340e78331806a033200cc6b9036e007400c920101c21abc35086ad0d4e3b3c19882f90c461f443ef87dd063e256408b87d50bce1a4434784ad1f0213743b986e10e4644a4095812f224a2f2c03081d5052a088c4d347d58b2a164c3ea47dd8d72038439f87390f3a1f8c2e885e70c3a18043ee47df8d721f442cb81b70d4238b43f6831f12b2045c300812b10ae1b842e8877321821a423e8c96713e6282450046238d72284c3f2895d20661fac889433180323b3c35c801d23de038419885790c461f443ef87f112ae0c944f547df863e16542c986a111ba1f563ef9033066a1f523e8c6a11e1a12b43e8834f21c51f4639f87390ebe3c3425687d120660e341c4858b07c91f4635086a70bce0a042e783fd082210348958a290966258a311d1ef0d72006476780e1003a0cc42bc85950b2e164c90086a1021a38b43f6831f109e237431185f70fbe17643e8484f8fe227c44ab8f1b13d51fc619a832112b51fb671681b70e7e1ce439d86e10dd204ac096818b00c20334048815d12bd15e64b389f3066a15e47868119095a12cc25d8a2b145a3f0451143318d42284c3f289ed12ba164c81980f50662058425d87eb14210cc618f832b11ba281a00ec0191d9e480442781bb003a00643f889070d4224041a883310fd9240648089070b2606ec8f786a1027e28343f6cf0d095a12c43f68960941b0c7c883831a9413045c2bc4961837604ea3f8c7f1027524361409032920f06ec3f2813a82430afc15e812103e524060dd87ef0275213e00c835f0b2e28842cb81b7109e41244af48dd85020c5c6a98318909f1ae44f691f712b90d7e83a8a12803b006400e8b6505f217d45048906803b00641af8597240247bc0708ecf109e23744fb8901063e00741984907892a3bc246ec6a10b26213c0dd8a090bea) (ReplayFast.packedGroup 6 0x3d40b084ad09662ad48568aad167a058e2f391e282771ae40db813b0c02045c8f3899b0dbe2af209dc98702be2aba057c6b9036e3b5416281bf227e25544e3815f01ea04d44e68161095a12cc4e98fc113a2046409580af13d1046e35c8fe7108e06bc52b80190d4e226417180f5067e057c0b088c9095a12cc33388d105da3efc1bd818f03220d247b48f6b057d03ce07a861d20e21e6a04ec7190549021e17686c71c61007e043827100da02742c985970b2a046c0df8ed51fc60b1418f80f30fca0d5c0b1801f152a165c0ec880b027507660ec85d915a9007e2cb8cab003e2a343fc813a803f01b43f281b70032038435085d7055e12b425881d902760e3c00f84f7177e0a342f988051cca20220ecc01901c217d424a8e83047e3fd46e2416380da09c4043809d0b26165c2ca9205023503ce036809d0b26165c2ca811b1fc60c7c76a82c50032099c07086a10b222aac0b1899712ee32ac35c81b706c6175c15781d90c02045c2bc861d1eea1c143c0879900c203ca0ecc7d71306076427c42af8bae1ae46cc41d9895a12c44c2814b0822129a0b1caab037e16542c9913f0fa61fba08dc6b9036e006407086a10b22058c71882c503b20bb408d884b0f9e227445988a909f20ca4300811721ae479c46a84c51199046e44986b9036e0d8c1a0811b0bae0abc6cc86b9036e12b4258835d0c0215e43c08649115a1f2417d88ae86bb1f1c45088a305f747a427c42af907a20ec3248601120907660db826710c246741a0811b0bae20cc42c87bf10aa13e432484c50ce612c442d41639556210204ec6b9036e00642c8809d037e3b541be82c5063e058c55591b5227e076455088191572180408b91e702762ba20ecccab03b21ffc09d8a9883b332ac0db85d7055e2a9c50281d8855f175c0db8601022e1de47ba41d981c22abc3838ab482c706fc1be831f1daa0b1435c81b704ce0d8c4d2897b12aa175c89f89870c02045c2bc861d1eea1c143b987810f32018426e80f38cca1c7c066912501220954128409d86c6164444c884711b2295c17181bd15563efc45882ed0c9242f434e88a4810f053400c827104ce01b407082af037e3b541be82c506ae057c07985930b2e076404e82fb06c213dc0438a94827b052c1ae40878d7205341ab801902be0c7c0db84bd09ba1dcc3b886e10e461b943c98a8d0796021c099813d0286058c2fd80911f3d021e0db86a1010e190c18e40878d5e1ab411b8087016206ac064811500c204ba321c2751f5a401c53985d3898244ea1e5c4bd0d721e8c12690ce86c3165c3fc9032813b165416286b9036e1a8435382ed0fb2270c4dd84bd206613741408773013a1d7c3ce89bd15b2477c89541d98b2e05340df837d06ae0c7c76a82c50d7206dc35080f523ee058425684b303b244fc1e5903306c21c8456d436186c22b921e5c38f2276205a0ecc7db139e2754390903281e705340df837d06ae0bfc18f8ed5058a1ae40db83630b220f2c3fe87fb154226fc25e913f09ba058453a87730ede03cc30081170e461e743bf861d224a2f2c32186450ba607621e5c14d037e0df41ab831f1daa0b1435c81b70d4203d48fb816113b212b4475913f15d60d861e5814b227642c485942af829a006403680e1055e0d8416282e319720dec8ce87c506ae1b1c81943618b2e0064070815f06c2224a363c6a705da0a047df8191057d0d8635c81b7067e03d48fb8161119a1f3c25684b3206623547dd818f1dee0df2157c6b9036e236444c82e323ed09c61388fe700da0abc4b6859712d50abe138806d055e0d8417182d9146d0d861b085950b2601b413882af003203840af87e11fc60c7c36387f3147a1fac27c46c782be1ae435080f502c212b4259875908c21ae40db8a4b003a162c36347e18032038443d815f0d721a8419f80f502c212b4259875908c222121b0c06d04e20abc35c81b7003229048bb8a4d01ea1fb408b801d0256174436e91fb0e3e0d245e5827714a50abe07082af06c11d661c7838d09461fd21b0c88906c20b8c43d43618b2a164c07086a7236a0bb47df837b031e064418f82bf238621ec35c80f502c212b42598f69110d09c6036836104e21d642cb81bf06fa0c7c76a82c50d721fc43f08a59037e25ac1c4c38902751fc6902836087130e341c484cf01520f9a3f7c4f9220e32b484a4759837e0df418f8ed5058a03844b68a67036e2aac6558a531482296c32485d70ce612c45308707828232440e9427186c206fc1be831f1daa0db403687f10eb2053418f82c500da0064070835705f607e4138870701a60bfc0d786b902be1fbc3fb8a450fe628dc25e9033022e13740b085b30ee603cc13e8a768fef1ae40d780f523ee05843fb84ad0966213c8194759837e0df476a82c5227e05341ab81af063e006407086b902be1fbc3ac87f7148a40cc07a8161095a12cc427c72114c51d660d7801902be1fbc35c8595029a038435391ff097a26cc3f984dd0eb240cc3b986e10f3a027451f85ff023246f23f8c2c514ce1bac520436180da0d8416282e305b20dec7df81bd0322038444c8a370d4e0afc3acc7f3121a0d5a1b0c06d003203842c887f10eb2213c1b0888d0d7206dc35087c310f620dc43e9033068215e455584c50e5a21fc7da888686c325b45338a4d036e1ae455583610c02294c3248899120b))) (q (q (ReplayFast.packedGroup 6 0x3d6a3c4c5030f1114c67f290c281cb14c4072469d8b4e1a723dfc05517211ef64c684b315811eee79c842f1c651ea63d48de5086637723d4c437086a3aba3cec0b501911e4e29881f08e1f15847fd870e8f03345c74b82051c751dfe293850f0a9d1de674b8e8d0772345a097c063025d1dc666483ab199d1d6629d8ae68e7f37b46fa842d1bdd1c961ef868c8e431c8421c842f1dd51c8677284311db91c1e3838cdf19c610b467647078e0e10e42178d668e0f35742188d548e0b476459d46ed9d7610e46ef46e98072111c82a46e58b6a1782371c6e50dc6346a372c6e307523472371c3b1076e3a9a36fceb11d520eb469146c79a463ae41028e428d3b149c284854e8cef19dc1da83bb1a3519de69283b71d5919d60b180af01a22d5c09946678cce349468e83ab1a35199e89383b307723a9a332ce11076e33a221dc43b1a1a0ed4689443b877610ea325c6471a9a0ed46a0464787760edc77f46459a460edc75443618b9a0d82262c4c51d5a0ea4759464396ca240a2f3cb6516a2242a2d2c3b5075e3b6a00ec2d900391656353852f024608522c8ce23085a383a27bceb11d720eac75444c5875e0ed475344b79d263ae430d8eba88c30eb46de443b876e39ea210c0a11ff9105e24a840f09250f2e5e5818b06110e3623d812686e301340f0436385c61baa1b0c0ed08410d761ae8361117a0b8c414436185b60b74417435d814a22441748822865f00c40354329865245cc17482d9113d0ca645e882f05a2229a183c5d70bb223320b0c5a702c10c16260842308d10bee7df819105810abe76a8922828f051c4d842a784360844160415182a22a1c55d832b131d09c649582d31261099e55b8b9684af103c242425180360a2a10ac52f073d07660c88fb882bf13a40af41b1852a3b220c3ced91bd60a647614163832212da0b0c50923e9057e27585a482bb06c419a837121e605720a8c15112f60c9453e4151866a0c844c5413d8b863fe2042c085010606aa09dcdc5047e3a0a099c059074504c62b68236823702340d540f38fd207da057c18f2211007e070801f0399021e1dc8cca803f007c07081d31fea019c066406d832246c200fc06d0032038400f8f17105e1eec4169033010e208c7f3881b067e162c0578827026a31e43f5882a810f03cc00f8019105a03843dd903304ce2074417806d1e2e20c4043811b1035021e41886b306c61644555904f104e0c7c41180870c92089c4128601060d046e00f801901e620bc359882d01c21eec8198267103a01b478b811b104e1b1c4118cb923fd046e25e912f02361cbc12686e9065d03ce036801f104102be35083490d1e0df42e1818f202d007e079806d003e02ba08dc345225e1ea433a40af803202bc08d80e1003209a465987cb206622fc0db8131107e1cfc09988b50faa32aa099c6a10032038465987cb20661cfc26288b90c8e12c40c38672826306dc3598269068a12f426e876f0ee21ca43728793225e0f2c45588b9027a22d407b85d50262093433b411b803232cc05780e10d421f0c440888d20660cec174904919563c3441b88850962131444340f381e60064036801f1966165c44140f3803201b400f80af01c200641348cb30f9640cc448811b107e03cc17181b70d72176407c87dd116e105c45c84af08761eda08dc2e302be03ce3f588b4815f222c13488bc803f007c46b85971189007e00f811b1fc60d2476a82c5015e165c7f3801904e2099c07080f3027644fc4bb85910b2e29ec35c83630d421a9c0af8a8d02a2180409987f9151e40cc26190ad02c505462cb8a6c82771f644a8903302be1fac4dd40f380da007c08d8fe306921f9418f8ed5058a02bc2cb8fe704e20064070920501e6262409d811704ee401c39286e3223a01848e8413b8b2e2602079c6b90d42057c07980f502c212b4259813b044e05443f59033071e0e34251880482a3043424a8dd28277200c2308aa4823702bc08d85971125046e35c80af003e3f9c00c827100da0384171811b02760c7c1a4815110761ef423082a682a30b8c0af80f30f8e1184450413b80da09c400f80af02360b8c35c85931fce006407086a106fa063c09d87e502a220ec3de883d04ee40cc11383291cc6170c8fc82a682a30b8c35c86a102be03d419f816101e612b43e388a121ce1a4209dc31b173e08da08dc2e30b2a164c7f3801904ce038435786a10d5a1a9c08d87e502760c7c0a882ed1f7e063c0c882bf0582470c0ec87bd107a3ec411385c31ce217643f1884283b30b8c35c86af0d421ab4353815f01ea058425684b3094e1f3446387eb1f61054617185950b2620cc3df815f09f21fac42c413b85c61ae47f3837b05da20cc3df815f01ea0cfc27c885902c2179c8f8411b8b261a841a4837b11ba0bb43df9032815f007c00c827100da038408d8fe306923b541628fe704ce0d8c35085910d4e1ae4057897b137e1ffc53e815f227e2a6453a860115222cf42f38133042a2a6a099c64b122d02be35c81b71fc60d2418f8ed5058a3f9c13383630b2202bc09d81d90c0215e4396877309ba12b4079898b044e09dc86b9007060a268439281330ec23da41fe840b2256267a079c1b70d7215e43b984dd095a1c1408b860106c603d4079812b0ba21b7457d871f0aea449412a82570dda054412841d98d721a843538807130e) (ReplayFast.packedGroup 6 0xc0c34483ec8017000c652836b06ce45e464081ef03862e4c13e8b7f0aba141400585bb191a17040ca819d02fa1114344880680170dac1b3917904fa2dfc06b8b9316aa0c7c0018ca50aea0e440f783ed0d12002c0ee81db0645002e1b5836722f2320403d802d070207bc0e1800b0ea2465a191c4ad06ce0da41b58365148e293c5248649037219ca181c36706ca0d4a13ecc8100063294352819d16c212a464c844d191a126421387048007000c2168c8d08722dfc07184331932109413e8f4316a909f6001843916fe10cc64c842d191a038c212810b188a19b47ab8c0f0a0a093c13e8c8122f62f2453c8f59192509f6001843916fe10cc64c842d191a038c212810b188a093c2ba8f57181e09f42db83810aba1e2213ec29712a1000e1b3836b00062f248bc8c8117262d544dc8c7f0e81036e06981c30b6e035c3bd86bf03ba28c2025c21d0ffd000e025800301b63232025c55f0a0a07bc1ad8b7f04fa26e40258959181d09f65bf855f0a0a0e440f7835b0476303c7c1804b8532035c2db802f0702070c3a087490e8a034c3bd86db00961e3c518827d0a461da408085df0bc204d418181af0f05000e7ab8c0f0b6e157c282838103de070c1b3836512b62d5487d8c9d0a42100427387410e260e4c00183231889256e0718f57181e204437e8c990602111c4a8c10b1889036e4ac8c0f0b6e0ff406d895112b626e47fa8b5492b7157c282838103de070c3a08f610ef63fd45aa807917a6076c01686be92b3157c2828391070207bc0e191711eae08ec5bf8c8d005a01e44dc80d90b6a1d0435f8f610ef6076c5e9495183461aac24284e912a2143c64e495187722c841d5916918e124de26c90de8de313cc27685508ba7102c2e94413824a18547c782c303c60bf20a2c5b501b22a02087c1450826129206ec0dd021d16ee1c08c770b761bc2499c26712950f6e1ed882a924b1f742a643db927e24dc0df83da922f44b47fb80cc921b3fdc0c2432d837e44b47df409d865a027208dc2330116046a39fc2ef0c1618f2390c7210e7d241e09681b5220524162a485b0920715042a384f88c870f9c3f483ee8bcf179c32142e785ce392a475c94b05ca2b3246ec4f109d6152a466c60b057d231681985aa83bf45fc0ef427786d20dac4ed827713b922f61478a6891670a540aa897289fb00ac0aa809a84f322cc6338be104f209341208af9169509e645986af0b5a2f8413c8c1d09fa0da4456ca0105a2242227ec1ef06ce0da41b5836513c227ec45682ad046a08cc60384f5162909e64048be106ce0dac45e823509ea0da4119801b051a301c4598c6717262d2c1268db118ae0e142ab81ef03861abc63185ab0a422ec427e8a01141609e43c248bd9166319c5f0836706d20dac5e088ad0482277c4ee88bd13b6419c13b8c06917b22f461d836906d627741b389df16ea2314603827713b52316352836706d20dac1b28baf2302316c6358351069e10c434684d113c522f61b5836713be0d944f086a5063e0c9c18089e7180e460434748b397c20d9c1b5836511662cdc5e088ad047a0c864f089df0642276a459cc3b115f0d9c0ca819d06ca46941a8834f22c21fc2456c1ef04aa2f022f3c36d0bcd22a6317907c8f8f38a4792842f1e6505663e38d6f02b2364a453c1a9032e136c45448a1914e01fc3948c7507622282454c0cf1185229e1d783bb15dd1236317848c91470b2c45248a196b22c9a394c4d909b6220a34cc3e10b590f2e06c84310b6a102204ec2cd04ee19242eb809d0e3e1ca41e5449d83223efa239c6990d2e0ffc239849d0ebb1d943ae45ed8bda179427c489d86d616843584893a06616ba441c52b073d05260a48882911b18bc24a4379837e0de2244c48907f5222e1e38a88910f052c32e83188be3142c2f848858b3e0e741fd4883828a0082244c1a109110fde1fa83f70d4227d2440c14b2169196632a865909f121fe05b83fa8c1b14a430684f890fb00dc868487b807602b201ec03d1ea9216e14f8cae90b3020c0448f6284530924180825504511c3e0e2870e90ab178c2f48b3c909f0da430586b0906f017c41b48418a8614f427c483d8c1218e202dc05b03ed20ee73c8e7b0766343241bc5370745121e3088486871f0e3c207904690670c5487a483189e213ac2a8482784c2098c05e81f49043005405c81f51ed920662ea91a0902f17242e286b09017404c295813300be3db2404c21d022516fe29681f48b7b16fc2de86b0900f14642fc48058caa2892401c65306390dce19d83728fff30ac61481aa8ffb14242a547fb8c0e181427c46218bfe18823fcc1a107f51d2e04b874b232d1fde08c8a928feb0ba47db47f38af6439404c47f18d1605f2240c48100ba0e923f7c5070ed216dc49244fb85b613ea3f6c03d22b11fae6918eb907723aa23f4c567079d1f9629986b08fc72f3c2a5421592fa09942d182148f771eec78e8b5e88cb11b449984648fc301641fa47bb8f763cb2376c6ed1d511ea63d48eab1d7a10e46f047dd89d213c42c747db873e01661d280591ec51f662b2858e8faf1a843e785aa8fab133434a47d38d4216b23e7c53f0a8a3f123e6c6cd00fd1f2e2a485ae8f9314ac2a745278a4e462a3e3c15702b6376a2d2c5a51dc20ea477342cf83720b3a374c1750dd11f1616c90068997194426547c38c2a)) (q (ReplayFast.packedGroup 6 0x18c4285857d8bee12bc31886f0809715f42ee8953034a24d40cb874d0f6224f40d4819f16462e04094804a92a7008c49e88c70d5a16bc8c6493d891a231c49e47b1a2aa12ba2eec48d118e135c2ee474d8e9a12ba2eec9530966272a246c4af09b2177421587b11326123428b91571701264e2ee842b00451ec63d885dd895e406c46385dd18ba10d40868b7c90270ee403f45dd895e406c28b85dd22ae2df22eec4af2036204c2ee44af8d4612b425789930d1912be46384af13323b4a257c4af09ae12ec25c89a29327231c5148a37096a135c26d84bb132528de26b84db095e264a514c8c7133228a47694999918e135c25e89989453135c26d8a2909662b42514c58b118e266a4bcc8c709ae2a5c2598978944b13ac0e948c7895a067c0cb8a1902fa472c256819f032e28640be80a90d46473434688c6944313b40e94a1f8c5e407a50dcf410009231e26d88c7095e12c456a48c789ae231c25c88d49433435428780049423320c24c8c8e941f11b458c8462808f011c02480528a6331748e48c08815705042988397015528362c1858909f105be2c2858d0ff501c60b780709413146c86a4a0580620cbc01080c70109051614f81290289101e06c842f080d20562858631102927f632890aa93e313240a089f093eb14242c7405d80ba2e120a5c14b0cba44ec20f8318811f023c2b9823693e306ec83247e583aa406429687cc817f02fc01041dd847e07745e9475d8d4e18e237fc57109f114be29787e48c071d7430140ab899e050429883c701560f9a009c0130dfd231600988c493df004c83449038026240a2f6c0130bd9196600986588c1b004c306414980260522449c01311251f5e00987d693d7004c7e549e9802643aa3e7c0130f9d1fee00987fa90ab004c42a484180262102210c0130841051e009814693bb004c59e49db80262e8a4eac0132271274e009911093a3004c7ee49cf80263f124e3c0131ea1270e0098f528bf7004c2fd40218026008227cc01309f126f6335857a8e2f314c38b84029377129c32149b38d4216ba4cbc1b3132d149e28585268fef050c3fb42578916095a005c50700152016260880486c3166c1b0473d8026411a2bcc2cd0af114c626085308dd71adc39e434386861baa39ac2d10e6903ae40080ea8aef14142bb49b1816e3d8a4d3c803069d1d763ae9038893b40a416142bb893a0aea4d2c2f300dd1fde13f831c843314b410c901c8eb711dc4be46218c421d6c3fb496b8d4e18da3dcce2112d61ee24d0c0130cae196c420415982b23652135c26b10b9267e0948d2293030eb458646038c0626024cbc4bb1fd5263e2a4863893171a84348498987723a024c3c60b0581261635a84dc85a71804169861c93071a7c348498187fe46524bdc4d108d525de16f82eb0149068e05a81a292e7182c15e470f84aa1c3a4b8c3a9076a3cba4b7c69f0c750dc6292837092d738ac2178f3492c718e44b0c69f0d1d13be26983ec833306f4899401389de004a0bfc199032205fa4afd161030525766fd8e01093237f24adc2ef06f52566177860b057e06441bf48c589d213cc29e88c492a33d347ea4931a0d61022497cfd517220992495c67f0d61239e0df837e916714cc30a9168914718e431e85eb091d201e299860922d11fc602a911a8f13015483647838ac6159435847698ed20592061c08501850d8e1a183628ed306b400f83228e6716642d747138672212a386d18d11ce03f449047058942135236bc4eb230519ce33986d705a20b2c54342578c12095a1b0c0bb06c11bfe2f185e909f11b5e49082c712611b3e8e58e508ce729d449582db155119262998609074d08ae12a822a8b77086c8a14523937200b439944fd914620b2273c24b1f2d12a60aa8098892f1824242444d81c227fa1e2c569078911160d0826484d7222413588ba860b0c1423643db849213f21e6c3db125d08b61808af104590f1664f8235011609921b0c3cd1ec50d6e08c8fa50fed0c8e05a8264860715a459c427d803216aa137c4a106c1077637f870904dd076e27984ed0a95068e0f18264820709545e9409b88b62e3a001c00309be09e2001c10316fe026c048800319420e440ca819d03b631140bd81a302aa303c8c08f57194a11a471082a112f1068e0018ca10136024408181db188a2cdc5e483010345076e1b38195033a0d941a787f106a1068e0818b7f013602441b38195033a31140bd88b28207000c8d28ca08137000c650916116a9002e2198c9a80070d9c1b48003194a002c8a58c0e8017002c00191cb1949002e5aa802d00162f240018ca50a0a026c0a68103188a055486c8b7e8207091c0f7836706ca0d4c3308a7917da1e1412a8f368137091c0f7915d0d923d848b38bd28017000c652850503de068c1b381a7032a06741b486ab06d645e4640855d001631140ee8103029a2e4c5aa817b049e01ec04d86c90da641747ae8749078a0e4c24b81db089a1ffc2428c8d055a0a3c1ff8a7083bb00b45c98b548207002c6228003194a07bc0d181a7032a0674081905d03b61ffc156828f12e1076e10d821d16420ee464e4103801631141b5836722f232045bf80d7052a2e4c2ae8b55049e01ec0aa809b0d921b3c3698f5d0dae1e341e2810301be1c3424b84250cc2135464c400b86d60d9c8bc8003194a15d41c88b930016) (ReplayFast.packedGroup 6 0x1f340ab807f040603540118129084a14640f087b1069a2c5a0f0c0490f9a01fc22c84d909b61d0437a837103c201142dc830b87422c6a0e3c04901aa12342578c8700fd055e2468157183e012403f83b9161a0eac20141578092123402584d90d52055c2468101835206940cb819f0ffd03560e38049091a012c26c86a901aa040458b8b2302af11548e2410180920014011810102ae12b40cf8197012205f426d88e082030404024807f0616474c38a8c648617040406a91cb169904068e9804900fe12341858101075e308a185d1d318fa0124619410180921aa424686390046147403f40d580920354017802281ab01243e68049000a012c1c8848d095a136435481d501aa18e4249846c81ab123435481a505820124011807f0a02012c21283930e921b6c0e380d502ae0c2c1c180d702020eac1488b0d0807474c6114383a3962d0a185c48d04331aa40d282c10b8603fe4a4828881ab03fc06a80d701b2251c7a38c0c838f01240118049091a012c35480f1038e08641c1830b0c710e0e07881c7043247240cb81a5091a009c024807f009610940d484d9033e124c60887ff01ae0a4408083b90db2317c3ca91d5194e16dc65742198092012c040881318ba115464741c7832e018424680f1009201fc25684d9033e1aa426b83fd01021f3410281c7093208641c188a311ca447a1c1c04900fe136424991c7076631ca10cc0490096204c62c84551421071e24680490f9a075426b822311ed0206024848d009612b426c86a90c72124c2334049809612b40d48197033e135c26d84650092115422b8b5901020f840be80cb0432071c1c1911f1396230a0e3c219095a067c232804b0092115c0cb808107c205f41e9852516b22c740e38af284331194025804908ae02041e9852504322dea1c1c4ad033e1194025804908ae065c04083e102fa0f4c292848d025230945a381c782ae1012040cb5908ca012c0248457091a02040e384491659071e292848d08ca012c024845508ae2d6404081c70b6a1b5426c84930c3210941c184030f2a1b4438b871116f625341ea8b690f2e2cd238bc5250b6a1194025804909b22d642498619084a2c744a683d515fe1c5c5794711891a04a4612894d07aa2ef43cb8b46838f30e40e38b8a8dab02045ac84650096012422b8455091a268c224866b187204a45c54449970e04a461b408188ca012c02484550d4612b43468525032e115c21f819f09ae136c88f817d01520f5447480810cd61124460452588ca012c0248457091a2d6421f8455095a1a8c26d8b7d184e2c7c09485250daa1a3449d46d588ca012c0248457087e2df42468c2716b22c7c0948197095a06a40cf83e102fa3dcc5a9452588ca012c0248457087e2df42468c2716b22c7c0948455192e065c256819f09ae1984335911f228e32521c1c4650096012422a86a3095a15d434684d709b6126456d4219893201240cb83e10352135c26d80cf1181020602483d508ca012c22a84d709b6322c24c88c1015212f42024049941e0122039c50f04263f5a024cb590092012c2568a4708d628f45248073075a2bda039c48d13024724039829f0522305a039d1c900e6035c1d68b0680e70204039804b084a1b543a081011f06071e0948b308103012c2128b07182e04a43a6407381a6012c21280810b6e01cc7a44081875a2cc2039c5071f061d343a282d9230d01260d2848d0d52012c2568a4708d6472415f8a3d0706109426b84db183e2ddc6368c09053e071c06b85b71496086458b804902523f7c08082ff0daa1b6435f879500e61ecc63487e918b201ec0408b4d06062f0a10cc0d7091a307c14f8a3d04322e84292804d055a28c438886f703c207ec5f14a4b96b22926524802f00522bda524cb77004e2c5a523c465148b18bc5954a3d88ca28f43178b2b08c928f63948c55091a308c0258425095a31f42838a0f08d62de48e48f83053e302c3a0874501ae16dc069878f0e9a3d2416c85de941f143c86a476789b2136c29583a688cb12340d28197148a3efc35487670582283c51e863b0a92012c25684d909ae41747f681d100221192522c767032e12347df86a9034a0b0426d8b59147a18ec4618a3f8352065c8e580c8947b06a40d28197033e248c3ff4a37815226d23b3c2130a5a283c246804b0d5240d431d85ed0ece0742257c1a9034a065c0cf84ae94532c8c1d68c5e8ecf123402584ad0d5a06a40d284d90d52135c0068011072e07d40f98465057e098c1188766941f142c02584ad09da143450749cb895a1a8c90349a3966219ac59649998a5a153a4c9cb13075a30fa49ec93d00fd25e62b486870b1d254e1d483b1162d24f626c8635092524d62f084e51ebd231e1dc8c6c891b123410e821b118d1fbe14c87ee918f46e4425c1a9032e136c06888c2908b212c25888448f7b136c46147b18a0200bc1c9474d9f0600bc7f7448d9fda12b426b84db039a072c7fb9104809724d424691b7091a01fc025811123a631ca2eecc5f0afb0ee459144af8ffe2c8c0948b80891b12bc50f848d12f2135c46381970afa3efc3de81a9034a067c3ff82db127915f62be821d0bb915f60fc84af0a1642240fc84af0a161d343d886310af91ec6586848d12f20b7c49e474d8e9a07e4257905d095e06a40d28197033e287c49e8b8102521ffa3a6c1f9095e))))) (q (q (q (q (ReplayFast.packedGroup 6 0x7861268874838f03540e3893c83bf1a2c24d909c838f14e41cd80d5225a137c5ae40ff8092228404d80450092228434480d51fe602546088c5f102a16ec2be807e80970ed403f404780922284228845b18bd011604a80491142071c022844b2392305a022c1c701aa02540228c170b761464583804700fe0ee426f8c08808f035404a821d1fda0744604800d0ece0eb4605404581aa2024351819f008a0c6c02581c709be011c89680d4808f01fc023804d918e2cc2023c0d50092228435685c30a320a0c143801103a20bb417885551ff2134434285ab02a1011602581c701aa286c0cb819f04f605ec0ef807f004607842dd8519039a011457984df07722d32022c7cd035203540cb85bb04f603240fc81c30046253426c84db0056011c58f8b1d16060e1c06c807b07b61b2435f8045009a0c2a023c7cd00fe1164011894d008e0a3c07f8be6851f008c0aa8249106903fe03d83850056070c2e18beb01b21b0437b9101055603fa0f0c27b044a03545588b6303c244b459841e182aa00ac03d8c9701b20e1c06a8047051e083c5d98bfd0386092459441df838e03540cb8b59043a143c7f681d1001a0df43b381e101aa18c417e404b838e035450d80491142310c5b98c51070e03642e1804b0c620a548a6404b863209ec5a4894d188201ec06a8a1b16e6071c62885bb1626009c04a804b054a1c6438f85c30d5a06a426c819700fe1f3422c8047040a070c0ef86c504a61bec88082ab0e6e0a2400d910b0b5603244674319838e314428c85c301aa012445086a3033e0c6c1418287002207441788555052b1144623427b8076035435681a903a63fdc275820f04ca11720e3c1c700460a8413d84df187909ee06a81c700460a8413d912d162509ee40981c78a1e035410e81d1001a1d9c5ac8fed038e0a844c98c3c838f143c06a821d03a200343b38b5914363fb40e341c582ae2dda06ac04b01aa30e40e28c1b05422dc45078022838b0714025809518021ab40d4850f04f60c3408981d30426003c132823284f7012c0e2850f1fea2ef40258b4716b21ab40d481970226084c5cc826517b6032412a823f10c5071602584d709b2025460091ab184e035461c85b5070e0124450807f08b213fc13d829500463fd42188b4706322ef40e28371186e0f5c61284df0ac2307c3bd874119350dc602580d51872116426b84d9012a30048d58c270b6a0e1c20082470abe1e145d84319832e0c347df8350852b012c26b84d9012a30048d58c2701aa30e426f8c1f085a0124450868b186e09ec03f84590b6a0e1c7fa8b4713721d042008bbd061a074c0078011047213d4145427b81aa012c61c8095180209ec02488a10d1630dc275807f08b2135c26c91ab184e16d41c380230a36307c7c1874108022ef41868f8d003608e213dc0d50d5218e403f804b09b2012445081a9034a065c0cf80230a2a146c61b8c1f04f6133c24887fe84f7116402584d709b2025460091ab184e035461c85b5070e3e0c3a084010efa2ef206ac04b012a30042e186a9034a03543e681d5058203fa06ac04b033e06a40d2819707050256025827b052e0a5406a809521b22dc206acb8b01aa001204ac0230c620c7c04a427b809609ec14c83191836314428f8c46812b08740cb8094863309ec14c804b035206940cb819f063230e41b8807f070729143ff437180960a6461c86cd0a320d340ea853900962c341dc8c1f04463fb218cd12d04f6202402488a106323fcc03f85dd0092026c4504319901201fc14c8b310772137c63641dd84aa0772147cfed118d09ee0258a1916e2080e404802283e7003454f40d59e8230e2025c0491142035402581f304062f5c13d8b6d05362f7c344813d0c5e2fba13dc03f08be43fa101c1f301aa01244508291051e2db44718bde83e7065c1628fbf01aa012c5ac81a9034a1aa40f98203019209ec15f89270c5e2e040d282c50d520afc0258b5905222c1c0948825058e20a213dc04b0a1e09ec10981cc84f703542e1819700962d640d48203019206941628fbf0a1e1aa426d82c1124e0a2400881d1043315244614203a39603520f9c197058a3efc06a804b16b2012445086a30352069426c819f0d52135c01f90e108be238c16090ff063207cc147836f0406032445a889f115622e430188b684072d6401f80491142117c87f83df1e86005c3b38953181507ce01f90e10092228422f90ff0d5a0b1435481a50582238c82e8b59173a301415681f322c228fc2d688a483e7065c1628fbf035203244528549065107865988c6d075a31f20e3cb7715ee055e1d68b7881ab0b1435481a501aa0754160804b0a1e2d640d4819702263fd40648fbf124e263c3de40d58096143c08990d504262ecc14f8b66810300340f9404b8f9a020435482c50c7206940ea82c10095020601182910a3201fc0ea82c50432074c26f803518120ee4583404b832e1a4a024c049000a012403f804b084a008c0ab80d5010247240e38ca718220a7c06b85b710b61e44069827b055a1b320e3c0490d52123406a86391655035606a815703c201243e682ad0096071c22a848d0d5206940ea82c100fe008c09484d909b6080c58b8b070b860a2400b83ab0615080e06a815703c20b2c16881c709b2124c28c804b032e135c2f5908922662a142588a8a83c3012c0e384550092) (ReplayFast.packedGroup 6 0x18e2043cdc3010e36d2354cf630a3d1a8e1208e748d2739d41208f0e8d13353c1208d0a8c4739cc1208f00811709944f781a1011642a411c46199a9e0934662460580763de215ac2b5202d049e056801b010a11fc09344d98b421362301cd0b047e33122efc24b04920dbc2ef8cd1040e23ca2fdc75d21b5177e12582491af604a466845dd8b96136413185bd09a646940c145cb8336064c8d2817a8b7b14543aa451b89d207d226dc51b09b515fe2bf824b0492369a2ddc4af0b1d16460948dfe857307540f781570572080c27c457f9b3a093476b457d85c60b6c566456f81c23fd22b0cef91de610dc6f945318b62099c69e452f86de237a292c69f0c71147e41b8b5c89ff13fc19d83391339146e19d871289ff2b1c1a2898c89b720fc1a288be89b31a9c070801f0ac627fc009863889af1cd445244d1935636aa257c7fb01fd126e23588c8856b0ad4144448d834a13e2241c3b91e0111960df80ce8223169c29f8509022213e222fc6230a1e46ba07ec45f08ca208c07e881a88cb03dc07c883888bf20ac44a80f51085116624987c31245112e340816c889306540d380ce886314fc50644298cb2128a138c6a70b59013e132804f065d099e13382711265109e4c382c10a52152a20ec21f1fd9101e05085fa880b17b40244403803627ba04ac59301290a260ab828887ff15bc1e743db86ce268402943d79a920eb4781439b87623dda1c4c4c50f7e19da18bcc15062d0e1e07c82db0d7a0cd4241438585e615244c790b90c0e181450690da8707408c2b483e886e30c347b5431b8b6a101a18cc455171d0c2e14c8f4880e700cc03942fd85fa0c2c71284331c150c2e21384291c290bf62c88e2e854b194c1a48690852b165c7b183f9234d0a3e30590be80bb0d944ac819f02ae1bfa002c00500b90a0e0028a0484f7001429740c3800a030a101c0050f05077e002892a81bb001406e41c7800a15fa08dc00502350716002889c835700143f14085800a02120d4c005102d069600285bc80b7001402d419f800a213a0cbc00516dd05b60028bce82d300146514157800a172a0a2c00502d9039e00280e6822300147504051800a0142080c0051fb103fe00289d081ab00147bd407f800a3e0203ec0051f6501ce0028f6680a70014358404d800a06aa025c1bb071101263fd863a808f00140b48f66808b001402e83a28047023c8484005808e013426c848f009601fc26d84d9000a468c1d58501004600bc0268061008a0124450842508a210f43d88c7d18de1d043a487450b6a03643a986db0f1e216c3a684071efe067c2ef404d80960e4426d84d9000a468c639811116b201fa025c0491142012c1ee86ad0b5a0124450804b07be229a025c00523a63154619804796b200160258047000a013458680491142136435481010926113c31c8c1f0e520eb4611404d800a1094023804b00922284354805300e6113c21e84531492035431c8729009a081c5fe81c5040e18645f182070a0e05145f5404d80fa013426d88f481ab2cac039407d800a0124450807308a6113c029812900462ddc394815680e7014c0268047009601cc287807d1fae12ba03ec053009a01145f7820711dd01ce354863b00fe008c1068c4d025223ea029c4d91646124c0238b3100922284002843d163e16d42278b170a0e114c5248425008a186403e85de809b012c0cb8fbf008e012c02281a50d52013431d80a512463134160821300fd0136023804b0d5201344c7884a809b01244508005089e011c0258045034a1aa405289230582084c03f861b009900160cb804b01aa00147df86a9034a01cc160804709b203fc248892300a503fe26c86a923e5035626c848f0096011c0228ca7170212bc48d843909be317a029c04b0201011e06a804700fe287c06a804700fe146402488a10896012c64780ff00a612ba07fc04509b2135c48d891f07fe2472029c03f1eaa014a06ac04700fe0124450845108b6014a023c0d5008e035426c8b8f091e317a06ac4d901fe0ee406a40ff80922284228857c81ab123c591404b81fe035410e804a833f06bc1ad40ff89be03545f181a90d5a083c132821d175a011407f91610b56290412a8bc321e2117207fc0d503521ab410e8045032e03242d7889881ab044c7fb909d008a1ab40d4819722c502562c185ac80a71ca45148c72808b014c26f80d5008a317c1dc880900fd014e02280d5225a2c8a022c04501aa012445086ad0352065c0cf81c702f2077c02985151476202489684df03a609945d6841d001e442c04a8b0315fe08fc12a8c9113c5025606a880900fe0ee402980d5008a28ec0d486ad04ca14540e9800f2216202403f8459009222840e3817909be10745d683d701fe02546368be30a6231645e184ff0b6a0e1c11f870e83c3113c5c741c7838e014e02981df89be035450d80ff012a136426b81df182e46ac81341df81aa080c04a8431087214c20e3c0450092228426c819703bd014e0e380d5101244b426f807f00a61e2c35680d5101216ac26f912d0352065c1418c6904f603240f08b4c84f703fc26f8c6d012a14c42da838701aa202403f84ff08b20124450827b07b22f0c62c82410e1d0a0e35680d5101201fc50d912d09be29242d5804911420ee4596828304f60f6457f8b1d0482467a141c0d5225a06a40cb80c915e6)) (q (ReplayFast.packedGroup 6 0x11168ee852f003e1114161438d86d60be403487fb04ba0b5457d85cf02e305c41c6804c893b118c0e484790fa2013c1a7831504620c341b581e704b61234358446388f21f44027834f062a0c4c18681d30a32038435889ef002e01ac0e980e10a321ac413281a113de005c7ea84e9009e0d6426f81310446118c077849d0c920be42098fcf1e21192631b8649175112761b5806905f20b0c2099029087a1242231c2650342013c1ac836b021a038c23180691fc2127417c46b1809e0d6444c8131041e078c339816b0d1a46147f0869383820a64763824d1b3511e602780b509b61a4c23c834b1e9e13862708ff488f302d426d84790076033223cc693016a136c09881d30a320384191820f03c6079423c448f907a123a231c4cd08c511e6027834f045e008418a86b108f218fc4918f8888f30384276804f069e0c54189830d0d82322418a836b0d1a131c029847908351b060b180ee8d6332240864693816a1a4c26dc0350422136c0e94693816a013c344d04d06b105ae31f816b1b46093477741c19ae209346f9417182e20702316c70507d1188e28a8b9f0c45189e10782f3003e0982311c5bd0692327a30ccdd5047e35e2309cd75047e3742301cd9f047e399a2efcda9047e39c22eece6d047e369228fc439086e3c8226ccdd3047e35da241ce6b047e368a17ecd71047e373a098d0f909be04c440082fd0a3e088a17ec131100214540e9800d09be43e4107826117222d72098c51509be013c7fa90f9234a16f44bc868b0bba136411181e7090604c423580cd05fa235a2eec04f0a2a074c0078833001a137c87c836b041e3f542e5cb5d0aff09ec1d141698a2a3fd40b445318a62384467483ad1c3514c629883b907563382298ccdf07663822215ce191c1e0eb467342fd971e232439087bb05fa1c1c298861b077210ac78f45318e421eec30d8f288a5f184c30784f889ff16842ce85ed12d5071631381c5002513862758b3889af189c02943d791ae0f5c41644d193a623221ebc3d711750f161e2826089070dac2b4825b0b750f5e027831f09ad0ea6029831d02ae185a1b7c8db0686212211ec23d11960c1e1838894847b206411e88da84970dac11c89c3026508f62ec881915410236189808d193d04ce189804c82630dac2c2858d035213e2088c68100a501a63168052809f013c7f6811100d204cc2878b591fa23f34006800f007e1f040988237046613c42b8883106ce153c0e3810107b60dec2bf86090bbe0e941eb8efc8267013c7d180690222013c7f683a909060dbc22e84eb1f9901a60278113009e092c0348133022208f2125c04f09c204cc088804f047b3fb47fb836e8267013c268813300d300d40e780e113de099400b8068826713447ea824b0222013c7f6823d03123f3427480e10266099226dc0e104c9134602784e1075304440278fed1fee08f20a1c1431a860ea46a0414387620edc77d4111a13a013e088804f02861b0211ec24b04923cc20a1c111009e137c28a81d3001e00d48858603009e044428a81d3001e442c01a84df047a092465f83b71b11044602784df0286044434484d10a1e2d6410981d30c323f540069013075a1bd2268c143009e137c088868909b600d410881d31faa13a47d386f5075613441268f0e86df1ac430c41118a2a074c00784ff042604441b784ff8a2a074c01a84db82860ad626f864a8287013c26f824b04920ad46dc81430a1e2d6410981d319a23f5400690131b7d050e124824b009e0ad46e3814309be136c1118fd5006a074c2748fa71b09136e02782b50496092426f8db90422402215ac51503a6003c15a821309b604467b78f6d0ad2327c0cd811089b70ad41b7c51503a6084c7ea8035009e033446143318342109c33942b58a2a074c01a8143049208f40278223056a0cc440088371b150cc626f851503a600d48ad859906f6088c0f181e7001e0dac2b48c9f09f2195c02987fb12450ad60a1851503a600d411181e70492013c26f837b02d217748ad836f107e0cfc44841698a2a0cc40e941438492092c02784df043a086c798804f041e086c066836b0a2a074c00881430b323dbc7b683c50336064c2e5837d09b60ad40b44143809e083c10d80cd015b3f54461404f9fea13ac027845d0a1e458426f80ad0d260ed431140ad847a092c74283b51cf9013e7fa80e10286013c7fa84df0a1e192c7fa91612232092c7fa80e1028602b4027c211009d02b60a18ff501c22f1401d80ad09fe363c287916109be2f1c0f186731c2513fe7fa80e10a1e13a48b084df041e086c7ea8265026606220a1cff501c2143c26f83230422192c01d8ff501c22f1419181e50042083c0f1821104963fd427580e1211a2ce40a18379016a2f141b5850f2396458401d84df031208544e1804d03761aa41ec86950a6218fc12b875b021a13fc2b0852f05f914c649186f70a611bee23e86168def0edc77145918b22352237acf05049a36b2344cf01049a36aa301c603076e1a2236dccc31b3e0eb46d046d9832a069c06846d59a120edc73346cd81a2069c33a46c58f86124a360c4df0f821a8e04783e8889f113c1f546899b5608fc73944838d12188c24183b90d4506260c48f191ab60eac6b146bf90761afc4c48d0e8d7f0eac1d68d1289a313446d746b1890609347e98dae8907120c78746ad8ff6) (ReplayFast.packedGroup 6 0x3940df83650cea2d72209c57f082903960228cb301ca0332207c40f03a6003400891cf0745103e27484ed101e0e8a1bfc00d002a43f40e943138c260ee430c41898312093418940e597ea011465980af01c907261b386a50dcd039602780451966039401d916103a613ac22e816709d21b6421d8675048206ec1a78653100646b464481c9159d039602280e5009d0ade3fb802083eb013c18f8acb159907268c6891081cb28dc1ac40718d06014a022c071008a03940e4908100dd072603880e5008a103c037908d1f3a06fc76a801f0b420dfc2d440e5808a01c40728413236a0982072c071008a03940e482b703e9072622280e5008a01c40d6908d1f3a072451d841281cb0394222c04510023dbc41b807108263fb482f84158d7e08fc18940e5808a01c407284150826098412f801f03260dfc0fa4413808a2004038883708251056038909c81cb011403881ad211a3e7422680e508273fb40b342b7808a0dac02786810d0e0a3c00f826104c6014c0c982b71f7d0fb62c085870d020ece297805287071a7c18882be862b2834187c35105020c5a02bc04f061e1a041b5826104c6015c1c141f5839a072c27480e1001a07d4130430f8fba1134413418580ae07d2022c0711f4610541d9804f008a0c5400f85ab009e1054022831507da06141d98071061e235a18ac959051e0dfc222830d037a19f41ab430f88f2118c46c8847105a3d9444c81cd0bae03d428c8f44808b10541f683b300e20dac0278fed08263d3418a8fd5061e06f40e684e90089104e209831386261dc41dc8460862b11e41b58f4d1faa0d5c18a81cb001a15fa231c34708c511e61a484638396073400791d6888b0dfc1778777033d10561d99053081d104e1268fed0311103e1f68071035a100e7d180cc87fb072c0e6800d0a350fb60388ff6839316840e443d789263c421d9c3b300e241fa1d9c7330b790e3e2c481cc871b16641b587fb00a50e0e3f281f4862736cc6db83b3198d0aa62b2825d8cae13e212cc9370c2213e2117c0171f2907b627a82388263123c24a40eb862a0d42038c73300e1039e0d4846a81730dac11783150042014c077840f082a185a038c04f026201c407380b909be097412c91c10c4e06641a38fe70446079c0f6801f04c606840cd84df009e00ec8e58ff502e61cf42768287197203bc12d823d071e03ac0b3425b9ce2090477c425980e2039c05c825d0262013c12d89c1044607540f383d704b2098c35080e10eba0b540e485c3185d096626f825903420f5c44c84df009e00ec8e5817902e61cf441686730552232412b80eb16b90aa607c85610482373a12ec0e7016a42342b78f4e84b7137c03880e7100204c4107826104be02f45c881678d7e09040c440e7806a08440b38260817301c4098804f01ce4704313822303ce02e4899818f0326098c070875d05aa07247ff835681733b5426f801f04c602e443d81ec81cf137c0388131009e0d6407389c10446079c0e4908d04c602e443d82598ce645d20e4c01f0b3a0716009875c81cf013c1ac834f0ca6137c03888010262083c7ce826104be181400f85a10b3a02e4009868d098e15ac1f44071809e01c40e48347038a00d410880e6838b01c40e48199009e0d1c26f84e1238204c40c281ed00e2013c0e4834709c2061426f81991fce06f4098820f1faa0c3c07387df001e00fc11c817d09e21b5c1d18189049a133c11e81c48393072412c822309b602d405e8f9484b301c40e484df238204c4027821103ce3b543e882590a32074c007883304b60dac8ba8cb900a606941c187fa84b301c48e081c904223b543e884df026245d465c883d12fa2d720f6ccb922e90726038804f06d60bcc00f820f04ca02e441981ed1faa44b426f85ca838b37046dd83ad19a505de8028cca82e335e465d83b91ae905ae220864080e3137c098804f038a01c41a58db102d63fd4277416b809e0d2c6d884eb167213ba073c1d309d60384201823880e3071423c882d1132137c098836b009e0d441868231062a01c4073800d002200fc01a803b0392088c22282f902d618cc26b84ff05aa23242e080f90f8e09346bb416b85f23f540278351062608bc46c882d113205c44b5816b04ca23240c989d282e3013c1a8823105f21fec1628315062608bc186882d06d601a412e82d50b9e05c446c889907da15ac2088ba511922acc0eb40e780e2013c1a88315062608bc186847911b2071409881d301c227bc00b80e71f2a2f1a0a2c4a11285039e0e980e104ca06844f7882d1132013c18f82c501ce0be446b841305861acc2eb85fd0c3a1e6c38d82a901e203bc1fe85d70d66187437587a10ec244ac56440e783a60384132819313de005c28c8fd5105a226426f836b00d2039c0a284d102d703e454e4145809e05dc07183ed177e250a073c1d30a3220b444c84df009e05e43ab86cf119203e42ed84b91c5d01c60278351062a08c4186847911b2071441688990262075410781e703c6079412c867300e200fc01d81c9038213e407c88c907ae1fec2f285cf02d6461421e82991d8a19ac7634071845e013c186889909be0dac0e980210a3205140388693230901c6027814500e205e407387210935071623c84df0262013c1a78359061a08c4189831508c600340088035039212741118fd5088a0be40e2838d0c91))) (q (q (ReplayFast.packedGroup 6 0x4cc07282132266064c12f9077000a04cc31780e50426151c899819304ca0b5435086a704be0664027830d0692173c0e0843d07dd070631683ee81c3039400281330a8e084c03691330326099416a859d0d4e3f545ac85410c7610142e08b8f0b2a2ea2036c11b01ca00141098fd5009e04cc2a38b5901c2074c26f800d001e404c0368673066227044b9830d217504f621f8b8e8237001408d8133800a087400f80e502e200145ac821304ca3f5405e81332382097426f8cb9202601b2099c00516b2039400f821304ca02f47ea81710266404c1ae84df00d904ce0028b59060d03960028b59026603840b889b501ca20b48998191000a151c1798199042643544c388a51132090416581c0826704cc072c005043a03840b8882d061e235c4da8005009e143c10990d501ca3f9c1a388d91132030c45885d705c6027412d88a5027a0aea072c171105a226412080e4861f001410e8005060f084c12e42f188721d3215bc171197109ee284902b0ed20d9413d428996b2033213dc27b12490a0e340869d00a50a06284818884f7112c2a642698a1e3f3212ecbc71fe909362a28ff4847b14243fe87dd0d0206aa0fac0b113a50726353863a82e300145ac813b019904fe32b865b120504ee87d80048267001408dc5471fe903f6295848680fb0d9c029807d04b903860028549003e16b2063cedf076e34da036c6db049a3b8c69e83ad1dd101165ac8004806304cc08d4005800a3e8c09d80050062086c01a8d870bf603f2018c031008a01b44da9133032200144d2882d018e08447ca8987027e229416588988147089c55d406d818e01b409d8171006244d40028211130e0d3426f84e901c219cc05141898406163a0a3d04b0c72182c0fb40c782e201140188147226a244400291cb0eba0d3426f8eed09d220f48b4887f0b4a0b6c55f409f813e27aa018c0c711ae20b4002803102e23e540c4813f800a015402284df06fe04fa0c4c2e31131031e0b8803102763b5400f8005008a2444776857d069a137c27480a3814600140228b8d0b4a08fc1268fa71cde023c4d840a39b4a093477a404d882e2752018c14702e23b540b88147009a001403280910276011402789111dda15f48e5834d09be07242748f890b4a00c47d3908f014500c60188149092a124c06384c31ed105c68968004828f00140188045009e26d47c58f85065e0d943b68050809b001410d8ed50099031e20b847b05050136002821b018a031c0188045009e24441a691491dda0d641a884df09d215f404f85a522d2051c4e1804c8147011405141678cba428209fc6030bba0eac6d0823f1cd1028e027831f014609a40fa413ba1f20012093c58d0b0a14ba043c0a1056d00160028087024e23142d580e10b2e137c7fa81d3001a0e8c0c44127800a021c07ec01f0b55021e043838f000903ce7c7897c810f001404380450b12224c2d784f3003e0bcc1c280f30b862562043c0050b164584022804f0a2a074c007910b09be10541a88005010e088c29b916d05520c52043c045000a160c8b0851503a6003c885804f06b2001426f841506a204fc0e9800f136610ec11f80fd05e20c3c27c8087092a124c2678477073a26ea07ec04f06a20c5c20785970f960be207cc08f0529039e8d791d081cb0b8c0e040c3846608d40078a2481074634386893e800b03940228127010600140de8a7f196900160938045196a039404181991fce001406184df06ca007c18983e907de023c267823d092a04ea061c045024e039465a882d0106066446b88991fce00141b284df0a2a46942de84150b1e030c0b886d701f204ec73f83068107020c0028045024e039c26f824107d20fbc04784cd021a030a073c04f01ca049c0228cb501061a1c2c6858502ce007c1a482350d021a2c002836509be469420a80c304f603f407384f882cf0bcc3564083824e0014072804f06ae020c1bb84df02ce1cfc4ac828f050214642fc845107dd059e09380e5008a32d404184df05da0ddc02783570512007c111816706ca25f430a81250706014a144c12701ca011465a808309be0bb4027835704460c347c7897d07ad090644c882d01ea211a041c045024e32d400280e501060bcc11184df22da06243ee80f281070a2418e80050106137c21d8241047e405218ec04509be0014351428981ca013c00f835706ca137c28a85bd03a6163c3ec800d0022159c144831d03363d8c072800506ca104a1bbc0e5008a32d41768005089a14542de858f0fb2067c46b86d711b222642eb882d05c6177a079c2230a2a03ca189c1a51ff105c628a87dd0b1e13d437d8202824f001406640c3862605c411f8cd68107020c3f38dc6810708fc1268e84800b03940028045018632d41768fab018601140728005196a21ec04180891fea03845fa82ed0d52088a061c0e5000a44fc7fb400597ea0012051c96d14c21e8c532400581ca11140028fe71fea21ec0708859118500160228445196a03947fa84e9000a0bcc0cc80c304450016022804f1fea13ac22e84e922c200ec2228f8b01ca0d9409381bd014605e40b38461138600141f24127808a013c7fa84eb08ba13a4222875722c232d48e5803b01ca0d9443d801503ee088c1bb808502ce12040938469047a03f471540c3a2d621ea002c005009a0fcc0614461800a0e92222cff509d2) (ReplayFast.packedGroup 6 0x124c3e18481000a21dc40f849b10ce1ae443187ad04aa1b54436856901f1126e00a8fd510d9090e6c88e5d04863a2a241c483091f088c17e80150ef21216002884c8907120c29c8015090a0014240448783f2044a242c877103e0fbc25685ef0bfe180443887c310cd120e12e826889033a3423dc3b71a2d11e6016919088ef157c8c844218ca60d3a16bc2970542379a0d9c1b310350b2621082c905ad11a67c88576835303f427c860d0351108621082d688cf00341d2405980b2220a232c3c709a9113e41b844e88c73a4c4cf8dde88c305b427c444f8f860e7c5db85330581113630483a4885310a46b483b51aad10a61dd83b71e450af629782bc8243048480844278982222a1b9c00506e5108621088fb059a23c2210c2e3084d0cf6002833320490b86837844f089a108419e842912ee208c4bb82e1105d10a62268421067a21442268421067a2074171885e884310844bb890b05c223f219ec44d002a154c002833d085225dc00a82e112950cf62268015067a23e222fc50d0f91113e7c481cc889b044c31f444ba2763eb444342c992ee0b84164444593ba0fd21a9d13b06a50e0e27a838288772afc19a8994886f00540b2801906450b5e05282d7014a26dc16c88ee85d71aac31c42d785d60b5a218cde31d820a6474444299d72029429d89be85930b24496442792ee0b2c4e240fb81f639721a9cbbf06a510864d78f9311d9107e3538132882f170c2fc4415957e2a4416d8938825b03d40964127824e077e00c81de8827468c8b4859f13610d161a28339151510462f480fe86ff182c1bf440f8ae215b426b42d785ae244a202c9512115056e338815b0fe50b9e84b82e711d50fce8dd830487af1a7c31b43b3881a13e21d6c9d508c90e3e35386a10b9e27720a2c3e9028a0fba1c6c41108510e1675d8ea908663ada1c1c4ed0b1d0666212819886ff0bbc17d4377803216ba1aac005233d097e0028f8681c3038412f42d38d760b4a13ec00504f90d0621c87ee81f700b407d4273800a09ca12bc1b31f35047e08f825684a30c3427684eb04a208e20fac1d503e90cfe29a8052867b25dc4eb433b884a1c32124c249095108fe11f917c8033001400c43319e423c9c21b8e0c865f04d486e4329938e0afa03ec5a700f90c7624984170e150c5e29782c0862b0b8c562431385ba0b6c4a041a983521212187c0130c750c1e04b90e51f310bf667a878085ab3a5c1da8e8c8573102c25242b79d9e2852154cb5923a10a0e87c822280db07540f7806c84b30964029426593ee09944f6425f84be47ac50b427b87ba0e22132c33d12ad097e19b833512d1096e6a483bb1e1109366a483b11e0509064d38358832306441604231a276107c0b341f583de1f9200ac01508bd07ae0c08183006627a20a4c149094907060708975067625fa0ccc41f0f71065e0cb81f4832310840ec417792e23c541d78f2282e31fec1ed415782ae0eec1db8ee082af34cc09dc3b51a7504ce31c87150c7902060e681cb09d20202091c44f1ea9046e809839f001a122c7aa40eb86d213e429781570241039e7518d1907723a72072cea31a32081471e406d83d601b2070c333067e0d044c840b99d720ed4754406d8b02161c4e783b2802b01b4073824d002901b600a8b591681005606690f90029015e1e98388809f012c1ac4015819a2d642d84005809e00140b8806d002a02e465a87ab04f6038407282ef0d3a015a072c0e1017205c400a800500da1eac65a8fbf03261a7413140e1817205c400a804f000a01b413d8cb506d614242b487550ff60a0a05cc0e1000a084c40480e504be064c7df80b881cb0384036804f234a00141098809002a14240b8882d136a0d9411e91330332064421388a50276090444c82cb05f90386027806d002a188c05cc01502e2001410980ad196502362b38f62802b0054070407d82ae210200ac00510120052022c12303423d8a00ac00500da1424027801506ca3eac02285830b4e1524249853f09f224dc340860d00fa0d5a022c0050426001403680151f7e064402282bb0582171c2184045800a01142a4813b056e120a022c00510120112045c52f057d011600a80451f7e0014027806d03263db4296808b0ad2169c28480e5207620cc02e8820811700141098f6c808b01b4885806d000a003c28481d2802b01b48d280451fda0054002808b04263dba045c04f000a01b400a80450b4e0dac284853f0ad213e40ab808d0a9220241098043171e0f147b6808b034202f405c4045802a01b400285a70a12013c02280eb20e63dbc0d080bd0a5a40d42df82b910122332075c56901ca1a0407540e586d614241c6816d20750116002853f0a92005403685a70a122d6410983c51ede3f54118807d101618342498ba8802b01b48d2817104da00142a4813b00da013c022801506d206740ca8367065203941ee817d0235039600282791012039208dc58b06a90056002806d0b4e05c478b826d0a92005408d853f0a12013c24989370d020aa41a8411b82e2046c1364015800a14fc03691a5000604ec0368171000a005426c880916b2120c0bb8129047e344200ac5a70a1215a488591a7011e13e400780151f0a3d8c0d281a920262ea448c83dd08cd046e0368431000903961db8b0a81c3044c002406d800a044c002821d023601b407084df000a)) (q (ReplayFast.packedGroup 6 0x115c001453383de07541118b9b0005144635785af0a2200e47e845118d5e1a640cb4241972606741b28173048112960178a6a872714441c984a489fb11543f644d78a121f7426b854a85031abc35385a7050102f605e908a89af18a414043d7a08a265a0bbc1771f4e10a2022c0450353137c0cb41018762348a022c01500de3fb45d480030a5614242a882e10c5618c42d3810104060f5c2e4804507a6135a022c52b00b201140d444d7832e4272250c2131331123e295848d8a16462a23fc553206a031a020c04108ae43fa228c635207510de432881f0596219a209c21d1fa10f36287821d0a561ed218ac0550916104c0354313843600c2174c005135909b621b826c85af128472d41a58a1618bc22881a50be1037e03d80df21ca434a0d8c2d7036237d2052c3cd014a0c4c18a40a5814a0ba4541444d8a82151c22641a58cf606920cbc21d032d118600a9035089701bc06344438d1a110c327864d120503ee74c8d9101f63a32221c5250d190f5e42083d68727142c33c85810b4e06960d28460800316d40048001085a24c41c9443b9faa202a208c137206d0ffe0ea81ef08210d5e74a8dd91b223a34743879f1d350c461888356825f046409743cf92ce005441a43a9800a13121b1c015157e24e456e899515221ae427d42879f460342142c4431755001e1b291350bea001a0f6c285050e006c0f6430f82de16141874359802a19ca1a3c0190b750cee00a88ac84b3005449c8abf05a22ab2118c347089507ce27e889883a717548189084832f084c10f80c682f30a646af416389a6060a084c47f092503a6074843a815f135c10581ff19ed00c60578031019903be26986948063001c89a8031007202a4084810d03e6047c29a87d501c203bc31a9145049903be504864a800f001c7a0803081cf1ae451940afa34a00c2027c1d91f3e06ec0cb8f4e800f03340188039000e06fc50481d309d21b345ae4007815200c401c801502c6001c08682f9041e28240e982c30d3e32241ac80e101ce0014267804f0afa28cc1b18a3480630874018408587c21c92034c68104b1013670b8a12806303348b080311fc6013401880cd041e137c33b803b03a613ac26f80af002a0064191845d0c96012c00289f301c2013c806832b066a281a027c00512cd01360188fe30062033402784df01520384026404f8062033401d820f091a0c8c26f81d309d61174057900d015200540a8804d802a013419d848e809b057c0734031819a00ec5fa806901de00c4236846b009e06fc899804d01a100c60b180af01de01a40668ff509d62fd401d8731037e3f0c068803116ae2754054808506ae0f941e78231083244ea0afc0150aed03be03480cd1fea13ac2748bf5007600540bc9123037e44cc17680af02c63f0c068803116ae27540af83a90852058c0578357087a03ba1d4c0cd224606fc01d80d113aa05e489983d917ea10a41ff835681df03bc1888053075211f45ae43ff89aa124420c888080d301a40668bf5015e058c29981bf010a2d5c1ff83e48a6702a4299834e80d313340668bf5085203345fa8683092a01a400c86768afb001400a89088aef001451143ff93fa0ffc346456f841e3fda246c6a10d1d103e28b840f091913066f184c119b115b66e58e55085e393a2b5c7591399158625d84b912d1017e142828700222882010c05f0041108634684210d29153631785528a8b35ac0ff8d0288773afc6b581fd1cb10706281874681c303840e0426588762a420e0c1c104c914fe76a834e8a6b0d641a784cd0a67194c346451b800a3ae227fc2051d810d161c18b3283830d140e042598b0a0962277c019136a0dac02944e1840a390226dccc1040a35fa26cc2ad1179135e6a681fd1c990cfe0f887930cbe0cfa0b8c54302e1011e0ce804686e71adc1b943a986ce0ea2125c0051e25036e14c80da846f092c11b411b8a56046a023c18f008d090e86382a50ea9041e0028242820b041c082802089a3159c4fa43c580320f144da41b3836e06ca267c00513e5130e26784c2852734fc699842d1a69061e1498186899f133c6f2829b1d49133e14e829f1bb5130e7458e9b05423762260c2051b9111d605f89dd1ec50e862ff8119101a11d210ac2211f45030631a84c0817b085405e80c10741130610e8552894b19e40d5436f86de20ba250c1ff0416341224ecf6b08d5126e4be8f7d22d9123e6fb8e0307723372241c03f21fd02fe05d80be88d3273c34844678d3e1a9c355825885770aec16582e314051196269817c8527119414f82931bd1119670382911d991166017802919b911364e7868e81f303e410381fb19ed0fce1f7846507d100c68d38030879b25041e682dd12350bee219866b08d10ade3e7868c818f0adc111909d056e088c063913d20de18e2166c60708990b2600c85ac856f031c0ccc5430a92073207cce3d04023462063c0c70332088c07c4199818e066422c8199018e0adc0cc82c90a7e2f1c06380050dbe074c491800d0f860e920ccc0c7002a066424987c319710aee47f890b059a23f20ccc4670592031c5e3837b21aa074c008801519721f0c17d82bb0c1e1be42f9819907e621ba233c2c9178e14fc00284830f86124c36f846703a5120e0638015197111a623487a48593031c07cc2e109261f0c16440c7891e120c29c8015018e) (ReplayFast.packedGroup 6 0x7ec15688a5032e214a042c277010a0ac60f781d50d4a1aac1b5836504da2d640cb86d909dd03661b2800503de0da4156833b13f502161588b6b04ee07bc1b482f101220a1c0428bd506162f6414882ad111d021613c836706ca3d5c8c08be9010a2fec06c85071f061d143c783a3094a0bd437243a3853e2f64185c21d229d0bc687d8b3e8563283c13b428796b23f2213bc27701222fcc00281ef03aa0da41b5836504da069c61882230b720bac2f341a78d4a0d9c35781a70d560d9489688af069e3d3c2d584ee84ef2fcc00281ef06ce0dac11d8b5b18262e4c5e6825504ee277a0c6c36906ca4364143414f802a112a090c52d0241036e00a88f881af10e401783810b6e035c1d189b905e2129433486630e821d140d7814f01a61e3c185817922a6045c85b86010e5a1cbc3958723031a1ebc15880750ab2036a203c46f06350f3612783cc87eb0cc428f84351e750f363368503126907061d184e503810efe2d78635008905560aa8bdc875b3b042db8e88827b19941dd813c8747140c2f09051137108b633685030abe29e43c28f6101a616dc11643a18a060c1a1cecce91a5e05e46b6438d922a243c11388fc86ff0c941e740018a0e00021b1c4b508210d1e279834686a7084c089409f8376027a1a3c4ed0719049e1b48126863b064c64880be861f02a4576887f0fe20fba16ec3c7136109ce0d485ae84cb137c1f3424b8b1a06ac0b6830e845706fc06841eba25a049626f8b59024a3b5412c85a51f46019412541259f4607ac11581250c120a9a115c1eb00c209942278727063a12547d1804b00ce08ac1b1426589be2d6476a8259002a287400282d484970e8c274834c8457101c1d641eb83d63e8c00a822b152107ae030801512722b5c1258abf04e607ac132427382323fa2132c015049609920f5c1eb1521092e00a8a9103d6005449c8995035e005449c80611f4644d456b8add06b60ebc35c8f768457005449c82db05c62afc89a8adc83d700547d1806515ae07ac89a822a83d7005449c8119015206ec0308abf036a427c37087390f4e2b7c26981eb063e3fa2115c01512722b74171849316b23f9c56f85d715ae1ae41d083af1e7a012c2fa41cf802a10520adc3cf0ac212f4513413d99d20ed466f41239bee0ed4701408f8b3e3d8c0c983f5073a14ac4d883f9024613a41a6808f136a44cc26f84930851048e2cf83f50a5616ba08dcf950445023e1bb8a5680b3143c250400986fe38ac09e850d011e2e241258df5039e056c1398e1d0a56046c2a7800907aa0fc41e98d7d038e38d4109813f1b9a37947ea91790a690026004813d011e14340e7862904e638742958b890086048c6f28203068d00260e78e1f05ba373409e850d04e6387408d83f90a560f841ef803d1c6a38bc212843f09161574712805909320efc4ee859b0ea21d3c2d987030d861024004845d1bca375c002822a85bb04f428682731c3a023c29582130a9d09ce09e8b59076233b20adc13d16b233b4286808f03f208040ad41cf827a2d64676850d011e073a125c13d16b233b4286808f0c6a073e2a5852b0955056e4cc8dcc827b114c1258cec811f11442d88de5000a023c00a8197109a023c0cb850f1bca092c67681fd040e37346fa90350c6a38aa047c24b19da37940e78d7d004a00142288e35011e38bc1e8874b1c3d023e288824b19da073c6be84511c6a12b41f5813d0f2e375c7f6808f042610ea09ecde50086114471a8511039e35f4002815b090a381c3e984ad0d1a0054365870904e60db42998e2b027a0f346fa8fd106a6225c48282dd11a514ce2288e351bca0014369878d0a6514d60ee8dd68a6712c42bd4511849633b4255c3b11c3912160fc8fd0839f073c1ef8485027a38aa242c4510fa638bc6f284851c3e001400a8e250946126443941cf8956143c01d8197039d12ae22885b0890b0f541bf44519bca12140fc824b19da07f410582071b9a38cc6fa852d08a201121bfc37f1c2912161258ced090a114e71984df08a5121600a81a9090a37921bfc3b7076a33b45ac8e3284973e8c108821b1bea12ac6f280050a2224241bf824b14250dfe1bf8a01059627ca125c21b1bea12ac1258de48a23084410d84ab1bea3794002890914660b6471586c5140112ae5ac8e33002a3e5402a83af1c39115e1088fa288a70ee470a4389832e16c217bc6af0b5d09062d78597071106160d082bf030908862a4854108d2135a023c0390336011a0bac1750d2908660ed8ff8810b2fec2168be880070904042821908a6000a10cc0850dd205d486c86a5033a0f641f1868f095502161208b930122021411d851121b20da41b2821921f60884162828785d6248a110c6a50d220d9c1108bfb17aa2ed45ee82970cde457a110c2790442304c5ff83b905ee086c58242418122021411d8240844309e43528691050e08843378671234a32da143cc4b18320ee417b821b162108861108bd1052e2a82110c1ef06ce0dac12a830114a9086604282790a22436487d836906ca32a41dc8b251f46086c61682eb04cd021610c8085034e065414340858a220dac1b2821904d643645fd83910d4a02141ef916f17e219ac46c42198432000c22b8494843314cc86c86af034e065435585350c6e08841ea80d11ec6086229ac457171d14ce299853522a2436409880028a6b)))) (q (q (q (ReplayFast.packedGroup 6 0x1e1c273400f80520214680808f00f201ec0fc909d01d226e43a08f6101a6040c6898f6520de07340e584eb04a2003c8cd839c810b00a40fc808520de0b5a042c029041607f403d8079011e02146e5800503f2024c0578097213a396204bc2a10cda0702049c02d213a39644dc87410e92034c369917d012e38dc7298db105fe0c340bc8e48811f01ec01481f9011e081c10581fd05fa024c6e5803f20ba0b5c2168e57050a3952049c39101e210e42b682d7018a395a047c07b0052023c68081fb05fa024c6748439085e0b5c6b480c51ac9024e0fc803f20ba0b5c2168d69050a3592047c07b005207e410481ff05fa023c66a803f20ba0b5c2168cff050a33f2047c439085e0b5c67f80c519f901ee01481f900f6082c0fe8fed1c9d01ee01481f900f607fc7f68cf880f707e47f68d5880f301e40fc807b1fee333a03dc079005207e40ff8ff7197901e601481f91fee3602014c1f901b200a47fb8d96805303640fc8029213a3afa014c02901ca023c0fc8fed1c7e024c12789b90e921d0c36987870952130482e8f9700f500a604880d9011e07e47f68e3f0126427475f89b90e82034c03c8e6104be00a203cc1f90396003c0e684eb1eca130483780d904a208e403c83ad08620bfc159402993721d24369802922f9036604781f91fda0ee471f40c58b8205aa049c425011e036417e80df098210e4217807b0d8e024c06240df811e07e401f905d00f610b436382850189036610682011c8903162708eb481271704320408f83f2023c8378d28811f07e46928fed1a3602142608439011e004401d84db0166349c4dc80930e8613942d985b70b6a1e1c68a8d2105160bfc37e8d0706e203941278f5e816707e484e40939a4a0214260808f0076136c0fc8cf11fda346c21c8501070214840e189b90e821d143a180d308021dec3c787871a0e157468f8db1039a0bfc0bc8d1504a2039415083cc811f07e40e5408583f23d9203dcd2909fe391a03cce391a2a081474440378006142431285410406004c0c4402192fa047c010402580f237dc021807b006e38146ed80851c0610742098cdd1bd6081c5c780251ae60f7c700808f09fa37fa012c0791bee0214701841d19ba376c01b8e050086104c6f5820700f62e3c01283d11c02023c22a8dfe811f00243ea866b11b22184482837b06b9009603c8df7010a380c20e8cdd004a02446ed8005006e38146fd83eb0742116c004408581b201e46fb807b075e21f46fc4079876e337403c8e03075637e401a805500f601aa03cc3b700f101fe219800880f7376c0428015000a01ec70183bb19ba37fc38a81e1001200dc7028e010d2a3f6a03dc015000a006414483d51362287201bc0371bee024c059803787ba000c6ed808507c235cc01b8e03083a33742898005019a21b41e98dfb011e01ec7d086c91eba0f0c1e0855712ba13e42e285c900fe21d201bcdff010a03146ed80d90f120f4c02a80370a260e64002871522420c54004814912ba086c6f5861b145d03661dd8cdc818b0ebc6fc4085810a37da059cb590245024e1db8cdc810b0edc091807996b2337202dc003018a472c02d80311fed016e00191cb0076275405980c5016e02d40c9819b21f62fd47fa807909d2016c0428f8f074e2d72042c27f015214fa03cc0c51fee006e7fa850f00060c4c111400389be006c001827900f202142dc800301262daa042c003010a2f6400d85390319024e001808517b2006c29c813917f502168968003003609e403cc3b91601000e357801b0a7201e40488003010a45842d5912d047609e426791cb07722c1457a8299165d021600d85390d4a1aac1b2808505ee13ba042c01500f22e4c002801b0a7207bc1b58085177609544f2407988920dac03c8b370d5e006c29c85ab06ca26d2042c36506d600140f7836901b2179c19d82eb13c2460412a8bb880f3037c00a836906ca19cc06f8015010a006c0f781ff04f22eec5a2802d00f222bc0ee8c3480f32d1403c81ef04aa00141b3836b06ca30640a8917117fe08a4180870114a228e436883350125054660c8367032a06741b2817b02a1037e04280df003609e40aa83ab06d23e540f980551841055600d85390d5e16ac04290f901bd04e6175851c81bf006c29c81ef03aa0dac1b28223018e3f241354085803609e4896808507722bf2042c1ef04aa021400d853904f207bc0ea836b06ca069c136821b23250216002836706d60d94190401b84f20d9c1b58139003600141588bcd22f232145c98b5b005a431c6588505060d006e09c808504f207bc1b38195033a0da41b58bf317ba2ed48bc8be5218e2e4c11a823317ee2cfc27a801b049e0a345ea80df055a2f647a0817b02aa0f3a06fc24f06ce0da41b289f913f60c9419380de827302140cb813917e62f745b5830b17b20a6c1b3836b16b22c04094838c8273065c04281ef06ce06540ce836b06ca001412a827713be27841928327079e04e44f34277810a0ac46254197800602148b882f1032e312c601830b050e09dc60c419783de02141788255000a000c352836706d60d9486c89df032e278434884d306fd0bc68b881ef06ce0da45f98bdd17aa0c2c18084d917b1065e04281ef06ce0dac1b2825513c2277c4f38327032d05560aa8b6a832f312c14381ef03aa0dac1b2826d032e26d213bc1ef06d2) (ReplayFast.packedGroup 6 0x2564128805c822303ec009811b022201647ea411b877e3dc2088c1f90166295a07dc0130b2e07e43bf40b3802607e47d180b70455004e05981f901f62314243800f0b56414c0f88593051e256428c80130bda105a085c1f901ff3fb406340fb81f63b5446140fb83f20bbc40480ef87fa003a064c11920f502c60d485b0814b16342c280c8813b00144de403d807a240a027c0a9009d00ce08681bb0065022e0d48268811306a400a815f023501c604e886680db1224249405f908a12f425988d480a312c4439402f843e1c5410a850b0c5e1182014c62f0a4e23740ed8110801b0f24222400b80160034342868721b2257a008c67d00a50036269800b239604ba005c4d30216053c07780b100a23f9c330814d0016003434a902915f6110c26f834b00e2017c4da89231d1a3a6c6ec83411d0d003626f814f0216004400580ef01623f9c017806d0d02458487b90f900be0034014835703ee031c339406d8216257a017c14f00a23f9c2c589b48017042c0a780ef016201447f3802f0a2a137c008800b136a0064036858101fe05fc18b4011a1d20d2c88681828017042c3d4802f0a2a053c0778fe722c243dc5d3800d002202244bd808b051613d418b8353028e0294005408b8f522334052835681133dac7c782bf0116183c2b3816a801703bc7468e951d3636446ec835700163dac3a0897b1d223a4c3a98407092100be085814f01de02c40288fe70d2a40a457d844309be0d2c03880c3136a1ea407d8ff509da02247468e5d1d2a3a6c6ec8e990abe00bc17d40898076058c7c782bf0652029408e808908d605ae265842282c73dac4bd80a481f71ea40a68ba701f6029424e82be82174694085415f80aa088a0a7c4d30162053c0af87d70d19057e2c5814f80a2053c1a58aa31185053e269869501de01440958899234a130a095c00510e901c603882b70b5503be07784df0162162c1c440ef89be02c4107821d04363f9c09584d301de2bec1a583e507de36c41308a370ced04ae0288fe709be4584058820f043a086c095816306960f1433b412ba34a134c085c10b14120fba058c0b1213a04ac3418ff7025f137c1f7412ba13a134c3464105835a033e84e811304f902c684e80ee80a306ec0548c4908ca134c0dd80a9019e02c420180cd00ce312402884df016e04145d58c4f0c85042e0b9817481c7033406780b703d50376054908f03d6033203dc33107ea01ec713409d8d72207c0db811705b2180406e80e30ee61edc256809d10f23f9c1e7886501ea04ac42b86dd0ba21c7c1528f2b0f8902763db84ad0556095c25883cf10e62194118809d10d1038e35c81b701c5037643580dd10f21ae40db80e30e721fd443a858b0591038e2bc886481bb1804375886481ab02ac43640c587c203142d78019048103162a4853d008a169c1f086350c520f6c069830300fa053c0c28263024102164ed850b0ffa021427c409f88824502042c5650109018e071810a807b15c4057401f803e09ca00dc59704e5001e00d8007002a2732003c015000e006c2bb81b9127e296c17286bd1f6e018c39c8375120e1b8425680f1214e04bc5698aaf15c2168c16e861515c612c42598ae9133602a418780dd02c500e600a8a228037001c01c801b02be00f2032c09f1e9d00f603280c506da005401e80d503ce05ac5c7877882d7142c2a5862f1d25035600a83230446149c749403d81aa00f419186a70a32472c2aa82f903b20b0a01ec217129e1fac28b803d019903563188633171e1faa032c0d5016a138c032892f22aa2d644a784f681ab03148aa8b5905a903162dc91cb0f3a0b148df80c4803700e400d80cd01aa0844066401b800e00e400a816b0aee006c0f1803102da20dc0bc8d1707623a3a0bcc36d04b105b606283f907aa12020b5c039042203567ea81ea818b031449482c7123503260e280d4818b0b6c1688a6e810302040074007800e00e600a8a5a800f05ac0df80b50066001c0df91351f4602d47fb80c88067031401980390191001e0b5817902f60cb42fa80b5037e00540648ed50152001c8d9816d0ad6125428d417b9daa3f8c1a480b5037e44b4064856f231d05e600a8a23000a12546ef416d802a2d64018855282d70054561412d80c60b7c096415d86560cba0aac1350611000e001824a82a3000c26b414980060e4a09cc0030441048e00183128223000c0d24069800601a2018c0030061013e001804e8207000c20740ff80060fb2074c003067d03960018188813f000c04f40df8006077a03ec00300f90376001811080e3000c03840d9800608f206ac003095d01ce001807281a7000c10140c580060372057c003038d024e00181aa8123000c0b6405180060142047c00301fd021600180d480a7000c029407f878e13240a083e707d625940be407b886a01fa03cc27512b100b607a91ed09f6062c0308f3f02b900a6001816d03ea088a007c1f91f4607e4014800500f601e4016808f010a003c0ff8091213a03a44dc919f0e8211dc67d80d319de3d9483781cd1b62335416b825105fe05e467940918052003c0ff807b010a023c03c800503f202bc05980e913721d243a186d30f0e3e5c16b905d04923352007c085011e01e403d802903f2003c048909d0a8902460578091000a07e44dc87490da6024c16b905d205a0262049c9b90e86)) (q (ReplayFast.packedGroup 6 0xddc262407380e60ea443a4073898a006443f8005002a2872025c5911da1011e2958092807b14a40494039800a004a00ec98300062582009c01d1212044400e8909036e004c515803907760ebc1ad4039803a1ae40098a2b121206dc085401d802628ac48481191466011c00e83cf007228d401e8a0b0692012c25684cd098e288c516813708e640bc3b9876f0ebe1d8c064404b8ca60f3c484801314561a447d785e3144638b4086814b08362d3c516403d93e600741e7804700961b8401e404b946600741e7832b00961a5c023872d01aa055403c8a00809700e451a8a33003a0f3c48489f307ae288c2f5804b096628b432889fd1912019c50e880513b900f6484812d0079012e0db84dd1f8e057201cc9f30072242200ec9f3003a2422023c04b008e284c00590868097284c0189025008e002c51a84b91446012c43a404794261af40098a2b121204641e791ed13e500f651989ad226a21d2009c909002627cc00ec039021d004e0098a35007227ca009c9f3079e011c51183871426004c16290c880270f3c0238a23070e284c089801d05e6004a00ec04702260f3c5118387142603d40d78a3301ce176401e801d14020bb48374047808e019443a401385de004c4d64047879e03d450982db01be040c25684b3145a19442e9840b069e129c012818f0336011c03980cb10e900c643a811d10ea3b54018411185c627ca018ca131e2600c4081836d02220f3c2598a2d003226d416e8a1c822300c406e89b4806300c443a410393e63c340819002821f002c51a41039e1a002c06f40fba2c20f9a004c009030d03de28a80e481e71fec31e40c986c61a6c06440ef854e3e8a071c2970459022e0458b4081bf0cd419983ce80bb143c404805c81ab0cac07d4009801206c205ec4551119018e2238062816b142409c40698b1a01a2057c8c3078e0fdc05784e9072a0f9c05a86a118c2128c4a2889a816b0f1c7a587e103360ae2057c3c7021e20144ee8475084e0e5c32c87dd07c902ae7b186a1213502061a8800b069d01c60798972806700cc4da406782de014a030c3e707d2020c26a405190fe07aa026c0111a2d00e601c806106860f3c02689010d6a00e40308343079e013406e81b7109a3eac17788770bae14ec30f887503a61e84436886f0eea02ac02884dc809b00e40268065823a3b52026c03900c20d0c1e781bd036e01c44338877022e075c437804d226621cc42684b1214e415c4c2406180720b2c16f806113520aec89a843680c30b8c01c806100ca21d400d886c80cb005489a8a3280c300e417182df135e239c426403980720b6c032403986860f3c03283370de63c3401c84b1009a0182032ca13002a21aa030ca2d002a21ca01cc03910dd013602580d510e900f68d98080806704ac018c01100320c8c1078019064600440d1903f1daa04c400880190346001401885e709be055a018c131002200c400c832303ce07940b4803d1daa002c26f8f11006614c486c8fe1084100ce0058011000a00cc8d9403d92fa0b341ff883c806717ac26684428063006484680b5002200540028031037e3f8c06f8a1d01c6019c7b180bd10b215cc11b4031802200f402680310ba200cc002857d003204bc19181d5002a049c519404d807a00cc002857d003200440d18b650646079405a8015000a03ac249806506bd00f600c832309c60044019857d034604bc030800516ca045c00a8111024a3fa4847804c806700540028909006604c400c8323000a03345e28015143a21fc0538020806702d40198253000e004489a812f00320c8c0f3908d016a0014098904d079e056c07b803d015e040c01840af800a033c1689040807b02d4826908d064603bc41b853119ca10ac057803d0caa1352077c0b5209a0b74551813d09aa03bc71341318032115c191412f803200440d18005002a2802093d1250e3e1e641698a1282473fdc8e58122823b44b448b81230237472c06640fb826a420a06fc015215e2872017c02f0a990256287852b01f5024e28480fa81071a1434580030b16020c093858d1132435426140838d160dec2c586730105000e3428003099a0f8c14481308007005433f86850126000c31f40938b0a163400a80830d160de433f809301be14bc04a40df87ba037c05c4095802a099a041c0eb012a046c08e85a7099a134c0868083019d047633f80af01d5046e342816f0c71044e8d9810d019d044600a8a1280130a7414d800881d703ac69b8f89069903ae26f80ea82170e6c310410589e213ac07d40238992008c0b340d1a31a04340124091815e024407d402b80b60342013c02b004e331207dc5510352152a077c13f015d03ae1db8ede819f033c26f8dec819f033c1db8cda819f0ed45ac8df0816712340d488a8810304340044011800a00444d6801510990046067800510ea005407580b30022154c04040eb9f462434059c005020a00540b28fa30166284c4d682e5000a03ac83c83ce81d71af400a8005005a27ca074cff7080502ce2be8104812b133424a405d9fda11fa009c1f9022607e4077401183f2004c00783fd0032004c305828f05de25644ad819f00223eac1884013802607e47d180fb02223efc0c9805d0166150c29e8f710b16025483080eb02e203a408540b383f202cc52b805d822203ec00981f91faa14b4400837b080a) (ReplayFast.packedGroup 6 0xc60018a42805b000c416402b800622c2013c0031175009600188988043000c423401d8006222200ac8d10007047401580dd004a00841bc8015039e024405b860b000618e445185e9110a0132001c01d0a8e1504047804d1316000c0324025802a0de41ac402186f200541ac8051004e000403e801506f202440288001076e0ec4305806d004a033474f8e9d014e028401087ec804f0de4070401589be005402d806d00a211ea00ec01d04d201e200ec01d002a00b200ec0dd004e014400e802b00620834000401d863e00d41bc801d01c100d6013831f06f201ca013c0511fda055a012c0510321002601a805100d60154037821f012d00060048d4f003e34c400d82b5234a00046968025005e010a004c575056a000469688091a62009c10981a919ee0ab4004805712e619ca004c50f020a02540ed82bd0286093453a808717360022013c02701fe09c47d48120804f00b402c80f8804b00940258291124100060008a0f0002192c020825a80030ad400080270087007c69880251aa20a7c68c801b099d009e000801b003e00bc027804b04d2100c41640018112009c6a08459008600946a8843901360f640138d4108b2354401284391a9e3e0c04d83bd0e921b4c02184ad0a1e2c3c6628d19000a08fc29180992322342c03b807502a6155c2ad809d0dde1dac7de80011a8e17340a291c300fe277429587f8813b353c6a88025004e35047c187430f0e010c22c84390e82026c68c80050af619a48c8855b0ab2155c662852300ee0ef43a984ad0a1e2c3c08a807f1a8e0c6c1e58471093e1d943d7407f8b9a03b403f91c3087a03f4182409b9a9e35040548d44804f010c6a780251a3200141ef8cc5004e0f446a283070a06026c6a84043813a35040218d19000a02ac13481a9002502ae2878ccd0306033442381a903a102766a78d4b004a0e4422c84350f4a1d0c3c383ef1a3202748e58d5081530d5468c4089805e3522043c51708aa17da01dc4df0ced00ae00a8051005603340918ed50112137c3398156805700ac89f80e8805701440668123007600ac7fa8ff704ba020427581e303d2194c22e808680b700e4746402b80a2033402d802b00a21a22015c051037e00ac03c409f848a038a00ed06f003a18e203cc051019901ce00a82e680a344b40f580b700f201cc5ac801521460144353875d10aa166c2cf81330bda027a028c5b900a1027e1a283f280a301cc028880716b218e203cc07316b201e440391cb0c7101e60f58b5900f201ce04f84df16b201ca04fcb59013e22cc26f806d01720424077409f96b2137c03682af05a9024600a90a48113143c15440319d460014034803080ff09bc1f4407d89be191a038c4c9078e01fc0c980aa80d3006c2d840498162006e00d809703523e8c7f681a90022006c37140458cf207d200dd09d0352006c00f88370505006e00d845700363e8c0d480688037006c2cb90ed008a007c2848091008e159403e80711e9a03fa022c0a9008a007c28a84bf01110116022801f0a2a088c2148837171e01242c1809e8153007c170409f8a6e126c1d9897c802f005c08f83a4812f137c039407990fe107c039406d800a00540094069803e0a0a02fc439012d017614c80d680af20241bd404d90aa023a017c0b30a52027c01781a9091e18bc026850b23ea01b4461402f817a015c017862f0a161bc4320847e80af00bc317850b08aa202423f404d96b2046a014c0eb009a06a401480570632472c1f74057809e0132019cb5900b9008e0e4863b12de019c81440079192047476a80570016015c0dd80a9006605042648181002624fc56181b515d20dcc1a887390e3a06ec05481410992060418f89f101e2001c129893f00462a6413a82db0545015e009893f158606d44cd805715d20dcc39d877504ad015e561801313360ce4019893f15a6131c849834f01a100ce2bb801315862b8c019899b067212cc812403395c6004c5618033157a403c5748a9909620cf2019c2cf000d007e26f8057006642740d4801e80af00cc84e81a9077e43b400c806900ae017a034c033077e006484e81a921da09ea02fc033018a0992024c3d3100215a414a401f803e0902019c04901964274019880909be086c33b4049a34a017c024868700d10126065909d11860bcc0248493015e01e487740af88fa03da02fc0cb00be04ac06488090ced017e065909d11320bcc024849505da0b141f083dd08aa060c03480af00be0dbc35c88a5105a06cc2bc87730f6d032e09190c52139032610d909c80d301a42c6858b213a0bcc08e804906fa124c24a819311861334442846880d316342c584df023a427417682f30d160d240248493092a230c03489dd081a11ac833838e80f7193c32689030a49019622689628093137c0248809007202e2024c2e121f2137c0248fbf0326032476a837b0a2a0194022842880cb03642c7868b0d0e4354236807b00c9032627885670ac604147b1817680933efc0c98515009213c42b3856301a63d8c304839f17510126079804f00910196032800510dd019625b88ca809f142c0d4804f04321894072404f835200dc0a4402d90ba00b403289c8805b013c4e6802d137d013e06d804f01b626fc1c386f312aa002c4ec404f85b626fa016c0db0d7a0b6c7d1802d009e255203cc4eb09ea159c222407380e6))) (q (q (ReplayFast.packedGroup 4 0xe1400340198036000c3ee801502a213441c1808513ea007401a800d0a12002c1b081a101260a043ed8497003e00b400b83e3003201c45ca90210086118a00cc01b00061f7400a815109a20e0c04289f5003a00d4006850900160d840d0809305021f6c24b801f005a005c26f8061083202fc003803f0dd9005e0cd84df0126007c00b831d0032111c5ac846280330f9c018846c801b000c00d801513ea00d41c185090019005600e804a8017006c2c789ff0119000e005801b003a00d400a801902c2011c1fd80bb0082024c296801f007a068416080030b0a469c06c837b010600841338106804301041e78a0f02b1007600d80388033006c01c80090032137c3334019803600d400f907f009a020c2c2858d12fa0e2c233805307e2137c07d4015a0fe007c00a804d0b1a161405280450d59005600d8013009e41fc00f801b006e01ec0338019006a168c0418023016a0c7c2c289030016006c01a801d2126008401390250966005200ec01b046a008400e802b078e0d1c00384bb2086028c72f404fa0fe007c00d803700f6019c00c80350b46020c284800b22660a94121818f18f6004c010801b003a00ae00d802b002a089c2598e5e8097137c025404d8012088a025c0090ced000e00180ac8087000c1174041800621ea01ac0031185) (ReplayFast.packedGroup 3 0x34ca000c001000634f2000c0010722283c0ab40018722000468b80110426055a000c0c7000234fc006800e8003033c6998b09000e000400b8cc3002a08940058d2b061a07b40618251039a47040404007819e34cc0038cc3002f022c01c8d16801f345c007822305d1005669980151a7e003409d40159986342469988111a72005c06780151a1234cc661855f048e11e200bccc31a12157c1238d33087211e200ac5d1084a0a4c24180631a56027c000400d901200a2005c50300b9001e127805e8007006c00187dd070600540a889f50a120a042688093010a007401a84df001a002c3ed83610342125c01680170032)) (q (ReplayFast.packedGroup 2 0x1401d8001000600043228007043a003a003c1011d61000600084df0c8900060038a0f0002137c0084001805e34a45078cd900020a7c0064011876e37740948e8c8007000c060400f8006117a006c0030049002e0018012800f00b4001c003009200cc0344003801201247f68199002219da000c00109be) (ReplayFast.packedGroup 0 0xb0012))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27355 : (runProg 6 (evenMask 217) (s27355,get4 s27355 0) p27355).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1.H3 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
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
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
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
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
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
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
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
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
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
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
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
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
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
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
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
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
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
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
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
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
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
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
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
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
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
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2528 := (m.upC 48 1 [49, 32] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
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
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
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
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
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
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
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
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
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
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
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
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3187 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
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
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4409 := (m.poolC true [25, 55] [16] 0 0 (by decide))
  have Z4411 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4661 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4669 := (m.poolC true [41, 61] [16] 0 0 (by decide))
  have Z4681 := (m.poolC true [42, 55] [16] 0 0 (by decide))
  have Z4689 := (m.poolC true [42, 61] [16] 0 0 (by decide))
  have Z4705 := (m.poolC true [44, 61] [16] 0 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 26, 44] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5981 := (m.poolC false [3, 27] [30] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5985 := (m.poolC false [3, 29] [30] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6240 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6296 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6352 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6356 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6360 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6382 := (m.poolC false [23, 43] [30] 1 0 (by decide))
  have Z6384 := (m.poolC false [23, 43] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6392 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6396 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 43] [30] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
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
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [18, 23, 40] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [23, 40, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  intro h36 h40 h44 h48 h76 h82 h86 h88 h90 h100 h102 h112 h128
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u18 := (R u82 Z864 82)
  have u38 := (R u102 Z1924 102)
  have u104 := (R u40 Z2030 40)
  have u39 := (R u48 (R u40 (R u36 Z2035 36) 40) 48)
  have u56 := (R u48 (R u40 (R u36 Z2047 36) 40) 48)
  have u8 := (R u48 (R u40 (R u36 Z2048 36) 40) 48)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u81 := (R u113 (R u82 (R u65 Z847 65) 82) 113)
  have u47 := (R u63 (R u48 (R u15 Z2411 15) 48) 63)
  have good : Claims4 f s27355 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4416 u90 90),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z978,(R (R Z5349 u56 56) u86 86),Z978,Z978⟩,⟨Z2089,Z6404,Z2089,Z2089⟩,⟨(R u63 Z3025 63),Z7124,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u1 Z213 1),(R Z4802 u8 8),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1274,(R Z5531 u90 90),Z1274,Z1274⟩,⟨Z2230,(R Z6610 u44 44),Z2230,Z2230⟩,⟨Z3212,Z7458,Z3212,Z3212⟩⟩,⟨⟨Z483,(R (R Z4940 u76 76) u86 86),Z483,Z483⟩,⟨Z1452,(R Z5974 u88 88),Z1452,Z1452⟩,⟨(R u49 Z2544 49),Z6776,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3524,Z7695,Z3524,Z3524⟩⟩,⟨⟨Z721,(R Z5119 u39 39),Z721,Z721⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z6152 u44 44),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2781,Z6929,Z2781,Z2781⟩,Z3773⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u81 81),(R (R Z4736 u8 8) u76 76),(R (R u65 Z34 65) u81 81),(R (R u65 Z34 65) u81 81)⟩,⟨Z1016,(R (R Z5396 u39 39) u86 86),Z1016,Z1016⟩,⟨Z2134,Z6458,Z2134,Z2134⟩,⟨(R Z3096 u44 44),(R Z7158 u44 44),(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨(R u102 Z277 102),(R Z4831 u8 8),(R u102 Z277 102),(R u102 Z277 102)⟩,⟨Z1307,(R (R Z5585 u56 56) u90 90),Z1307,Z1307⟩,⟨Z2326,(R Z6682 u44 44),Z2326,Z2326⟩,⟨(R u127 Z3254 127),(R Z7518 u88 88),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u79 Z555 79),(R (R (R Z4976 u56 56) u76 76) u90 90),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1501,(R Z6010 u44 44),Z1501,Z1501⟩,⟨(R u49 Z2598 49),(R Z6800 u88 88),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3574,(R Z7759 u44 44),Z3574,Z3574⟩⟩,⟨⟨(R u79 Z751 79),(R Z5184 u56 56),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R Z1813 u100 100),Z6256,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u127 Z2850 127),Z6973,(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3863⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4760 u8 8) u39 39),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1080,(R (R Z5428 u56 56) u90 90),Z1080,Z1080⟩,⟨Z2165,Z6504,Z2165,Z2165⟩,⟨Z3124,(R Z7314 u88 88),Z3124,Z3124⟩⟩,⟨⟨(R u79 Z346 79),(R (R Z4878 u8 8) u39 39),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1392,Z5733,Z1392,Z1392⟩,⟨(R u102 Z2379 102),(R Z6717 u88 88),(R u102 Z2379 102),(R u102 Z2379 102)⟩,⟨Z3319,(R Z7565 u88 88),Z3319,Z3319⟩⟩,⟨⟨(R u79 Z648 79),(R Z5040 u76 76),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1518,(R Z6048 u88 88),Z1518,Z1518⟩,⟨Z2682,Z6829,Z2682,Z2682⟩,Z3632⟩,⟨⟨(R (R Z810 u76 76) u112 112),(R Z5233 u90 90),(R (R Z810 u76 76) u112 112),(R (R Z810 u76 76) u112 112)⟩,⟨(R (R Z1893 u38 38) u39 39),Z6310,(R (R Z1893 u38 38) u39 39),(R (R Z1893 u38 38) u39 39)⟩,⟨(R u113 Z2946 113),Z7008,(R u113 Z2946 113),(R u113 Z2946 113)⟩,(R (R Z3988 u8 8) u86 86)⟩⟩,⟨⟨⟨Z141,(R Z4783 u8 8),Z141,Z141⟩,⟨(R Z1177 u88 88),(R Z5500 u56 56),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2182,Z6556,Z2182,Z2182⟩,⟨Z3177,(R Z7408 u88 88),Z3177,Z3177⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4913 u39 39) u76 76),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1409,(R Z5840 u56 56),Z1409,Z1409⟩,⟨(R u49 Z2510 49),Z6739,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3434,Z7649,Z3434,Z3434⟩⟩,⟨⟨Z694,(R Z5081 u86 86),Z694,Z694⟩,⟨(R u63 (R u15 Z1572 15) 63),Z6098,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2719 49),Z6853,(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3722⟩,⟨⟨Z941,(R Z5316 u86 86),Z941,Z941⟩,⟨(R u102 Z1969 102),(R Z6362 u88 88),(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨Z2990,(R Z7091 u88 88),Z2990,Z2990⟩,(R Z4264 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4496,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z988,(R Z5356 u86 86),Z988,Z988⟩,⟨Z2108,Z6412,Z2108,Z2108⟩,⟨(R u127 Z3050 127),Z7128,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u65 Z227 65),(R (R Z4810 u8 8) u56 56),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R (R Z1285 u81 81) u90 90),(R Z5540 u90 90),(R (R Z1285 u81 81) u90 90),(R (R Z1285 u81 81) u90 90)⟩,⟨Z2241,Z6624,Z2241,Z2241⟩,⟨Z3222,(R Z7498 u88 88),Z3222,Z3222⟩⟩,⟨⟨(R (R Z506 u76 76) u90 90),(R (R (R Z4949 u56 56) u76 76) u86 86),(R (R Z506 u76 76) u90 90),(R (R Z506 u76 76) u90 90)⟩,⟨Z1470,Z5981,Z1470,Z1470⟩,⟨(R u113 Z2568 113),Z6781,(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3546,(R Z7724 u44 44),Z3546,Z3546⟩⟩,⟨⟨(R u15 Z727 15),(R Z5130 u39 39),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6166,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u102 Z2791 102),Z6936,(R u102 Z2791 102),(R u102 Z2791 102)⟩,Z3814⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4740 u8 8) u76 76),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1044,(R Z5403 u86 86),Z1044,Z1044⟩,⟨Z2142,(R Z6474 u44 44),Z2142,Z2142⟩,⟨Z3105,(R Z7165 u44 44),Z3105,Z3105⟩⟩,⟨⟨(R u102 Z288 102),(R Z4837 u8 8),(R u102 Z288 102),(R u102 Z288 102)⟩,⟨(R Z1314 u18 18),(R Z5605 u56 56),(R Z1314 u18 18),(R Z1314 u18 18)⟩,⟨Z2345,Z6690,Z2345,Z2345⟩,⟨(R u127 Z3258 127),(R (R Z7526 u44 44) u88 88),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨Z579,(R Z4984 u76 76),Z579,Z579⟩,⟨Z1505,Z6018,Z1505,Z1505⟩,⟨(R u113 Z2622 113),(R Z6805 u88 88),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3589,Z7765,Z3589,Z3589⟩⟩,⟨⟨(R u79 Z755 79),(R Z5195 u86 86),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u40 (R u36 Z1819 36) 40),Z6280,(R u40 (R u36 Z1819 36) 40),(R u40 (R u36 Z1819 36) 40)⟩,⟨(R (R Z2906 u104 104) u128 128),Z6981,(R (R Z2906 u104 104) u128 128),(R (R Z2906 u104 104) u128 128)⟩,Z3873⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4766 u8 8),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1090,Z5432,Z1090,Z1090⟩,⟨Z2170,Z6520,Z2170,Z2170⟩,⟨(R u63 Z3128 63),Z7329,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R Z400 u88 88),(R (R Z4886 u8 8) u56 56),(R Z400 u88 88),(R Z400 u88 88)⟩,⟨Z1396,(R Z5740 u56 56),Z1396,Z1396⟩,⟨(R u102 Z2383 102),Z6722,(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨Z3372,Z7577,Z3372,Z3372⟩⟩,⟨⟨(R u79 Z659 79),(R Z5050 u76 76),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1530,Z6060,Z1530,Z1530⟩,⟨Z2691,(R Z6834 u44 44),Z2691,Z2691⟩,Z3641⟩,⟨⟨(R u82 Z906 82),(R Z5265 u56 56),(R u82 Z906 82),(R u82 Z906 82)⟩,⟨(R u102 Z1900 102),(R Z6330 u44 44),(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R u113 Z2955 113),(R Z7054 u88 88),(R u113 Z2955 113),(R u113 Z2955 113)⟩,(R Z4004 u8 8)⟩⟩,⟨⟨⟨(R Z188 u76 76),(R (R Z4787 u8 8) u86 86),(R Z188 u76 76),(R Z188 u76 76)⟩,⟨Z1184,(R Z5509 u90 90),Z1184,Z1184⟩,⟨Z2186,Z6564,Z2186,Z2186⟩,⟨Z3188,Z7425,Z3188,Z3188⟩⟩,⟨⟨(R u65 Z449 65),(R Z4919 u76 76),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1413,(R Z5851 u56 56),Z1413,Z1413⟩,⟨(R u113 Z2525 113),Z6745,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3456,Z7658,Z3456,Z3456⟩⟩,⟨⟨Z702,(R Z5087 u86 86),Z702,Z702⟩,⟨(R u127 (R u79 Z1598 79) 127),Z6112,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2733 113),(R Z6875 u44 44),(R u113 Z2733 113),(R u113 Z2733 113)⟩,Z3739⟩,⟨⟨Z951,(R (R Z5327 u86 86) u90 90),Z951,Z951⟩,⟨(R (R u102 Z1973 102) u104 104),(R Z6378 u88 88),(R (R u102 Z1973 102) u104 104),(R (R u102 Z1973 102) u104 104)⟩,⟨Z3002,Z7096,Z3002,Z3002⟩,(R Z4288 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4681 u56 56),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u82 Z999 82),(R Z5366 u86 86),(R u82 Z999 82),(R u82 Z999 82)⟩,⟨Z2115,(R Z6432 u44 44),Z2115,Z2115⟩,⟨(R u127 Z3061 127),Z7134,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z247,(R (R Z4815 u8 8) u90 90),Z247,Z247⟩,⟨Z1291,(R (R (R Z5563 u39 39) u56 56) u90 90),Z1291,Z1291⟩,⟨(R (R Z2291 u76 76) u112 112),Z6660,(R (R Z2291 u76 76) u112 112),(R (R Z2291 u76 76) u112 112)⟩,⟨(R Z3226 u128 128),(R Z7506 u88 88),(R Z3226 u128 128),(R Z3226 u128 128)⟩⟩,⟨⟨(R Z510 u90 90),(R (R Z4963 u56 56) u76 76),(R Z510 u90 90),(R Z510 u90 90)⟩,⟨Z1480,Z5986,Z1480,Z1480⟩,⟨(R u113 Z2572 113),(R Z6788 u44 44),(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3555,Z7731,Z3555,Z3555⟩⟩,⟨⟨(R u79 Z743 79),Z5147,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1712,(R Z6240 u88 88),Z1712,Z1712⟩,⟨Z2806,(R Z6947 u88 88),Z2806,Z2806⟩,Z3842⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4750 u8 8) u76 76),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1064,(R Z5411 u86 86),Z1064,Z1064⟩,⟨Z2146,Z6482,Z2146,Z2146⟩,⟨Z3112,Z7170,Z3112,Z3112⟩⟩,⟨⟨(R u79 Z328 79),(R (R Z4846 u8 8) u56 56),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1366,Z5636,Z1366,Z1366⟩,⟨(R u48 Z2351 48),Z6702,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨(R (R u127 Z3263 127) u128 128),(R (R Z7534 u44 44) u88 88),(R (R u127 Z3263 127) u128 128),(R (R u127 Z3263 127) u128 128)⟩⟩,⟨⟨(R Z591 u44 44),(R (R Z5009 u56 56) u76 76),(R Z591 u44 44),(R Z591 u44 44)⟩,⟨Z1510,Z6028,Z1510,Z1510⟩,⟨(R u113 Z2633 113),Z6818,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3596,Z7794,Z3596,Z3596⟩⟩,⟨⟨(R u15 Z761 15),(R Z5207 u86 86),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u40 (R u36 Z1825 36) 40),Z6290,(R u40 (R u36 Z1825 36) 40),(R u40 (R u36 Z1825 36) 40)⟩,⟨(R (R (R Z2911 u88 88) u104 104) u128 128),Z6990,(R (R (R Z2911 u88 88) u104 104) u128 128),(R (R (R Z2911 u88 88) u104 104) u128 128)⟩,Z3881⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z4770 u8 8) u90 90),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z1101 u18 18),Z5443,(R Z1101 u18 18),(R Z1101 u18 18)⟩,⟨Z2174,Z6532,Z2174,Z2174⟩,⟨(R u127 Z3153 127),Z7361,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R (R Z404 u88 88) u104 104),(R (R Z4895 u8 8) u56 56),(R (R Z404 u88 88) u104 104),(R (R Z404 u88 88) u104 104)⟩,⟨Z1400,(R Z5818 u39 39),Z1400,Z1400⟩,⟨Z2393,Z6729,Z2393,Z2393⟩,⟨Z3378,(R Z7638 u44 44),Z3378,Z3378⟩⟩,⟨⟨Z680,(R Z5059 u90 90),Z680,Z680⟩,⟨(R (R Z1548 u86 86) u90 90),Z6072,(R (R Z1548 u86 86) u90 90),(R (R Z1548 u86 86) u90 90)⟩,⟨(R Z2697 u100 100),Z6838,(R Z2697 u100 100),(R Z2697 u100 100)⟩,Z3670⟩,⟨⟨(R (R u82 (R Z914 u81 81) 82) u90 90),(R Z5300 u56 56),(R (R u82 (R Z914 u81 81) 82) u90 90),(R (R u82 (R Z914 u81 81) 82) u90 90)⟩,⟨(R u102 Z1955 102),Z6346,(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨Z2965,Z7072,Z2965,Z2965⟩,(R (R Z4060 u76 76) u86 86)⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u100 100),(R (R Z4793 u8 8) u86 86),(R (R Z193 u76 76) u100 100),(R (R Z193 u76 76) u100 100)⟩,⟨(R (R Z1207 u8 8) u56 56),(R Z5515 u90 90),(R (R Z1207 u8 8) u56 56),(R (R Z1207 u8 8) u56 56)⟩,⟨Z2205,(R Z6582 u44 44),Z2205,Z2205⟩,⟨Z3197,Z7433,Z3197,Z3197⟩⟩,⟨⟨Z459,(R Z4924 u76 76),Z459,Z459⟩,⟨Z1429,Z5954,Z1429,Z1429⟩,⟨(R u113 Z2530 113),(R Z6765 u88 88),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3465,(R Z7681 u44 44),Z3465,Z3465⟩⟩,⟨⟨Z713,(R Z5102 u90 90),Z713,Z713⟩,⟨Z1629,Z6124,Z1629,Z1629⟩,⟨(R u113 Z2744 113),Z6889,(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3759⟩,⟨⟨(R Z965 u81 81),(R (R Z5333 u86 86) u90 90),(R Z965 u81 81),(R Z965 u81 81)⟩,⟨Z2015,(R Z6386 u88 88),Z2015,Z2015⟩,⟨Z3012,Z7115,Z3012,Z3012⟩,(R Z4312 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4728 u56 56),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1006,(R (R Z5390 u39 39) u86 86),Z1006,Z1006⟩,⟨Z2122,Z6450,Z2122,Z2122⟩,⟨Z3071,Z7141,Z3071,Z3071⟩⟩,⟨⟨(R (R Z271 u8 8) u38 38),(R (R (R Z4823 u8 8) u56 56) u90 90),(R (R Z271 u8 8) u38 38),(R (R Z271 u8 8) u38 38)⟩,⟨Z1298,(R (R Z5569 u56 56) u90 90),Z1298,Z1298⟩,⟨Z2300,(R Z6674 u44 44),Z2300,Z2300⟩,⟨(R u63 Z3233 63),(R Z7510 u88 88),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u15 Z519 15),(R (R (R Z4971 u39 39) u76 76) u90 90),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1496,Z5994,Z1496,Z1496⟩,⟨(R u113 (R u82 Z2576 82) 113),(R Z6795 u88 88),(R u113 (R u82 Z2576 82) 113),(R u113 (R u82 Z2576 82) 113)⟩,⟨Z3563,Z7739,Z3563,Z3563⟩⟩,⟨⟨(R u79 Z747 79),Z5173,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R Z1762 u100 100),Z6248,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u127 Z2841 127),(R Z6957 u88 88),(R u127 Z2841 127),(R u127 Z2841 127)⟩,Z3858⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4754 u8 8) u90 90),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R Z1074 u81 81) u86 86),(R Z5419 u90 90),(R (R Z1074 u81 81) u86 86),(R (R Z1074 u81 81) u86 86)⟩,⟨Z2156,Z6492,Z2156,Z2156⟩,⟨(R Z3119 u128 128),(R Z7307 u88 88),(R Z3119 u128 128),(R Z3119 u128 128)⟩⟩,⟨⟨(R u79 Z340 79),(R Z4854 u8 8),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1382,(R Z5651 u56 56),Z1382,Z1382⟩,⟨(R u48 Z2360 48),Z6712,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨(R u63 (R u48 Z3270 48) 63),(R (R Z7558 u44 44) u88 88),(R u63 (R u48 Z3270 48) 63),(R u63 (R u48 Z3270 48) 63)⟩⟩,⟨⟨(R u15 Z634 15),(R (R (R Z5033 u39 39) u56 56) u76 76),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1514,Z6040,Z1514,Z1514⟩,⟨Z2647,Z6825,Z2647,Z2647⟩,⟨Z3616,Z7841,Z3616,Z3616⟩⟩,⟨⟨(R u48 (R u15 Z768 15) 48),(R Z5224 u90 90),(R u48 (R u15 Z768 15) 48),(R u48 (R u15 Z768 15) 48)⟩,⟨(R u36 Z1834 36),Z6298,(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨(R u49 Z2930 49),Z6999,(R u49 Z2930 49),(R u49 Z2930 49)⟩,Z3886⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4777 u8 8),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1167,(R Z5481 u39 39),Z1167,Z1167⟩,⟨Z2178,Z6540,Z2178,Z2178⟩,⟨(R u127 Z3164 127),Z7395,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u1 Z415 1),(R (R Z4902 u8 8) u56 56),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1404,(R Z5830 u39 39),Z1404,Z1404⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6734 u88 88),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3418,Z7642,Z3418,Z3418⟩⟩,⟨⟨Z690,(R Z5075 u86 86),Z690,Z690⟩,⟨(R (R Z1552 u86 86) u90 90),Z6088,(R (R Z1552 u86 86) u90 90),(R (R Z1552 u86 86) u90 90)⟩,⟨(R u49 Z2701 49),Z6845,(R u49 Z2701 49),(R u49 Z2701 49)⟩,Z3710⟩,⟨⟨Z935,(R Z5311 u56 56),Z935,Z935⟩,⟨(R u102 Z1959 102),(R Z6354 u88 88),(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨Z2981,(R Z7083 u88 88),Z2981,Z2981⟩,(R Z4200 u90 90)⟩⟩,⟨⟨⟨(R u1 Z200 1),(R (R Z4798 u8 8) u86 86),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1248,(R Z5520 u90 90),Z1248,Z1248⟩,⟨Z2218,Z6592,Z2218,Z2218⟩,⟨Z3208,Z7444,Z3208,Z3208⟩⟩,⟨⟨Z475,(R (R Z4934 u56 56) u76 76),Z475,Z475⟩,⟨(R (R Z1443 u76 76) u90 90),Z5966,(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨(R u113 (R Z2540 u81 81) 113),Z6769,(R u113 (R Z2540 u81 81) 113),(R u113 (R Z2540 u81 81) 113)⟩,⟨Z3501,Z7687,Z3501,Z3501⟩⟩,⟨⟨Z717,(R Z5108 u90 90),Z717,Z717⟩,⟨(R Z1653 u88 88),Z6136,(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨(R (R Z2776 u38 38) u56 56),Z6898,(R (R Z2776 u38 38) u56 56),(R (R Z2776 u38 38) u56 56)⟩,Z3764⟩,⟨⟨Z970,(R Z5340 u86 86),Z970,Z970⟩,⟨(R Z2027 u104 104),(R Z6396 u88 88),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R Z3016 u90 90),Z7119,(R Z3016 u90 90),(R Z3016 u90 90)⟩,(R (R Z4392 u39 39) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4424,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z979,(R Z5350 u86 86),Z979,Z979⟩,⟨Z2095,Z6406,Z2095,Z2095⟩,⟨(R u63 Z3037 63),Z7125,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u65 Z221 65),(R (R Z4805 u8 8) u39 39),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1277,(R Z5535 u90 90),Z1277,Z1277⟩,⟨Z2236,(R Z6612 u44 44),Z2236,Z2236⟩,⟨Z3213,(R Z7482 u44 44),Z3213,Z3213⟩⟩,⟨⟨Z484,(R (R Z4941 u76 76) u86 86),Z484,Z484⟩,⟨Z1465,(R Z5976 u88 88),Z1465,Z1465⟩,⟨(R u49 Z2546 49),Z6777,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3525,(R Z7700 u44 44),Z3525,Z3525⟩⟩,⟨⟨Z722,Z5120,Z722,Z722⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6156,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u102 Z2782 102),(R Z6932 u88 88),(R u102 Z2782 102),(R u102 Z2782 102)⟩,Z3774⟩⟩,⟨⟨⟨Z35,(R (R (R Z4737 u8 8) u76 76) u90 90),Z35,Z35⟩,⟨(R Z1021 u88 88),(R (R Z5400 u56 56) u86 86),(R Z1021 u88 88),(R Z1021 u88 88)⟩,⟨Z2135,Z6460,Z2135,Z2135⟩,⟨(R Z3097 u44 44),Z7159,(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨(R u102 Z282 102),(R Z4833 u8 8),(R u102 Z282 102),(R u102 Z282 102)⟩,⟨(R Z1309 u18 18),(R Z5586 u90 90),(R Z1309 u18 18),(R Z1309 u18 18)⟩,⟨Z2342,(R Z6684 u44 44),Z2342,Z2342⟩,⟨(R u127 Z3255 127),(R Z7519 u88 88),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u79 Z556 79),(R (R Z4977 u76 76) u90 90),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1502,(R Z6012 u44 44),Z1502,Z1502⟩,⟨(R u49 Z2607 49),(R (R Z6801 u44 44) u88 88),(R u49 Z2607 49),(R u49 Z2607 49)⟩,⟨Z3575,(R Z7760 u44 44),Z3575,Z3575⟩⟩,⟨⟨(R u79 Z752 79),Z5186,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R Z1814 u100 100),Z6260,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u127 Z2852 127),(R Z6977 u44 44),(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z3864⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),(R Z4761 u8 8),(R u82 (R u65 Z71 65) 82),(R u82 (R u65 Z71 65) 82)⟩,⟨Z1084,(R Z5429 u90 90),Z1084,Z1084⟩,⟨Z2166,Z6512,Z2166,Z2166⟩,⟨(R u63 Z3125 63),(R (R Z7315 u44 44) u88 88),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨Z349,(R (R (R Z4880 u8 8) u39 39) u56 56),Z349,Z349⟩,⟨Z1393,(R Z5735 u56 56),Z1393,Z1393⟩,⟨Z2380,Z6719,Z2380,Z2380⟩,⟨Z3324,Z7567,Z3324,Z3324⟩⟩,⟨⟨(R u79 Z656 79),(R Z5041 u76 76),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1519,Z6052,Z1519,Z1519⟩,⟨Z2684,Z6830,Z2684,Z2684⟩,Z3635⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z5234 u90 90),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R (R Z1894 u38 38) u39 39),Z6312,(R (R Z1894 u38 38) u39 39),(R (R Z1894 u38 38) u39 39)⟩,⟨(R u113 Z2947 113),(R Z7028 u44 44),(R u113 Z2947 113),(R u113 Z2947 113)⟩,(R Z3992 u8 8)⟩⟩,⟨⟨⟨(R u36 Z161 36),(R (R Z4784 u8 8) u86 86),(R u36 Z161 36),(R u36 Z161 36)⟩,⟨(R Z1179 u88 88),Z5502,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2183,Z6558,Z2183,Z2183⟩,⟨Z3182,Z7412,Z3182,Z3182⟩⟩,⟨⟨(R u65 Z441 65),(R Z4914 u76 76),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1410,(R Z5844 u56 56),Z1410,Z1410⟩,⟨(R u49 Z2515 49),Z6742,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3437,Z7650,Z3437,Z3437⟩⟩,⟨⟨Z695,(R Z5082 u86 86),Z695,Z695⟩,⟨(R u63 (R u15 Z1573 15) 63),Z6100,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2727 113),Z6854,(R u113 Z2727 113),(R u113 Z2727 113)⟩,Z3733⟩,⟨⟨Z948,(R Z5320 u86 86),Z948,Z948⟩,⟨(R u102 Z1970 102),(R Z6364 u88 88),(R u102 Z1970 102),(R u102 Z1970 102)⟩,⟨Z2992,(R Z7092 u88 88),Z2992,Z2992⟩,(R Z4268 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4648 u39 39),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z989,(R (R Z5360 u56 56) u86 86),Z989,Z989⟩,⟨Z2110,Z6416,Z2110,Z2110⟩,⟨(R u127 Z3051 127),Z7131,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u65 Z232 65),(R Z4811 u8 8),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R (R Z1286 u81 81) u90 90),(R Z5541 u90 90),(R (R Z1286 u81 81) u90 90),(R (R Z1286 u81 81) u90 90)⟩,⟨Z2271,Z6628,Z2271,Z2271⟩,⟨Z3223,(R Z7501 u88 88),Z3223,Z3223⟩⟩,⟨⟨(R Z507 u76 76),(R (R Z4950 u76 76) u86 86),(R Z507 u76 76),(R Z507 u76 76)⟩,⟨Z1471,Z5982,Z1471,Z1471⟩,⟨(R u113 Z2569 113),Z6782,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3547,(R Z7726 u44 44),Z3547,Z3547⟩⟩,⟨⟨(R u15 Z731 15),(R Z5135 u56 56),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6168,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u102 Z2793 102),Z6937,(R u102 Z2793 102),(R u102 Z2793 102)⟩,Z3816⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4744 u8 8) u76 76),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1046,(R (R Z5405 u56 56) u86 86),Z1046,Z1046⟩,⟨Z2143,(R Z6476 u44 44),Z2143,Z2143⟩,⟨Z3106,(R Z7166 u44 44),Z3106,Z3106⟩⟩,⟨⟨(R u102 Z291 102),(R Z4838 u8 8),(R u102 Z291 102),(R u102 Z291 102)⟩,⟨Z1341,Z5606,Z1341,Z1341⟩,⟨Z2347,Z6692,Z2347,Z2347⟩,⟨(R u127 Z3259 127),(R Z7527 u88 88),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R Z588 u44 44),(R (R Z4988 u56 56) u76 76),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨Z1506,Z6020,Z1506,Z1506⟩,⟨(R u113 Z2623 113),Z6806,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3591,Z7766,Z3591,Z3591⟩⟩,⟨⟨(R u79 Z757 79),(R Z5197 u86 86),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u36 Z1821 36),Z6282,(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨(R (R Z2907 u88 88) u128 128),Z6982,(R (R Z2907 u88 88) u128 128),(R (R Z2907 u88 88) u128 128)⟩,Z3874⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4767 u8 8),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1091,Z5436,Z1091,Z1091⟩,⟨Z2171,Z6522,Z2171,Z2171⟩,⟨(R u63 Z3140 63),Z7340,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R Z401 u104 104),(R Z4887 u8 8),(R Z401 u104 104),(R Z401 u104 104)⟩,⟨Z1397,(R Z5744 u56 56),Z1397,Z1397⟩,⟨Z2384,(R Z6726 u44 44),Z2384,Z2384⟩,⟨Z3373,Z7586,Z3373,Z3373⟩⟩,⟨⟨(R u79 Z660 79),(R (R Z5054 u56 56) u76 76),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1536,Z6062,Z1536,Z1536⟩,⟨(R Z2694 u100 100),Z6835,(R Z2694 u100 100),(R Z2694 u100 100)⟩,Z3661⟩,⟨⟨(R (R (R u82 (R Z911 u81 81) 82) u86 86) u90 90),Z5293,(R (R (R u82 (R Z911 u81 81) 82) u86 86) u90 90),(R (R (R u82 (R Z911 u81 81) 82) u86 86) u90 90)⟩,⟨(R u102 Z1906 102),(R Z6332 u44 44),(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R u113 Z2956 113),Z7065,(R u113 Z2956 113),(R u113 Z2956 113)⟩,(R Z4008 u8 8)⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),(R (R Z4788 u8 8) u86 86),(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,⟨Z1187,(R Z5510 u90 90),Z1187,Z1187⟩,⟨Z2187,Z6566,Z2187,Z2187⟩,⟨Z3194,(R Z7429 u44 44),Z3194,Z3194⟩⟩,⟨⟨(R u65 Z450 65),(R Z4920 u76 76),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1414,(R Z5867 u56 56),Z1414,Z1414⟩,⟨(R u113 Z2526 113),Z6746,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3458,Z7677,Z3458,Z3458⟩⟩,⟨⟨Z705,(R Z5094 u39 39),Z705,Z705⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z6114 u88 88),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2738 113),Z6881,(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3741⟩,⟨⟨Z952,(R (R Z5328 u86 86) u90 90),Z952,Z952⟩,⟨(R (R u102 Z1974 102) u104 104),(R Z6380 u88 88),(R (R u102 Z1974 102) u104 104),(R (R u102 Z1974 102) u104 104)⟩,⟨Z3003,Z7107,Z3003,Z3003⟩,(R Z4292 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4689,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u82 Z1000 82),(R (R Z5370 u56 56) u86 86),(R u82 Z1000 82),(R u82 Z1000 82)⟩,⟨Z2116,Z6438,Z2116,Z2116⟩,⟨(R u127 Z3062 127),Z7135,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R Z268 u8 8),(R (R (R Z4818 u8 8) u39 39) u90 90),(R Z268 u8 8),(R Z268 u8 8)⟩,⟨Z1292,(R (R Z5564 u39 39) u90 90),Z1292,Z1292⟩,⟨(R (R (R Z2293 u76 76) u100 100) u112 112),Z6664,(R (R (R Z2293 u76 76) u100 100) u112 112),(R (R (R Z2293 u76 76) u100 100) u112 112)⟩,⟨(R Z3227 u128 128),(R (R Z7507 u44 44) u88 88),(R Z3227 u128 128),(R Z3227 u128 128)⟩⟩,⟨⟨(R (R Z511 u76 76) u90 90),(R (R Z4966 u76 76) u90 90),(R (R Z511 u76 76) u90 90),(R (R Z511 u76 76) u90 90)⟩,⟨Z1481,Z5988,Z1481,Z1481⟩,⟨(R u113 Z2573 113),Z6790,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3559,Z7732,Z3559,Z3559⟩⟩,⟨⟨(R u79 Z744 79),(R Z5167 u39 39),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R Z1737 u38 38),Z6242,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u127 Z2834 127),(R Z6948 u88 88),(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3847⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4751 u8 8),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R Z1070 u81 81) u86 86),(R (R Z5415 u56 56) u86 86),(R (R Z1070 u81 81) u86 86),(R (R Z1070 u81 81) u86 86)⟩,⟨Z2153,Z6484,Z2153,Z2153⟩,⟨Z3113,Z7171,Z3113,Z3113⟩⟩,⟨⟨(R u79 Z331 79),(R Z4848 u8 8),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1369,(R Z5640 u56 56),Z1369,Z1369⟩,⟨(R u48 Z2352 48),Z6704,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨(R u63 Z3265 63),(R Z7536 u88 88),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨Z618,(R Z5010 u76 76),Z618,Z618⟩,⟨Z1511,Z6030,Z1511,Z1511⟩,⟨(R u113 Z2634 113),Z6819,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3613,(R Z7835 u44 44),Z3613,Z3613⟩⟩,⟨⟨(R u48 (R u15 Z762 15) 48),(R Z5208 u90 90),(R u48 (R u15 Z762 15) 48),(R u48 (R u15 Z762 15) 48)⟩,⟨(R u36 Z1828 36),Z6292,(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨Z2912,Z6992,Z2912,Z2912⟩,Z3882⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4771 u8 8),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1129,(R Z5451 u56 56),Z1129,Z1129⟩,⟨Z2175,Z6534,Z2175,Z2175⟩,⟨(R u127 Z3154 127),Z7374,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R (R Z405 u88 88) u104 104),(R Z4896 u8 8),(R (R Z405 u88 88) u104 104),(R (R Z405 u88 88) u104 104)⟩,⟨Z1401,(R (R Z5820 u39 39) u56 56),Z1401,Z1401⟩,⟨(R u102 Z2394 102),Z6730,(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨Z3380,Z7639,Z3380,Z3380⟩⟩,⟨⟨Z682,Z5066,Z682,Z682⟩,⟨(R Z1549 u90 90),Z6080,(R Z1549 u90 90),(R Z1549 u90 90)⟩,⟨(R Z2698 u100 100),Z6839,(R Z2698 u100 100),(R Z2698 u100 100)⟩,Z3697⟩,⟨⟨(R (R (R u82 (R Z915 u81 81) 82) u86 86) u90 90),(R Z5304 u56 56),(R (R (R u82 (R Z915 u81 81) 82) u86 86) u90 90),(R (R (R u82 (R Z915 u81 81) 82) u86 86) u90 90)⟩,⟨(R u102 Z1956 102),Z6348,(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨Z2976,(R Z7077 u44 44),Z2976,Z2976⟩,Z4124⟩⟩,⟨⟨⟨Z194,(R (R Z4794 u8 8) u86 86),Z194,Z194⟩,⟨(R (R Z1208 u8 8) u56 56),(R Z5516 u90 90),(R (R Z1208 u8 8) u56 56),(R (R Z1208 u8 8) u56 56)⟩,⟨(R (R Z2212 u44 44) u47 47),(R Z6584 u44 44),(R (R Z2212 u44 44) u47 47),(R (R Z2212 u44 44) u47 47)⟩,⟨Z3200,Z7434,Z3200,Z3200⟩⟩,⟨⟨Z460,(R Z4926 u76 76),Z460,Z460⟩,⟨Z1438,Z5956,Z1438,Z1438⟩,⟨(R u113 Z2531 113),Z6766,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3467,Z7683,Z3467,Z3467⟩⟩,⟨⟨Z714,(R Z5103 u90 90),Z714,Z714⟩,⟨Z1630,Z6128,Z1630,Z1630⟩,⟨(R u113 Z2745 113),Z6890,(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3760⟩,⟨⟨(R Z966 u81 81),(R (R (R Z5337 u56 56) u86 86) u90 90),(R Z966 u81 81),(R Z966 u81 81)⟩,⟨Z2016,(R Z6390 u88 88),Z2016,Z2016⟩,⟨(R Z3013 u90 90),Z7116,(R Z3013 u90 90),(R Z3013 u90 90)⟩,(R Z4316 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4733 u8 8) u76 76),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u82 Z1010 82),(R (R Z5391 u39 39) u86 86),(R u82 Z1010 82),(R u82 Z1010 82)⟩,⟨Z2130,Z6452,Z2130,Z2130⟩,⟨Z3086,Z7142,Z3086,Z3086⟩⟩,⟨⟨(R Z272 u38 38),(R (R Z4824 u8 8) u90 90),(R Z272 u38 38),(R Z272 u38 38)⟩,⟨Z1300,(R (R Z5578 u56 56) u90 90),Z1300,Z1300⟩,⟨Z2313,(R Z6676 u44 44),Z2313,Z2313⟩,⟨(R u63 Z3237 63),(R Z7511 u88 88),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u15 Z531 15),(R (R Z4972 u76 76) u90 90),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1497,Z5996,Z1497,Z1497⟩,⟨(R u113 (R u82 Z2577 82) 113),(R Z6796 u88 88),(R u113 (R u82 Z2577 82) 113),(R u113 (R u82 Z2577 82) 113)⟩,⟨Z3564,(R Z7754 u44 44),Z3564,Z3564⟩⟩,⟨⟨(R u79 Z748 79),(R Z5175 u56 56),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1765,Z6250,Z1765,Z1765⟩,⟨(R u127 Z2846 127),Z6959,(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3859⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),(R Z4755 u8 8),(R u82 (R u65 Z67 65) 82),(R u82 (R u65 Z67 65) 82)⟩,⟨(R Z1075 u81 81),(R Z5420 u90 90),(R Z1075 u81 81),(R Z1075 u81 81)⟩,⟨(R Z2162 u44 44),Z6494,(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨(R Z3120 u128 128),(R Z7308 u88 88),(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨(R u79 Z341 79),(R (R Z4856 u8 8) u56 56),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1388,(R Z5660 u56 56),Z1388,Z1388⟩,⟨(R u48 Z2361 48),Z6713,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨(R u63 Z3271 63),(R (R Z7560 u44 44) u88 88),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u79 Z645 79),(R (R Z5035 u39 39) u76 76),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1515,Z6042,Z1515,Z1515⟩,⟨(R u36 Z2667 36),Z6826,(R u36 Z2667 36),(R u36 Z2667 36)⟩,⟨Z3618,(R Z7845 u44 44),Z3618,Z3618⟩⟩,⟨⟨(R u79 Z786 79),(R Z5228 u90 90),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u40 (R u36 Z1837 36) 40),Z6302,(R u40 (R u36 Z1837 36) 40),(R u40 (R u36 Z1837 36) 40)⟩,⟨(R u49 Z2932 49),Z7000,(R u49 Z2932 49),(R u49 Z2932 49)⟩,(R (R Z3976 u8 8) u76 76)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4779 u8 8),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1168,(R Z5491 u56 56),Z1168,Z1168⟩,⟨Z2179,Z6546,Z2179,Z2179⟩,⟨(R u127 Z3165 127),Z7396,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u1 Z426 1),(R Z4903 u8 8),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1406,(R Z5831 u39 39),Z1406,Z1406⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6736,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3420,Z7643,Z3420,Z3420⟩⟩,⟨⟨Z691,(R Z5076 u86 86),Z691,Z691⟩,⟨Z1553,Z6090,Z1553,Z1553⟩,⟨(R u49 Z2705 49),Z6846,(R u49 Z2705 49),(R u49 Z2705 49)⟩,Z3716⟩,⟨⟨Z936,(R (R Z5313 u86 86) u90 90),Z936,Z936⟩,⟨(R u102 Z1960 102),(R Z6356 u88 88),(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨Z2984,(R Z7084 u88 88),Z2984,Z2984⟩,Z4252⟩⟩,⟨⟨⟨(R u1 Z201 1),(R (R Z4799 u8 8) u90 90),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1259,(R (R Z5524 u39 39) u90 90),Z1259,Z1259⟩,⟨Z2219,Z6596,Z2219,Z2219⟩,⟨Z3209,Z7450,Z3209,Z3209⟩⟩,⟨⟨Z476,(R Z4935 u76 76),Z476,Z476⟩,⟨(R (R Z1444 u76 76) u90 90),Z5968,(R (R Z1444 u76 76) u90 90),(R (R Z1444 u76 76) u90 90)⟩,⟨Z2541,Z6771,Z2541,Z2541⟩,⟨Z3505,Z7688,Z3505,Z3505⟩⟩,⟨⟨Z718,(R (R Z5112 u56 56) u90 90),Z718,Z718⟩,⟨(R (R Z1654 u88 88) u128 128),Z6140,(R (R Z1654 u88 88) u128 128),(R (R Z1654 u88 88) u128 128)⟩,⟨(R (R Z2777 u38 38) u56 56),Z6899,(R (R Z2777 u38 38) u56 56),(R (R Z2777 u38 38) u56 56)⟩,Z3765⟩,⟨⟨Z975,(R Z5341 u86 86),Z975,Z975⟩,⟨(R Z2028 u104 104),(R Z6398 u88 88),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R Z3017 u90 90),Z7120,(R Z3017 u90 90),(R Z3017 u90 90)⟩,(R (R Z4409 u56 56) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4452,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z980,(R Z5351 u86 86),Z980,Z980⟩,⟨Z2104,Z6408,Z2104,Z2104⟩,⟨(R u127 Z3045 127),Z7126,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u65 Z225 65),(R Z4806 u8 8),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R (R Z1282 u81 81) u90 90),(R Z5537 u90 90),(R (R Z1282 u81 81) u90 90),(R (R Z1282 u81 81) u90 90)⟩,⟨Z2238,Z6618,Z2238,Z2238⟩,⟨Z3220,Z7486,Z3220,Z3220⟩⟩,⟨⟨Z492,(R (R (R Z4944 u39 39) u76 76) u86 86),Z492,Z492⟩,⟨Z1468,Z5978,Z1468,Z1468⟩,⟨(R u49 Z2547 49),Z6778,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3530,Z7703,Z3530,Z3530⟩⟩,⟨⟨Z723,Z5122,Z723,Z723⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6160,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u102 Z2787 102),Z6934,(R u102 Z2787 102),(R u102 Z2787 102)⟩,Z3810⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4738 u8 8) u76 76),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1023,(R Z5401 u86 86),Z1023,Z1023⟩,⟨Z2136,Z6464,Z2136,Z2136⟩,⟨Z3099,Z7162,Z3099,Z3099⟩⟩,⟨⟨Z284,(R (R Z4835 u8 8) u56 56),Z284,Z284⟩,⟨(R Z1310 u18 18),Z5591,(R Z1310 u18 18),(R Z1310 u18 18)⟩,⟨Z2343,(R Z6686 u44 44),Z2343,Z2343⟩,⟨(R u127 Z3256 127),(R Z7521 u88 88),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u79 Z557 79),(R (R Z4978 u76 76) u90 90),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1503,Z6014,Z1503,Z1503⟩,⟨(R u49 Z2610 49),(R Z6803 u88 88),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3578,(R Z7761 u44 44),Z3578,Z3578⟩⟩,⟨⟨(R u79 Z753 79),(R Z5191 u56 56),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R Z1815 u100 100),Z6272,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨Z2855,Z6979,Z2855,Z2855⟩,Z3866⟩⟩,⟨⟨⟨Z88,(R Z4763 u8 8),Z88,Z88⟩,⟨Z1085,(R Z5430 u90 90),Z1085,Z1085⟩,⟨Z2168,(R Z6514 u44 44),Z2168,Z2168⟩,⟨(R u63 Z3126 63),(R Z7317 u88 88),(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨Z380,(R (R Z4881 u8 8) u39 39),Z380,Z380⟩,⟨Z1394,Z5736,Z1394,Z1394⟩,⟨Z2381,Z6720,Z2381,Z2381⟩,⟨Z3325,Z7574,Z3325,Z3325⟩⟩,⟨⟨(R u79 Z657 79),(R (R Z5044 u56 56) u76 76),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1520,Z6054,Z1520,Z1520⟩,⟨Z2686,Z6831,Z2686,Z2686⟩,Z3637⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z5245,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R Z1896 u38 38),Z6316,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u113 Z2952 113),(R Z7030 u44 44),(R u113 Z2952 113),(R u113 Z2952 113)⟩,(R (R Z3996 u8 8) u90 90)⟩⟩,⟨⟨⟨Z173,(R (R (R Z4785 u8 8) u86 86) u90 90),Z173,Z173⟩,⟨(R Z1180 u88 88),(R Z5506 u56 56),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2184,Z6560,Z2184,Z2184⟩,⟨Z3185,Z7422,Z3185,Z3185⟩⟩,⟨⟨(R u65 Z446 65),(R Z4916 u76 76),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1411,Z5846,Z1411,Z1411⟩,⟨(R u49 Z2518 49),(R Z6743 u44 44),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3452,Z7651,Z3452,Z3452⟩⟩,⟨⟨Z696,(R Z5083 u86 86),Z696,Z696⟩,⟨(R u127 (R u79 Z1589 79) 127),Z6106,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2731 113),Z6871,(R u113 Z2731 113),(R u113 Z2731 113)⟩,Z3735⟩,⟨⟨Z949,(R (R Z5324 u56 56) u86 86),Z949,Z949⟩,⟨(R (R u102 Z1971 102) u104 104),(R Z6370 u88 88),(R (R u102 Z1971 102) u104 104),(R (R u102 Z1971 102) u104 104)⟩,⟨Z2994,(R Z7094 u88 88),Z2994,Z2994⟩,(R Z4272 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4661 u56 56),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z990,(R Z5362 u86 86),Z990,Z990⟩,⟨Z2112,Z6428,Z2112,Z2112⟩,⟨(R u127 Z3056 127),(R Z7132 u44 44),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u65 Z237 65),(R Z4812 u8 8),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R Z1287 u81 81),(R (R Z5559 u39 39) u90 90),(R Z1287 u81 81),(R Z1287 u81 81)⟩,⟨(R (R Z2289 u100 100) u112 112),(R Z6654 u44 44),(R (R Z2289 u100 100) u112 112),(R (R Z2289 u100 100) u112 112)⟩,⟨(R Z3224 u128 128),(R Z7502 u88 88),(R Z3224 u128 128),(R Z3224 u128 128)⟩⟩,⟨⟨(R (R Z508 u76 76) u90 90),(R (R Z4951 u76 76) u86 86),(R (R Z508 u76 76) u90 90),(R (R Z508 u76 76) u90 90)⟩,⟨Z1478,Z5984,Z1478,Z1478⟩,⟨(R u113 Z2570 113),Z6783,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3551,Z7727,Z3551,Z3551⟩⟩,⟨⟨(R (R u15 Z741 15) u47 47),Z5141,(R (R u15 Z741 15) u47 47),(R (R u15 Z741 15) u47 47)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6234,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u102 Z2796 102),Z6943,(R u102 Z2796 102),(R u102 Z2796 102)⟩,Z3817⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R (R Z4748 u8 8) u56 56) u76 76),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1048,(R (R Z5409 u56 56) u86 86),Z1048,Z1048⟩,⟨Z2144,Z6478,Z2144,Z2144⟩,⟨Z3107,Z7167,Z3107,Z3107⟩⟩,⟨⟨(R Z294 u86 86),(R Z4842 u8 8),(R Z294 u86 86),(R Z294 u86 86)⟩,⟨Z1343,(R (R Z5629 u39 39) u56 56),Z1343,Z1343⟩,⟨Z2348,Z6696,Z2348,Z2348⟩,⟨(R u127 Z3260 127),(R Z7528 u88 88),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R Z589 u44 44),(R Z4989 u76 76),(R Z589 u44 44),(R Z589 u44 44)⟩,⟨Z1507,Z6024,Z1507,Z1507⟩,⟨(R u113 Z2624 113),Z6807,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3593,Z7767,Z3593,Z3593⟩⟩,⟨⟨Z758,(R (R Z5205 u56 56) u86 86),Z758,Z758⟩,⟨(R u36 Z1822 36),Z6284,(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R (R (R Z2909 u88 88) u104 104) u128 128),Z6983,(R (R (R Z2909 u88 88) u104 104) u128 128),(R (R (R Z2909 u88 88) u104 104) u128 128)⟩,Z3875⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z4768 u8 8) u86 86),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1092,(R Z5440 u56 56),Z1092,Z1092⟩,⟨Z2172,Z6524,Z2172,Z2172⟩,⟨(R u127 Z3151 127),Z7350,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),(R Z4888 u8 8),(R (R Z402 u88 88) u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨Z1398,(R Z5750 u56 56),Z1398,Z1398⟩,⟨(R u102 Z2391 102),Z6727,(R u102 Z2391 102),(R u102 Z2391 102)⟩,⟨Z3375,Z7587,Z3375,Z3375⟩⟩,⟨⟨Z671,(R Z5056 u76 76),Z671,Z671⟩,⟨Z1542,Z6064,Z1542,Z1542⟩,⟨Z2695,Z6836,Z2695,Z2695⟩,Z3665⟩,⟨⟨(R (R (R u82 (R Z912 u81 81) 82) u86 86) u90 90),(R Z5295 u56 56),(R (R (R u82 (R Z912 u81 81) 82) u86 86) u90 90),(R (R (R u82 (R Z912 u81 81) 82) u86 86) u90 90)⟩,⟨Z1913,Z6338,Z1913,Z1913⟩,⟨(R u113 Z2958 113),Z7067,(R u113 Z2958 113),(R u113 Z2958 113)⟩,(R Z4032 u8 8)⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u100 100),(R (R (R Z4791 u8 8) u39 39) u86 86),(R (R Z191 u76 76) u100 100),(R (R Z191 u76 76) u100 100)⟩,⟨Z1193,(R (R Z5513 u39 39) u90 90),Z1193,Z1193⟩,⟨Z2188,Z6568,Z2188,Z2188⟩,⟨Z3195,Z7431,Z3195,Z3195⟩⟩,⟨⟨(R u65 Z452 65),(R (R Z4921 u76 76) u86 86),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1425,(R Z5872 u56 56),Z1425,Z1425⟩,⟨(R u113 Z2527 113),Z6747,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3460,(R Z7679 u44 44),Z3460,Z3460⟩⟩,⟨⟨Z709,(R Z5099 u56 56),Z709,Z709⟩,⟨Z1606,(R Z6116 u88 88),Z1606,Z1606⟩,⟨(R u113 Z2739 113),Z6882,(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3756⟩,⟨⟨Z960,(R (R Z5329 u86 86) u90 90),Z960,Z960⟩,⟨(R u102 Z1975 102),(R (R Z6382 u44 44) u88 88),(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨Z3005,Z7108,Z3005,Z3005⟩,(R Z4296 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4705,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1004,(R Z5371 u86 86),Z1004,Z1004⟩,⟨Z2119,Z6440,Z2119,Z2119⟩,⟨(R u127 Z3063 127),Z7136,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R (R Z269 u8 8) u38 38),(R (R Z4819 u8 8) u90 90),(R (R Z269 u8 8) u38 38),(R (R Z269 u8 8) u38 38)⟩,⟨Z1294,(R (R Z5565 u39 39) u90 90),Z1294,Z1294⟩,⟨(R (R (R Z2294 u76 76) u100 100) u112 112),Z6668,(R (R (R Z2294 u76 76) u100 100) u112 112),(R (R (R Z2294 u76 76) u100 100) u112 112)⟩,⟨(R Z3229 u128 128),(R Z7508 u88 88),(R Z3229 u128 128),(R Z3229 u128 128)⟩⟩,⟨⟨Z512,(R (R Z4967 u76 76) u90 90),Z512,Z512⟩,⟨Z1482,Z5990,Z1482,Z1482⟩,⟨(R u113 (R u82 Z2574 82) 113),(R Z6793 u88 88),(R u113 (R u82 Z2574 82) 113),(R u113 (R u82 Z2574 82) 113)⟩,⟨Z3560,(R Z7736 u44 44),Z3560,Z3560⟩⟩,⟨⟨(R u79 Z745 79),(R (R Z5169 u39 39) u56 56),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u102 Z1755 102),Z6244,(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨(R u127 Z2837 127),(R Z6955 u88 88),(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3848⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),(R (R Z4752 u8 8) u86 86),(R u82 (R u65 Z64 65) 82),(R u82 (R u65 Z64 65) 82)⟩,⟨(R (R Z1071 u81 81) u86 86),(R (R Z5416 u56 56) u86 86),(R (R Z1071 u81 81) u86 86),(R (R Z1071 u81 81) u86 86)⟩,⟨Z2154,Z6486,Z2154,Z2154⟩,⟨Z3117,Z7172,Z3117,Z3117⟩⟩,⟨⟨(R u79 Z334 79),(R Z4852 u8 8),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1371,(R Z5644 u56 56),Z1371,Z1371⟩,⟨Z2355,Z6708,Z2355,Z2355⟩,⟨(R u63 (R u48 Z3267 48) 63),(R Z7554 u88 88),(R u63 (R u48 Z3267 48) 63),(R u63 (R u48 Z3267 48) 63)⟩⟩,⟨⟨(R u15 Z621 15),(R Z5011 u76 76),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1512,Z6032,Z1512,Z1512⟩,⟨(R u113 Z2635 113),Z6823,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3614,(R Z7836 u44 44),Z3614,Z3614⟩⟩,⟨⟨(R u15 Z764 15),(R Z5219 u56 56),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R u40 (R u36 Z1830 36) 40),(R Z6294 u88 88),(R u40 (R u36 Z1830 36) 40),(R u40 (R u36 Z1830 36) 40)⟩,⟨(R u49 Z2920 49),(R Z6996 u44 44),(R u49 Z2920 49),(R u49 Z2920 49)⟩,Z3883⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4772 u8 8),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1130,Z5453,Z1130,Z1130⟩,⟨Z2176,Z6536,Z2176,Z2176⟩,⟨(R u127 Z3162 127),Z7385,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z406,(R Z4897 u8 8),Z406,Z406⟩,⟨Z1402,(R Z5822 u39 39),Z1402,Z1402⟩,⟨(R Z2397 u112 112),Z6732,(R Z2397 u112 112),(R Z2397 u112 112)⟩,⟨Z3412,Z7640,Z3412,Z3412⟩⟩,⟨⟨Z688,(R Z5070 u56 56),Z688,Z688⟩,⟨(R Z1550 u86 86),(R Z6082 u44 44),(R Z1550 u86 86),(R Z1550 u86 86)⟩,⟨(R Z2699 u100 100),Z6842,(R Z2699 u100 100),(R Z2699 u100 100)⟩,Z3701⟩,⟨⟨Z917,Z5306,Z917,Z917⟩,⟨(R u102 Z1957 102),(R Z6350 u88 88),(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨Z2977,Z7079,Z2977,Z2977⟩,(R Z4128 u86 86)⟩⟩,⟨⟨⟨(R u1 Z195 1),(R (R (R Z4796 u8 8) u56 56) u86 86),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1235,(R (R Z5518 u56 56) u90 90),Z1235,Z1235⟩,⟨(R (R Z2214 u44 44) u47 47),Z6588,(R (R Z2214 u44 44) u47 47),(R (R Z2214 u44 44) u47 47)⟩,⟨Z3201,Z7441,Z3201,Z3201⟩⟩,⟨⟨Z471,(R (R Z4929 u39 39) u76 76),Z471,Z471⟩,⟨(R (R Z1441 u76 76) u90 90),Z5958,(R (R Z1441 u76 76) u90 90),(R (R Z1441 u76 76) u90 90)⟩,⟨(R u113 Z2534 113),Z6767,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3498,Z7685,Z3498,Z3498⟩⟩,⟨⟨Z715,(R Z5104 u90 90),Z715,Z715⟩,⟨Z1631,Z6130,Z1631,Z1631⟩,⟨Z2753,Z6891,Z2753,Z2753⟩,Z3762⟩,⟨⟨(R Z967 u81 81),(R (R Z5338 u86 86) u90 90),(R Z967 u81 81),(R Z967 u81 81)⟩,⟨(R Z2024 u104 104),(R Z6392 u88 88),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R Z3014 u90 90),Z7117,(R Z3014 u90 90),(R Z3014 u90 90)⟩,Z4352⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z4734 u8 8) u76 76),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u82 Z1011 82),(R (R (R Z5394 u39 39) u56 56) u86 86),(R u82 Z1011 82),(R u82 Z1011 82)⟩,⟨Z2131,Z6454,Z2131,Z2131⟩,⟨(R Z3094 u44 44),Z7144,(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨(R (R Z273 u8 8) u38 38),(R (R Z4825 u8 8) u90 90),(R (R Z273 u8 8) u38 38),(R (R Z273 u8 8) u38 38)⟩,⟨Z1301,(R Z5579 u90 90),Z1301,Z1301⟩,⟨(R Z2318 u47 47),(R Z6678 u44 44),(R Z2318 u47 47),(R Z2318 u47 47)⟩,⟨(R u63 (R Z3247 u47 47) 63),(R Z7512 u88 88),(R u63 (R Z3247 u47 47) 63),(R u63 (R Z3247 u47 47) 63)⟩⟩,⟨⟨(R u79 Z550 79),(R (R Z4973 u76 76) u90 90),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1499,Z6000,Z1499,Z1499⟩,⟨Z2594,(R Z6797 u88 88),Z2594,Z2594⟩,⟨Z3566,Z7756,Z3566,Z3566⟩⟩,⟨⟨(R u79 Z749 79),Z5177,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1808,Z6252,Z1808,Z1808⟩,⟨(R u127 Z2847 127),Z6971,(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3860⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4756 u8 8),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1078,(R Z5424 u90 90),Z1078,Z1078⟩,⟨Z2163,Z6496,Z2163,Z2163⟩,⟨(R Z3122 u128 128),(R Z7309 u88 88),(R Z3122 u128 128),(R Z3122 u128 128)⟩⟩,⟨⟨(R u79 Z343 79),(R Z4857 u8 8),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1389,(R Z5690 u56 56),Z1389,Z1389⟩,⟨(R u48 Z2364 48),Z6715,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨(R u63 (R u48 Z3274 48) 63),(R Z7563 u88 88),(R u63 (R u48 Z3274 48) 63),(R u63 (R u48 Z3274 48) 63)⟩⟩,⟨⟨(R u79 Z646 79),(R Z5037 u76 76),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1516,Z6044,Z1516,Z1516⟩,⟨Z2678,Z6827,Z2678,Z2678⟩,⟨Z3619,(R Z7847 u44 44),Z3619,Z3619⟩⟩,⟨⟨(R u79 Z787 79),(R Z5229 u90 90),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z1871,Z6304,Z1871,Z1871⟩,⟨(R u113 Z2940 113),Z7006,(R u113 Z2940 113),(R u113 Z2940 113)⟩,(R Z3980 u8 8)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z4781 u8 8) u56 56),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1171,Z5492,Z1171,Z1171⟩,⟨Z2180,Z6548,Z2180,Z2180⟩,⟨(R u127 Z3166 127),(R Z7399 u88 88),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4905 u76 76) u86 86),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1407,(R (R Z5835 u39 39) u56 56),Z1407,Z1407⟩,⟨(R u48 (R (R Z2477 u44 44) u47 47) 48),Z6737,(R u48 (R (R Z2477 u44 44) u47 47) 48),(R u48 (R (R Z2477 u44 44) u47 47) 48)⟩,⟨Z3432,Z7646,Z3432,Z3432⟩⟩,⟨⟨Z692,(R Z5077 u86 86),Z692,Z692⟩,⟨(R u63 (R u15 Z1563 15) 63),Z6092,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2706 49),Z6847,(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3718⟩,⟨⟨Z937,(R Z5314 u86 86),Z937,Z937⟩,⟨(R u102 Z1967 102),(R Z6358 u88 88),(R u102 Z1967 102),(R u102 Z1967 102)⟩,⟨Z2986,(R Z7085 u88 88),Z2986,Z2986⟩,(R Z4256 u86 86)⟩⟩,⟨⟨⟨(R u1 Z206 1),(R Z4800 u8 8),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1260,(R (R Z5529 u56 56) u90 90),Z1260,Z1260⟩,⟨Z2223,Z6600,Z2223,Z2223⟩,⟨Z3210,Z7451,Z3210,Z3210⟩⟩,⟨⟨Z478,(R (R (R Z4938 u76 76) u86 86) u90 90),Z478,Z478⟩,⟨(R (R Z1446 u76 76) u90 90),Z5970,(R (R Z1446 u76 76) u90 90),(R (R Z1446 u76 76) u90 90)⟩,⟨(R u49 Z2542 49),Z6773,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3517,(R Z7692 u44 44),Z3517,Z3517⟩⟩,⟨⟨Z719,(R Z5113 u90 90),Z719,Z719⟩,⟨(R (R Z1656 u88 88) u128 128),Z6148,(R (R Z1656 u88 88) u128 128),(R (R Z1656 u88 88) u128 128)⟩,⟨(R Z2778 u38 38),Z6900,(R Z2778 u38 38),(R Z2778 u38 38)⟩,Z3769⟩,⟨⟨Z976,(R (R Z5344 u39 39) u86 86),Z976,Z976⟩,⟨Z2083,(R Z6400 u88 88),Z2083,Z2083⟩,⟨Z3018,Z7122,Z3018,Z3018⟩,(R (R Z4411 u56 56) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4460 u56 56),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z987,(R Z5352 u86 86),Z987,Z987⟩,⟨Z2107,Z6410,Z2107,Z2107⟩,⟨(R u127 Z3049 127),Z7127,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u65 Z226 65),(R Z4808 u8 8),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R (R Z1283 u81 81) u90 90),(R (R Z5539 u56 56) u90 90),(R (R Z1283 u81 81) u90 90),(R (R Z1283 u81 81) u90 90)⟩,⟨Z2240,Z6620,Z2240,Z2240⟩,⟨Z3221,(R Z7489 u88 88),Z3221,Z3221⟩⟩,⟨⟨Z503,(R (R Z4945 u76 76) u86 86),Z503,Z503⟩,⟨Z1469,Z5980,Z1469,Z1469⟩,⟨(R u49 Z2549 49),(R Z6779 u88 88),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3545,Z7709,Z3545,Z3545⟩⟩,⟨⟨(R u15 Z726 15),(R Z5124 u56 56),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6164,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2790,Z6935,Z2790,Z2790⟩,Z3813⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4739 u8 8) u76 76),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1025,(R Z5402 u86 86),Z1025,Z1025⟩,⟨Z2141,Z6472,Z2141,Z2141⟩,⟨Z3101,(R Z7163 u44 44),Z3101,Z3101⟩⟩,⟨⟨(R u102 Z286 102),(R Z4836 u8 8),(R u102 Z286 102),(R u102 Z286 102)⟩,⟨Z1311,(R Z5595 u56 56),Z1311,Z1311⟩,⟨Z2344,(R Z6688 u44 44),Z2344,Z2344⟩,⟨(R u127 Z3257 127),(R Z7522 u88 88),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R Z562 u76 76),(R Z4980 u76 76),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1504,Z6016,Z1504,Z1504⟩,⟨(R u113 Z2621 113),(R Z6804 u88 88),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3579,(R Z7762 u44 44),Z3579,Z3579⟩⟩,⟨⟨(R u79 Z754 79),(R (R Z5194 u86 86) u90 90),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1817,(R Z6276 u44 44),Z1817,Z1817⟩,⟨Z2886,Z6980,Z2886,Z2886⟩,Z3868⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4765 u8 8) u56 56),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1086,Z5431,Z1086,Z1086⟩,⟨Z2169,(R Z6516 u44 44),Z2169,Z2169⟩,⟨(R u63 Z3127 63),(R Z7319 u88 88),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z390,(R Z4884 u8 8),Z390,Z390⟩,⟨Z1395,Z5737,Z1395,Z1395⟩,⟨(R u102 Z2382 102),Z6721,(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨Z3327,Z7576,Z3327,Z3327⟩⟩,⟨⟨(R u79 Z658 79),(R Z5049 u76 76),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1529,Z6056,Z1529,Z1529⟩,⟨Z2688,Z6833,Z2688,Z2688⟩,Z3639⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z5255 u56 56),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u102 Z1899 102),Z6328,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u113 Z2953 113),Z7034,(R u113 Z2953 113),(R u113 Z2953 113)⟩,(R Z4000 u8 8)⟩⟩,⟨⟨⟨Z179,(R (R Z4786 u8 8) u86 86),Z179,Z179⟩,⟨Z1183,(R Z5507 u56 56),Z1183,Z1183⟩,⟨Z2185,Z6562,Z2185,Z2185⟩,⟨Z3187,Z7424,Z3187,Z3187⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4918 u56 56) u76 76),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1412,(R Z5850 u56 56),Z1412,Z1412⟩,⟨(R u49 Z2524 49),Z6744,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3454,Z7657,Z3454,Z3454⟩⟩,⟨⟨Z697,(R (R Z5085 u56 56) u86 86),Z697,Z697⟩,⟨(R u127 (R u79 Z1595 79) 127),Z6108,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2732 113),Z6873,(R u113 Z2732 113),(R u113 Z2732 113)⟩,Z3737⟩,⟨⟨Z950,(R Z5326 u86 86),Z950,Z950⟩,⟨(R (R u102 Z1972 102) u104 104),(R Z6372 u88 88),(R (R u102 Z1972 102) u104 104),(R (R u102 Z1972 102) u104 104)⟩,⟨Z2997,Z7095,Z2997,Z2997⟩,(R (R Z4284 u39 39) u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4669,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u82 Z998 82),(R (R Z5365 u39 39) u86 86),(R u82 Z998 82),(R u82 Z998 82)⟩,⟨Z2113,(R Z6430 u44 44),Z2113,Z2113⟩,⟨(R u127 Z3057 127),Z7133,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z4813 u8 8) u90 90),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1289,(R (R Z5561 u39 39) u90 90),Z1289,Z1289⟩,⟨(R (R (R Z2290 u76 76) u100 100) u112 112),(R Z6656 u44 44),(R (R (R Z2290 u76 76) u100 100) u112 112),(R (R (R Z2290 u76 76) u100 100) u112 112)⟩,⟨(R Z3225 u128 128),(R Z7503 u88 88),(R Z3225 u128 128),(R Z3225 u128 128)⟩⟩,⟨⟨(R (R Z509 u76 76) u90 90),(R (R Z4952 u76 76) u90 90),(R (R Z509 u76 76) u90 90),(R (R Z509 u76 76) u90 90)⟩,⟨Z1479,Z5985,Z1479,Z1479⟩,⟨(R u113 (R u82 Z2571 82) 113),Z6784,(R u113 (R u82 Z2571 82) 113),(R u113 (R u82 Z2571 82) 113)⟩,⟨Z3553,Z7730,Z3553,Z3553⟩⟩,⟨⟨(R u79 Z742 79),(R Z5145 u56 56),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z6238 u88 88),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R Z2801 u86 86),Z6944,(R Z2801 u86 86),(R Z2801 u86 86)⟩,Z3823⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4749 u8 8) u76 76),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1063,(R Z5410 u86 86),Z1063,Z1063⟩,⟨Z2145,Z6480,Z2145,Z2145⟩,⟨Z3111,Z7169,Z3111,Z3111⟩⟩,⟨⟨Z300,(R Z4844 u8 8),Z300,Z300⟩,⟨Z1364,(R Z5635 u56 56),Z1364,Z1364⟩,⟨(R u48 Z2349 48),Z6700,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨(R u127 Z3261 127),(R Z7530 u88 88),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R Z590 u44 44),(R Z5005 u76 76),(R Z590 u44 44),(R Z590 u44 44)⟩,⟨Z1508,Z6026,Z1508,Z1508⟩,⟨(R u113 Z2632 113),Z6815,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3595,(R Z7788 u44 44),Z3595,Z3595⟩⟩,⟨⟨(R u15 Z759 15),(R Z5206 u86 86),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u40 (R u36 Z1824 36) 40),Z6286,(R u40 (R u36 Z1824 36) 40),(R u40 (R u36 Z1824 36) 40)⟩,⟨(R (R (R Z2910 u88 88) u104 104) u128 128),Z6989,(R (R (R Z2910 u88 88) u104 104) u128 128),(R (R (R Z2910 u88 88) u104 104) u128 128)⟩,Z3880⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4769 u8 8),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1096,Z5442,Z1096,Z1096⟩,⟨Z2173,Z6528,Z2173,Z2173⟩,⟨(R u127 Z3152 127),Z7359,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R (R Z403 u88 88) u104 104),(R (R Z4891 u8 8) u56 56),(R (R Z403 u88 88) u104 104),(R (R Z403 u88 88) u104 104)⟩,⟨Z1399,(R Z5751 u56 56),Z1399,Z1399⟩,⟨(R u102 Z2392 102),Z6728,(R u102 Z2392 102),(R u102 Z2392 102)⟩,⟨Z3376,Z7633,Z3376,Z3376⟩⟩,⟨⟨Z676,(R Z5057 u86 86),Z676,Z676⟩,⟨(R (R Z1547 u86 86) u90 90),Z6068,(R (R Z1547 u86 86) u90 90),(R (R Z1547 u86 86) u90 90)⟩,⟨(R Z2696 u100 100),Z6837,(R Z2696 u100 100),(R Z2696 u100 100)⟩,Z3666⟩,⟨⟨(R (R u82 (R Z913 u81 81) 82) u86 86),Z5297,(R (R u82 (R Z913 u81 81) 82) u86 86),(R (R u82 (R Z913 u81 81) 82) u86 86)⟩,⟨Z1923,Z6340,Z1923,Z1923⟩,⟨Z2961,Z7070,Z2961,Z2961⟩,(R Z4048 u8 8)⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u100 100),(R (R Z4792 u8 8) u86 86),(R (R Z192 u76 76) u100 100),(R (R Z192 u76 76) u100 100)⟩,⟨(R (R Z1205 u8 8) u56 56),(R Z5514 u90 90),(R (R Z1205 u8 8) u56 56),(R (R Z1205 u8 8) u56 56)⟩,⟨Z2189,Z6580,Z2189,Z2189⟩,⟨Z3196,Z7432,Z3196,Z3196⟩⟩,⟨⟨Z455,(R (R Z4923 u76 76) u90 90),Z455,Z455⟩,⟨Z1427,Z5942,Z1427,Z1427⟩,⟨(R u113 Z2528 113),Z6764,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3463,(R Z7680 u44 44),Z3463,Z3463⟩⟩,⟨⟨Z711,Z5101,Z711,Z711⟩,⟨Z1617,Z6120,Z1617,Z1617⟩,⟨(R u113 Z2743 113),(R Z6887 u88 88),(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3758⟩,⟨⟨(R Z964 u81 81),(R (R (R Z5332 u39 39) u86 86) u90 90),(R Z964 u81 81),(R Z964 u81 81)⟩,⟨(R (R u102 Z1976 102) u104 104),(R (R Z6384 u44 44) u88 88),(R (R u102 Z1976 102) u104 104),(R (R u102 Z1976 102) u104 104)⟩,⟨Z3008,Z7112,Z3008,Z3008⟩,(R (R Z4304 u56 56) u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4708,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1005,(R Z5372 u86 86),Z1005,Z1005⟩,⟨Z2121,Z6448,Z2121,Z2121⟩,⟨Z3068,(R Z7140 u44 44),Z3068,Z3068⟩⟩,⟨⟨(R (R Z270 u8 8) u38 38),(R (R Z4821 u8 8) u90 90),(R (R Z270 u8 8) u38 38),(R (R Z270 u8 8) u38 38)⟩,⟨Z1295,(R Z5567 u90 90),Z1295,Z1295⟩,⟨Z2295,Z6672,Z2295,Z2295⟩,⟨(R u63 Z3232 63),(R Z7509 u88 88),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u15 Z518 15),(R (R Z4968 u76 76) u90 90),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1495,Z5992,Z1495,Z1495⟩,⟨(R u113 Z2575 113),(R Z6794 u88 88),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3561,Z7738,Z3561,Z3561⟩⟩,⟨⟨(R u79 Z746 79),(R Z5171 u39 39),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u102 Z1756 102),Z6246,(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨(R u127 Z2840 127),(R Z6956 u88 88),(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z3854⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4753 u8 8),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R Z1072 u81 81) u86 86),(R Z5418 u90 90),(R (R Z1072 u81 81) u86 86),(R (R Z1072 u81 81) u86 86)⟩,⟨Z2155,Z6488,Z2155,Z2155⟩,⟨(R Z3118 u128 128),Z7304,(R Z3118 u128 128),(R Z3118 u128 128)⟩⟩,⟨⟨(R u79 Z335 79),(R Z4853 u8 8),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1376,(R Z5650 u56 56),Z1376,Z1376⟩,⟨Z2358,Z6710,Z2358,Z2358⟩,⟨(R u63 Z3268 63),(R (R Z7557 u44 44) u88 88),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u15 Z622 15),(R (R Z5029 u39 39) u76 76),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1513,Z6038,Z1513,Z1513⟩,⟨(R u113 Z2636 113),(R Z6824 u44 44),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3615,Z7839,Z3615,Z3615⟩⟩,⟨⟨(R u48 (R u15 Z765 15) 48),(R Z5222 u90 90),(R u48 (R u15 Z765 15) 48),(R u48 (R u15 Z765 15) 48)⟩,⟨(R u40 (R u36 Z1831 36) 40),(R Z6296 u88 88),(R u40 (R u36 Z1831 36) 40),(R u40 (R u36 Z1831 36) 40)⟩,⟨(R u49 Z2921 49),Z6998,(R u49 Z2921 49),(R u49 Z2921 49)⟩,Z3885⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4773 u8 8),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1135,(R Z5461 u56 56),Z1135,Z1135⟩,⟨Z2177,Z6538,Z2177,Z2177⟩,⟨(R u127 Z3163 127),(R Z7389 u44 44),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z4901 u8 8) u56 56),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1403,(R (R Z5825 u39 39) u56 56),Z1403,Z1403⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6733,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3417,Z7641,Z3417,Z3417⟩⟩,⟨⟨Z689,(R (R Z5074 u86 86) u90 90),Z689,Z689⟩,⟨(R (R Z1551 u86 86) u90 90),(R Z6084 u44 44),(R (R Z1551 u86 86) u90 90),(R (R Z1551 u86 86) u90 90)⟩,⟨Z2700,(R Z6843 u44 44),Z2700,Z2700⟩,Z3703⟩,⟨⟨Z922,(R Z5310 u56 56),Z922,Z922⟩,⟨(R u102 Z1958 102),(R Z6352 u88 88),(R u102 Z1958 102),(R u102 Z1958 102)⟩,⟨Z2978,Z7081,Z2978,Z2978⟩,Z4140⟩⟩,⟨⟨⟨(R u1 Z199 1),(R (R Z4797 u8 8) u86 86),(R u1 Z199 1),(R u1 Z199 1)⟩,⟨Z1236,(R Z5519 u90 90),Z1236,Z1236⟩,⟨Z2217,Z6590,Z2217,Z2217⟩,⟨Z3203,Z7442,Z3203,Z3203⟩⟩,⟨⟨Z472,(R Z4932 u76 76),Z472,Z472⟩,⟨(R Z1442 u90 90),Z5960,(R Z1442 u90 90),(R Z1442 u90 90)⟩,⟨(R u113 Z2537 113),Z6768,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3500,Z7686,Z3500,Z3500⟩⟩,⟨⟨Z716,(R (R Z5107 u39 39) u90 90),Z716,Z716⟩,⟨Z1644,Z6132,Z1644,Z1644⟩,⟨(R (R Z2774 u38 38) u56 56),(R Z6896 u44 44),(R (R Z2774 u38 38) u56 56),(R (R Z2774 u38 38) u56 56)⟩,Z3763⟩,⟨⟨(R Z969 u81 81),(R (R Z5339 u86 86) u90 90),(R Z969 u81 81),(R Z969 u81 81)⟩,⟨(R Z2025 u104 104),(R Z6394 u88 88),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R Z3015 u90 90),Z7118,(R Z3015 u90 90),(R Z3015 u90 90)⟩,Z4368⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R (R Z4735 u8 8) u76 76) u86 86),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u82 Z1012 82),(R (R Z5395 u39 39) u86 86),(R u82 Z1012 82),(R u82 Z1012 82)⟩,⟨Z2133,Z6456,Z2133,Z2133⟩,⟨(R Z3095 u44 44),Z7151,(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨Z275,(R Z4827 u8 8),Z275,Z275⟩,⟨Z1304,(R (R Z5584 u56 56) u90 90),Z1304,Z1304⟩,⟨(R Z2319 u47 47),(R Z6680 u44 44),(R Z2319 u47 47),(R Z2319 u47 47)⟩,⟨(R u127 Z3253 127),(R Z7513 u88 88),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u79 Z551 79),(R (R Z4974 u76 76) u90 90),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1500,Z6008,Z1500,Z1500⟩,⟨(R u49 Z2597 49),(R Z6798 u88 88),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3572,Z7758,Z3572,Z3572⟩⟩,⟨⟨(R u79 Z750 79),(R Z5180 u56 56),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R Z1812 u100 100),Z6254,(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u127 Z2849 127),Z6972,(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3861⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),(R Z4757 u8 8),(R u82 (R u65 Z69 65) 82),(R u82 (R u65 Z69 65) 82)⟩,⟨Z1079,(R Z5425 u90 90),Z1079,Z1079⟩,⟨Z2164,Z6500,Z2164,Z2164⟩,⟨(R Z3123 u128 128),(R Z7310 u88 88),(R Z3123 u128 128),(R Z3123 u128 128)⟩⟩,⟨⟨(R u79 Z344 79),(R Z4858 u8 8),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1390,(R (R Z5729 u39 39) u56 56),Z1390,Z1390⟩,⟨Z2367,Z6716,Z2367,Z2367⟩,⟨Z3317,(R Z7564 u88 88),Z3317,Z3317⟩⟩,⟨⟨(R u79 Z647 79),(R (R Z5039 u56 56) u76 76),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1517,(R Z6046 u88 88),Z1517,Z1517⟩,⟨Z2680,Z6828,Z2680,Z2680⟩,Z3620⟩,⟨⟨(R u79 Z792 79),(R (R Z5232 u56 56) u90 90),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R (R Z1892 u38 38) u39 39),Z6308,(R (R Z1892 u38 38) u39 39),(R (R Z1892 u38 38) u39 39)⟩,⟨(R u113 Z2943 113),Z7007,(R u113 Z2943 113),(R u113 Z2943 113)⟩,(R Z3984 u8 8)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4782 u8 8),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1176 u88 88),Z5493,(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2181,(R Z6552 u44 44),Z2181,Z2181⟩,⟨Z3175,(R Z7407 u88 88),Z3175,Z3175⟩⟩,⟨⟨(R u65 Z437 65),(R Z4910 u76 76),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1408,(R (R Z5836 u39 39) u56 56),Z1408,Z1408⟩,⟨(R u49 Z2509 49),Z6738,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3433,(R Z7647 u44 44),Z3433,Z3433⟩⟩,⟨⟨Z693,(R (R Z5080 u39 39) u86 86),Z693,Z693⟩,⟨(R u63 (R u15 Z1569 15) 63),Z6096,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2707 49),(R Z6851 u44 44),(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3719⟩,⟨⟨Z940,(R Z5315 u86 86),Z940,Z940⟩,⟨(R u102 Z1968 102),(R Z6360 u88 88),(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨Z2989,(R (R Z7090 u44 44) u88 88),Z2989,Z2989⟩,(R (R Z4260 u86 86) u90 90)⟩⟩,⟨⟨⟨(R u1 Z207 1),(R Z4801 u8 8),(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1273,(R Z5530 u90 90),Z1273,Z1273⟩,⟨Z2224,Z6608,Z2224,Z2224⟩,⟨Z3211,Z7452,Z3211,Z3211⟩⟩,⟨⟨Z481,(R (R Z4939 u76 76) u86 86),Z481,Z481⟩,⟨Z1447,Z5972,Z1447,Z1447⟩,⟨(R u49 Z2543 49),(R Z6774 u44 44),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3519,Z7694,Z3519,Z3519⟩⟩,⟨⟨Z720,(R Z5114 u90 90),Z720,Z720⟩,⟨(R (R Z1657 u88 88) u128 128),(R Z6150 u44 44),(R (R Z1657 u88 88) u128 128),(R (R Z1657 u88 88) u128 128)⟩,⟨(R (R Z2779 u38 38) u56 56),(R Z6918 u88 88),(R (R Z2779 u38 38) u56 56),(R (R Z2779 u38 38) u56 56)⟩,Z3771⟩,⟨⟨Z977,(R Z5345 u86 86),Z977,Z977⟩,⟨Z2084,Z6402,Z2084,Z2084⟩,⟨(R u63 Z3024 63),(R Z7123 u44 44),(R u63 Z3024 63),(R u63 Z3024 63)⟩,(R (R Z4412 u56 56) u90 90)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27355 ok27355)
