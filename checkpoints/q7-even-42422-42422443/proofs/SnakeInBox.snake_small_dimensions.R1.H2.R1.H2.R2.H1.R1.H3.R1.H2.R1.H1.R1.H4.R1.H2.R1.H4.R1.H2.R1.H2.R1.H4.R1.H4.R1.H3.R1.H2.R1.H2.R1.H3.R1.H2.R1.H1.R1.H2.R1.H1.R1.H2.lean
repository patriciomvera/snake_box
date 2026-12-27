import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1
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
private def s31834 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3359031) (lf 57349) (lf 57349)) (node (lf 2214797329) (lf 1135030262339436640) (lf 2214797329) (lf 2214797329)) (node (lf 12027736550504384708614) (lf 138552827412566) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 16040943787) (lf 103365233573926) (lf 16040943787) (lf 16040943787))) (node (node (lf 2885902347) (lf 3211625) (lf 2885902347) (lf 2885902347)) (node (lf 58827831894059) (lf 9298239956233342550032) (lf 58827831894059) (lf 58827831894059)) (node (lf 131405532684431) (lf 12819300408) (lf 131405532684431) (lf 131405532684431)) (node (lf 16846332147) (lf 127556503011396) (lf 16846332147) (lf 16846332147))) (node (node (lf 87970662170760) (lf 105564055535640) (lf 87970662170760) (lf 87970662170760)) (node (lf 7852204083) (lf 8265006121918684200988) (lf 7852204083) (lf 7852204083)) (node (lf 104576584825608357357895706) (lf 1004418178912763974) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 16846119099) (lf 103359462211632) (lf 16846119099) (lf 16846119099))) (node (node (lf 14698127515) (lf 981884785264377910) (lf 14698127515) (lf 14698127515)) (node (lf 1548349) (lf 7896071250339426730030) (lf 1548349) (lf 1548349)) (node (lf 1892515) (lf 666609716033650700) (lf 1892515) (lf 1892515)) (lf 17249050817))) (node (node (node (lf 1204363) (lf 3547567) (lf 1204363) (lf 1204363)) (node (lf 1368227) (lf 8043483056850111528976) (lf 1368227) (lf 1368227)) (node (lf 15637979273) (lf 14965932095) (lf 15637979273) (lf 15637979273)) (node (lf 16980517101) (lf 129753781469226) (lf 16980517101) (lf 16980517101))) (node (node (lf 1206980094371930122) (lf 3178869) (lf 1206980094371930122) (lf 1206980094371930122)) (node (lf 15839232170) (lf 1080956277062172696) (lf 15839232170) (lf 15839232170)) (node (lf 50033618214931) (lf 14966997074) (lf 50033618214931) (lf 50033618214931)) (node (lf 7986896983) (lf 118761349382226) (lf 7986896983) (lf 7986896983))) (node (node (lf 7748434236364146507923) (lf 878301993364799516) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 65424633159703) (lf 9298239962830412316700) (lf 65424633159703) (lf 65424633159703)) (node (lf 68725718605853) (lf 1004421478253002834) (lf 68725718605853) (lf 68725718605853)) (node (lf 139105067245757) (lf 120952453726256) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 85837127663781805736280084) (lf 1080971125435793466) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 139100906021021) (lf 8265006136212335362102) (lf 139100906021021) (lf 139100906021021)) (node (lf 16443613413) (lf 828739302619283468) (lf 16443613413) (lf 16443613413)) (lf 3178761))) (node (node (node (lf 882786900221427845) (lf 3359055) (lf 882786900221427845) (lf 882786900221427845)) (node (lf 127005875364007) (lf 7600842263873569800208) (lf 127005875364007) (lf 127005875364007)) (node (lf 13893197963) (lf 1062924286098661384) (lf 13893197963) (lf 13893197963)) (node (lf 16040943791) (lf 103366038880306) (lf 16040943791) (lf 16040943791))) (node (node (lf 5301739535) (lf 3506559) (lf 5301739535) (lf 5301739535)) (node (lf 855780147877691534) (lf 13825064984) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 48934106587207) (lf 1004410480183771174) (lf 48934106587207) (lf 48934106587207)) (node (lf 16577798329) (lf 972868784883105830) (lf 16577798329) (lf 16577798329))) (node (node (lf 1677910023) (lf 1135014318951071772) (lf 1677910023) (lf 1677910023)) (node (lf 4362543159) (lf 102265856147496) (lf 4362543159) (lf 4362543159)) (node (lf 778327) (lf 9127198728) (lf 778327) (lf 778327)) (node (lf 1056891) (lf 1062950674377605176) (lf 1056891) (lf 1056891))) (node (node (lf 8117288054694580748428) (lf 981897979403911246) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 96718788228421268288241712) (lf 123157785346106) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 16577781959) (lf 120956211920916) (lf 16577781959) (lf 16577781959)) (lf 3408153))) (node (node (node (lf 1122313) (lf 3277149) (lf 1122313) (lf 1122313)) (node (lf 57728185999369) (lf 113259361976336) (lf 57728185999369) (lf 57728185999369)) (node (lf 129757137682628) (lf 1004410478975811604) (lf 129757137682628) (lf 129757137682628)) (node (lf 111225898279995991998988336) (lf 127555697705016) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 44533509398543) (lf 13087408144) (lf 44533509398543) (lf 44533509398543)) (node (lf 11216124826914795094032) (lf 92369446043676) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 9076798001593970114710) (lf 1004411580903374904) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1153056760108089528) (lf 97861903990832) (lf 1153056760108089528) (lf 1153056760108089528))) (node (node (lf 84626873552489231146975240) (lf 1008913530189774888) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 33539064487979) (lf 123156577386536) (lf 33539064487979) (lf 33539064487979)) (node (lf 1013431976714764448) (lf 846751500763267080) (lf 1013431976714764448) (lf 1013431976714764448)) (lf 2023647)) (node (node (lf 1564833) (lf 16107044899) (lf 1564833) (lf 1564833)) (node (lf 1614019) (lf 9298167925027583557696) (lf 1614019) (lf 1614019)) (node (lf 15638241449) (lf 1062930883168043028) (lf 15638241449) (lf 15638241449)) (lf 3162407)))) (node (node (node (node (lf 90119) (lf 3391803) (lf 90119) (lf 90119)) (node (lf 6509830161) (lf 756683904919994384) (lf 6509830161) (lf 6509830161)) (node (lf 15503909063) (lf 131956428636256) (lf 15503909063) (lf 15503909063)) (node (lf 1941613) (lf 118758396592166) (lf 1941613) (lf 1941613))) (node (node (lf 11476770955) (lf 3178861) (lf 11476770955) (lf 11476770955)) (node (lf 12550791339) (lf 981870486713761816) (lf 12550791339) (lf 12550791339)) (node (lf 1071978770998018190) (lf 13154902084) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 16577880243) (lf 118760544075846) (lf 16577880243) (lf 16577880243))) (node (node (lf 5570207763) (lf 117658683621400) (lf 5570207763) (lf 5570207763)) (node (lf 4094107669) (lf 7896134290838605381660) (lf 4094107669) (lf 4094107669)) (node (lf 138003542139083) (lf 1062972120894373958) (lf 138003542139083) (lf 138003542139083)) (node (lf 70926889558109) (lf 1062952873400696880) (lf 70926889558109) (lf 70926889558109))) (node (node (lf 14698111115) (lf 1080971125167358006) (lf 14698111115) (lf 14698111115)) (node (lf 4094124061) (lf 113261375242286) (lf 4094124061) (lf 4094124061)) (node (lf 1990819) (lf 101164465455116) (lf 1990819) (lf 1990819)) (lf 17248952545))) (node (node (node (lf 1089541) (lf 3260741) (lf 1089541) (lf 1089541)) (node (lf 30239724216359) (lf 6420223621556246741008) (lf 30239724216359) (lf 30239724216359)) (node (lf 127556637982856) (lf 12818907144) (lf 127556637982856) (lf 127556637982856)) (node (lf 16980484325) (lf 12616958000) (lf 16980484325) (lf 16980484325))) (node (node (lf 9731940491) (lf 3449251) (lf 9731940491) (lf 9731940491)) (node (lf 15839232140) (lf 1080959575597105176) (lf 15839232140) (lf 15839232140)) (node (lf 12470512451469747699730) (lf 14967079004) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 2023655) (lf 129756868477016) (lf 2023655) (lf 2023655))) (node (node (lf 1946361877) (lf 927831143905607708) (lf 1946361877) (lf 1946361877)) (node (lf 93696104730989123407757334) (lf 95668786282536) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1567320846287716380) (lf 1062972122102333528) (lf 1567320846287716380) (lf 1567320846287716380)) (node (lf 141304224719085) (lf 990910671452045360) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 86322065875085) (lf 12885426211) (lf 86322065875085) (lf 86322065875085)) (node (lf 1135012671898730652) (lf 123157516910646) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 1892455) (lf 990868890010124300) (lf 1892455) (lf 1892455)) (lf 3178765))) (node (node (node (lf 2617434119) (lf 3211601) (lf 2617434119) (lf 2617434119)) (node (lf 8486322021408760414342) (lf 8855220860888101011472) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 129207314800843) (lf 14966423564) (lf 129207314800843) (lf 129207314800843)) (node (lf 8855513644349823500462) (lf 118759201898546) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 11745239183) (lf 89619861536784) (lf 11745239183) (lf 11745239183)) (node (lf 8781505959233624260750) (lf 14630469656) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 47834326425623) (lf 122607894986800) (lf 47834326425623) (lf 47834326425623)) (node (lf 17248985273) (lf 6936804525309719674918) (lf 17248985273) (lf 17248985273))) (node (node (lf 5838921751) (lf 878304193193394216) (lf 5838921751) (lf 5838921751)) (node (lf 35737953558553) (lf 9297996775047603634216) (lf 35737953558553) (lf 35737953558553)) (node (lf 1827031) (lf 107761266884616) (lf 1827031) (lf 1827031)) (node (lf 1007711) (lf 1044938474622943292) (lf 1007711) (lf 1007711))) (node (node (lf 8117414157133615890572) (lf 1080977173353726030) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 106115557171361) (lf 8855446063959214129210) (lf 106115557171361) (lf 106115557171361)) (node (lf 1908841) (lf 6789149498030877360148) (lf 1908841) (lf 1908841)) (lf 3375389))) (node (node (node (lf 9740061028098481635332) (lf 3408225) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 101716168335497) (lf 9298086833846011674640) (lf 101716168335497) (lf 101716168335497)) (node (lf 1062970471896088716) (lf 1004418175557320724) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 1153054011731837160) (lf 108864268189756) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 44533509398537) (lf 1008913528579162128) (lf 44533509398537) (lf 44533509398537)) (node (lf 3959840787) (lf 9297915703657241051164) (lf 3959840787) (lf 3959840787)) (node (lf 189122443157528) (lf 1004421476508172344) (lf 189122443157528) (lf 189122443157528)) (node (lf 8389615707) (lf 846777889042399280) (lf 8389615707) (lf 8389615707))) (node (node (lf 84628054252200188107210760) (lf 11678277678) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 94905178124558541550665770) (lf 9298122875837170237480) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 876647) (lf 1062924286098276360) (lf 876647) (lf 876647)) (lf 1827007)) (node (node (lf 1826971) (lf 16912769148) (lf 1826971) (lf 1826971)) (node (lf 1613893) (lf 123159127523406) (lf 1613893) (lf 1613893)) (node (lf 1908905) (lf 8560117993903508357140) (lf 1908905) (lf 1908905)) (lf 3424553)))) (node (node (node (node (lf 1138821) (lf 3522875) (lf 1138821) (lf 1138821)) (node (lf 15100813469) (lf 9663873040) (lf 15100813469) (lf 15100813469)) (node (lf 14564253893) (lf 8855446079352376918102) (lf 14564253893) (lf 14564253893)) (node (lf 1639378441600868458) (lf 11408900138) (lf 1639378441600868458) (lf 1639378441600868458))) (node (node (lf 13624369291) (lf 3342701) (lf 13624369291) (lf 13624369291)) (node (lf 15772115115) (lf 783718697226534936) (lf 15772115115) (lf 15772115115)) (node (lf 62127843434513) (lf 14966898758) (lf 62127843434513) (lf 62127843434513)) (node (lf 9224480056519836713138) (lf 118760812511306) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 10403094675) (lf 123158389325848) (lf 10403094675) (lf 10403094675)) (node (lf 1387141674337452052) (lf 119857237147676) (lf 1387141674337452052) (lf 1387141674337452052)) (node (lf 9224371956933029675210) (lf 1004423676739420234) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 68726792364093) (lf 108857020432432) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 15944730714125) (lf 927843788759089210) (lf 15944730714125) (lf 15944730714125)) (node (lf 8389140541) (lf 123156980039726) (lf 8389140541) (lf 8389140541)) (node (lf 7852597349) (lf 118756651761676) (lf 7852597349) (lf 7852597349)) (lf 3187075))) (node (node (node (lf 1409392645) (lf 3211591) (lf 1409392645) (lf 1409392645)) (node (lf 88859811120682653817520134) (lf 7600815242275805528080) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1663051) (lf 1004403881100640264) (lf 1663051) (lf 1663051)) (node (lf 7584211023) (lf 655408) (lf 7584211023) (lf 7584211023))) (node (node (lf 9731940485) (lf 3391869) (lf 9731940485) (lf 9731940485)) (node (lf 61026049810471) (lf 1080963973643681816) (lf 61026049810471) (lf 61026049810471)) (node (lf 133605092909203) (lf 15839256684) (lf 133605092909203) (lf 133605092909203)) (node (lf 16577880247) (lf 129757942218856) (lf 16577880247) (lf 16577880247))) (node (node (lf 85771907383428) (lf 10469531676) (lf 85771907383428) (lf 85771907383428)) (node (lf 100617327796375) (lf 9297942731852075089960) (lf 100617327796375) (lf 100617327796375)) (node (lf 16980386013) (lf 6936606350433440595976) (lf 16980386013) (lf 16980386013)) (node (lf 141304224522429) (lf 1099008059235991600) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 88521223348365) (lf 963875884313002048) (lf 88521223348365) (lf 88521223348365)) (node (lf 516143) (lf 8855401025763917086774) (lf 516143) (lf 516143)) (node (lf 7986798631) (lf 97866467393556) (lf 7986798631) (lf 7986798631)) (lf 3375377))) (node (node (node (lf 11208302727) (lf 3277139) (lf 11208302727) (lf 11208302727)) (node (lf 26940786663433) (lf 8855256889685120040976) (lf 26940786663433) (lf 26940786663433)) (node (lf 13624713357) (lf 1004421473555382284) (lf 13624713357) (lf 13624713357)) (node (lf 62129722695761) (lf 103366441533496) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 11745222791) (lf 878297594512916496) (lf 11745222791) (lf 11745222791)) (node (lf 35737416622097) (lf 1008926169741606936) (lf 35737416622097) (lf 35737416622097)) (node (lf 119311441748167) (lf 122608834625584) (lf 119311441748167) (lf 119311441748167)) (node (lf 17248887001) (lf 909820588183650346) (lf 17248887001) (lf 17248887001))) (node (node (lf 14429642887) (lf 11275624488) (lf 14429642887) (lf 14429642887)) (node (lf 3825541145) (lf 8265006128515753967656) (lf 3825541145) (lf 3825541145)) (node (lf 70925010313297) (lf 127552476479496) (lf 70925010313297) (lf 70925010313297)) (node (lf 2105591) (lf 1044942872669454404) (lf 2105591) (lf 2105591))) (node (node (lf 221207) (lf 14362894422) (lf 221207) (lf 221207)) (node (lf 9445602264933595545760) (lf 117660629778496) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 1621357445551783976) (lf 828743699055116308) (lf 1621357445551783976) (lf 1621357445551783976)) (lf 3490077))) (node (node (node (lf 11342520453) (lf 3514795) (lf 11342520453) (lf 11342520453)) (node (lf 101166412513416) (lf 131951059927056) (lf 101166412513416) (lf 101166412513416)) (node (lf 61028331806791) (lf 14966636582) (lf 61028331806791) (lf 61028331806791)) (node (lf 140753663525096) (lf 120958896275516) (lf 140753663525096) (lf 140753663525096))) (node (node (lf 82209907429036952849072136) (lf 89620666875928) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 133603213598867) (lf 9297942725255005323292) (lf 133603213598867) (lf 133603213598867)) (node (lf 1843417) (lf 1004418178778546244) (lf 1843417) (lf 1843417)) (node (lf 16980599027) (lf 101160438923312) (lf 16980599027) (lf 16980599027))) (node (node (lf 3959660571) (lf 878304194132918326) (lf 3959660571) (lf 3959660571)) (node (lf 103916399648923) (lf 9298239969427482083368) (lf 103916399648923) (lf 103916399648923)) (node (lf 1892581) (lf 6936804508817045258248) (lf 1892581) (lf 1892581)) (lf 8658067553)) (node (node (lf 1564815) (lf 1080981571400237142) (lf 1564815) (lf 1564815)) (node (lf 1459221259480481796) (lf 8265123242996786741326) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 7315742795) (lf 8117414150532183326740) (lf 7315742795) (lf 7315742795)) (lf 3326251)))) (node (node (node (node (lf 1138823) (lf 3440961) (lf 1138823) (lf 1138823)) (node (lf 1008911880453062800) (lf 6198808649475800924176) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 14564253833) (lf 9298239996915272777818) (lf 14564253833) (lf 14564253833)) (node (lf 16980484331) (lf 107763548586026) (lf 16980484331) (lf 16980484331))) (node (node (lf 15944059559947) (lf 3457393) (lf 15944059559947) (lf 15944059559947)) (node (lf 15906349227) (lf 927833887449874456) (lf 15906349227) (lf 15906349227)) (node (lf 1513271052884099088) (lf 655423) (lf 1513271052884099088) (lf 1513271052884099088)) (node (lf 16980549875) (lf 14764703824) (lf 16980549875) (lf 16980549875))) (node (node (lf 14161207443) (lf 138551552344088) (lf 14161207443) (lf 14161207443)) (node (lf 1499191) (lf 8265105201110486532124) (lf 1499191) (lf 1499191)) (node (lf 9224371956382669815962) (lf 122610042732624) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 114852565098911132447113276) (lf 972888576092618800) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 51131384569877) (lf 981891933633462330) (lf 51131384569877) (lf 51131384569877)) (node (lf 106115557187741) (lf 8855446057362144362542) (lf 106115557187741) (lf 106115557187741)) (node (lf 7852564549) (lf 846753699786522636) (lf 7852564549) (lf 7852564549)) (lf 3293443))) (node (node (node (lf 10000343173) (lf 3195211) (lf 10000343173) (lf 10000343173)) (node (lf 127005338443943) (lf 8855193839290336739344) (lf 127005338443943) (lf 127005338443943)) (node (lf 12175328513094792527882) (lf 1004421473286946824) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 16175194343) (lf 15570108464) (lf 16175194343) (lf 16175194343))) (node (node (lf 1155205) (lf 3539325) (lf 1155205) (lf 1155205)) (node (lf 96218744414351) (lf 963875879145439256) (lf 96218744414351) (lf 96218744414351)) (node (lf 1089988771729391762) (lf 16375513183) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 16577896681) (lf 828753594659766310) (lf 16577896681) (lf 16577896681))) (node (node (lf 85771907383428) (lf 1008895937198424092) (lf 85771907383428) (lf 85771907383428)) (node (lf 9076653869361651925142) (lf 7896026211044618059816) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1135030266232520860) (lf 6124985639985762959368) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 139104127525053) (lf 8560172056890246201400) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 121506572181645) (lf 1080971125838446656) (lf 121506572181645) (lf 121506572181645)) (node (lf 1564847) (lf 8855301948771138011194) (lf 1564847) (lf 1564847)) (node (lf 15638257863) (lf 108861583835156) (lf 15638257863) (lf 15638257863)) (lf 3522833))) (node (node (node (lf 11208417415) (lf 3359067) (lf 11208417415) (lf 11208417415)) (node (lf 57727112241161) (lf 7896071233846752313360) (lf 57727112241161) (lf 57727112241161)) (node (lf 15906611397) (lf 14966489108) (lf 15906611397) (lf 15906611397)) (node (lf 70926084153393) (lf 12348686392) (lf 70926084153393) (lf 70926084153393))) (node (node (lf 1187857) (lf 864780748316999696) (lf 1187857) (lf 1187857)) (node (lf 62126769446953) (lf 1135039055815114776) (lf 62126769446953) (lf 62126769446953)) (node (lf 9076798002144061571270) (lf 14965932080) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 1153056760913527000) (lf 990885382684278826) (lf 1153056760913527000) (lf 1153056760913527000))) (node (node (lf 31337759285257) (lf 981877088682983464) (lf 31337759285257) (lf 31337759285257)) (node (lf 12416639145) (lf 8265069178910537269288) (lf 12416639145) (lf 12416639145)) (node (lf 106390194929471084095537184) (lf 6789149491433807593480) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (lf 2056439)) (node (node (lf 86441664369572614215221262) (lf 15033172003) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 565315) (lf 138551351017536) (lf 565315) (lf 565315)) (node (lf 15638257833) (lf 909808493555744788) (lf 15638257833) (lf 15638257833)) (lf 3440927))) (node (node (node (lf 1006739467) (lf 3228003) (lf 1006739467) (lf 1006739467)) (node (lf 1044936279962468488) (lf 8855419019271705673744) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 100949364644900102929432590) (lf 778288) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 7986896979) (lf 13153992772) (lf 7986896979) (lf 7986896979))) (node (node (lf 720655664502898824) (lf 107214061027352) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 1089973376418857106) (lf 102265050841116) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 51133398278171) (lf 909835982755938374) (lf 51133398278171) (lf 51133398278171)) (node (lf 16846315739) (lf 1044936275599491120) (lf 16846315739) (lf 16846315739))) (node (node (lf 6107389979) (lf 12215148598) (lf 6107389979) (lf 6107389979)) (node (lf 9224227824150620029098) (lf 102266258800686) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1876131) (lf 990866690986868744) (lf 1876131) (lf 1876131)) (lf 8657838145)) (node (node (lf 2214830105) (lf 1080983768276009050) (lf 2214830105) (lf 2214830105)) (node (lf 1630279) (lf 9298239990318203011150) (lf 1630279) (lf 1630279)) (node (lf 16846266603) (lf 8707908119275567382548) (lf 16846266603) (lf 16846266603)) (lf 3506479))))) (node (node (node (node (node (lf 90117) (lf 3424567) (lf 90117) (lf 90117)) (node (lf 4362346521) (lf 1135030264486920288) (lf 4362346521) (lf 4362346521)) (node (lf 14430101703) (lf 123159932829786) (lf 14430101703) (lf 14430101703)) (node (lf 16846250187) (lf 107763280150566) (lf 16846250187) (lf 16846250187))) (node (node (lf 5033517067) (lf 3228009) (lf 5033517067) (lf 5033517067)) (node (lf 58827026554891) (lf 756690501989793816) (lf 58827026554891) (lf 58827026554891)) (node (lf 1071978770998051014) (lf 14966784056) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 16443662547) (lf 129755526299716) (lf 16443662547) (lf 16443662547))) (node (node (lf 87970662154376) (lf 113262784528408) (lf 87970662154376) (lf 87970662154376)) (node (lf 4094058517) (lf 8855301932278463594524) (lf 4094058517) (lf 4094058517)) (node (lf 104576584825607806998102042) (lf 1004421477447696454) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 9298289549712696230074) (lf 972880879511109680) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 12550627475) (lf 1008906383028650038) (lf 12550627475) (lf 12550627475)) (node (lf 4362575931) (lf 8265006131814288850990) (lf 4362575931) (lf 4362575931)) (node (lf 1990891) (lf 8559955859918876213260) (lf 1990891) (lf 1990891)) (lf 2105585))) (node (node (node (lf 1335443) (lf 3178821) (lf 1335443) (lf 1335443)) (node (lf 1400995) (lf 8264843985735028801552) (lf 1400995) (lf 1400995)) (node (lf 15638143113) (lf 1004379691844468744) (lf 15638143113) (lf 15638143113)) (node (lf 16980517101) (lf 134151828045866) (lf 16980517101) (lf 16980517101))) (node (node (lf 1206980094170578948) (lf 3277173) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 15839084684) (lf 1134999473395925016) (lf 15839084684) (lf 15839084684)) (node (lf 63227757748243) (lf 14497079384) (lf 63227757748243) (lf 63227757748243)) (node (lf 7986896951) (lf 127557442535506) (lf 7986896951) (lf 7986896951))) (node (node (lf 1220629) (lf 837759151358033948) (lf 1220629) (lf 1220629)) (node (lf 93694038668630720082395158) (lf 6715398561528040243240) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 68725987057693) (lf 1004423677276291154) (lf 68725987057693) (lf 68725987057693)) (node (lf 139105067180253) (lf 127550328799280) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 85837127663781805736280076) (lf 1135009371618508858) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 12953559197) (lf 8855301946572114755638) (lf 12953559197) (lf 12953559197)) (node (lf 15906676933) (lf 8560117989505461846028) (lf 15906676933) (lf 15906676933)) (lf 3260681))) (node (node (node (lf 1105927) (lf 3408207) (lf 1105927) (lf 1105927)) (node (lf 6715398561535624495238) (lf 95667175669776) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 15772377291) (lf 1062972116733624328) (lf 15772377291) (lf 15772377291)) (node (lf 16040911055) (lf 107764085456946) (lf 16040911055) (lf 16040911055))) (node (node (lf 5301985295) (lf 92369916026920) (lf 5301985295) (lf 5301985295)) (node (lf 1071961176664260774) (lf 1080977167783411736) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 65426915254343) (lf 122606687223846) (lf 65426915254343) (lf 65426915254343)) (node (lf 16577667257) (lf 1062940778772693030) (lf 16577667257) (lf 16577667257))) (node (node (lf 3691192343) (lf 783718705078321192) (lf 3691192343) (lf 3691192343)) (node (lf 3825655849) (lf 8043618178033072422952) (lf 3825655849) (lf 3825655849)) (node (lf 778319) (lf 97865662087176) (lf 778319) (lf 778319)) (node (lf 1056887) (lf 1098979471933440056) (lf 1056887) (lf 1056887))) (node (node (lf 8117414157133615939732) (lf 1008919577168183374) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 96718788228421268288241696) (lf 131953878499386) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 16577781927) (lf 127553281785876) (lf 16577781927) (lf 16577781927)) (lf 3424537))) (node (node (node (lf 13745036271623) (lf 3342685) (lf 13745036271623) (lf 13745036271623)) (node (lf 10920724719606218145800) (lf 7896134284241535614992) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 120959836651660) (lf 1004411578487455764) (lf 120959836651660) (lf 120959836651660)) (node (lf 111225898279995991730552880) (lf 129754720993336) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 26939175837705) (lf 963877532305375248) (lf 26939175837705) (lf 26939175837705)) (node (lf 11216124835161333628944) (lf 7895963154052764991516) (lf 11216124835161333628944) (lf 11216124835161333628944)) (node (lf 1777753) (lf 122607895183416) (lf 1777753) (lf 1777753)) (node (lf 1153055660596461752) (lf 972875381952888880) (lf 1153055660596461752) (lf 1153055660596461752))) (node (node (lf 84628054144109948558278664) (lf 1080956280485314600) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 32439015923739) (lf 131952670539816) (lf 32439015923739) (lf 32439015923739)) (node (lf 1153045214564941984) (lf 74772159791112) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 2023615)) (node (node (lf 1826977) (lf 16107462768) (lf 1826977) (lf 1826977)) (node (lf 1630403) (lf 9298239982621621616704) (lf 1630403) (lf 1630403)) (node (lf 1974505) (lf 6936804515414115024916) (lf 1974505) (lf 1974505)) (lf 3227943)))) (node (node (node (node (lf 155659) (lf 3440955) (lf 155659) (lf 155659)) (node (lf 6510092321) (lf 783705503086870544) (lf 6510092321) (lf 6510092321)) (node (lf 14430036103) (lf 138553498501216) (lf 14430036103) (lf 14430036103)) (node (lf 68727060930667) (lf 120957419880486) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 13624254603) (lf 3195245) (lf 13624254603) (lf 13624254603)) (node (lf 11745452171) (lf 1008892084880637976) (lf 11745452171) (lf 11745452171)) (node (lf 8781650092016033906830) (lf 13154115652) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16846315731) (lf 127556637229126) (lf 16846315731) (lf 16846315731))) (node (node (lf 5570256915) (lf 117660831105048) (lf 5570256915) (lf 5570256915)) (node (lf 7852236857) (lf 8265069172313467502620) (lf 7852236857) (lf 7852236857)) (node (lf 138003542139035) (lf 122609103142986) (lf 138003542139035) (lf 138003542139035)) (node (lf 68727329366109) (lf 1098981670956531760) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 14698373275) (lf 1135007172595253302) (lf 14698373275) (lf 14698373275)) (node (lf 8389107771) (lf 8265069182209072152622) (lf 8389107771) (lf 8389107771)) (node (lf 8929278100447367282850) (lf 103363488743436) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 17248952513))) (node (node (node (lf 872488965) (lf 3293509) (lf 872488965) (lf 872488965)) (node (lf 56628003282983) (lf 6715371526736136437776) (lf 56628003282983) (lf 56628003282983)) (node (lf 1044953874094915720) (lf 9127583752) (lf 1044953874094915720) (lf 1044953874094915720)) (node (lf 1941733) (lf 13153894448) (lf 1941733) (lf 1941733))) (node (node (lf 9731940491) (lf 3187075) (lf 9731940491) (lf 9731940491)) (node (lf 1433647) (lf 12214255640) (lf 1433647) (lf 1433647)) (node (lf 12470512453668770955282) (lf 15570821224) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 2023639) (lf 134154915053656) (lf 2023639) (lf 2023639))) (node (node (lf 1677893637) (lf 927848736091652124) (lf 1677893637) (lf 1677893637)) (node (lf 101717107957927) (lf 7895990182247599030312) (lf 101717107957927) (lf 101717107957927)) (node (lf 15101305051) (lf 1062972122370768988) (lf 15101305051) (lf 15101305051)) (node (lf 141304224719037) (lf 1044953867785797680) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 103914386186389) (lf 12886237248) (lf 103914386186389) (lf 103914386186389)) (node (lf 532543) (lf 131953610063926) (lf 532543) (lf 532543)) (node (lf 7047274567) (lf 91269397528596) (lf 7047274567) (lf 7047274567)) (lf 3195149))) (node (node (node (lf 4765048839) (lf 3244369) (lf 4765048839) (lf 4765048839)) (node (lf 8486322024707295297670) (lf 9297942718657935556624) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 8634058124478159274122) (lf 1004413776973873164) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1974385) (lf 120958225186866) (lf 1974385) (lf 1974385))) (node (node (lf 13892722831) (lf 107212047581200) (lf 13892722831) (lf 13892722831)) (node (lf 35737416622121) (lf 15033171992) (lf 35737416622121) (lf 35737416622121)) (node (lf 65426780905495) (lf 103360468844592) (lf 65426780905495) (lf 65426780905495)) (node (lf 16443580633) (lf 801734195516145706) (lf 16443580633) (lf 16443580633))) (node (node (lf 12282159251) (lf 864783498371137576) (lf 12282159251) (lf 12282159251)) (node (lf 31339772715033) (lf 7600923341861002149928) (lf 31339772715033) (lf 31339772715033)) (node (lf 1827023) (lf 9127460872) (lf 1827023) (lf 1827023)) (node (lf 974959) (lf 1062952873400860732) (lf 974959) (lf 974959))) (node (node (lf 270363) (lf 1135020366734786638) (lf 270363) (lf 270363)) (node (lf 141300197728441) (lf 9298239979323086733370) (lf 141300197728441) (lf 141300197728441)) (node (lf 1621357445551800420) (lf 6936723450620822208532) (lf 1621357445551800420) (lf 1621357445551800420)) (lf 3391773))) (node (node (node (lf 9731907719) (lf 3440993) (lf 9731907719) (lf 9731907719)) (node (lf 128105521160359) (lf 117657408552976) (lf 128105521160359) (lf 128105521160359)) (node (lf 129757137633420) (lf 1062972117538930708) (lf 129757137633420) (lf 129757137633420)) (node (lf 132507124990184) (lf 111063291478076) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 44533509529617) (lf 1080953530431176720) (lf 44533509529617) (lf 44533509529617)) (node (lf 102816619585683) (lf 7084333436405832597532) (lf 102816619585683) (lf 102816619585683)) (node (lf 15101272279) (lf 1004411581708681284) (lf 15101272279) (lf 15101272279)) (node (lf 8389615675) (lf 882806686598234160) (lf 8389615675) (lf 8389615675))) (node (node (lf 84628054252200188107194376) (lf 13087653934) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 94905178124558541550665754) (lf 8265123222106065813544) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 942183) (lf 1098953083654111240) (lf 942183) (lf 942183)) (lf 9445859000902036996286)) (node (node (lf 1237135) (lf 16913031292) (lf 1237135) (lf 1237135)) (node (lf 178127595151426) (lf 131955220676686) (lf 178127595151426) (lf 178127595151426)) (node (lf 1925227) (lf 7453331363877431509012) (lf 1925227) (lf 1925227)) (lf 3162411)))) (node (node (node (node (lf 1204357) (lf 3350935) (lf 1204357) (lf 1204357)) (node (lf 12953329809) (lf 1008885487810838544) (lf 12953329809) (lf 12953329809)) (node (lf 15637995717) (lf 9298167937122211463254) (lf 15637995717) (lf 15637995717)) (node (lf 1639378441399517284) (lf 97867943788586) (lf 1639378441399517284) (lf 1639378441399517284))) (node (node (lf 13624500363) (lf 3285391) (lf 13624500363) (lf 13624500363)) (node (lf 102816082649227) (lf 819747494782369816) (lf 102816082649227) (lf 102816082649227)) (node (lf 62128917192721) (lf 13557555274) (lf 62128917192721) (lf 62128917192721)) (node (lf 2007157) (lf 127556905664586) (lf 2007157) (lf 2007157))) (node (node (lf 12013707411) (lf 131952334995480) (lf 12013707411) (lf 12013707411)) (node (lf 1387172460931514418) (lf 123155772080156) (lf 1387172460931514418) (lf 1387172460931514418)) (node (lf 8191345281055680184474) (lf 1062972121162809418) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 114852675792889672658419772) (lf 945864778902454320) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 51129237069837) (lf 927848738104918074) (lf 51129237069837) (lf 51129237069837)) (node (lf 68723839311901) (lf 131953073193006) (lf 68723839311901) (lf 68723839311901)) (node (lf 7047258181) (lf 127552744914956) (lf 7047258181) (lf 7047258181)) (lf 3219847))) (node (node (node (lf 4630618117) (lf 3260743) (lf 4630618117) (lf 4630618117)) (node (lf 88859811120685952352403462) (lf 92368640737296) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 58829979639883) (lf 1004413776705437704) (lf 58829979639883) (lf 58829979639883)) (node (lf 7584210991) (lf 14093533232) (lf 7584210991) (lf 7584210991))) (node (node (lf 10537279629) (lf 3416479) (lf 10537279629) (lf 10537279629)) (node (lf 91277957943850287122169870) (lf 12482723864) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 133605361344659) (lf 15838576735) (lf 133605361344659) (lf 133605361344659)) (node (lf 16577781975) (lf 134155988795496) (lf 16577781975) (lf 16577781975))) (node (node (lf 85771907383428) (lf 13087506460) (lf 85771907383428) (lf 85771907383428)) (node (lf 135801968418983) (lf 7084369471799921393704) (lf 135801968418983) (lf 135801968418983)) (node (lf 15101304989) (lf 7969624018563054534664) (lf 15101304989) (lf 15101304989)) (node (lf 139104664527069) (lf 6936804531906789441586) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 103914654638229) (lf 981890282822516800) (lf 103914654638229) (lf 103914654638229)) (node (lf 1581247) (lf 8855446061760190873654) (lf 1581247) (lf 1581247)) (node (lf 6912794663) (lf 101165002326036) (lf 6912794663) (lf 6912794663)) (lf 3408145))) (node (node (node (lf 13355786375) (lf 3359063) (lf 13355786375) (lf 13355786375)) (node (lf 57727649128487) (lf 7084387473004291375120) (lf 57727649128487) (lf 57727649128487)) (node (lf 15906611403) (lf 1062972117002059788) (lf 15906611403) (lf 15906611403)) (node (lf 62129722695729) (lf 107764488110136) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 13892706439) (lf 819744752043212816) (lf 13892706439) (lf 13892706439)) (node (lf 62126769446959) (lf 1135026961187029016) (lf 62126769446959) (lf 62126769446959)) (node (lf 119311441748119) (lf 111063492804656) (lf 119311441748119) (lf 119311441748119)) (node (lf 17248886969) (lf 93463857463338) (lf 17248886969) (lf 17248886969))) (node (node (lf 14429905047) (lf 11274838056) (lf 14429905047) (lf 14429905047)) (node (lf 35737953443865) (lf 8855301938875533361192) (lf 35737953443865) (lf 35737953443865)) (node (lf 53332555735073) (lf 129751499767816) (lf 53332555735073) (lf 53332555735073)) (node (lf 2105583) (lf 1062957271447371844) (lf 2105583) (lf 2105583))) (node (node (lf 221199) (lf 14630469667) (lf 221199) (lf 221199)) (node (lf 1153027620231151776) (lf 119859653066816) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 16175145191) (lf 846758097833033748) (lf 16175145191) (lf 16175145191)) (lf 3522845))) (node (node (node (lf 11342585993) (lf 3539297) (lf 11342585993) (lf 11342585993)) (node (lf 127555698237606) (lf 138548129792016) (lf 127555698237606) (lf 127555698237606)) (node (lf 44535523106831) (lf 12819185706) (lf 44535523106831) (lf 44535523106831)) (node (lf 1990771) (lf 127555966140476) (lf 1990771) (lf 1990771))) (node (node (lf 82209907429036952849055752) (lf 107212852920344) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 837769598262853778) (lf 100066027552796) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 1794139) (lf 1004421477313478724) (lf 1794139) (lf 1794139)) (node (lf 16980599019) (lf 945857082320945200) (lf 16980599019) (lf 16980599019))) (node (node (lf 6107144219) (lf 864791194952532022) (lf 6107144219) (lf 6107144219)) (node (lf 138001394393267) (lf 7084369475098456277038) (lf 138001394393267) (lf 138001394393267)) (node (lf 1925349) (lf 828737103596027912) (lf 1925349) (lf 1925349)) (lf 8658067521)) (node (node (lf 1826959) (lf 1135024764781297750) (lf 1826959) (lf 1826959)) (node (lf 1459221259480481796) (lf 8855419053356566134862) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 7315742763) (lf 990873288056635412) (lf 7315742763) (lf 7315742763)) (lf 3359023)))) (node (node (node (node (lf 1204359) (lf 3473729) (lf 1204359) (lf 1204359)) (node (lf 1335331) (lf 6862891436130552741904) (lf 1335331) (lf 1335331)) (node (lf 15637995657) (lf 9298240000213807661152) (lf 15637995657) (lf 15637995657)) (node (lf 16980484331) (lf 11409162282) (lf 16980484331) (lf 16980484331))) (node (node (lf 15944059559941) (lf 3482023) (lf 15944059559941) (lf 15944059559941)) (node (lf 15906201741) (lf 11274616856) (lf 15906201741) (lf 15906201741)) (node (lf 1513271053890756624) (lf 1564752) (lf 1513271053890756624) (lf 1513271053890756624)) (node (lf 16980549861) (lf 15570108496) (lf 16980549861) (lf 16980549861))) (node (node (lf 12013756563) (lf 756694358065217564) (lf 12013756563) (lf 12013756563)) (node (lf 30239992635415) (lf 8855401011470265925660) (lf 30239992635415) (lf 30239992635415)) (node (lf 1810525) (lf 122610311200848) (lf 1810525) (lf 1810525)) (node (lf 114852675792886373586534460) (lf 990902974870536240) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 51131384569869) (lf 1008908582051905594) (lf 51131384569869) (lf 51131384569869)) (node (lf 139101174472891) (lf 9298239972726016966702) (lf 139101174472891) (lf 139101174472891)) (node (lf 15906709733) (lf 882782497342357516) (lf 15906709733) (lf 15906709733)) (lf 3318163))) (node (node (node (lf 13221568645) (lf 3244363) (lf 13221568645) (lf 13221568645)) (node (lf 100616656707719) (lf 9297915697060171284496) (lf 100616656707719) (lf 100616656707719)) (node (lf 12175328519691862294538) (lf 990866691188293640) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 16175194319) (lf 15838576688) (lf 16175194319) (lf 16175194319))) (node (node (lf 1286285) (lf 3359103) (lf 1286285) (lf 1286285)) (node (lf 131403384971431) (lf 1008911876090232856) (lf 131403384971431) (lf 131403384971431)) (node (lf 1089990970752647314) (lf 16376389748) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 16577896665) (lf 846767993437683750) (lf 16577896665) (lf 16577896665))) (node (node (lf 10470203524) (lf 1008913529384468508) (lf 10470203524) (lf 10470203524)) (node (lf 9076653869361651826838) (lf 8264961092519480180776) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1826911) (lf 666607514862911496) (lf 1826911) (lf 1826911)) (node (lf 9445872513900345131228) (lf 8560199078488010473528) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 121508719730837) (lf 1135012670153392192) (lf 121508719730837) (lf 121508719730837)) (node (lf 1581121) (lf 9298023806540972556346) (lf 1581121) (lf 1581121)) (node (lf 15638257831) (lf 111060607123476) (lf 15638257831) (lf 15638257831)) (lf 3277077))) (node (node (node (lf 13355901063) (lf 3391835) (lf 13355901063) (lf 13355901063)) (node (lf 31339370061833) (lf 8265006115321614434320) (lf 31339370061833) (lf 31339370061833)) (node (lf 14832672909) (lf 1004393986301149204) (lf 14832672909) (lf 14832672909)) (node (lf 62129454063665) (lf 115461069619256) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 26939175854093) (lf 878307490117713936) (lf 26939175854093) (lf 26939175854093)) (node (lf 62125695639569) (lf 6420223628153316507676) (lf 62125695639569) (lf 62125695639569)) (node (lf 8191327264458147414166) (lf 120952655151152) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 1153056760913526968) (lf 6936777505910978658346) (lf 1153056760913526968) (lf 1153056760913526968))) (node (node (lf 48929945329673) (lf 1008898681950502947) (lf 48929945329673) (lf 48929945329673)) (node (lf 12953526441) (lf 8855364989270316662824) (lf 12953526441) (lf 12953526441)) (node (lf 106390194929471084095471648) (lf 765686706665242632) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (lf 2056431)) (node (node (lf 1319067) (lf 15033720928) (lf 1319067) (lf 1319067)) (node (lf 581699) (lf 8855401031261475225664) (lf 581699) (lf 581699)) (node (lf 16175145189) (lf 81369229557780) (lf 16175145189) (lf 16175145189)) (lf 3473695))) (node (node (node (lf 1812045835) (lf 3309923) (lf 1812045835) (lf 1812045835)) (node (lf 127555698237576) (lf 9298140877041540218896) (lf 127555698237576) (lf 127555698237576)) (node (lf 100949364644899552838074382) (lf 1826864) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 7986896947) (lf 115461874925636) (lf 7986896947) (lf 7986896947))) (node (node (lf 720655664502898824) (lf 100066497314840) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 8929061901273685835922) (lf 8855274910680699322396) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 67626206978123) (lf 1004413780866187334) (lf 67626206978123) (lf 67626206978123)) (node (lf 16846315707) (lf 1062950674377408560) (lf 16846315707) (lf 16846315707))) (node (node (lf 10537361555) (lf 13087719478) (lf 10537361555) (lf 10537361555)) (node (lf 9224227824150620029082) (lf 8855274920576303972398) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1925351) (lf 81373255860236) (lf 1925351) (lf 1925351)) (lf 2105597)) (node (node (lf 2214830097) (lf 1135026963804553306) (lf 2214830097) (lf 2214830097)) (node (lf 47834057990151) (lf 119861129461846) (lf 47834057990151) (lf 47834057990151)) (node (lf 15906726091) (lf 93469628776486) (lf 15906726091) (lf 15906726091)) (lf 3522863))))) (node (node (node (node (node (lf 286725) (lf 3506487) (lf 286725) (lf 286725)) (node (lf 6509830169) (lf 1135039058432458864) (lf 6509830169) (lf 6509830169)) (node (lf 15503843527) (lf 131956025983066) (lf 15503843527) (lf 15503843527)) (node (lf 16846250155) (lf 111061815083046) (lf 16846250155) (lf 16846250155))) (node (node (lf 9597722763) (lf 3309929) (lf 9597722763) (lf 9597722763)) (node (lf 10994736874783047434250) (lf 864776894657298456) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 999912930287337614) (lf 12819333180) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 16443662515) (lf 134153572876356) (lf 16443662515) (lf 16443662515))) (node (node (lf 1204243) (lf 1335320) (lf 1204243) (lf 1204243)) (node (lf 7852236851) (lf 9298023790048298139676) (lf 7852236851) (lf 7852236851)) (node (lf 121510733439179) (lf 990900776048754758) (lf 121510733439179) (lf 121510733439179)) (node (lf 2072701) (lf 990895278289027120) (lf 2072701) (lf 2072701))) (node (node (lf 14698111123) (lf 1008913531129298998) (lf 14698111123) (lf 14698111123)) (node (lf 35738222026781) (lf 8855301942174068244526) (lf 35738222026781) (lf 35738222026781)) (node (lf 1925315) (lf 91268860657676) (lf 1925315) (lf 1925315)) (lf 2105569))) (node (node (node (lf 1597587) (lf 3195205) (lf 1597587) (lf 1597587)) (node (lf 1466531) (lf 8855139796094808195088) (lf 1466531) (lf 1466531)) (node (lf 127557845958852) (lf 666607518017028104) (lf 127557845958852) (lf 127557845958852)) (node (lf 1974509) (lf 11945787440) (lf 1974509) (lf 1974509))) (node (node (lf 1206980094371930116) (lf 3309941) (lf 1206980094371930116) (lf 1206980094371930116)) (node (lf 129754989936780) (lf 864786790262095896) (lf 129754989936780) (lf 129754989936780)) (node (lf 63228026183699) (lf 14967046232) (lf 63228026183699) (lf 63228026183699)) (node (lf 7986667575) (lf 120960775323736) (lf 7986667575) (lf 7986667575))) (node (node (lf 1677893651) (lf 878304192388087836) (lf 1677893651) (lf 1677893651)) (node (lf 93696104730989123407855654) (lf 6862972514117985091624) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1567320846489067610) (lf 1062972121699680338) (lf 1567320846489067610) (lf 1567320846489067610)) (node (lf 139105067180221) (lf 134148203872304) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 85837127663780156267462668) (lf 1135014320964337722) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 16980123837) (lf 8855364996966898057270) (lf 16980123837) (lf 16980123837)) (node (lf 16443547845) (lf 846753701128798220) (lf 16443547845) (lf 16443547845)) (lf 3293449))) (node (node (node (lf 2617319431) (lf 3490127) (lf 2617319431) (lf 2617319431)) (node (lf 8486322024707362447522) (lf 7895990169053459496976) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 14698504331) (lf 12818939916) (lf 14698504331) (lf 14698504331)) (node (lf 16040911023) (lf 108863597101106) (lf 16040911023) (lf 16040911023))) (node (node (lf 9731956875) (lf 113260637044803) (lf 9731956875) (lf 9731956875)) (node (lf 1071961176664260750) (lf 1135020364117164056) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 48934106488855) (lf 1004423674323501094) (lf 48934106488855) (lf 48934106488855)) (node (lf 17248985321) (lf 1098969576328527910) (lf 17248985321) (lf 17248985321))) (node (node (lf 5838675991) (lf 819747502097350696) (lf 5838675991) (lf 5838675991)) (node (lf 3825655833) (lf 8264979106917989695528) (lf 3825655833) (lf 3825655833)) (node (lf 1843423) (lf 101164197019656) (lf 1843423) (lf 1843423)) (node (lf 1056831) (lf 8707908139066776682552) (lf 1056831) (lf 1056831))) (node (node (lf 8117414157133615939724) (lf 1008919579315667022) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 96718788228421268288176160) (lf 138550948364346) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 15503777959) (lf 134150351650836) (lf 15503777959) (lf 15503777959)) (lf 3473689))) (node (node (node (lf 22541666230281) (lf 3318163) (lf 22541666230281) (lf 22541666230281)) (node (lf 10920940896786848227366) (lf 8043708236831480463376) (lf 10920940896786848227366) (lf 10920940896786848227366)) (node (lf 129755929673868) (lf 1004413777510744084) (lf 129755929673868) (lf 129755929673868)) (node (lf 132507192107241) (lf 134152767569976) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 44531361882121) (lf 981874338628845584) (lf 44531361882121) (lf 44531361882121)) (node (lf 1466419) (lf 8264898035527627112476) (lf 1466419) (lf 1466419)) (node (lf 53332287348761) (lf 1004418177973239864) (lf 53332287348761) (lf 53332287348761)) (node (lf 2056315) (lf 990889780730806320) (lf 2056315) (lf 2056315))) (node (node (lf 84628054252200188107210772) (lf 1134999476013858856) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 67623924949035) (lf 138549740404776) (lf 67623924949035) (lf 67623924949035)) (node (lf 1153045214564909216) (lf 972852292208689160) (lf 1153045214564909216) (lf 1153045214564909216)) (lf 1958111)) (node (node (lf 1269911) (lf 16107044931) (lf 1269911) (lf 1269911)) (node (lf 1663171) (lf 117661569302606) (lf 1663171) (lf 1663171)) (node (lf 16175145129) (lf 828743700665794580) (lf 16175145129) (lf 16175145129)) (lf 3309863)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3473723) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 10805813393) (lf 864770297587499024) (lf 10805813393) (lf 10805813393)) (node (lf 127008023109831) (lf 138554572243056) (lf 127008023109831) (lf 127008023109831)) (node (lf 68727060930661) (lf 127554489745446) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 11476787339) (lf 3244397) (lf 11476787339) (lf 11476787339)) (node (lf 15772016811) (lf 1080949679992307736) (lf 15772016811) (lf 15772016811)) (node (lf 62128917192783) (lf 14966882372) (lf 62128917192783) (lf 62128917192783)) (node (lf 16846315699) (lf 129755660517446) (lf 16846315699) (lf 16846315699))) (node (node (lf 5570453523) (lf 119857706909720) (lf 5570453523) (lf 5570453523)) (node (lf 7852204053) (lf 8855364982673246896156) (lf 7852204053) (lf 7852204053)) (node (lf 138003407855819) (lf 1004418179181199434) (lf 138003407855819) (lf 138003407855819)) (node (lf 68727329366077) (lf 107757508788272) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 8043618171440365453450) (lf 1135014320695902262) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 68723570860061) (lf 117659421818926) (lf 68723570860061) (lf 68723570860061)) (node (lf 1876069) (lf 107761535320076) (lf 1876069) (lf 1876069)) (lf 17248821441))) (node (node (node (lf 1409359877) (lf 3342661) (lf 1409359877) (lf 1409359877)) (node (lf 30239321546759) (lf 6862945479326081286160) (lf 30239321546759) (lf 30239321546759)) (node (lf 127557845958792) (lf 14966390792) (lf 127557845958792) (lf 127557845958792)) (node (lf 2072813) (lf 13288128560) (lf 2072813) (lf 2072813))) (node (node (lf 10537246859) (lf 3219847) (lf 10537246859) (lf 10537246859)) (node (lf 26941189349415) (lf 981884780365135896) (lf 26941189349415) (lf 26941189349415)) (node (lf 133605361377491) (lf 15570108511) (lf 133605361377491) (lf 133605361377491)) (node (lf 2023607) (lf 127558113624156) (lf 2023607) (lf 2023607))) (node (node (lf 1946329093) (lf 10469269532) (lf 1946329093) (lf 1946329093)) (node (lf 101717107859607) (lf 8264925063722461151272) (lf 101717107859607) (lf 101717107859607)) (node (lf 16980353243) (lf 76974940848136) (lf 16980353243) (lf 16980353243)) (node (lf 141304224653533) (lf 1098997064119550000) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 121506572230805) (lf 12885450816) (lf 121506572230805) (lf 121506572230805)) (node (lf 516155) (lf 138550679928886) (lf 516155) (lf 516155)) (node (lf 7047274535) (lf 93468420816916) (lf 7047274535) (lf 7047274535)) (lf 3293453))) (node (node (node (lf 9597689991) (lf 3293521) (lf 9597689991) (lf 9597689991)) (node (lf 1384489) (lf 7084369458605781860368) (lf 1384489) (lf 1384489)) (node (lf 14832722117) (lf 122604942393356) (lf 14832722117) (lf 14832722117)) (node (lf 62129856913489) (lf 127555295051826) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 11745222795) (lf 734172510832263184) (lf 11745222795) (lf 11745222795)) (node (lf 26941189333009) (lf 16107044888) (lf 26941189333009) (lf 26941189333009)) (node (lf 103366625961301253300994070) (lf 122608700391472) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 16443580601) (lf 828755793683021866) (lf 16443580601) (lf 16443580601))) (node (node (lf 14429642899) (lf 927833893154439208) (lf 14429642899) (lf 14429642899)) (node (lf 4362543145) (lf 105564391079976) (lf 4362543145) (lf 4362543145)) (node (lf 1843297) (lf 118756383326216) (lf 1843297) (lf 1843297)) (node (lf 115457138689183988937637950) (lf 8560280145480326545468) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 270359) (lf 1135020368882270286) (lf 270359) (lf 270359)) (node (lf 869299194305118368) (lf 113262583201856) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 13282160193960349040680) (lf 6936741465019331723284) (lf 13282160193960349040680) (lf 13282160193960349040680)) (lf 3440925))) (node (node (node (lf 11342520455) (lf 3473761) (lf 11342520455) (lf 11342520455)) (node (lf 128104447402121) (lf 119856431841296) (lf 128104447402121) (lf 128104447402121)) (node (lf 1695823) (lf 1099000914557960212) (lf 1695823) (lf 1695823)) (node (lf 140753663541484) (lf 12617121852) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 82208726765350394861289480) (lf 1080971122617221136) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 133603213631667) (lf 95667980976156) (lf 133603213631667) (lf 133603213631667)) (node (lf 15101272279) (lf 1004413780731969604) (lf 15101272279) (lf 15101272279)) (node (lf 8255332443) (lf 891813885987192880) (lf 8255332443) (lf 8255332443))) (node (node (lf 1269787) (lf 1008913530592428078) (lf 1269787) (lf 1269787)) (node (lf 94905178124558541550600218) (lf 8855446054063609479208) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 942187) (lf 6936777487219280986120) (lf 942187) (lf 942187)) (lf 2105473)) (node (node (lf 1564823) (lf 1008923977362178134) (lf 1564823) (lf 1564823)) (node (lf 178125514752004) (lf 138552290541646) (lf 178125514752004) (lf 178125514752004)) (node (lf 7449976939) (lf 846758099175309332) (lf 7449976939) (lf 7449976939)) (lf 3244331)))) (node (node (node (node (lf 1335429) (lf 3375425) (lf 1335429) (lf 1335429)) (node (lf 15100813457) (lf 1080943082922508304) (lf 15100813457) (lf 15100813457)) (node (lf 13356277897) (lf 9298239994716249522262) (lf 13356277897) (lf 13356277897)) (node (lf 1639378441600868452) (lf 101166478721066) (lf 1639378441600868452) (lf 1639378441600868452))) (node (node (lf 7453250302387237781643) (lf 3375473) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 8633913991695749628042) (lf 837761893560287256) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 1513271053890756686) (lf 13556768842) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 8389566579) (lf 14093533264) (lf 8389566579) (lf 8389566579))) (node (node (lf 14161191059) (lf 131954482479128) (lf 14161191059) (lf 14161191059)) (node (lf 11363716799950966112276) (lf 131951865233436) (lf 11363716799950966112276) (lf 11363716799950966112276)) (node (lf 9224371956933029675162) (lf 1099000918181838922) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 114852675792889672658288700) (lf 972886377069330480) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 33537050976269) (lf 12483584058) (lf 33537050976269) (lf 33537050976269)) (node (lf 8389107741) (lf 138550143057966) (lf 8389107741) (lf 8389107741)) (node (lf 7852630117) (lf 129751768203276) (lf 7852630117) (lf 7852630117)) (lf 3227907))) (node (node (node (lf 4630683653) (lf 3293511) (lf 4630683653) (lf 4630683653)) (node (lf 100617059377319) (lf 7895963147455695224848) (lf 100617059377319) (lf 100617059377319)) (node (lf 50033081278475) (lf 122604673957896) (lf 50033081278475) (lf 50033081278475)) (node (lf 7449731119) (lf 14496235568) (lf 7449731119) (lf 7449731119))) (node (node (lf 10537279629) (lf 3441021) (lf 10537279629) (lf 10537279629)) (node (lf 91277957943850287122137102) (lf 927847081589604376) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 1089990970954113218) (lf 15839518828) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 16577781943) (lf 134156257230956) (lf 16577781943) (lf 16577781943))) (node (node (lf 10470203538) (lf 981874339434151964) (lf 10470203538) (lf 10470203538)) (node (lf 7010591510958326464662) (lf 7600878305864728363048) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 139103322218653) (lf 8117197971152999383048) (lf 139103322218653) (lf 139103322218653)) (node (lf 139104664527037) (lf 8117396152626348228658) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 121506840682645) (lf 1008911880586788928) (lf 121506840682645) (lf 121506840682645)) (node (lf 1564859) (lf 9298167919530025418806) (lf 1564859) (lf 1564859)) (node (lf 16040927463) (lf 103364025614356) (lf 16040927463) (lf 16040927463)) (lf 3457297))) (node (node (node (lf 11208351879) (lf 3211609) (lf 11208351879) (lf 11208351879)) (node (lf 31338833174537) (lf 102264245534736) (lf 31338833174537) (lf 31338833174537)) (node (lf 14832722061) (lf 12819005460) (lf 14832722061) (lf 14832722061)) (node (lf 70926084186161) (lf 108863999754296) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 13892968591) (lf 878301992559493136) (lf 13892968591) (lf 13892968591)) (node (lf 62125695688721) (lf 1080987063388209176) (lf 62125695688721) (lf 62125695688721)) (node (lf 135804116164807) (lf 122609103093808) (lf 135804116164807) (lf 135804116164807)) (node (lf 17248755897) (lf 945849385739485226) (lf 17248755897) (lf 17248755897))) (node (node (lf 963870385950048390) (lf 13087604776) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 106115288719529) (lf 9298023796645367906344) (lf 106115288719529) (lf 106115288719529)) (node (lf 70925010280529) (lf 134149546344456) (lf 70925010280529) (lf 70925010280529)) (node (lf 2105567) (lf 8707908145663846449220) (lf 2105567) (lf 2105567))) (node (node (lf 778267) (lf 14631067738) (lf 778267) (lf 778267)) (node (lf 1153027620231119008) (lf 123158187999296) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 1908967) (lf 882786895388868628) (lf 1908967) (lf 1908967)) (lf 3359007))) (node (node (node (lf 756683911430455428) (lf 3162467) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 127554691580040) (lf 8855401004873196158992) (lf 127554691580040) (lf 127554691580040)) (node (lf 100948774286038799349235726) (lf 14966669354) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 7852679251) (lf 134153036005436) (lf 7852679251) (lf 7852679251))) (node (node (lf 79724190736521) (lf 92369915805720) (lf 79724190736521) (lf 79724190736521)) (node (lf 1089973376620322978) (lf 8264961085922410414108) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 51133398278219) (lf 1004423676336767044) (lf 51133398278219) (lf 51133398278219)) (node (lf 16980599003) (lf 972878680487821360) (lf 16980599003) (lf 16980599003))) (node (node (lf 3959644179) (lf 927841589735833654) (lf 3959644179) (lf 3959644179)) (node (lf 102816351084699) (lf 100067235512366) (lf 102816351084699) (lf 102816351084699)) (node (lf 1990885) (lf 846751502105542664) (lf 1990885) (lf 1990885)) (lf 8657969249)) (node (node (lf 8191210140627507527822) (lf 1008926174237950042) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 1876165) (lf 8855446074954330406990) (lf 1876165) (lf 1876165)) (node (lf 7181262891) (lf 1044916484390387732) (lf 7181262891) (lf 7181262891)) (lf 3440943)))) (node (node (node (node (lf 1335431) (lf 3506497) (lf 1335431) (lf 1335431)) (node (lf 319523) (lf 7084252365015470014480) (lf 319523) (lf 319523)) (node (lf 15638143173) (lf 1826879) (lf 15638143173) (lf 15638143173)) (node (lf 1941739) (lf 118758665027626) (lf 1941739) (lf 1941739))) (node (node (lf 9887580933094851559428) (lf 3506545) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 15906349197) (lf 963862685005709336) (lf 15906349197) (lf 15906349197)) (node (lf 1728595) (lf 778320) (lf 1728595) (lf 1728595)) (node (lf 138554908754148) (lf 15838576720) (lf 138554908754148) (lf 138554908754148))) (node (node (lf 14161240211) (lf 878294296783290396) (lf 14161240211) (lf 14161240211)) (node (lf 65424633258023) (lf 8855419025868775440412) (lf 65424633258023) (lf 65424633258023)) (node (lf 68725987057755) (lf 129757338239056) (lf 68725987057755) (lf 68725987057755)) (node (lf 139105067245805) (lf 115454224498736) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 85835946946058649289785356) (lf 1008913531397734458) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 12685107357) (lf 102266795671606) (lf 12685107357) (lf 12685107357)) (node (lf 16443580645) (lf 972854491231944716) (lf 16443580645) (lf 16443580645)) (lf 3326211))) (node (node (node (lf 10000375941) (lf 3293515) (lf 10000375941) (lf 10000375941)) (node (lf 127005875314855) (lf 6715398548333900709904) (lf 127005875314855) (lf 127005875314855)) (node (lf 14698537163) (lf 1004423672310235144) (lf 14698537163) (lf 14698537163)) (node (lf 16175194287) (lf 16375513136) (lf 16175194287) (lf 16175194287))) (node (node (lf 1171471) (lf 3383707) (lf 1171471) (lf 1171471)) (node (lf 131403384971407) (lf 1080969471201902616) (lf 131403384971407) (lf 131403384971407)) (node (lf 8929206034056095482002) (lf 122606686961702) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16577896633) (lf 909818389160394790) (lf 16577896633) (lf 16577896633))) (node (node (lf 1237015) (lf 1080971123422527516) (lf 1237015) (lf 1237015)) (node (lf 9076653868811560468630) (lf 8855256902879259574312) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 794719) (lf 6789068426640514777096) (lf 794719) (lf 794719)) (node (lf 9445872513900345131196) (lf 990893079265935416) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 121508719730829) (lf 13825761358) (lf 121508719730829) (lf 121508719730829)) (node (lf 35738222010417) (lf 8855364999165921312826) (lf 35738222010417) (lf 35738222010417)) (node (lf 16040911047) (lf 9932767252) (lf 16040911047) (lf 16040911047)) (lf 3326229))) (node (node (node (lf 13356032135) (lf 3490139) (lf 13356032135) (lf 13356032135)) (node (lf 57728186064937) (lf 8855301925681393827856) (lf 57728186064937) (lf 57728186064937)) (node (lf 15906414733) (lf 122605479002132) (lf 15906414733) (lf 15906414733)) (node (lf 111225898279995991999184976) (lf 118759604551736) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 44531361898509) (lf 927831143100301328) (lf 44531361898509) (lf 44531361898509)) (node (lf 62126769446929) (lf 6862945485923151052828) (lf 62126769446929) (lf 62126769446929)) (node (lf 9076798002144061571222) (lf 127550328922160) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 1153056760913395896) (lf 828760191729549360) (lf 1153056760913395896) (lf 1153056760913395896))) (node (node (lf 48932092846101) (lf 1008898686447255592) (lf 48932092846101) (lf 48932092846101)) (node (lf 105565532897448) (lf 117659019165736) (lf 105565532897448) (lf 105565532897448)) (node (lf 106390194929471083827036192) (lf 801715503818473480) (lf 106390194929471083827036192) (lf 106390194929471083827036192)) (lf 2056415)) (node (node (lf 1319063) (lf 15033172035) (lf 1319063) (lf 1319063)) (node (lf 614467) (lf 8265123235300205346880) (lf 614467) (lf 614467)) (node (lf 1908965) (lf 972858889278455828) (lf 1908965) (lf 1908965)) (lf 3490079))) (node (node (node (lf 2885787659) (lf 3342691) (lf 2885787659) (lf 2885787659)) (node (lf 1400875) (lf 8855446040869469945872) (lf 1400875) (lf 1400875)) (node (lf 131405532717255) (lf 12819251250) (lf 131405532717255) (lf 131405532717255)) (node (lf 7718199347) (lf 118760409858116) (lf 7718199347) (lf 7718199347))) (node (node (lf 79724123619464) (lf 107214597963800) (lf 79724123619464) (lf 79724123619464)) (node (lf 4094107699) (lf 9297996768450533867548) (lf 4094107699) (lf 4094107699)) (node (lf 51133398212635) (lf 122608834707526) (lf 51133398212635) (lf 51133398212635)) (node (lf 16846250203) (lf 1098979471933243440) (lf 16846250203) (lf 16846250203))) (node (node (lf 10537361547) (lf 963870386754863158) (lf 10537361547) (lf 10537361547)) (node (lf 9224227824150619963546) (lf 7600923345159537033262) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1990887) (lf 6124985642184786214924) (lf 1990887) (lf 1990887)) (lf 17249050865)) (node (node (lf 4362346525) (lf 1080987066810892384) (lf 4362346525) (lf 4362346525)) (node (lf 12027664488512300269574) (lf 123159664394326) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 15906726059) (lf 11140464678) (lf 15906726059) (lf 15906726059)) (lf 3326257))))) (node (node (node (node (node (lf 548869) (lf 3359035) (lf 548869) (lf 548869)) (node (lf 4362346513) (lf 702640708586242064) (lf 4362346513) (lf 4362346513)) (node (lf 13893165191) (lf 138553095848026) (lf 13893165191) (lf 13893165191)) (node (lf 15772246187) (lf 11140726822) (lf 15772246187) (lf 15772246187))) (node (node (lf 10403029131) (lf 3342697) (lf 10403029131) (lf 10403029131)) (node (lf 10994736881380117200906) (lf 10469212184) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 1071978770998050958) (lf 14966816828) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 16577880275) (lf 13288210502) (lf 16577880275) (lf 16577880275))) (node (node (lf 3422724115) (lf 1597464) (lf 3422724115) (lf 3422724115)) (node (lf 7852154901) (lf 113260167282716) (lf 7852154901) (lf 7852154901)) (node (lf 138003542139091) (lf 1004423676470984774) (lf 138003542139091) (lf 138003542139091)) (node (lf 68727732019293) (lf 1044938474622779440) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 12550627467) (lf 1080963977066709046) (lf 12550627467) (lf 12550627467)) (node (lf 68723839311931) (lf 9298023799943902789678) (lf 68723839311931) (lf 68723839311931)) (node (lf 1990851) (lf 9395634188) (lf 1990851) (lf 1990851)) (lf 2105537))) (node (node (node (lf 7158066364012550996100) (lf 3227973) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1368103) (lf 9297861653864642740240) (lf 1368103) (lf 1368103)) (node (lf 118760544960648) (lf 1004384089891045384) (lf 118760544960648) (lf 118760544960648)) (node (lf 16980484325) (lf 12348489776) (lf 16980484325) (lf 16980484325))) (node (node (lf 86321394720907) (lf 3252619) (lf 86321394720907) (lf 86321394720907)) (node (lf 129754989936780) (lf 11677319192) (lf 129754989936780) (lf 129754989936780)) (node (lf 12470512453668972421186) (lf 14765514844) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 2023667) (lf 127557845188696) (lf 2023667) (lf 2023667))) (node (node (lf 1946329107) (lf 864780749122306076) (lf 1946329107) (lf 1946329107)) (node (lf 93696104730989123407855638) (lf 7084333443002902364200) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1567305453124927516) (lf 1004423677678944344) (lf 1567305453124927516) (lf 1567305453124927516)) (node (lf 139105067049149) (lf 1062964968028782640) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 85837127663781805736230924) (lf 927847087293972544) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 16980091037) (lf 119858981978166) (lf 16980091037) (lf 16980091037)) (node (lf 1099008067021611204) (lf 972854491232206860) (lf 1099008067021611204) (lf 1099008067021611204)) (lf 3326217))) (node (node (node (lf 4764803079) (lf 3539279) (lf 4764803079) (lf 4764803079)) (node (lf 8486285992611741450374) (lf 8264925050528321617936) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 15772246155) (lf 9396019212) (lf 15772246155) (lf 15772246155)) (node (lf 16040714415) (lf 11946033202) (lf 16040714415) (lf 16040714415))) (node (node (lf 9731956871) (lf 123156241842243) (lf 9731956871) (lf 9731956871)) (node (lf 1071961176664227982) (lf 14362001432) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 65426781003847) (lf 105014769352746) (lf 65426781003847) (lf 65426781003847)) (node (lf 17248985305) (lf 6936777503711955402790) (lf 17248985305) (lf 17248985305))) (node (node (lf 3691175955) (lf 837761900606865448) (lf 3691175955) (lf 3691175955)) (node (lf 35737953558569) (lf 8855274917277769089064) (lf 35737953558569) (lf 35737953558569)) (node (lf 1827035) (lf 103363220307976) (lf 1827035) (lf 1827035)) (node (lf 1007735) (lf 990895278289190972) (lf 1007735) (lf 1007735))) (node (node (lf 8117414155484147122316) (lf 1080977171206242382) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 96718788228421268019740704) (lf 8855401027962940342330) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 9076870068535266164902) (lf 747678905225494548) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3490073))) (node (node (node (lf 9740061023700435124228) (lf 3375457) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 89464347826477860678582280) (lf 8855364976076177129488) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 129757137682572) (lf 122605479264276) (lf 129757137682572) (lf 129757137682572)) (node (lf 1153054011731837160) (lf 107764756545596) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 44533509398541) (lf 1008895936393117712) (lf 44533509398541) (lf 44533509398541)) (node (lf 3959873587) (lf 8855193845887406506012) (lf 3959873587) (lf 3959873587)) (node (lf 189121973370904) (lf 972882535221231672) (lf 189121973370904) (lf 189121973370904)) (node (lf 8389615731) (lf 1062947375842476080) (lf 8389615731) (lf 8389615731))) (node (node (lf 84628054252196339615170568) (lf 878307492130979886) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 94902964506261946789871642) (lf 8855401018067335692328) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 876645) (lf 990866690986606600) (lf 876645) (lf 876645)) (lf 1958079)) (node (node (lf 1269903) (lf 16107724912) (lf 1269903) (lf 1269903)) (node (lf 1728707) (lf 119860592590926) (lf 1728707) (lf 1728707)) (node (lf 16175145129) (lf 8117396136133673811988) (lf 16175145129) (lf 16175145129)) (lf 3326247)))) (node (node (node (node (lf 1106053) (lf 3506491) (lf 1106053) (lf 1106053)) (node (lf 12953329821) (lf 927820693310210064) (lf 12953329821) (lf 12953329821)) (node (lf 8486466157489704943750) (lf 8265123247394833252438) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1639371844329750628) (lf 129753513033766) (lf 1639371844329750628) (lf 1639371844329750628))) (node (node (lf 11476885643) (lf 3309933) (lf 11476885643) (lf 11476885643)) (node (lf 12550758539) (lf 1134992876326060056) (lf 12550758539) (lf 12550758539)) (node (lf 53331750412305) (lf 13289119814) (lf 53331750412305) (lf 53331750412305)) (node (lf 16309182643) (lf 134153707094086) (lf 16309182643) (lf 16309182643))) (node (node (lf 10134659219) (lf 123156241842200) (lf 10134659219) (lf 10134659219)) (node (lf 7852236821) (lf 117658213859356) (lf 7852236821) (lf 7852236821)) (node (lf 120410684874907) (lf 1004421477716131914) (lf 120410684874907) (lf 120410684874907)) (node (lf 68727329235005) (lf 972885277557686320) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 1286173) (lf 864793393975787578) (lf 1286173) (lf 1286173)) (node (lf 4362575901) (lf 119858445107246) (lf 4362575901) (lf 4362575901)) (node (lf 7315726437) (lf 9395896332) (lf 7315726437) (lf 7315726437)) (lf 3162371))) (node (node (node (lf 4630585349) (lf 3162439) (lf 4630585349) (lf 4630585349)) (node (lf 88859811084653856798556166) (lf 7084306408210998558736) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 127557845942408) (lf 122604673695752) (lf 127557845942408) (lf 127557845942408)) (node (lf 1957999) (lf 13556596784) (lf 1957999) (lf 1957999))) (node (node (lf 1155211) (lf 3375485) (lf 1155211) (lf 1155211)) (node (lf 26941189316623) (lf 1008906378532012056) (lf 26941189316623) (lf 26941189316623)) (node (lf 120410953375891) (lf 15571083368) (lf 120410953375891) (lf 120410953375891)) (node (lf 16577880279) (lf 134155183489116) (lf 16577880279) (lf 16577880279))) (node (node (lf 10182728842672787832836) (lf 10940022812) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 135802102669479) (lf 8855220874082240544808) (lf 135802102669479) (lf 135802102669479)) (node (lf 14832853149) (lf 6789032397843495747592) (lf 14832853149) (lf 14832853149)) (node (lf 141304224653501) (lf 1098999263142838320) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 121508719730843) (lf 13087801408) (lf 121508719730843) (lf 121508719730843)) (node (lf 516151) (lf 8265105215404137693238) (lf 516151) (lf 516151)) (node (lf 7986798663) (lf 9932505108) (lf 7986798663) (lf 7986798663)) (lf 3326221))) (node (node (node (lf 10134560903) (lf 3162451) (lf 10134560903) (lf 10134560903)) (node (lf 31339370061863) (lf 100065222246416) (lf 31339370061863) (lf 31339370061863)) (node (lf 15906463941) (lf 1004418175020449804) (lf 15906463941) (lf 15906463941)) (node (lf 62129856913457) (lf 134152364916786) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 13892706443) (lf 756694357259911184) (lf 13892706443) (lf 13892706443)) (node (lf 62125695688745) (lf 16912449560) (lf 62125695688745) (lf 62125695688745)) (node (lf 103367511432038939215052822) (lf 108864469516336) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 16443449529) (lf 846770192460939306) (lf 16443449529) (lf 16443449529))) (node (node (lf 12282159239) (lf 11274616867) (lf 12282159239) (lf 12282159239)) (node (lf 4362543129) (lf 7896071247040891846696) (lf 4362543129) (lf 4362543129)) (node (lf 53332555800657) (lf 120955406614536) (lf 53332555800657) (lf 53332555800657)) (node (lf 2105595) (lf 8707908141265799938108) (lf 2105595) (lf 2105595))) (node (node (lf 778273) (lf 14362632278) (lf 778273) (lf 778273)) (node (lf 1153027620231151800) (lf 8855365002464456196160) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1621353597059760168) (lf 801722100888240148) (lf 1621353597059760168) (lf 1621353597059760168)) (lf 3473693))) (node (node (node (lf 9731907717) (lf 3490145) (lf 9731907717) (lf 9731907717)) (node (lf 128105521160329) (lf 123154966773776) (lf 128105521160329) (lf 128105521160329)) (node (lf 44535523139655) (lf 12819152934) (lf 44535523139655) (lf 44535523139655)) (node (lf 140753663541480) (lf 118759872987196) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 82209907429036952849072140) (lf 1134996725959720976) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 133602945163411) (lf 8855220867485170778140) (lf 133602945163411) (lf 133602945163411)) (node (lf 1777879) (lf 122608700489796) (lf 1777879) (lf 1777879)) (node (lf 8255135803) (lf 909828284765110320) (lf 8255135803) (lf 8255135803))) (node (node (lf 1946378259) (lf 1080971124630487086) (lf 1946378259) (lf 1946378259)) (node (lf 103916399648939) (lf 9298167911833444024360) (lf 103916399648939) (lf 103916399648939)) (node (lf 106994141370981130044981282) (lf 801715505831755784) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 8658067569)) (node (node (lf 1826967) (lf 1080981569252753494) (lf 1826967) (lf 1826967)) (node (lf 1459221259480481796) (lf 8855401038958056620110) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 8255283307) (lf 7748479269057321205780) (lf 8255283307) (lf 8255283307)) (lf 3309867)))) (node (node (node (node (lf 1597573) (lf 3408193) (lf 1597573) (lf 1597573)) (node (lf 15101075617) (lf 1134986279256260624) (lf 15101075617) (lf 15101075617)) (node (lf 15638143175) (lf 8855446081551400173658) (lf 15638143175) (lf 15638143175)) (node (lf 16175177963) (lf 103365502009386) (lf 16175177963) (lf 16175177963))) (node (node (lf 1155085) (lf 3408241) (lf 1155085) (lf 1155085)) (node (lf 12684976269) (lf 864783491727163416) (lf 12684976269) (lf 12684976269)) (node (lf 1513262256791076880) (lf 14966931530) (lf 1513262256791076880) (lf 1513262256791076880)) (node (lf 1675407238955417700) (lf 14496235600) (lf 1675407238955417700) (lf 1675407238955417700))) (node (node (lf 12013723795) (lf 138549404860440) (lf 12013723795) (lf 12013723795)) (node (lf 1387172460931514388) (lf 138548935098396) (lf 1387172460931514388) (lf 1387172460931514388)) (node (lf 9224371956933029609626) (lf 122609640030288) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 114852675792889672121417788) (lf 1062958370958917680) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 51129237020685) (lf 13087752250) (lf 51129237020685) (lf 51129237020685)) (node (lf 12953559227) (lf 8855401021365870575662) (lf 12953559227) (lf 12953559227)) (node (lf 7315693637) (lf 828739301008605196) (lf 7315693637) (lf 7315693637)) (lf 3285391))) (node (node (node (lf 9463472261) (lf 3162443) (lf 9463472261) (lf 9463472261)) (node (lf 96218610196615) (lf 8264898028930557345808) (lf 96218610196615) (lf 96218610196615)) (node (lf 12175328519692063694914) (lf 1004418174752014344) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 16175194347) (lf 14764703792) (lf 16175194347) (lf 16175194347))) (node (node (lf 1187981) (lf 3506557) (lf 1187981) (lf 1187981)) (node (lf 91277957943849737030778894) (lf 12885426200) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 981902380672499858) (lf 16376127604) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 16577650871) (lf 801731996492890150) (lf 16577650871) (lf 16577650871))) (node (node (lf 10000416900) (lf 981891931620196380) (lf 10000416900) (lf 10000416900)) (node (lf 9076653869361651925158) (lf 100066832859176) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 16980353181) (lf 81372987424776) (lf 16980353181) (lf 16980353181)) (node (lf 139104664395965) (lf 846777890384609336) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 103914386137229) (lf 1080969474624847936) (lf 103914386137229) (lf 103914386137229)) (node (lf 1564855) (lf 105565599039546) (lf 1564855) (lf 1564855)) (node (lf 16577798375) (lf 107762072190996) (lf 16577798375) (lf 16577798375)) (lf 3490065))) (node (node (node (lf 13355835527) (lf 3277145) (lf 13355835527) (lf 13355835527)) (node (lf 57728185999399) (lf 105562780467216) (lf 57728185999399) (lf 57728185999399)) (node (lf 15906463885) (lf 9932890132) (lf 15906463885) (lf 15906463885)) (node (lf 62129722499121) (lf 111063023042616) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 7600842263877932630150) (lf 837759150552727568) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 35737416572945) (lf 1135030259721961496) (lf 35737416572945) (lf 35737416572945)) (node (lf 118211661586583) (lf 12818448432) (lf 118211661586583) (lf 118211661586583)) (node (lf 15638143161) (lf 972870983906361386) (lf 15638143161) (lf 15638143161))) (node (node (lf 48929945346069) (lf 963862690173468712) (lf 48929945346069) (lf 48929945346069)) (node (lf 12953526455) (lf 113260972589096) (lf 12953526455) (lf 12953526455)) (node (lf 106389051217826615441096736) (lf 747672308155727880) (lf 106389051217826615441096736) (lf 106389051217826615441096736)) (lf 2105535)) (node (node (lf 188431) (lf 14631329882) (lf 188431) (lf 188431)) (node (lf 1597507) (lf 131954281152576) (lf 1597507) (lf 1597507)) (node (lf 15638257833) (lf 891794094777827348) (lf 15638257833) (lf 15638257833)) (lf 3408159))) (node (node (node (lf 1138699) (lf 3195235) (lf 1138699) (lf 1138699)) (node (lf 1044936279962468488) (lf 8265123208911926280208) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 100949364644900102929465358) (lf 1564720) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 7852679219) (lf 111063828348996) (lf 7852679219) (lf 7852679219))) (node (node (lf 88520417976457) (lf 107213658325016) (lf 88520417976457) (lf 88520417976457)) (node (lf 1089971177395601554) (lf 7084387479601361141788) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 67626206978131) (lf 1062972120760156228) (lf 67626206978131) (lf 67626206978131)) (node (lf 16980598971) (lf 990893079265738800) (lf 16980598971) (lf 16980598971))) (node (node (lf 6107127827) (lf 927848737836482614) (lf 6107127827) (lf 6107127827)) (node (lf 7010609527555859234970) (lf 8855256906177794457646) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1876163) (lf 972852292208951304) (lf 1876163) (lf 1876163)) (lf 8657969217)) (node (node (lf 1318945) (lf 1008926176385433690) (lf 1318945) (lf 1318945)) (node (lf 1613957) (lf 9298167932724164952142) (lf 1613957) (lf 1613957)) (node (lf 16040960235) (lf 1062930883168305172) (lf 16040960235) (lf 16040960235)) (lf 3457327)))) (node (node (node (node (lf 1597575) (lf 3522881) (lf 1597575) (lf 1597575)) (node (lf 352291) (lf 85771570872336) (lf 352291) (lf 352291)) (node (lf 14564237449) (lf 122609103093823) (lf 14564237449) (lf 14564237449)) (node (lf 16175177957) (lf 127554758180906) (lf 16175177957) (lf 16175177957))) (node (node (lf 1206973497100812292) (lf 3539313) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 12617859212) (lf 1008898681950502936) (lf 12617859212) (lf 12617859212)) (node (lf 63228026216531) (lf 1826896) (lf 63228026216531) (lf 63228026216531)) (node (lf 2023543) (lf 16375513168) (lf 2023543) (lf 2023543))) (node (node (lf 14161436819) (lf 819744752848519196) (lf 14161436819) (lf 14161436819)) (node (lf 65424633258007) (lf 8855446047466539712540) (lf 65424633258007) (lf 65424633258007)) (node (lf 53332555816989) (lf 134155384815696) (lf 53332555816989) (lf 53332555816989)) (node (lf 139105067245789) (lf 118753162035248) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 85837127537679366701088780) (lf 1080966176089964602) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 16980091067) (lf 105565330604086) (lf 16980091067) (lf 16980091067)) (node (lf 15638241477) (lf 990868890009862156) (lf 15638241477) (lf 15638241477)) (lf 3350935))) (node (node (node (lf 13221666949) (lf 3342667) (lf 13221666949) (lf 13221666949)) (node (lf 100617059360903) (lf 7084333429808762830864) (lf 100617059360903) (lf 100617059360903)) (node (lf 15772278987) (lf 1044909887320743944) (lf 15772278987) (lf 15772278987)) (node (lf 16040943823) (lf 101167015591986) (lf 16040943823) (lf 16040943823))) (node (node (lf 3154255887) (lf 3408255) (lf 3154255887) (lf 3154255887)) (node (lf 131403384938639) (lf 1135012667535654936) (lf 131403384938639) (lf 131403384938639)) (node (lf 1761367) (lf 1004403883113906214) (lf 1761367) (lf 1761367)) (node (lf 16577798361) (lf 91264834207782) (lf 16577798361) (lf 16577798361))) (node (node (lf 1677910035) (lf 1134996726765027356) (lf 1677910035) (lf 1677910035)) (node (lf 1515577) (lf 7084387486198430908456) (lf 1515577) (lf 1515577)) (node (lf 778331) (lf 91268592222216) (lf 778331) (lf 778331)) (node (lf 9445872513899808129212) (lf 1044936275599687736) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 6936696433977169445004) (lf 13826023502) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 96716463925156082222497824) (lf 119859250413626) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 16040911015) (lf 118757188632596) (lf 16040911015) (lf 16040911015)) (lf 3375385))) (node (node (node (lf 7305658333200028598407) (lf 3539291) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 57727649128457) (lf 9298023783451228373008) (lf 57727649128457) (lf 57727649128457)) (node (lf 15906611341) (lf 1004403881905946644) (lf 15906611341) (lf 15906611341)) (node (lf 111225898279995991999184944) (lf 120958627840056) (lf 111225898279995991999184944) (lf 111225898279995991999184944))) (node (node (lf 26939175854089) (lf 10939924496) (lf 26939175854089) (lf 26939175854089)) (node (lf 11216124835161333678120) (lf 7084306414808068325404) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 9076798002144061472918) (lf 1004410481391730744) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 1108019664322756792) (lf 846774590507466800) (lf 1108019664322756792) (lf 1108019664322756792))) (node (node (lf 48932092846089) (lf 1008898681950724136) (lf 48932092846089) (lf 48932092846089)) (node (lf 1531963) (lf 119858042454056) (lf 1531963) (lf 1531963)) (node (lf 1153045214564942040) (lf 828737101985349640) (lf 1153045214564942040) (lf 1153045214564942040)) (lf 2023663)) (node (node (lf 1319055) (lf 15033983072) (lf 1319055) (lf 1319055)) (node (lf 680003) (lf 8855446067257749012544) (lf 680003) (lf 680003)) (node (lf 15638241449) (lf 990873288056373268) (lf 15638241449) (lf 15638241449)) (lf 3522847))) (node (node (node (lf 5033271307) (lf 3178857) (lf 5033271307) (lf 5033271307)) (node (lf 32438747488267) (lf 9298167898639304491024) (lf 32438747488267) (lf 32438747488267)) (node (lf 113813078204559) (lf 14966734898) (lf 113813078204559) (lf 113813078204559)) (node (lf 16577896691) (lf 120959433146436) (lf 16577896691) (lf 16577896691))) (node (node (lf 87970662170764) (lf 107214866432024) (lf 87970662170764) (lf 87970662170764)) (node (lf 3825623061) (lf 105563585773596) (lf 3825623061) (lf 3825623061)) (node (lf 104576584825608357357961242) (lf 945864779774967878) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 16846250171) (lf 882808885621522480) (lf 16846250171) (lf 16846250171))) (node (node (lf 12550643867) (lf 963877534855512118) (lf 12550643867) (lf 12550643867)) (node (lf 9224227823600260169882) (lf 105564793733166) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1892547) (lf 666609713886167052) (lf 1892547) (lf 1892547)) (lf 17249050849)) (node (node (lf 6509830173) (lf 1080987068958376032) (lf 6509830173) (lf 6509830173)) (node (lf 12027736546106338197510) (lf 131955757547606) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 16040943819) (lf 101166210285606) (lf 16040943819) (lf 16040943819)) (lf 3424565))))))
set_option maxRecDepth 524288 in
private def p31834 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x157a2b1c5450ac541c61f19070a09f0f9c8274fb38a923eca7e8c2251fa13ee61db8fb88c2b088430a508582ca420e43587c391521f0a162c243049216fc16250819c7a1c2c71b507f8582034406480748faf1f5c0ec507d806a0fc23f4c8a90fd1200e4548802a0f718f4334507985120dda452c82b114941de10783d2a0eb015483782468dc7014437150738ed60afc0fa507180ba1714207506f81a2033401343f187b20fc2836c57f003e091a835c53d0ef21562834cddf1e0a06546cf50678c6e199a25cc3e709713e961dc80c91f4941960ff887303421f4e41087d28c731bdc1bc455d8a7a157231bc6390c6e162a831c17b004d4186028803900e912e634784b8815b05f405681bea0bf1df4311873ca0bb1524359840909bd12e608f84b8a0b70f94303858a86f70ed41bd47f190261fc282cc1150975415e00b801f00e941562e19050a0a7006c03a505180a20922827c5470a9212d22e1c5c30b7e1daa826c28906f1412e1f381150971412637b837aa08f0f9c25c50458b9e01a4821c8850f4b21943d25041844216ec1224f93817e0ebc319877509263f8c33187f39f261fca3cfc0bf056919ee2d8867b063a15bc118879f10f90df61da837ca07f0ed437b837ca07b05fc0e2503b841a02cc07f42c787720b1a81cc3b3041e0f3281bc5930b9d40d65148a2f05a628e2819c2c320631914320858aa05f087c03e82868acb1e242b243d58f1a0f52697cd2f1abe03946cb4d2f81ce03a4697502d9ba2357c0ad8ef4a0571d643a786e0a0531dbc38a5027876a1a04342837e9f070f742fa8f83204540961da86810d0a0de2811c21f01060a1a1f9c5970be60f6410f807d00660fca415c8651055408641687bd90261ef27b7c57b0afa1c0a43cc5730aea1c0a3f6c5c51edd1f8e3c685628f6b1e0439f4147892608243ba853d0c660ec405f835f10ce21b445e889b0faa1fcc45d87b51132407415a80ef01e21984331827d0b5a011403e802b0be6163c14387ef0fda2194453879910f21f8c006856f0462051c35181d90e9a05b4372837ca03f1e3410b83d2a03b18cc1d882d5017e0aca44bc8b11166225a80dc0c901fd40663c083d2a02f1dcc1e150158a7a1dd4249855aa027084c1e943ef87b2165c1f750119fe21dec3b5500f87c6152c2a4840ea0171e34805500d8d821b4c3b5410381060a1207ec10303be03f251fc2cf05b228fa805c545042e1592804ce830b2a3a12803c2511c05401608f84bc864f0ebc1934fd787563f5a801c02f07dd3f861f1805701aa103a661c3e30a963f84661500186563dba7ffc4e5159d3ff60138f7305de0ce27fdc8151ff322f43f94ff782b636ba7fac8691fe722cc3e54ff18de61bc42c54fef8bfe1922123c221048d3dbe1108f6e9fdb0ecc3c3835707a93fae1d983d49fd3084c0814fe782e614027f2c633059e198a7f1c63304520ad27cdc54b01aa3e6a243c3e3058e121c7f0c05d081d3f7e40e886f90e221ba7eec3af068e3f5a7edc21302013f663c386f10d320e9439e4fd784160f1a7eac6ef02f20daa7e9c547076a1c043b54fd18d1e047c17b41c98cfe1aa42c541c7838e076c0e44fc38ade3f0c3094fcf8b66012c2004fcd8c7a19b27e5c1b702611b8e02e842a8dbf1b8c3a886de9f93214c45e87be9f8f00ac072809e9f8b20bc4114fc3911222ac43a4fc18ca6183a7dfc6511f7b17c43074fbb8be6183a446c3ef0c261fae4138791914e22321f9c2870fd61e4441183f29f731adc0a98338906f20dc455882287d70f641f54fb78b3200d41f94fb58d1a1c0417c4fb38d6e054c26e4fb183fe07642ac87d5117a219a3ddc8930f753ebe0518fad906e22ac3d44fab8d721b143b54fa98c7619b27d3c1df03ba0b1c3af833a9f4b18f4163413b8dea145209ac13b002604d27d1c5450ac918562dd826b065a016412446118c2a159c30846719f3a04c2335c66b0ea619c27d0c5f10c253e7e2c586490d021daa7cec111021e07d27cdc647090d3e661dc82c49f2f152c323848a9ecb08947b24f87800e000c7c347e78a96121a3cfc79f0fcd20d643288349f2b1d3433188bb1f2722f444a4f91915620da417c791105d3e3e00280010b5a08ba7c6c82f115621fa7c2c8ab0fd52286418883890a317cc7c2456b90fe22842b547978f2e21427c5c00700023e262d583fe9103173c3c9c793110115ae2e7856b0d2d20c63c988309f0f17c421c4f859112184a7c1c4391f031e6c3f74f7f906e22ac444483d8ede198a160c3b905811e6e3cd883c8fc322ac3f04f7d8b5a173a7bdc115027103ce0798f7990da3dde44d87b49eeb05340a880269ee7053c0a5802687a70ecc1e94f71817e0b440784f6f80ba09227b6c547087a121a7b5c399041e0f4a7b4c807117a22ba1e2c3ab07893d9e3ab875305160b127a2c65b0cae3d127b2c1130d0a0bda7b0c1dd03ca07127a7c1df03ce07124b3cf4f12ce3d827b1ce591cda0bf4723496792ce39d27a7cf4f06160bf47274f5f9c4e0c2c71e49b98eae1d3c0bf837a92cf0c0472048db9ebe26e446d82d512cd3d7e7af896f05a223b27b0ce511e9f39941828e3e9e133c2432b86511e0d3c26784865b1e9d3d7e16982dd11a13d7602a805903e93d6e01e813887db0f641f64f599eb23d6c0158d7a9eb734dc7acc02d006234b27abc20b0785) (ReplayFast.packedGroup 6 0x1572893c17f224d1f763cd87dca26f02ec15251358c0a0a52899c63310ce21b47fc8899203a198413e8609054944c605f863320a944be1c98773078944b629187710ab544ae144874f0ea60df40f390faa25321b444c8f7710ce3fe416d80bf0c663f943cf825901e1051e16a8146a24f0a24892d0fb0eb60df2891c17122431bac1b6511f8ee644761e2911b8e2e44664498816a22f211443d45358efe14d23d5c0a30b9e1e4c3d550a7a14e198288ac55d210605a284ac775212a4052889c793111544462188476a21f3fe43d8510d818611e2885c7010a3105be0b781a0816302c40548026a2131a94883c149099d4416312866aa207124c16e90b2a15f18c48575101878a42ec07750ff8df6060c178837ea1f318cc16990f8a1fb032487dc2891f3143e686190f7913e19823ebcff30fad43d631290f38bce19aa878c44b08c91f4e3e988b8a1df05e4377836ca1db0a5415150eb819240ea874c051048d439e07f84570fcd439684a855aa1c716ec12350e1828a05a229ac2110a6a158a86fc5310ac543760c08516a1b718c423b50d982e614843748500a1af10f428b50b583fe42d286ac0b5041a42fa869c4410129434621e8f9a8fe308443f850cf913a198a866c43d2197062c3808516a193100c244875f09bd431e05b80fea18b07fc2ad50c383fa43063bb83c4a17f032c07f50bd8772152c7cd876b087e19fc2c550bb8f6e207285cc0c91f3142de3bc83c4a16b40547fa81a2a1671de41e290b19fbe156a857c0c108ed42b644c8662913f207c44f50ab842a158a854cff30f81429e850855ca14b1f1c40e50a38ab64286437889ca13f191c7cc509d8c6a0ad284dd04d0cc5426637484fea12f224c3a650958e2e424e4498868a1234054847cf7901e1423612c8e3887ab0ecc1ea508b816a07023f8c5330ac51f7e3f887dea1131e744335079841e3faa83ac04d009e07d2079c49301e64052839c1d910f541560778661209b1ee444f50338c76122280bc01900e9401e31d8666a007100c26f4ffd818203c27f3ce2b0b3238f27f1c7710a4615627e6c6251f993f7631e82c29f63047c34782f89f4f003c00d81388b2b1c542ca8716828f0ed40a344878772121a7c9c3b920e53e261db8ffc9f0714f47d8488d87b22232162c221058919ee10e867a9ee30ee48194f57844241522b5c5910ad5330e1109074947f0b6c7c948c1a00e38aa45fc2cf1fc522f61da90789177020c7c1479f87621e7a459c3b9209922c616d8a3e8fc715143f148ad8756405a455c549198522a61ec9002820717d408148a78a7e3f9a451c1e11f4d226e1ed8f8890e31de47ee43c787560f1a159c3b105650a1e10f8286850b087c1424865840e3dc22adc53d0ab510061ed840086530ebc1944231843a08c2117c21d045d08ce10e8232856b0ec415a443987ba10e2192c3af06490c8e1d7832286d30eb41b442b787620ada42ec3ab1ead0f0e1d583c287830eac1e043bf87560efa410c03507d912a61ef84a887fb0f6c1fe43ff87b60ffa253c3df094d140629f850088ef150c23b47d990421f6240fc821103d204641088108ff720843fd47b990421ee20ecc87103b11f4643887d0908b21c4422481390e221723dbc8710f6d1f1e43887c6801b204c00647fd90261ff23d7c8130f5d1e9e40987a68f3321943cc484d90ca21323d6c8650f59226644d88988fef226c3fb47ff91521ffa449c8b31161216e459885a901322cc4044877917a21da3cec8bd0f39216645e885890a722f44294841917a2102403c8bd100d200645e880090fb224c45148619126218242bc89310ad212e453884a9077229c41d4855915a2152424c8ad109121d645588748f1f22ac3c7484f9156213a3a6c8bf0e9921ee460874c90ef22ec3a6456f90ee15ba43ac8750add1f7e43e856e8fbb21ec2b741d98fba07623edc7db03b11f663ef81d88fab1f640ec479d8faa0762006c79d00191e663cc800c8f2b1e54006478f8f1e00323e5c1ff0a7a156c43488b30f9605c40d088b10dd61c5443388bd100e0c1c1b54367875a0d9a1b5c3ad06d50db61d6836c8a0714fc28144ff8a7e13fa266c5410999133e2a084ce88eb150c23a447b8a8611ea23cc54308f110ee1ee843a886f0f7421b44ab87be12aa2acc53d0ab1155e29e8556a0d7082c8354639876a18e209dc547027515962a2856487ab085c1ea50518442414282dc22320b541261da9048a0b30f9c82c50018b8a400280ac20920293f5e3bc8fd6a04717d481150878426406a802c68f20093ede1ec8fb69f6b08947da4fd5875a3f527e7c3db1f9d0b0e1dc82c285930ee4164448b8a96122a288c5470a21112e1f2844a890b152c24244838a96120a244c54b09110cde1db833686770edc19d433d876e0cf225ac3e709690dfe1da837e86f30ed41bc4377876a0dda124c2210491091611082448497088412542f3844a0bca17bc22505ed12f61f384bc896f0f9c25b42438442090a270c54909c1137e2a484de89bb152426e4335876e0cd219cc3b706713d9e0668f669ed70ed47b542fb844a0bea17ac22505e90be611282f8852b088c14a440f87c6103a25dc3e7097513662a484d889b7152426d43cf87660f3a1e8c3b307a10f361d983cc8a33151c28c45158a8e1452289c5470a25145e2a385168ac315142b0455f8a8a)) (q (ReplayFast.packedGroup 6 0x3e4126924518de48ac6558c8f1912114464d8c930be2499a91fc58f247e173292bd25719620a8c91e8cab247e498a934c0a322823e82931c0f9049a48f46558c6f2456323c91b8c930be2163c2d59262a4cf163c2d5865124c71734889860ea4af491491e8c6f24561d9c0f8875703c232ac6478c89188a40d622784891936324c2378c7714cf19bc07f865b01ce299a07cd245247a31bc91583b5076e0ee41218245008600642bd82951956323c6398c8924ca311403e80f9089e326c649846f0bea498a07cc3b5077231bc1db82450af6090c00c8295248a31cc021923d195648ac6478c89240649946148cab0ece07c43ab81e124ae03e4334903518ed4996228845d1936324c65885f108de020c931c89b24a3228421c524b8fde1eb490c503587720ecc12f9034a48b0fa491e8c6f248a494465583f1104a1e4c9254aa585aa0b74552524587d248f4637922b24a232ac6478c771852011c12f88a9105a1e9c03380e9193548f663783b7077241041359245190248f462a52618d06411a92fc3b507724952922c3b718de0ee42dd9244a4bb31cc91b8c92a4b700bc61452598d06162a91ec2ff247a31f292bcc7701c6311292ac2a9053e17f414a47df8bea1f7c81152538f4e01a2928ccab0b263222927c2d5100a1fcc3cf524d85aa2dfa925d22b191e16ac901824d18ee173432d8c9aa493141425a5247808e01a2922c24b2487003c00d8136a4831cd434e523f8ca631da91ec3b5076e0ee491dc2f505e615f400d824aa47301f404f5237876a0ee491ac60701260a522b7c56f0b9d48ce2fa8438a46312a4917c797106548b62a180c303b148ae1db83b92453171402e824aa44f178c36c52258ca2183a911c0830bea10ea910c07f0145487e0df845b038548762c78fc0a4371a1417a521980fa028a90bc7e7081d485641583f0a42706e47ad52118d061ccc34e520f8b56011c200520d8b5640da905c67d021a12a2904c115026d481e20f86e0a40b1d5c1db876307660d7436d5203876e0ee4900c051048520163198804a3ff0e4445651fd875a1bac43b519f83be079c8cf51fb870e052435282e706820c9c4568801102944063bb820705ba44028fcc22304420b0a8fbc4b109c11a263468688a3eb1bac38b517d804e41bc8be51f39f320b1c14682390b15159610a8564a27f030c89f51f18ebe19a205ac0b5041a07128f7c18b0e0214528f6c7850db9031e06280c7004d437e3bf90dea17742ec1e351eb82e247a6375836aa3cf14c48f347e3842e1f8a8f3c77f0c5a0e7c39f51e58ee214742ad51e3842a3e8a8f0c3a307a54536104848f2299477e35281490651477610991db86b6474a8ecc5230345475e401880a901320243a651d58a462d928e9c7871fd547466a28e6104be389a8e7c521181547360a984e0a22b081488a4a8f8a3a2a3a8e5c6e921c947261028168a38f047408c81f4a2472d1c5b8912315cd217e10183910ee60d3c1e148118302110c28b45018dd21de40bc850110be216440f8811115e21747ea83010e2947160f383f908fe133424e8512a38702d407e51c18c8e035424448a58b320fc44528696a1a7033c86951bf882a104c13a518f8292463a8dec415082609ea8ddc1b31f39459e8b383f0a2870e848a150b7841642da8dcc3a70c5a02ec154504982fe41228dbc207203a1ddc7fc8815078d451643b9144a36b03040fd848f225a3de67bc80eea07f05fc81f51b385120df282ac775041241523edc7db01dd422629e84e5028a42242ae40df82e20eb40fd80df033a036c07187cd8faa1f0c0b040df8f9a1f243e1879d01be05828d1d1a3030a0bca8d8c29b06f946be0228230a323191c8c851ad858207ac19e51a39fa2468c17a51ab8dd642528d4c1a103a205828d3c12903f206828d2c6e90e2d201616a86608f8f1f1c4025183a30606828d1c68d0a2940f605d839d2079468600480a2a33f02ec0df519d85ce3f528cdc2e706d544ce16a9132a333044c179519782a6137a872c77121c9465683782c6a3270f9c1f28512a3230354163518f8d4a0c9a8c6c4450312145a8c3c43d230d462e3ec8846a31305243529072a30f1d3c3a9851703ce1f9a8c2c3551fd645de3a8875322ed1f4e3e981a2a3071f4440751818b260fc28bfc2610cc51f2e29187caa2fb0a2c7cc517b83ce145a2b7c7930add45e604b82a2a2eb08d416182c10ebe45d23eec47908ee16ac3ee843aa2ef08d4163917583d60cea8b9c22906863ae2892c397224945c6144909f81aa427a8b7c07f00660fc48b6c09f22d71ebc416416f905a0fc2093c12702dd45a630482a2a2cf173c8b2c7931049418e2a5848903ea101c831516385220df289ec3b52279458601c9075004d457e01c915da0ea01d2849d0930ab1456e3e1915990320f1a86bc6f521ad42ce10590b2a2430a3c8905157880610928aad0bb1fad454e1e291518346453e3e8881ca29b030407750558c62030482a5125a2560a241e981db03be449211fc23f22430bac013503f851240fa0bec171224105ee0bd817d004d44861c69120a297050c0b45019842640628a4c18103891f6e7bb87daa28f216c4215145912a19828a1c17f207d45063d788908de702ec316903d038a1cfc0be86f3052a0a9a89fc63508ed44f637d837b0d131a243b5513b8c6a0aca89cc81d10de) (ReplayFast.packedGroup 6 0x11cc630856b0b260fc463688231f2214e421d8733094115ae2c882590056459a085c10b18b113262a4854b0b5a16ac62d907118c512862f88c6a88e7319c04b81f303c6151c2a58411083e318c61380fb14c9042e239809703e6078c2a584c924f2325c6608411083e03ec96384730942132464b84f51982138c04b8caf03e61d542a2854903c614ec3b085470a96300c5fd8be713a61b6c19f8ac9083e1044102814501f6059453687c3091e03044358d1f19fa308461a87d50aba0fec015806502161c242b54cc18eaa1d8436c4c1f88de2f9a3d0d18b08ed133e3df8853099d154e2378c9e8aa315242a585ad0b5633048388cea89ef13f427d9072897b15242a384bc894332bc93c8d231a22025c0f981e30a9613dc67a8d1b0942349c20f841101f64b2a27bc09707d2118a239c473099105be3d7816e8993025c2314473a4ee32bc23984c909ee349c69184a19a3601fc1ee85490a96154425092b51a0d128668d809703e615240f185470a9641c420a8cc501f630f410e804504b24a2c01580e500ce29b43d084a10f1d154668d809703e615142a481e317fa1304683841501f64ae461e44f7a4ee025c0f9854503c6152c27b8d211a2e153c5f4846f1a02105407d92b9186d13de04b84f503e615140f185470a962f9c60184f70a9e11bc2478d03253229b227bc5450a8e300c2a48bfb1a32139494d44c9812e07cc2a2854903c634346878d111a16153c5fe84c119f6105407d92b9186511ce04b927703e615142a481e30a76152c20f841101f64b2460f8d0d1a22342c6198cfb258a039427c84f714de298453585510aa611c423984c7099241ca964c09703e6078c20f80fb0822152c9648d1b259730f492d8d06a593025c0f981e3083e03ec20892770a964b1427a92c79a2e30dc92d8d00a58b107c04b81f303c603ec2a285470a962f9c6018a6d091e30d40718cd8a58713d433e52c18f26172a95fc11305f148f6342923ca57b48648b583eea577130423785490a962f9292dc0e524b54ae60728a6ea56f13042a78bfca56b13042378be4a567012c2d983fea09f15242a384b7209e006c2be900ea56306ec09a52af831e04d2956c145040a13943b890850ab13ebe7d7843a94cb03942378a64a557025c0f181e90a8e048c0cb81c109ea2c42954c5450a8e2c5c603851f181522362cb888ca54f151c2a592a58126181c22552a382264a8634282f8a53f039450f529d8e6e14e294dc54715914a6620a80faa52f15142a5929595964a4e560848d15994a4643e8696a50f0b74943528d8a8a151c946528f8a92151c8024ad78c5a1cea569c03f026d2b46089813695132a2456b8ad10a462b4a56bc51f0a422b5a946cac91596147c543513b818644ea810d021025d215642a8824a51715242a58be5091e29aa944c7650eaa19a2943c7770c62081c2489285a15a0f1a941c77509264054850d0a10cc54a063bb83c0a4ff1d943aa866ea15b42b440d527d84161de4374851d072247fc93dd1190e2912f608a84bca42b485444252798a92151c93a52778d06413a93ac115096d40161f39004a4e71ce40dd8538a4e31dc438d526f962e49b628e8b10a4d71c040c5837ca23b1dcc374911ca4cf17c464dc597193549961c183071fa92a3e110827295132a245478a8aa4c745942e6525d8f0a42aa8d7c5bb235d350e6a183071a6d496e2378a60a3e31e0c8f886d8a4af1bd4288523f80fe027a085c3df021601ec3c7523d86de0be2908c07f2421486e2d5804707fd48462f88438a39b17cc81751af865609228a9c5ad235d41662d585cea06b0cac17b4f8b8d6e473265bc40f00a610ba658c28f030e0dda653c50520b1323e0fe91528cfb043433e84aa99131ccc642c5a10d3931f60ad806898e717cc3094c558b424842622cc8f188a31546428c7d076e0ecc63982e707062e7a639cc85076a0ee41d98b79176e0e3c57c80b314aa0b4463b4c55991e322463e8c45076a0ecc65b8c5518e602ec1d44c73806a31146588c731056329a65bc1b7026932c61838cb698e7223c1da83b3053a0a5c6588c730b2e17cc05d83a90e0a184a653c73507de32c2647cf8b188a32241da83b707720ecc179919905ea008462a85830d0a0a5465b8c73206a486c1d481bd053a323c653870b1961486e65b8c8918aa1c14647c29d196217cc647888f0c2540d665b8c55061e32127c5cf8b0b3232227c5c3b5076e486c65b4c9b87e21fac3074c8f90563eda637c5ab01f319442e64001a47a32ac81a80010be617c492e400198de000481a92032456323c12692671935000600080f9185200ac6224c9388de3e1c4508f8a800348fc81a860901f2000491e8c6f24560ed43b381f10eae0ecc6558c8f24b63224932845118e6122464d866719260a5c328846f017632145de8bcf070a2c3291fd03501f2000c91e8c6f24560edc1dc920300a209341258cab191e16a492b8c8908a2326c64985f108de48fc21c883b1105495e637920318ee40d491e8cab0ca6163c1db83b900a2092c2d4824d248b1734442882b07d540d607c923d18de48ac6558c8f196216ac81a926308ae496c2c98c931936480c237824d18ee3e2c32d882f10fe173281ac0f9196231bc9158c8f247a32ac3b381f10eae07846228033206a322207cd24524ae03e4931cc8908ba32c207cd23d24ae))) (q (q (ReplayFast.packedGroup 6 0x12943b287550a9617245f98bf51a46113422c8d0d1a4a199c68b8c3788de19445f54bf58b92129461184c10a8a15242a58bf508b22f945fe928917fe123468e865319b12fd66548bf3894a127c2e48bf30982146c2a2854903c607a45fa8b0f0382048c0028bfd0a9e31325fac4c10a8a152461b851f17f92fce28d849f24ee15140f181e90b92313c0028197024607046768d16893f308c93b84a508b62fcc22887650eaa15242a585c908ba199c24f8d1b1a463444695865108de13045f7449f8eca1d542e486670a8a152c61e849f188634345fa8d169887152426084f517fe19446854c3d986e1d943aa85c90cce15142a38d251a2e19442a78c16986f15242a384c117f52fce611845b08a249dc00384a50a8e152c2e48d0f1a4e348427a845d251234a468c865108de2fca619c039026d308e00384a507f217242124c1f832e02721f4c2db01e1019e28e911c800f0fa46468007094a1d943aa85450a9617246118047186600b460f86090b1e199c64f8c6f0ca222145f58c090f4a123c0334c1f9866308c20f9277193e048c25281f303c607a460f80fb186e11bc61e844d0382113c6298cf11a5530f63b287550a8a172462580e514de12343378c62986f152c53080e51891307e2a3854b08b6114422e8d2b1a26127c60f4c338b92333465a85c9000a308c0038c9f0b1e1294637887f105e486c2378c4908a2325a611c41f24ee12942a3854b0b9230dc68380051846117422d84512512310c61e8c33186a194423784f517e5341e93b841f186e129461a85c91a2a310c94486511a0d345622e8459089e308c61e92ab1865341e61a81f30a8a078c2a58beb181211bc2478c3314e2114407d4d0396ae2d842468b628aa749bc589400787d2340c130800719190fa61f48d030aa617246688cf78612321a1f4c5530b920fa467b8593099200d48b343e987d231646668a6508d533de6818cf70aa6164c2e48c49000a00c408483f1105a1ef46838351025d341e2a28547031e4a746834d09802201d2683cc49032e32a2681c6cf1905154e2a98cf7a4ee32822a9c5c919ee154c6668cb48aa733dc65a8035094a164c1f88823109e3e44084855308be32a22a9c457192e13d4255856d0aa610da67bc6cf19ed340663f8303190d33de67b8c8304ba31ea67dcbeb1812123c5384cf7894a164c1f588250f2631bc64f4cf5837204d2678c197253d33be272812e97eb153c328846f17e933b62a78b12894b15242a584a499c315242a58ce120e232fa675c26920a1335605d813099a3001462444c98a92152c2644ccd98b2001465792791942312422b845d08be325c6468ca90b260fac411884f258631fc62c868525460014624875d03d246c4662c5a12481324e2a3854b0116112a636ccb7084903ce10480f298d702ec09a4c61869e30be0b28c19a14a0f0a24fcd1309ea3492239c49f1641001600292a708e6113c6178c1918e930be0198c8c9833327c2278caf191a460441687af2472039c63d4a798a42299e2918c0293a7459481b45518042004409b449f9832147c60d4473800a4a9c8bc410b8a8a151c93940f9822604c2002c10b01f2274c019800524fe11646578ccd012e07cc0f18cef01fe196c6304005995e1d943aa86690009001e20f8c2c800b00ac019927914ce00146868cf1186e10546808c931a2d0016239858f0066001c00180050a9233b466685510be2194c7e088891f2221d421d849f17fd11ce2398cd50ca6318a239c1e303e6025c07f858f005617c453c8cd9186a194c20a8fc119fa16ac2394a798056324c3288a7101ce30bc20a8cd094cf344c67b8c4314ce34724e9ca7913a632d2634c41f08c9274e085845913a6323463d8caf0b22325c03f83f118ca327a633c46f2565274e63d810b14f232d46578c6918ce274c68a4c6798ce31a622c8c8c98cf01fc657859313a6347c1f88c6581ce45b24e9c59302de274a53cca79192d318e66a809703e6078c68580ff18c3039c5384a798c1229e2610d2c1104929e6657858f0eca1d5464f86671f7e308453c8889111e3e44415921107e211bc6468c5d882a324262dc03920a604da610c07f0b1e3efc8a08fc694f3163c2a28c33186a19447df8889111e3e443d69211247e123c6044a67a4f2349420a841f1a124aec6944a65837615142a3929c93a715142a387330a72063c051807f192d13262d685ab094b31c48388c908943082c3bc83c71fbe41aa07ccc6501f2319c2378c67012e32bc3b281f30eaa078c2a58a6718b911ce960888a81f331940858caf18c611cc2508c6101f2116463540f98a9615248388c5b082a309c02282590056413c634821d00fe0f74264858f0be2129443f80f918cd12963c784a510e9128663184a1195d1c26249856b89222fa2250c59300660fc441287930992152c2a4907118b6173c1298c5c88e7318c0f181e9012e11cc0df84a118c232bc3848c270832014c2b5900f18da15c42be87370d391c2601985930a961524631907118b6132412c916688e7318c2398c61094310546138097195e1d940f9875503c6151c22c8c6701f631ac33380e50ca229e2239ccaf08e601fc2c9803307e2208c7c8843b0be21284635456b8eaa1d8434986d889431d542a287610a8e14e439986d888e7152c2a48c6320e2316c03f84c90a8a151c20c8c270056) (ReplayFast.packedGroup 6 0x2c829a2c7670eb61d943a99344810b021c04281f48237046c1b882f2a68f0b9c8c753458b86092a9a1c153230a0cf29a0c1e706fd4cfe9618972a67b14ac855532b83ba4caa7b4cf6923e92df62468b7ca67704a45795339865620d28d6c223044208948d647c78f8e477a99bc22923bd1f1e3e391c8a66b211440e533383fa0e3c1e153318412123c2ae532f8afa160c324532d83ba13720a7c339066e053c123485b8ee204a4291885aa65707ac07f53298712037a8f1c4f123c5420e8418558a64f100c26c52c38442089419b485b83f2156443588690f863fcc96181648e9b216c3a65325a25e0e340b8918298c7190c6314c2f869e30ba10bc21723b530be1018129071e30ba991c3e707c613628c2c22507ce1a3c2c548a386aa461411a88a2a6431d4c3af84ef263f17a4370531d860e392298dc2230442486a98ccf7509bd4c5e278900aa62b0dbc1795313869a47fa971c4df25c61362988c51903ca138284bd09723490da63758368a127424c8fa530f82522b82986c803064d4c2e0a287712229473e8e78e9aa613097c1288e0ca60f06042978516a58304a4960530582522bb2981c15306794c060948395218e148c43588690f863fcc0b192ff83a2308a960c39525814bf60948b14a5cb1d4c3af92e4a0cb41942ad52fb82862ce60a28b38a5f308d413952f786ae1b6a97ac205040228da979c83525e3196c976cdc325da3aca41ace9f106a36f2938c89324e14bbe0298484a5db0c1c72652eb8a56157a974cfc902d14b9e291839320d5197624682050cb94b9627886d8a5c7053425d52e18286445296fce9b04be352a96ec1e506794b6e28b8511030a411a858c7792162217296cc81507854b5e3ba855ca5ab13945ff465d8eea19742ae52d38806192260cc20302520e3c60c8166a5a3046c0fa52cf89da1b82966c1dd09bd37e608d8df8a59707f4964c39311594b1e42d8816a58b083407f41cd82e61f4c8d241cb825205820d2c1a50396069a0b5c7c3028605820b3c16b039a059a961c1d103414b0629190c71fea069a3e5c7710f954aee8388fe105814ae628c85389c8b406c72252b581261192955c34516654a7e12e824f1c194a7674f830d1b7928c651c8a311e83123451b4f3f9e8a3d043298f3ea45b01641244e8f95422d4c1a48b3c9c47096c1278d3e9c2736b470983071c45391691680fe9b733a3c6dc83071c894a6e7d8833ca53308148d8528b8a5a1cea944c18b06fd017602e8246a4ff34fc1298d50a49f01649274fc79a9a09447044d559d4e194c7544d439a8635525e7cbcf091e2f7a7a9c14502862ec26fcc37105f137de3298f529beb37d432d86571bf137d66fb86531be9345668a8fc6a4e7039c6c8526f9d4e094c704526b80a2013c19e4835860e391a3f2c7e5106a3f3a927c32d049144e61059138a3ef47dc32b924ea3ef47dc758524f8ca63a6a920c6eb1aed48fe0168d48a10b42142ae522d81961922835d06b1fbe217289cc77922722172052c2131fd502860b7923e8007029400180a0a44b01dc04f521b81920b0232ec86d113219728fbc65b1d3947ce15d8648a3d715a490e4f8f8b5a173443f88850fc220ac7c783f0a3cf00cc8f0d26307e147662d685cca39f094c70344879fc2121a8b3c59322cd1f7e1ee87dea2fb47e48be51cba06247ca280c3910a0142261029088847f089411f513185aa44c27c4c5871f11102e357840aa36f163c91251b18a3a472a8cbc633249d41562489054a1f307fc8ec4f578eee43e23e5c38b0f95346e9018f568b6b16d468d490b83fe242a628c20918a130f628f8c3ca0fb164c83e518b80660fc27dfc58f1f7d461e1d8922ca303147c8e7517985ba46da893c39d224d440e1049102917f0ec445f423b829e08ea8a9c25922a5459635791f6a25f0e348f5512d8dee479a81fc39f207d20462978810a1af07f489750c783fe44b284ac52d21ad040e10f810290bb1de442e5033819640ca827c1db03ce03fa4d1d04f212a268c1c2893ea12b0e1c1c98922a09f263c4dd838d124d40de2c988a89f8f474412e8d509f8316641f8440b8b12161c7ba80270816137a7bcc441019e12126d3c6b7232d35de29190949a67083c8f04d2b873a0a249354d29811202147cc4d2783021452692c2110ac1348e22584609a3f1be468f4d2183ca07740e04d1f830212b429785149a3b17fc2254d1b8bee166c2c5405780ae07d211dc23b0675345603091d11a27096c1308e389a23030424784749a1f030c31a847a9a1b343468780e501d23672687cd3301ce3592686cf1f1aee038c6d34d0b9b7e0c0c724422f8b5a08ba683c54b019607d2678c20302c9242e28f855892132424485858a99db07f41038203140d336657f8129156d3336173831498df0e9480c4c638c7e162a629c52b087a461c2b181db03be145c3ad87e698a30b5405f84931ef24052627c0c1092218c423c4c4d8ef61b62625c0cb0426431a621c63125052c26584848d163530f60b98bf4986f298c2468a74984707fc0d04bf583fe068a5f9c873103e3f5a24fc30718fd001e25281e303d217240038c2324ee127c5f98c511a4200140918bf5038217240028d27032e1d943aa85450a964aac5898b071a1e113c68c8667091a2c525fac7650eaa152c2e4844d08b2343c6948667186e34625f9cc2324ee)) (q (ReplayFast.packedGroup 6 0x1a2e34586870ed518f631e878b2827189433654118b76092284ec49b1097212c413467f8d0219fc3b54ce981864272673cce919ce07d2a07c63504521e7aa01c6a90d4e162a314c3532805186e30d8628a81b18c42488660a177081c85d540b8d5650262019003280f07ac2445405840e019416b90bba17603c2a01c06505ae47248528fd6a8031e1c05253fd8baa4ff2378c6f50de21d642778c4d0d364b8c2048ff0a7ff08a46e353cf8eb61e0431193cea7f31dd49fc53fd8bba3fc239dc77b0e754fee20191c0a7f30824249855ca7ef1a6462653f584520ca29f9c6ab09bd4fc6259851898330d3c60c4b2f8f0a13c42af4a2994522cbc51c82d116a529d65c08a74a7df389c9f6ce3904ae37f29f5c5fb08952c9e2e0876a94532c9c16e82d314512c9e59382d5145d4fa68fc802720de014416353e784420b229f2c20727714f8e1c58391176d4f8610383c4a7bf42ec07753dd85ce0c9a692c683096914ce2998d24a7b7124488053d98746404a93dc3910ee649ec42f529b82a6369c7d9805d25354f5e05d81c6a7ab025c15253d384523aea9e8cf091e014f3e33485db8bb6174c7f84007800e32ba9e6c7851f4543de3bb90f707814f2e2f293c98f0619ba9e3c5f92019286e9e3877705ba28ec5168a1b23e94f1e5aa91f3167e1dbc8fa539795b62b9c1698ade95bb47cc1c38adc9e63065c0cd8dd296d70f8c7984b0196022daa8f9cadf16aa0e3459f4b21870e2c825f1c2bb277d2f863ba877117c52df61678b7c960347cc16c8b0117c214845ee51f3982e306c2908b1e96d72dac5b7852115c92e0e5c191f2a70700b41f84d538c02354a8f1c609272d45961009382a21b18d48864fc1805e3f0285ec78523c501762e2805ca09305348b248118dfa20421d0c3a120911e8632390bc89ef14fc27b46f38a861e8229bc5370de53cc62de858a8fd71fac1f54ee788b60aa26f0cde11dce0c1c7985343a6863eca9e2d1cf1c612e5e55484e5172d4b562018da69e5f4b546044ee597aa2bfc28f8bd29bbf3cbc77283071bbd4f0e0b493c1a14a0efa9dfc051048d143e048850f0319406e80d8246a77b0b2c16c8b92968705cc0b88b42a76f4edc6a753bb8b7e09129d3d3bb27452f6e2728bdaa5ab4b54566527f828605145d74b8397060b2c16c8b98a1471dd48518660a11b49fc84651f3a74e2d42599caa1152e0b4c5484b2396662c8c1698b3c9aa716fc8f94d519aa2354a9ddc89f273d4ee6860889f274148ce0419232a76f3ab412c8e0a983f01f460f530993c626f424689daa4ff4c2493f53b596522d341698b62a767166475953b1922627bc27289fc92af23d44ab84e512b9354670782591d6134fe9d88d511a7e095c6a253b1a762098412a8e0ca76337fc12c8e60a75f165c2c98eb0848f16fc12353ad8a9e2b2a846cd41211a37f29d5c15b1bbd4ea66a38e7304b238025c1cbdf059e2e0a9d3cb6d05a62cb2966c68f25994e5e2cb9008a6a318043244a85a72e2a12856c777215a430a542ca8526a14e961058203121d308e0b9851f18454e8e3bb83c6a7431ddc33050a78eea429a7efc20b0ef215747ef90b6a73f1ddc32f539d887a12129cdc89f21814e661f183e1084d02a614580a905454e5e542820303fa2a2a9cac28902fe0e741be539385120e7c15053918dd205cc29084fea7030bd44b352d3822a1a425c3c5bd25a52bc61d482a8949b29345788395170d4d963b387650c020a549b2808d03e93686151836f055129369c082dd149935ce6d080e31ae54e3e111829ea71b0e5452f4231809608c29c5d2350545294e1d3875b0ea614dc9bd4a1b943628741c68a529ed33da40be4b73a0ba162a51ecb7314792c161c4838b16094e260ee83d2834f04a40d34a1b870e0e4c50d5387a5fa2b329c2c2d517214e0e10181f914394e0652682d117354dfe0fc937d82524c929b9c20b0ab949361d2924c8c5318a42c54b7396e60b749b9537b8c5a1cfa926c62d0f692e065c0924d17ad2e0616e8b80a59b047c25d4b7396e62e8a5c3cb0305aa2baa528d2cd1f4529365f182d5170d28f65268a3d14a12dce16a8b72a6f30e943da537787220e3c513537591d60b4c46c537385a22dda51ec2d314792e061688b9294b32e0452c8a44a6e34dcc9b84b8197020b541688bdaa6e74dcc16e937497032e0416e8b96a6e34dc453e4a759486295c1698a7094b329641698a74a6e72f7c1688b98954b4dcc5528a0d05a6282a9bac2d517054dce55e8a1505a22aa29b8ca4705a6296a02fc40700bd4c467f581dd06753d0e3ad875f262137967a18de5061e3cda992c2e726494dbe0399332a127148c849536d8ece1d9408b92d0a6d70a3c04a50bf842a42fa9b4c77707854d9e19c826906794d96047935aa6c704d40904f4b8b7a103a7a4cf4b0ca63d229b0c68505ed4d26065848497734d245dc838916054d7e1bd935aa6bb01649a24a85841607fc1028a84a6b7180414a535980420be29abcbe316060e345dc423b84763e2298cd32326312bf61c1838f07222bf29aac1f902524c929a9c2a305520e7414a5351957607e4580534f84460a8a999c0b701f9069e1c79333229e069a9a5c1132696031a9a6c1fd071e4ccc8a7819ca2a307f41c7915126654d2e2c382f6a6930e3c1c18afa95e34d24169838f07222bc29a4c38f0722) (q (ReplayFast.packedGroup 6 0x2b3498b8acb02fa28443c386251f522b0424787f706ce0d5c555874b153645b45438905120e188c83d8669159e2a9c9dd8395059a4f4a311c787279e188c7ec905f0d36419a3a5c2a521ea2b32152c2a5262e2b2a3a3c74706d50a968b68a8702fa28440fd84930eea1fdc3a587b5283a025c8998aa7224a2acc8b68a8702fa284424987cb159e0e243fb8787079e0a941ab82e715551fde8b68a87074a0e5c56787cb15651ed60be8a11092645b454381fb0e9650746288869154e3fcc8928ab302e20e245fa474b8f0e45b454385230e962b3a3c6c4f11f451d2e28d851f15921bd49bd43678f160f3a152d16d150e407c565817d142218b4152851b0a3e1ed437a8ac8854b05c480a90b510ce025c40382a504fa0d9a191c3a528410ade1838e3c82fb0adc3c3821320260e5c7f68ab315560b9c8b68a87072a05c4375836b100e22bc191817d04fa02dc3a58acd0ede45a48fa474b816e1894151417d82fa0c961098fec82fb05f415bcc6f159d05f6555821322da2a1c3c391dd20263fac54d8397067e2acc0be82e71016203440187f7056e02dc8438aa6864745b4543852306461e3456543238a36148c8558aca856f08a4191832503ae1d2c15b516d8f0e34ca8adc5710afa1a728abc2db045202fc319879f221e03c25a4cb7116aa2ba4169838516620a245a4511b86ae1ab437050a185aa18cc3ba93f909264282885c1670406456a82ec75f277e0cea04ed16b013940a623193eb08d5401e2c993b29e87014c0bd84d703e93cc6019816f82de000a682c0c701fd33fe11193e699f33ecc3f64ca7876e052c9688c8b8d5a0ce262bc031032a028a61fcf9d1865303e1018207142522a67988d7f033236623e9c21f00fa1e3a3a4d16d11511c2e260920e8ac319d42554541830a048226acaa102522b9a268c1dd1fd5112635584d8850f0ee4322876a839f112414381cf0a8615042758be48893073c2a1853f17ce0a1c3c292ea881b06247a143fd806e1c2a143ccff039f0ff40e7917b050e322a1fec1cf0d8e0ff2143cc53050d0f3610983cc850f073c143853f0a8214f43c28c0e850f073c3a983fd0d8e502a0eac2150ac1073e1fe8d05039e1a0c0ea8403194d075661f853f0a7a10f460141cf9a0a30fc29e8287089210344ed81cf18c610f426841cf8a7a30fc1fe9029050e16842ce9007181210f41fe85a10b4a146c349874903aa073c29e852f0a5a11945898c0b012e0e543e9440d9a0a0ff420685a50b3a455a206cd05050e112461f853b0a7a276c206444987ce0f941f18c56881b318c2068cf90dfa162c22487e703e213543b54287987e0a1a814c53f0a7a30fc6018d051f6f10f42018c949a0b322c61fcc3f09d63e8c0ee81df219130fe6298c3e8fa71f4c8144cdd875210f463c4cad83161c041bd41a7869e069a620c6ab09de400a26ac75909aa3372615c3e50b4230aa1fecc41195a3edc975911b1f6e32b462083fd0a861d443a7932322164b142b081db03ba145c28a905d095a26f468252c5995a14ac7db517b8ea61d44a04440d8afa16042068cf8a237150c2a08be522173edc6298cac9f6f33fc2a0853d1f6e446c67f8c410a8214f4885511b99fe32b462083fd0a8214f41f3911b19fe150429e8fb6a2372ff425689db19f1442e66d8bfc9f6f100c5fe4f43830a009a682c4430b1533fe2a1853d17d133e66318483091211240f586b30b1533760f3847f0a31336e26d84d903d61d7c2444cb9a79a1aac9964cb3a2360f0a656cc3f18820a1c2a1853f195a100c5f3477f8efe14c42af4cad8a8614fc65681dd03be137c3af848917cd32b67d187510ea6137ca0385430a7e2f9a653c483090a1d7c0f584e0992b120c242875b22f531e60c5910a988331e462083fd192a150c29f853d17d2276c60189df080613447a184ad18c5325663c8c8b8a8214f45fe4c7989d630fc2758c530a8615045f244d189061f9c268840d03ce1bf428c4c579e86120a37ec6f90dfa162a620cc41087a150462b854317c9315e620843d0a8614f42758be89883310461f4c4781961222620c53f0a7a13ac60145b78b6e1abc2c54c3f8a7e15045fd4c3b8f0a157a615c5fb0b15163605392c48a4b212441c44a78f0610de35586d887fb0fd464583fd0a8614f42c683eb104a212424a865b18f10ff665c83fd094e166c61d85251856209442488231f22150c29e8cad086e125c0728c4708aa325261dc58d115230aa292c82910c230fc6208525187530fe41488610b1a32b4292942701d2336a253c58d187e509c0748cdc87fb32e465686090b4e32b42ba858d0a861504659804300a60fac4118829105e3e44427886107fa10dc253852519fe33e46828ca718ad32cea148c570072178403a4c57995a150c29e8c571f6e209442484950cae31e2656ccb3195950a606c858d284d129e29f85410cea129a659c59b1965509e2a1853d092e212c1f545258a7e14f4292470b8116009a044c089004d14963858524886f150c29f85f1086d50960cb8526a84704540134b7387c20fd45b942878a7e14f460140819f0a020414381750f1d50863c083ce887717c421d541f8a460e4c881541d8eea156a858c20b2161506e34c869b18c550661db86ad0ed53d767ae824aa82f49bc71a46b38d66137a721cdb7060e390aa0ac68905e9460e0b8918302f9) (ReplayFast.packedGroup 6 0x1cc20a869b16932d241f190710d563dd426e84af0a72348a5a4d02b07c6100c5a484611f3614e491481851ee6146425c8c8a96931b7c1138007043219ac23e847f087a329c29c922908d63e6487d829723ee14e409a8bb91ca239c46da8e6f02ba2a2225ac4190836014c1f18b4900e22a3c13985c5201e476c3c381df079e446c37092290ebe1aac35384871f3241c40498027041e07740ed8135072e0bd4090843d096932ae1d1903897772eec32d8df697773d4432b8f54969350040298b4901562e8e0098074969f124c3e54b498832106c3f68b2b8f0e446a558c41b23ed28e60298074946b05746fa4285850a0d141a08abc910f4dc455284e514b122165388b6305ae2f5a426c2db05ba2d32266c14509ca05a47e484cc90870b642e88b0515ee0e545dd4089811203fa2f7cb4915ee0e4c8f945d19e123d22267c143040a139435284cf02d115565b38b2b05a62d3a24dcb2b05aa28d21fecb2905aa28ca171c53908d50a16558834f174504ce0558021020a003420a841907f20a1409980e707fa3a0c73e8e030b5a173443f8885110e220c42787ad109a1ff43c880030936126417182e1243a3efc30885230aaa11b41c98d0f0bd617bc73b8e7f1086112c44984f30a0a1c542b08e7a87fb0fac1fe88251c1e1e4c8ec42859cf2381c1f585ad24c504ce006841502660fac7418e031b1a16b42e6887f11063e143f08791050a38642e88e7f0c221c4414b8e668ba317344418791082a3efc22a8e76826720943c985d08157003405581330b2628e432d8cab26060faa655c0ab1472196c0998593001a383c2d685cd110a20ac8c58d95011238841568f8e947302ac0998e9d0b2600343298e070b5a173443f88851f0a1f8441582851c3602248c58d8e87fb194c2c99303231508b62e086ab081d04ce20a81331d050226111805307c600dc04441338156194c2c7841b0cd6003420a81330b5a1734441879107fa088c73c822d1f7e39da1fec00d0156194c099858f0b5a173443f8f850fc20a1420a8e18850b0ab42f9822f00120a12116c41500a60f8c7dd8e190126009c0388b628267105470140ab801a106c335841500a60f8c74091f71d624ebc1f588270f22183c7dd80ab0be2387c037822d1d2502ae20d8e9b00a60f8c3078fbb0be2387c749822301260ff40138d9300e2039c51c400d882a106c1268dfb239e38149d793db23d60fac41688270f5e1e440998035001a02aa116c2230126009a055c657083619ac02983e313c608b406c806f004e01dc055809f1b2508b603a822d006e0aa22c6c40f0af6112a116c65714e23eec0738e1f052e364a006c021020a004c20d84151c0a04cc01a91cf1bf64f6c9d78419282e4f9c1f58825109220b410e865707b219ac126805300ea036424d84990a9a11b4797814d279e047c25791dd180a2eac114822d172600340648435058e34745c241338836105470291cf1bf64f6c9d78419282e47ac1f588251092208c4278cab195e195c335824d00a60f8c6e1803900ea036424d854d1e863a8c09981131c9a482c25f8f2e8267370c4f18133004e031c2c64f4380720f8c08a8f7b13c63cbc10680c71e854f9e8f5841b1c1947ae20d91cf082a38146fd93af27b6195c1f58825104e1e4c3c891eb0b954f6e75882531c1d4f4e356833ca79f1aac26e53bda77a2dfc1678bd6a7674ecc16682cb14ad4ece5bf82d7148537ee6fd82530836093420c9417239e4ecc14d8e1f055a00dc83f841b0832117c756854f0c4a02dc458900b17214ece6fd82530836105470291cf1b2600cc1f6882d0f5e4f3c73993b30532387a9e7c0e70066027c001807f03362e142298eac9bf7106c20a8e051c1a164c1f58823105a20947c287af10924f3c700841b1c1a473c20a8e0527a637ec14d8d850066039c0b7809f033601fc705845317094f4e20d84151c0a473c20c9417276636149e982cd0206115c5c253d39c1a196c24d854f08be382a9e7c41b1c1a0a646fd84151c0a164c1f5882d0f5e473c14e8d85276700cc8d54d05822600e4112805307c603e403a81b3036e34129bdcc790a7146ae07392389c0b380c1298e80970b3a4c1298e0494bb160c8d54a4984a6364a458c8b114920b341658a5c9493292416b8b8489630f8c204814d09ba12c42c553699bfe094c730477d8efa19ba996c68318554c0e41288270f261e448f585cc82df164c073816e956f05f455b52d180ba1fb484f8fb920e14b167d88fb8a49703241634fcd83fe147c2ad48978f063f3232fc8970cbd477635b930293a7274c81b51d7a49647328d5c28d1ee144ce1c582e7233a475c8c744a3808e0f7c417878f0946483a67cccf920e1410e82185cea223092482080551f3143b63418505097542ae0608543103220743e187b703b205840c8c19101d93cce1c290c2834705c41c681a2839b14840e64c8f8ae6160c34e4c29802200dc8764a5f94be28ec16e8b5494bf0b6416d8a5e95ef2bf45828af697eb02ec0e24a1b8d061a7245cc81d108a124431880c122220304248881d10361edc44c80ef281a025c3048466901b0b9c79947f7800e19fa3ecc2dd09224ee23dac03928451d2e1d781430fb119a650d88b9103e4da45aa8a2f167e46ac5a84623800230a41288c7686cf1dcc0b98521191d0a9606093da82fb0a9456685e3054a))))) (q (q (q (ReplayFast.packedGroup 6 0x3422285c2d914ad13361d4829e892b40c42c585fd1f3111ee6538aa0823f014c2e28221010a106420d83e300de01cc02e80c9016e413c08f802722fa0a2c3af87530c8e025467c932d0db10b8658a8bd718124b9c606411f80e6017405b932b00a6088491585c5201e1fb4042841908f6047c67c8f9b05c230ac35886850cfe1b2419c448785de1a42170c41900e61fb408f805d00de032405b932b209e0f8c02982212456171480780a7083604d4090832b0dbd047e042807300ba032401080b701fe08540fb908707c6014c11085c508360fe424e87b5023e0b842018f9b265a189403092f309990b86110808500e601743f68119083241c435b82e088f701cc02e8221010a046420c875f0c8e41c4170c62b0961029e0bd820d03ea03fc0538f72835f1dec37041338a0a14e208cc5f70bfa42e2055c7710a463da2042c05307c62d2424380ab00de021408c40e19f3633e2042c0e1015601cc04281af0b8a40049278133024202dc8274133835e02142e28ceb065e014c8078487015603241dc8b49083610641f191c7042603dc10682df217243ec154828d02660ea216fc2bb054506be55880ab00e6106c335800d16c504ce0438c4c81c3121c05590eb026902ae55880ab083214cc09a80e081d74d5c0758afb07262f2a075c385164102ae20d8419010a121c0d780e10246014c01c807504d202ac1ad810f022a464419f866b00c229c407581330f7e1f0c4008819179e0b7c243808504d202ac0898111070222f415480bb083619ac5dc42df867e0f0c42e88ad0e862b5460d8359279e4e4c5d98f5327ba2f22099c133091e2b540b081450286304425a8bb282672b0c0b0814502862fbc25a8ba481c3121c042841500a60384126800d0b8a493c675900f065e04cc03a8011002600dc1dc912505520a8c1d183c907960ae45f1876b03ea0634285846a8267106c070866b049a2212070c08501c2106c335826916c503860d784870556021419f841b082a022c20c83f90266022c7538eb11b863a0401a83ef24ce20b441288271d261ff4424879105c20b7c307861101d6039c07085ed0ee6364c22a8ead0a9e1c4424a83c3266a11ea0d7c085083606bc13491f70836105404581331d3506be0298ba316b6121c0428b490836105420c83e30156089c2e288ab055206bc1e4866b23ee22120d7cceb065e493c11383b905460a3414482b917c607d41ab82a917be31341d481af08d52f7e364808728321fdc1d481810e052d6e0298b5a97b72af45ed8bde96b700dc03a4a9796b6123c5b64487883647dc0428487001a106c3358a9716c5343e37b9378952f01cc042841b0cd60d6c53a4a358d4a05149749106896b477408f8fb2890f09a402e41198152009a044d1910fce032c51440859692106c20c87a10112348c04290710dbe01cc8fb82270b8a12d433583e3023211fc53a8235213e181c0438bd7181a2b345d58bff040643ec3b9834923be2f0c400838725b1046620d80891a4602148388073096a19ac7cd8a74810b022420c841b0d561b843c281190176021208cc089082a01c408c83e300a62d2401392b50545046651a841b0832105436f808900e201cc8fb8d23096a2d2402983e300c20084243817b152e127408f81191916343c20186ab095e1b843bd8c8f21e1343e91486df044e001c2e2922b0cd60fe47f081f503ee0844266cbff17ae2b34604834f09992a5e36f91f7044e001c3d0902b0cd6343c54b9229154a50643c288871cba0d3c5eb4a979a1e1b7c11380070b8a48ac3d0866b046a3f8454b867f0f0a34a254bc7a11f32343c3358a9703ba4f34694cbab17ae2b3479783491cb9121e51a841b08321b7c0448d23044e001c2e2922b0f4240ac04293cd0f0a076c0ee81df0dc219fca0c855f0d5648a42438f9924922a5e090828905e928d604480710836106436f8d23044e001c91587a116920f8c09a813700420454089810f1a1e322c838922901aa418c8dd81b10551022620d8419096a19ac044803900de2a5c51a91f7194f285416b8abc946b19ac51a8884952f19ac4218b63146b355451a8f3e9087282454b82dd1541022669187ed00ba106c20c86df044e001c3d0805300ea032485c8843041a329c04448439a46017420d84190f42014c03a80c90dbe089c003902b0fda50643c288429a47106c1398d229087210c5a4c221004602aa421c41908361e840428b491a5217144214d2988360214691c66b001a47dc5b14d0f829a4f3a421c053201e106c20c87a1205612d402e87ed1f3250643bd90fb1a1e12d420d866b0752348c42188849a470ea433585ef0ba22d8a687c41b08321e8481594190ef6014c1f1806f004e329c1d480f70551330e370877b0d392d2620a83e30022008405585c500ba330c69492b51f311e863af87530dc1021620d84190dbe09cc11380070b8a48ac25a807304322a3c815841507c61e84042877b010e1b84223875f0d5a1aac24392288f43106c13985c5151e106481586df07c62d242b98c8f0ef61b8435686ab24521e84838408ba75e3a0c2c78e80810f1a6434d858a810b0084687808b010a021c23085390a32135c9304d0f88d6119422285389693106c13985c5151e01cc0388419096a105402983e3004e343c2c5940327ee2d22687c3e300a601c420d8a8f004e106436f8273096a) (ReplayFast.packedGroup 6 0xd6c1914925914607ec8928097133a26144928a03179e068c3e4880712570b9c8974925804a0f941f38c4b074a3d6c4fb891102520e24524492187c20f942308625123a27fc24889c4923b123c24989c891e7247410b9125004a161c45182fb124224941ad832311e625041a282e7179e3cd248ecbb312562c8c1f083e5123a118404b86090c4a1f8c49e893b05b64152682c3e507ce464c28881e719d71d6c7cc4ca787ca0f9c8c9851103b61d3c1e94c4b87ca0f9c92b4c11933205b48c94bef8a862f7e1738941004a005c48c8131028604a41a293291b9d24de49b85210a4627da49bc93b0a3a24da5e7cbdf127614745e7893697bf148429189f7179f464c0ed91da914f436c8a388a6979713bc3559322979313c43bf4bb9871a47d25d9c64707c60f9406a848a974b178c2144ba384160e1c8d84b5ba29a443c89d4b4989ca2d2435589d095bb0f8c1f38143028a2b725a4c4e309ca4c8c4e84b3181aa3e5a4dcc9b920ed2c8e1f083e508c52b764bd8f8b13a12ac60128017026e071a524cdeb1be213d46f7494386ae0f3a455c3570d5a0ce40ee8fec8ba715c42be85d320cd129e2f184ef094d210e3f691908e5b1cb46e283051b611cb6181830f1c9d12ee3b5850d09751c8e39687230ed519a622987e68bdf212c24c45c1840a082c55e45559ce6094c70044bb8d1612ea1fec1bf02fe495210ac18726d505ae0ff851f20c9047e94f9368816729246c240ab9c863a12044c215279902164b1894305a6252a006c0850c4a0214316811f001a02ac04480b302d6297c5b8416b823e003405580890166210c029811f0112464411680ab016600340428419083601d40098037007205ac16182c70532079c0ef81bf22ca077c9e681eb051209f430483fd0eda155436f833f0b8217bc1c98adc8bdf0f0c40a880722460b7451945c196a62d4456f91f30a4619a22aac1eb05120a64364833b0bde394424dc34f25550ff636c86e106ba4a8419e416b8ebe1d4c2fb87a11e961b642d0861b06b902ce04284190836032408c82c711561d7c3a985a10db10226055811f001a021420c841b00a628a41fe80890ebe1d4c2fb8b871e96435424d4089823e003405583fd145242f45c18b330aaa43545a680890a360e441a78d032161022608f800d145242f45c18b33040a02cc5a6932b209e083403081c50382048c6828089067a217c1a78b2302d620622aac0ab023e00341fe9397023e003451490bd1706148c599820500c22d341c9885f069e04a440c881d0f861f4497f8160893728a485e8b83272e2ccc10286090dc21b6419f8693169a148c964839324e2205a1fecb3116e20b4c5aa4089823e003451490bd17062ccc10280850832106c029806107f2170435686ab0d4e103c591835d0aaa022436f84e5185628d41a7894a8157047c20c841b00a61e1c88d80ab00ea0044009803707fa0f4c0ed81df09361d643af86a7058e0bdc1bd92548937021420d8419023e0ecc3c380ab1562014c03a803707fa0a7c2fe83d303be07740ed81f7079e0cfc69980150022446c805800d082a01841fc86d90b422c945a485bd080a0b1c3b592550e0240a428d8ba51522126c0a28b2d0eea139451a91151456124459a4b2d946e0b545964b4987c6162c20786850cfe1a048c8935e964b0f8c2049259279d0ff65588053015601d401b80150f0e10641d9811f001a021420a841b07c60e5c59283fd03be3fac5a48b5b0db12d260f583e30d7a2d2424088ad279e3d2a1fec39705321e1c1d982c107fa0f2436f86e10f4219fc3558c2b242d0ff63c38d3320160ecc7f5833f174617dc3248b8708fa118c28d83fd174b2dc45b68aa116ce4bf49564ba387c62d245adc6a710912d2636c8b010ed6168433f86fd0e052c963c385710afa1704590c69d0db12ac602980ab00ea00e43c384192016047c00680850c12106c0f181f30eca32bc62c83d3058e0e04699839709aa2ac432d8a3b146e28643e58a2c81571e1c042821307a602ac0f9829d01fd02ae0298085042602ac590875f0b82103c06590e6964302ac04283b308321e1c20d80530db216846258f4b0cfe1a72055c085023e00341d9841920161e1c20d821307a60e045b1860907c6152420484030d561b642d08b0127b20e5c4558f9f12ba250c4b2891b0156251a580c5f70bf21daa57dd2e714312b564a588cf05a2250a561c0b700e902ae375852303fe02ac87282ad0cb63832558c2d516622cb4592924115b52a4654882d5141122ae8c8841900a60f8c037931b2436032414582c7004e1d7c2588f4a8c3710242f6c6b72685047e042841908360f8c11085c50fda047c30d86b127ed047e08f86250109047e2f6811f20c2021420c841b115633e445685c504420f8c44292f30d1e212245ec84305b60b6450648ad8b42286a455c5ed20e2106467c87ed00ba44947d883571f7117b6042805d213e0a6406a864721f63e6c029811f00ea00dc00990610b8a48ac113822108360f8c86884531092071c2f692a10fee2cbc3c386c9110a297c7b1865b1d5a2c0428e8523092628822f6c053023e01d4009805d21a217b48308037010a3e6c22981c7031a106406a87ed083622ac36f8357165e0862455c0530b8a403c3f6922b03ea493c1988966909318ac30e858a8ffb14e4814466ba4e63a5a2f6c053023e)) (q (ReplayFast.packedGroup 6 0x8a42378ebc87cf15941f388e88acb13c42b243e7a17a277a0b4cbcb003e15fc12483e307ce40cc7d290bd0aee26144b6822902d115de47b85e704163f5c40c87c3100615dc4bf90e111f915de47b85870aee16142bf87f512124cdc47c47f591ee179c8a543e78bc60f841f18bb282d323dc2f383e307ce271467487f50f86200c8ef89ed0d561384488813d040605a2194c91d11da13444c48955112e23dc2f38bcb217a27c448a89ff0d4a05248e487bf0f86200440c88710651247606c9057123921c6114896f10e2068248ecbf3123a179c9cc84f11796255444b88f713e227fc48a86a5029218a48e481a10f7e25bc40093f4923b13441f083e3174a262244bc06117e6279a268c4d1112e01849cc86d707c20f8c21449198ef226e247fc783244d225e268835911fe415c85e8357135e23dc2f38955120e279c56e89df0406225c3bc91c912d61f0c165915891ff13441ac93990d9e1b5c4aa908d0656009400b81371a85236e3bc89c889a3279c26888970bc641b4495895489a323fc87a891507c60f9c7c589f1028a134410183bb0d5a23dc2f388ed12e201840b48bcf0f8627fc40c8779222a3f5c46d891c89a326bc3c381a1123241b42688b22923317a413d89af0f0e27ac3568587004a108c36d89190b0e15dc4fb869c9207189415048f7920623fc47b490391ee17a41f083e3120610a24b8c3e307c217a421449039406304448885e900c2280c4658903220a2452481c2090bce0f8c1f2877527f225c4249886d17de3ddc481897701e130462f483e107c613c421248f7982223dc2789057273123de60883e107c623dc2f18bb3a0ae10a247bca030bce23dc48888cb122a4fe4249820912e21dd44369129113223e45d9890317de18c48bf4c119822280c1a688f698230cfca0089ae97e70f841f18ba4949311bc74942798bd209e2501ca03067e161c012834f135e1e1c7f581dd05f2322c5244bef8182123c847933097bf2194887879e94070d3c5014bcf8f0a13c498f4b4989e247b247fc5e911fd2c8e356833a95631dc42ac4a49868a25ea501c33f135e1e1c1cb83ce93ef26bc1cdc39b284127ae2f3810c91ff0f841f188fe93af3e3482c49cd8252308a4e4cbf326e526e61029084934b0e64335498d828a33c2405d30d10151f6631887d88bcf179c4c649a189d221541f6499d85520a8c1cb829493331ddc169866292e30b7416a81a111f1179e27189708acb0f841f18565084e10942f3905692e342f44b849978726469c8a7885e932701948ab498d93be2d244834977817a12124b8c3e107c6109c21285e920ad25860b991a692931ba43b98714906f38d41278e088f371ab419b470d88de462c41b92108cd705fc1bb45678f0e404a21cc1db0a310f5e8058538877b051c2499128821b0f5c21c8e6f07c63a241f28e9107c239f40128017021a364403f83bd0f521ebc7c8882d07e2159c03f8948877b315c0518dbf031e04c2086c10d1c3a0f5c21c8e6f07ca3a441f08e7d053638d475485970be20fc444688270e1a1e44755860f1aaa1b341de8e5c88730f8473e8025002e00cc01a8d9119aa36fa1ebc3e11cfa009400b8961021a387414b8e3507ca3a446c8807f07c239f41f6882d0f5e19ac04f410d87c63a241f38ea107ca3a441f08e7d0b0e00941eb821f010617d43cd87ef20460d7c17c8e4906c239bc4b8810d07da208c7c8884f0f1e10e41fd920a92e30f8473e8025002e258601980351b223f2c6df479b87ca3a442fa808307c63a243cd8949887211bc74b482b8b2e17c43078889111e3e444158f8707e1236e5d988da877b0e041de89af12831e1c1e7493d8a3a4ab249bcfc507e116ce3ac874f0db908c62d9823092671b6c3ac873c9257047c9f7492584fa0a9a490c4930cc518f605b829e834306844d782130c7a084c00f857f23b63fb4124921b052e421a47fc073085106864d781a122da24ca3e4c39913710fa6100806507d11e06107863d8f0e0f4a17dc20f23b506864d7878111c2146c5d98587004a0f8c1f381fb0c7a449447f82fb05f224ac492897712e2150c060838b02520eb40b881a10f921e7409e8145124225fa495c8ab13190bee47f912511c22ecc012858706320bec0c7892b139a2fbc4d2492b9256265a3ebc143075e1f5c8d3492b83f6146c9be48ff91c22ecc47f80c1120523fe89288e111fe23f4492c587004a246617c88aa91ff2ecc4929125123205c447f49258a86240a48cd125075e07ec48c88ff124a0764407892a924b161c2bb85850afe0f8c1f3813d02922424490c6ab09c11f3e27291148c7b26bc31e89af224a1e0429888e10a362ecc29689df137e03040be89d713ce265c56e8b4902e61dd41d68f828f0323844d787cf0f0123ce6a893b70e224ea23e7c0bb07462ac23c0c9af17662c8c04b912511e624943f18921127a1f3c4f5801f0afe1e049268323074a0f4c3ad81df058e0d5c12447cf926e18f43e7493d994e0a5c68247cf83f61f3c0d18949133a264c4d082db23691f3e0fd87cf1fe63ddc43490c712c227144ff80c105b603ba492c217114607ec892809717662484492893d132625c40608941127626924a0c53d218e21a44398ff312820e0465388ff133205cc3a54941a1f230f4608493d9766248489280250b0e228c17d87cb0a7a24ec5ef898c9277) (ReplayFast.packedGroup 6 0x88480f865509ee234415388ef140a0824249877522524fe448b806509ca455c4f991dd13150a9e46888e109ee407c32a82a711d6197c4fc847b133e0894489806506a20e2c6b6856305ce261a32fc209017a02fc29e822504420d94489806506a2197c6ac879b0452261a32fc913017a0ec41128023002a1b341ab8d43130e048c09881430f9a19ac0bc899e8637197c8d242a7a03e195447088d111be02f416786330ee2088405f8209092644a480a90c723ca146c1538097226203bc30487b711e6227418d42a7817a02fc167863304460a9c3048661113a1edc1f4890d11e2083c8a448d189ee407c32a80bd0446233c4b1896505aa0824319849311a2251c471891b041e239c62888d72145239e28d851d12b206045fa48e38dd6088c1c6852302e235dc85a88d78c124f52468c493118602f4112821b044626940a390c712351c6e1ab879a8cf71b5c8054281850219ea32aca010caa0894111838b072a266c4d289388cab239c32a801d002a01d46a3465592ba0194487456386ae35c227bc22312050ebe04b88d086cb088484643618ea6077c7f5431d8eea18c484d914c86371724331414981764d3a05ec969063a02f498d88f70ac6123c48388ea817b25a405e931b11bd02f605e831d11ae25a41128221044647e416087530eb6079c0ef837f0292251c4a583d31a660e9448d87cb12c905264b480bd23f21d7c8d6822304420b040ef814923b625ca0a4c969017a08948fc875b0446088416081e706fe052448e898e8293088c11082c103be476a05ec31d0412036429e89690caa0884111877906ca052416e836111f242dc1d791f905821d7c31780bd235a0c6c4ba436192d20c741b2814905ba08941118ee106c23b4a0a4c2230ac6241c0a48381070e1c6c502414981820824110822323f20b043af862f0eb6079c0f591ad130e05241a4891282931de41d5885d216244e440e851b09c6211423c847707f210c426f851713de27e4352814909ed0d964b4831d06ca0894110822323f23f74160875b2682267a2b1c6550442088c7ee89c686cb1de41048655044a0b741b290b3216e0ebc4c8847b1382147c28e89290742272a1d7c51b05ba22e21b2c65504460e044718991271e0a8404b860920a90c762b189690caa270c46b895d120e27f43188543044a0884111931b23f20b0447388f70ebe1d6c05e81e703be46b41bf898313360c6c8ed89b486370ebc112822104460b743bb82071dc23b4c75f836306ca0c6c18e9072920f08841118fdc91af25a411082231fba25a432a931b122a235c47b88eb091e271a46bc22512d247e43ad822304420b040f3837f0ebe46b498d824d002a41fc718890705b6235c469891d85ce391a483c22511d6267c4c38907122524564b4931b0ac627f447382db11ee38c2488c9b5120213944d84909818242ea483c2e700ca35ba47bc56312d2195448388f711cd241e2b189690caa124c24889c291fb391c72c82ff1b7923e688190b311ef123446e489fa73e227c94048ed93b624bc28f89d491d3080c1a9810c91c70894111837706f2079c3ad8cfe91c3007400a80748fb3081c3ec48af870e4f82377c3532809195606a864719fd158e4b491f90ea61fc44b491f90442088c16081df0ea6158c4b4931b23f208848c882231fba0b0405e81df044a079c3ad837f0ea618bc28d8fa321be14ac27589bd11be238404b89cf12d247e41108223058208940f3875b06fe26542a1896923f208841118fdd058202f43af91ad0c5e0eb4471893f140a262c4fd81fb02e2124445786a502921bbc3ed865520e5238e1d6854312d247e43af91ad0446088416080bd0c5e3f7437589d513c624bc4bc81790ede07ec8c448e1939e24bc4ca934f0c12278c457c9e902e20eb40fd85430dd61dbc5dc88b7115e21140ec88770996313a46ac631091a4e820e6c22305420a7c304809703992346304934e8c730894111839f0c71232e1838e74917b02ec9c748b18b1215e434e48a98a422522335c22504460e743354897812e4d3a442c3a70e8d21c61d2874784461c6e31682a08c7b088c31e4161840201940b043278e8e0c9a23dc18b08f51c6638d87410e312136175837e900316ec13690508feb13944c647c78d761b1c3b545cd8b26012c90a85cd091a24dc44d46a98b2638e22bfc0350afd179e3af87530db1161e35485c68b0b00d4084857fa0420fc22bbc8a920d1159631d93c88a1736947a381971bd913460ff81fd03f6296a23dc22504461c041bf43e783fa07ec46c43e58c761e0ca0943e3916228a21f0c391071e2c5a194c885109a142c519415982b205746b241a199da0efa086c7772509009645e847a802f179c08684f113be0f841f18017034210a40308025120d06862f3810d11ee1b5c72c4017802e0f8c1f2848d092623849a489be82d3124c8984025802e1dd447b85e715ba445200fc35b0bca09ca00bc01721ea279a00bc4d1112e255448e801713ce007c2bf824911ee179c1f183e51796178c012903307ce2e149e2897b120e27444df820508de28d2012c5e3003e15fc12490572119005e48e8955112e134447b85e706522f2c0b481a1135e0f9c00b88d511c62344465814904521f1a00bc5e30f06007c2bf82490b0e00941f0801707c60f9481980a5084a0bdc36793c5026e25ec4b589bf1b72))) (q (q (ReplayFast.packedGroup 6 0x894110876f06ca0f9c0b886eb042e231c0248097269e18248cb940d228a227434f9187027a0c8419e89828b5f04a46d743e7842e266a1b2c3e71336251c1ea88e10cf60d921f3c0bd0ede02fc16a8633003a005432a807507ce0d942e48663113a22543db8ff907d2243447d43e7831e008c00a8131044a251447a82e70252373a1d7c127031e0ea40e6421fa7ca0ebc8804127824e18e44f44127825a1dbc23d835f017a18cc32581cd07020ec41cb865f07ce049c46e88e511b2150c06181730dd2148488e83c5114e183440e8815102621147fc88772132443489d85af043d049e3b7847b039a0e04093851b0a4226cc4e088b927c1049e1af81271355087e33c821e824f02f405f876f0c6607341c0821b27ca44049f0860b0132026c40e88150fa21edc4228ff9024e219480e82b5008a40bc3f7879907b6313c46242af839a0e0405e892312d211ec1cb893f124e0abc16890b28f6704a46ed47a7844208948ee89108f2b44fc886913b19d22434911883f10721e9c418924709ca3f3a13fc6250291068e1d181cc825b27d44f1404982e207ec2a180bd017e07341c083b1043603bc3ed87b10f663fe440388411fe644ec674912f227e068c0ce827f00920ba4290812d0f2a20ec91149f593e643d405e82ab039a38c41d287898f122b5416588d88f1302f415582cd15a919be3c485e325ca19ba4f9c8b1044a008c00a8137106927c637c84b31a4d277e297818113bd016e2ce869c80af016c02b49ef8bba17542c549ed8eea43124f5c98b0381279e0bd81c093bf083484549d5844e170c2dd800693a3034c01349cf82e6426496392ca9393124c1049090938f12447a049c589b2369c35782f69387042425549bf8ebe1d4c36d45658bca15923f2c03f241108c63f28230937718142c549b9805a31f24dbc5bd164d12563428120802f005c24a40a7802e029a043c017010d212600b88488ba7005c2e949b5802e46524d8c01714b91ed600b87b48dfb005c37e45b7802e16da206c017081926be00b93e882f7005c0bd49a5802e4ff2378c0170de1268e00b9402933f005ca0d45db802e176a4ccc0172241265600b8c628b6b005c2da4991802e45f2063c017018d263e00b91ca931b005c818423f802e08fa4c5c01722c102c600b80b08c6f005c31b4989802e3dc24c2c0172021072600b81c89303005c7f8497f802e3e7a4bdc0171ee525e600b8f74804f005c013458b802e162a4bbd1190e3125d61c5919c864f206440a8803100e0c9a4b8d04f01291f3e0a287790f9d25b6011801512da25be09b8dae92db25ac11282b7856e38924b5c2211256093400a801d0442423403a80bd044a1b3c85e941712d608a44bc89db120a477427289ce92d708846fe4969839a18e41d389228fe71fcc7f249558f063ea24a4c34712850d0e1a1835111f5250e47d897d09ca260a49bc20327851c6e38d8464926b1454814491f8eb619ba48ec22504424f4a468c1ff11a122be3b988ae91530e4c454470d8c6626621bbc5970e1902161bb80848cd3032c334491580660fb23fbc0010fed2436166940e920f13bca05423b8b1208ea406c589101921360c1884c92071de49b949018f0e250a47bc20b181d23ce2768cb8830b06149f846a78d4e4fda478c77917c1239e0e78c9c91c7005c15580bd20dd235e0ff906491a31dc484948cb83fe4c0229bc3a70a6d069e10181a684771ac411d48bd844a4d2a42dc39510b51f7e0fc92c08cbb18c432e421f843e1f7a280c51d0a0120363588f888faf0e0c582405f81a6017a3a3d09f25751c6e235852f089519ae6fe8e2704aa350232fc0bd0cbe0b4416a89b68cbf4dd405e463da09e02d22b1c0cb0fcd14fe1148d5686ef02f416582cf136d0c7e85b8ffb056907363a381cc856326d446c848f134d0abe1588523055d0ac649a851d12710abe29089f4855b14848d342a787060a9a140c36b05020db2153c341101907360e68023002a0ab445e893f071e04c448b8129054d0ab61c8831e854f02f411082231ba637341568dca839b07341538225044626ec9c782b10c7a263c23d83770ac619ac4d9816d12e614fc32f82a7124e02f40118221002a240409881f902521f5c6e982af1b95197e29080bb124d18f61538225044218f44b983590f3518f617380bd044a08841118edb1dbe0ab476343638bd22a3a158c2a70cbe0a9c4dd866b072a249a0e6c2a7039a0ac44dd898f07160c7e1108e291c0202f411182ad1c2d0ac615881cd017a0b2c153938f1c5202ec4d142b1839a0a9c05e83b105560894110822312ca251c38d87730c7a2b544678ebb19963b3c76f80bf040e22bc1588363103a20540ec91fd027a0c7c34f833d12891f369d289b5040a240238dc965070e251a32fc8bd13450d9e4658e4086371dbc18d41cd839a25942b1898b044a088c1bb817f127e02f411482a713760b2c110838f1d750736112822306ee05fc15381cd06ce0e444934367872a073615380bd06ce197c11481cc86cf0894111837702fe0de4372856308f602f44b98981128a247c16581fd0a420d9a32fc2210ac60a9c0e6834306ba3b220e6c22504460ddc0bf847b1296256448d877303fa07321b3c36711ae447a153c63d054d195611282210e35158e112822104460de41bb875925b90a9e15384f786b62502153c0bd044a) (ReplayFast.packedGroup 6 0x3ef2140c6f5251509fe3d4921884630514630421f82e60ab2025c04b11bd086e0728e3080970124025865f010105a63c287f0824f17a413a4081844a008c00a8e3d1c4a0c1c4b7404b803a005404080750caa073405e822100960b341a1908d1c4e172436b83c9009202f41128023002a4f3409b8d4300ca244c4878a3f11f5012e0408950809302f402580490cbe049c16a82cd0102258a093c65f017a23ac16788cf01030d6c1b1404b8096020400fc565003d020602580810f16007c31d94128103012c0b4801f0096233c4a58693039a0e0404089650f061dcc9f0881711263ea430487130dd21bac4ac847b128d02060e687350e563ea2025c04b0436087c0408963119e049c4a54081843e22c40e68737009602f4112822112d6172436686b9165e1e6c0408983130e234c99f82090c660d34086421f90e222c210dc5890af21a7444281cd0e6e007c1108b2f0bd238dc13a88ed043610f420a8c948437073439a8737003e10f423041a3887a119a0c9c7750cc504b629089ce8097012c2c4857917921a72077c7850fce077c3c6404b803e012c2b289e311be124c4ed404b844a0884024804b12d61b3435c83370102261c46984931305020605e822122e5012e4b188cf09262572024c3e5003f012402588df0102278c09689bd091e03bc00f41698bc625aa077c0bd059a43d44ae401f8092020402589e3025a0ac4110801f0092237c4de848f003a020402589e3025a243c00a80ef00ea01946a0412d825a1f8c4d5412d8b1215e4298869d0cdd020602589e304fe0202077c95d091e2532040c8df125e02f41688023002a04e42d789048097012446f8491137901260e68381017a04b43198049009605a416a80bf00d202049f290b7063e207440a881b0f6e3fe444c8865203a1c342f9858f0b5a0964190861280d3082405f82d50eea14f4319884710821fec3dc8895203a0ad407880ef100a198c022802b0be6163c12c86131112223c7c287e10f4a1eb48e6915300d248640b8874a810304b402581690346012410480bd05aa1dd429e8633215e313c0c980812146429c27d84fd055d020605e831d086610d41ee80bf05aa086c10f90151392314462188670056011c2c785ab10b2184c7e188890dda020425184fe843f02f418e820905aa147c27d84fd0462453410f8f7710da4b5a118c3dd041202f405f82d50eea14f431981cd07020ec411890a125ae2fbc2c78867225200ac0238ff9100e21dc8eb8281056908c61fc87750a7a02f431983b1044a088427183650cc63e5444e88950d3e130c8c38ff9027a08c415a43658b92163c2d5896d1f420c86440888a863b10d410480bf05aa1dd4319901d16b61fe47fc886f0f6e22547e680f1100a198c015858f24d10abe27183f9017a0b5431983b1044a08848cb8661228a227434f84c3230e04f4118c321067a137c4be421f841202f405f82d50eea14f431983b1229a0c743ed87b10b9213147fc887712da0ad41908230832705a4096804b034642bc02480bd05aa1dd431981930ff2227480e88050cc6163c0a441a3834607320c9c0bd039a064c0d1c9cb074a269a0c9c209017e0b543db80ef01e200ac3ba886f0ab64fe429e83b1215e313c03f81a3098a07640c9852910c61ebc05141a3817e0b5431981a3112a3fe480e82b5244622847e741a385aa18cc4028663087622849074169809607344778169074a23620b4c04b11de237402480bd025a18cc0e6838105a623e485b820b2772207440a881b108a3fe444c913f22761c342c78885119a147c0a4d2231f222142025c8df025a01243ba80bd0c6607341c082d5017e08240a4804b0cc2429c0b491b1113a22543db88451ff203c4015821f03460fa445f865511f5087e2a680bd134e1e9c3ca897283470124096814904121dd405e804b02d202fc16a86330cc222743db80f1005622547fc88452146148c0e683812362429c8cb854d0a7a0e8c15781a323fa313c3ca84c30461012e0258609017a148c44b8c50809702f416a8633017e1dd40d1821f219e02f416a80bf0c66082410f87f9056a4074305860d0eea14f411085c90096211c3dc80f101de018412c804506ca09d4461404b817a0b5405f8633043e1fe415a901d0c1618343ba853d0762086c8578c4f07ba020c02583af04b20d948a68c510f62147438388770fba1a8c3508230875f02f43fc901d215e0b5405f8633056a16b42e4860d139214744b69223110220e21b2c80f039a0e0405e83b1043600ac12c91d724321bac3d4887b01020a0210fc60b041221bc3db884523ca03c4077802b215e01fc7d741a3839a24a41d189a6829302f409682d50c66012405f87750a7a07341c083b1283e4f9488088f9216e0c7c3068707103a205440d88770f6e3fe444c85b110ca4074386802b04b201f43d5404993e607341d28049039a068c0a483a71251068e0e683a71271052605e8149017e04b416a80490c6607341c08535124e1ddc9f2910127c2182404b881d108a42bc218853108cd0526024812d039a23340a483a711dd052632581a30cbe236405e8633043e206c44c93a10c12052210fc85f1191012646f81cd00920e9409689ab024f02f405f82d50c6607341c0821e809304b409383af137a02f416a818f0046005402481310b5e245a024c54303f602f416a86330762)) (q (ReplayFast.packedGroup 6 0xfca0dcc599025e31fc0618ca91f8230b401c80f90372462c624431f86ca0c7c1f9800f08e20fa4648436586ca042a219c26b235d0fce1878c59025e2b4463f4321861e31640978c7f02262b4a18fcca103df127493b9279075d042e0858c82825f042c0978305060632ec64186cd037b030c6548c59000a33d4624412f85ca07bc680810b190607bc083812305ca030c65485450a8e06f465783210d9e49dc39b8007194a3284230831f185a0eb4016804502b626e43d187bb025e063c29c431f9922132462e8c8d006a164c1f888250f26173c126800d18f506f609182e5037907be643813918b106f636683208273030c9588ca88217042c09c81bd195e095c00341bd82721b2c652813924ee042c0f781bd04ae09546578ca1185a130420d8c9083df042c1a68351067e1d542a481e31fd62ae20decca10982129209cc3f3037a044c0618ca919760c2c64381bb018632a42a285470a7204e43828029007e32ec646831f1149042e0618ca902160fcc65d830b2562321a0dec47b18fd042e08580070d96042c00392770a9207bc6528ca1094a05740de41ef8216001c19f876103de10cc19d85bb2586167419c86850b16030c654875d03d231645329163254510ce2518c590216001c6388801067e49dc2a48ca51942129421981bd898217a454e410b82160cfc3b081ef044e0cec19f849f018632a41f987370a8a151c29c8c59031e06f417f8c4918fe00c4342869d190a0bd42d28cb506de323495e8c7487e732ec1868c5882170cfc3b081ef044e0cec3aa84a3097a1b6c20e84a308f6030c6548cbb18fe323418581132332321c909835f06de042c6248c7507e632d225ec33f0ec207bc113833b09461d5436e44a3818632a47b28a6518fe0bf4643449f990633dc62c44718a92152c238447b860232ea238c5b9081d118626083e9245e482a21ac345174104c601c813084a7094c2e743e989823f3a1e8c0e50e910ebe2a385490642401465042778cea19dc13b8ca0868717c42f98c97254e31d218fc6730cea12f46504277a51e31fa118ca271442147451140c386860c7c3678277063e08c400382270ec207bc19d80c3086a04d41a2933b18b109de18f8231000e089c3b081ef06760d0c2718caf099209dc06185450a96337c2c98435026a0fac62c8825267604a43c98b13160e173c2e58775091a09649704343863e08c40038caf099209dc06187550a8a15243b085470dc20cfc1d7806107a20d0c1ad83591dca10d409a8a8518b24cec095812916262c3c2728a350f9e173467943d1863e08c40038caf04a7094c63d43af84620c7c0038caf075a08c465784c904ee030c2a28549086a04d462c812916262c3c2728cf313a630e21b1c5d90b1508c611885e9068508c61f4831f0d9a08c41b1822704ee030c28d876503e61d542a281e30a8e118495382c91fd63b949de834d199108c618f823101861d542a281e30a8e1cd41e88ee5069a320a1b1c31f046215142a380c311da1da43ae875503c60ebc1b183e908e21cd430c83d1010e3b944ea834d197d11c612682770a361d940f9875503c611ac23092a7192615ec7f58f99277a43a465e43e984621d5431087650cd90ebe18f80c303e607bc0f181e906c61b2c09a843508e20d4467343638d9a0c7a13bc3e904ee0d8c1d78435063e3294238c6cd0866317c0af8c268867056c0ae8c3087d30d8c62c8277086a08c406187650efa0fa42198d1887d30ebc21a815b07d230d221ac0c3251910ce2a2854b02524bf4589848d160d0fa606185450a9e4a5c1f3c12916250f763288f2e8687030c2a2854706850ebe18f827724ee15142a48ca1193e317495b8ca4810302045f443ad84b230b21b1c0c302690d0e5708b610a3e2d7a13bc31f083e1074003822701861b3c09a8c5904ee34fc9878a9a863f1d543ae851b15ae08c606192a9018615142a3823124da2c4a118c5450a8e29e2105c48f179905e6101823081870d0c1c0851b0a8a15240f181e90a8e05e46018bfb017640f41d183a703822efc5e98c070246082c8fd8ba701862d7c1a6931310321f0c3fa8ac8818715142a38c030a962f9c0f7876101860d6419d40c3844e08d45c780c30c6a0c7c16882d321ea4dbc538417986860e0428d854503c607a40bc8363075a02ec1d181c117b20ebc1a78ace875f2f642a48c010246217440c87c30fea2b3a1d6c3a706850d8e1d38c0a82f30d0c1c0851b0a8a15240f181e90a76152c28e86e917d22ff405d903d074607045e08bd524f20eb40bc877306c644cc5d483dd044e0f9c1f483af094a130423784c308e21d3428143e9875a07bc29d876119ca0ce467082e508e2131c4048fd487cf338c2a4854b20e249e41d78cfd0a9215145fe84c11a2d0f760f785450ec20cf41728fd5100e205442f8aca875f048c66883658dae32921b1c545069e2b2a1a1c51b03c607a45fa433785a64ee2190cc59093e32ea18ec045008e1292158c59119750abe1c3906a855b13942468be48023004480b4081891e1244604404b806e4572024c2050252148c8d4401f938a053426d401d8b2a0ab200ac0490102007400a801f00ea01240e682250046088415783a3009604c441a80e9119e23244668251025236aa157c0bd05561e22025c049039a089401180151a860e8c098401f803e012a156d2111efe) (q (ReplayFast.packedGroup 6 0x3bc475c8eef01063bb2440d09d231521ee8c585ab18412166048840d089517be2f783ee8beb2164794446f9c123a2474880838bea020c237925118cd21c61db858b0d6a11c40a7452588de4844292849890db3c2c1838dd290c700d46d74859a756359a428c2011445212e35a8338908f077c4f3474b88e21d2a41fc00d1b4e200241dc52b21e120e629592a49067094470546ff881612c482446fb8dfe1bec4f74831928e25944ae88d11235203e2cc91e31d6906967fa81a488e711cc291851d16391ace3af87530db916e62dc86b290131bec1bf480593461b62380c70125111fee3c384fe8fe328ac1a28a088fdf11043f347dd8e9e247a3edd2c51f651f3e1ad870a8a071e1c281435586aa09ea3e3c05904851eee91484288f7308340e047318eb20dcc19e47278e4e1cc23d6c6b5045d1eae3ac837306711e9e02a82488f4b1d3c1bf47998f3210a23d1c35d0f411e6621784ef1e951e5e3bd847a8f2b35545b1478d8a464ab23c5c34304911e267e8801e886b10d455d45f98bf21bec2c5476b9b7e4c747554769956e2f442728bd48ecb287c52b8a6f25ce29ca3b0ca6d0a3a29ca3aeca61091a29ba3aac4650a5e4a923a6c50525491cc6398822e826704cc232474b8952048235ac6b50d62162a3a4c40d0a2d1cbe301822e8e571af4364822e8ce316ac338472981ce03a469647258242238a391d2fd02f91c4e392872f045d07c636186d5045d04060f081f102011c4604680d68e17268c36d47079b4a039c0718d748ddb13bc3a34333844e00042388333098a162a351c77b0e791a7e3bc81a68387079c0ef81c28d171d643a786da8d1336cc1878e648d0f196c142467f8a9e125c33dc84b07d90bc6178858a8cf316ac33bc59323c119c62c991e68cdf084c07f466da65e16d2186c30d1ce9199e238858a8cc7044c0134661809a4bba32fc5a5143519565088129143d19361868e3c8c971bf42bc4639881a145231ac1e103e203fa310c0af08ce186604982a28b9b1bf42884155831a07d208bc11702a9170e2b685eb095613cc22545b18c9211c21efc7630eae1b721edc3db07be3c4a2cac24f1c0d164623882f68af3180c22545658e2218422a5c6fd0a2d15267d890cb2009151e26081090cea48c41f445459d32065c6c745439b12397c0cb8db28a7b060c013414b829604820c4c02103123ed428c436786ce36d202cc05900aa07d229dc48d14250f4601783d08a6b16447be453189ba053409b45038d5a4bda1ccc1fd069e072a0bfc20f02fe0e640df44ff8d5613bc3704057876622ac23d847113750016002805689fb00148ae404b800a012a27dc005136d136e00289ea899300143e344c7800a5052262c005160112ee00284ba8987001439140a7800a029a143c005050d12f60028c3e8953001434544a5800a19fa251c0051eb9127e00293c688f70014a0c4471800a1a2221bc005237510ce002898a87e700148af43af800a44f21d6c00520e90d960028f92868700142e14321800a346a18fc00520190c760028984856300147d54283800a25fa13bc0050ce1094e0028f9c845f00143b541f5800a07d20f9c33f1a2634546a041ef95362d842728b5c83d3268c36e41e3800a06a433841bd800a088438e87290c32170c2c5416b8f0a13b421b402d805a039460f41398afa1a1c19e936721d104be3288fba8217014413690e281f70e4c85840c389262d62023c17302d5001e1cf8538800b00140618ca92562011c00380050702042c1d7812f1976316436b8caf0562030c65481f303c6152c09c8c8d08b6107c2268c49185a327c07d925b192d04e62648109183a09dc83e882310522094427887d0f26270c25486970b96131c64f876f0dd2030c29d864d0ca2425a097c007075e0f7c0238005197609dc64884a518b2105c20c8109195e30b41588259063a00b40978823206e1044646412f899208743f088750f1e08bc1a18283196a0a6463a4047800e06f46528047027204bc0218c2d094a3164016815b03d232bc26482b104b241120f4cc9f0bc64a5a097c139008e32940de8007192230b42528c59201e11c42d48caf05620964821831e808f32940f78007000a030c6548cbb04ee3284260804710661e5c254810925623162023cca5037a30b402381ef194213040978c7f000a042c3b281f307d21c2c2008c71195e16a4195826b0866091400d93151f3104e609c8004837b07bc6508ca5037a106c0f484c1192107a62a285490a962f945fe8c9f091a178c5ff41bd9982001e08581bd03d21b3465780070992323401a859307e220943c98252863f0eb4616831d137107a600280c319521cdc09785a50d3a1a1463f41bd800a030c6548a6518b10016085800506421b3c652812f18fe1a1418f81bd03de328465780c3195232241b28123190e030c65487650eaa15142a481e303d2152c22d921f18ba31242608c9f0cce06545848bfc86cb32d42c784c9191a00d41f888250f26327c32885ca864330b4190800502161b3c6524321863e32bc002800704b204bc0618ca918fe06f4342812319120c842c78cb4864332bc18e84c918b2410c4dc431f800a1b3408540059976001464341b980a210ca002c12f018632a41878c7f18b2044c0dc8005242631220dcc321191a0c3c62c812f18fe042c0dc8823105e0c7c6388433001e) (ReplayFast.packedGroup 6 0x13640f78acf0da606e44b9829924be0c7c56b864726b6261446e4ad78c5e0cfc9978a2705120d5c1794ad59bae37646338dc6959f38d471386dd069a1e1c3b44ab9892629822f6ce3100a601d401c80290836273c0088015123618ac30e85ed08da3e6c2028849159e1a1455c4ad383de38d255cce2b0d520fc44118f851f222b541af829515712b3e7cd846d1fce1b7c47d88050f0e38ac46e83f1052a208c7c88ab88bdb0054315861d134618b42318ad318aa33e456786c9190a15f43408c6d0bda13741ae81e51a664ae256acad5053238a46d783031c492b5671790231c212b4e2318fe70dbe2a3c71a88fb100a0cfc80087871c56361c1ae83f10c3620b465b87af0afa3cbc25c876905f231e429c818f272a48640019179092612445c54acf818633e44954ab99c5e48cc7084aaf876e1ab426249e98af6046487447ad876e1eb24eacf471b5206546f948818d56141426c484390864702165c2cb13d20b649cb487b851a275241ccefb1b2e3bac7788ef91dda165c328887a87df013c0288b2312563a3a1bbc83905450b8677d8d971dd63bc477c837700660fbc2cb8651104e22042f787910a9a11b40978ecd0c0e4a94049846b0e3614b41704a999df63bc43288ef8940b106c62349db9e5e1da416c81ee912b4ef49da488b80662252307ca050b1e183c445879313b616b42e54a978d564fcc98c932b00212a3e3ac874f0db12a263288e3a85970b2c5814a6594ca0f8a543c0c70cdd29e63af875b0d222652502c65114091d36232874d08d529964e7801100ea26bc3af926a86932a6459a83491695296e52d8b4d22722d824a2c69110910d1e4a28347173e0d2c55b4a5d8aee288252dcb41169a0e1c5b24085937a0212525c1ef0ed20d4c5448e3691d7005403a88eb0b152526488891d1292255a523c785084a3e8c35c89ef03c21312077c78500a6106c3d086e10abe08b422980ee881310242e28a41925607ba51fc3e3131a28c600889cf135e0f8a515d11525c22ce2514c53908a606144b149058ef62412147c28f004d289e67d876911ee4e9a512d41701863c7a50dcae1162a4f1450d941694432c4c58784e5150d286e58982ad150d281675f8f111dc2118478e4a03998e333c0418cd2940333ec38489ff94ae128453749fb93f60b3c16d8a4a93fb0b3c16d8a4293f72a041668b9a93f32c34512848f163d27de5738b7116da23445a349f5859e0b6c520848d148d030e51880c3152d271e5b38b7116da4c2c55040c39462271c06149f3931a0b1a4f8cd9b006237524f5c0331b0d141e286850708c50b2e9cb82cb15dd27a69cb82cf15d5276e75b8dc7060e3b12162d20300a2480406482c493ab09042c5486d90da3b7a4e7c01320a5272e02e85c50e8d27167968ee3060e3772486c5f10fd5040e0818f8124450bc617881ab07e520fe90c80a300fe3b42313c357262111ce2a68472837b189c0de412f8b1e04ba00bc9bd002d1a3e3a8890c8cdb09b441f46658cca19b209cc68f027101a6249806882df00cc0b749b5a3f226d24d8c57313611bc64d286f0931f26f44c74989937a262249fc93f19010dce3468372938707fc7f149c1892242ba0c2c6f9030926f698d8014937701c40368073002a009a1a1c227068526e610090aa936f2c949f949b385b22df24d5c91b1c890b461688bde8c37186c6d349a78b263cc24cdc6b725350e361c69182893f17dc24f4999844a26624c5ce611ca639646c4854302dd261e7cd805c930b3dac9bd498388a6192c49a497f9e2a3b5c78f8f1901063b024bec07f00663192178c13102220fca06bc0d703e9060e0c182f086ef365c7788eeb1dda3bec1bb8eee88df38742378e9692e738b47178dfd1c62020c70849719d863c5c1f48f26811f0e5c1e48c29011e13f24b5d3b312d62d324b7d29d1cb125ae51982d1165125a60b891a692cb0c14725484b86724b0c4bd43359096088419a4963804e031c4b8495d8546368414a4959883233e24a8cbd9072a2bfa4a6c3a9018e40ea497c6e9125d252e5728b6f153e4d545a244cda46a13324a3c4a909b910d621a837d869e0d0455742f1839a0bc41be494589362a6a49fc001049e31da1a3c353068e2aaa49ec9450682252a3c1c7830db524e60068424926f080c1c8892f8ee632ca494cd0b1cdd249e6058bc1070e2f52178c29105e20dea491c1cd0bb61b3482f408f811e0a52419c8331c6d12c601184b08e9718d4827874a923f2bf48f9491b8bc6441248bc6ab035d174e3c185d291a30e344684913a6da0bca487ce271a8a09446ff490d84421d6435a8320920b268c402871d045d0dce1b982f48b2b39642ca8e3091f70adc6d748339066353a47ccfc71c6920de41b8e5c91eb3d7c774864d1ba523be4b5808691db0d4c46d48eb80a2161a472c68506791fae2cb87eb0c1d23868f784b90e01237e1138245068700041a148dd85da0d7246cc4190b8a41c467c858b11a712b429c48cf881a144a466d1d515c123260f2809512f50276019809d1229231e3568c850db523161be81830b220de245fc45313e24faa458c8b1117d230e5e88bd5156e2f6449e8bd2917f2abc4478bae91732b24565851d159d22c60a18936914f2a7c5a88349167522865b48aa309ca2dba0f9c1f323a1225e2c98c2107d5225601a8d7a911f051449b48859d9a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x52e00b85a3011e046431a8415084226f41478459019203fc106932b27e600ec8278051026a0eb45f185e70f4626344b1865f0d0a052a1d6c135217243f414c857715ee2884781428f8d4e2634482401788ca246c047828f081218d4a00849f08c6146c3c3821307a60e8c1d28397210e0a641c086c1067e413c1d6810b064a18249958017001a4fcc9a4806100de1754324822f0dca11bc24c865d017a199616793b08cbb28a44f74499914212643b78717116a22dc3e188030fa2199432e8b3b15ca4dfc5a24665953a2a549a38a928cbb13940248ae289332db455084e51762305458d937f178d1026204867b1236005c042828f011e00349a4806b00de175433280850c1217249958635249612645c18b231cba20dc14283490cba2cca332c6650b6a43ac90d84630c5a19a224cc6c109320d7233dc91b002e0214147859b011e01444f4810b0b7603242c580ff00de083433d8be3053e258c87f87cd8c5a0ea233dc08f051e042c06480ff041a166c48d85bb00de27a400b80850b162004028867a8813023c48d8017265600349f989da851f24e400bce3508ca102400b808f051e199e109878707a6158e14c8972851f0a3c2ea808f00de01ac2318609265610249f993490b92005c48d86670ac619942da862f0bee486c4d581f7041a19a439987690d660cfc9d38f2e8cd30a2c01381850a71158e48d808f26560a3c2e4840927e618242b18667817a1f344a48911276218cc9d34563851e199c35686b90ac5199e00b808f24960a3c2ea859b08124d249958635123612642b186c5098a0a0a2b1c08f00de102400b835d0ac60a6447a896701f222f481d4563868e221224cc59b16460cf4369849f0ccd102620d828f802e0a3c7878d9d1d823cac01985ad0b260fc44128793282e173a147c42508ca118c047904f051e19a486a875b0bce1ccc62a92b8851f118c04780530932005c31a806f051e32dc7a585710afa130c20487871641102624c828f196e18d42318f4b0986492c2b1835d081123661428349091a229a2b1c5810afa4cac19e88d312c60a7c17581130752277c7b7856291a70a644cc935924a9158e06c8963053e21341d4818f1c56361c4d38e38851f118c99593cf18aa1b7c2f386d924961e1c1ae891d096a266c147896289331d7c2b1822c802f023c24c810b019203fc10688010b76014403785dd08ca118c00b862d11a619ee09a867a91a7042c06480ff041a01441108be3145119ee99590b913220a2c3a586d31019126624c8424814337546bf8dd90d52028224cc08f044218d4028806f0fda017406480a72656106c7cd85c518da1ab426e846508c627a462a8c4d0c562362230c1150261027603f81290139023e48d808f0932118224bc5ed14c9118624b803b00ea1984028808f001a108400a891b08c22a5c0f791cf0c1f02cc50a80e70a751186a0b8460892f023c48d84970933402c1944497811e00342128015123617742ea846508c626bc316861d1092268c24b86cd0d8a315434084d908720f8c4ed88371d2e3e6c06144399a663fac21c8538892f0054047800d084a1774232891b0baa26bc424862d08c6316c28d89cf06521e1c3078d3311a62c0c23684850cc247040ef807507a600a414c839705e611bc41a80ab03de27ec33d8497059a0b6c5bb8aa915de4dfc5bd4497892e12641678a4509ca282a581c01508ca18744d184630c5a0ca43c386dd1a660ecc42485390dfa0c7c997912505e620d43b580c3160305f450aca0f05b63cba507cb0114dd14ee50a853b141d2c062728c3695d7449499748d391a611224d7c465011e0034212801512362004307832891d7121424191c103be07ac9b246278f0e1ab4313460f8d5a1e1c1ab88ab155e1b7434289ee88c3030c74b40ef92ba0cf2047c01501de108401d8075011e402c9e6878503c22b742d2877f191e1a744d18685094a49ac3d1408f81de00ec03a866100a2105421089cf002a246c51288eb152e0fd40f7808f24c217b47168e251bfa1184719408f80ea01444958015152e273c00885e7135e183c4028757011d183e1518c5b00ea01444e785eb0b060a4482382f91c72183c71d408f85520a8c00880151346023c4ae926b06b923ae07784150076005448d842100ea01440268661152e168c512845918b607bc495862d0c3a268c475869d0d9215f4342926b06ba0ecc699828305820a6452e48eb802a246c00889cf01de1054210803b00ea014433085a3144a2a5c30e89a303de24ac2f38805135e23ac3c3835d24d6237414a897281df03bc2324a478f8605824d0ca89112d261e30286010e5517b66d092a0837321ec02e40ef802a246c2f6900b01de10942cd8c5b279a17540ee81b9148e1b342c18685066a23ce1a38e2683734f340f081f70a661e142cd85c92016153430480151fce38d430e8849134647b419f8e2b13d60fc44d088fb104606e4238882f0c5e23cc56a8dda91e733649d392fc81df17b4805841b15ba4f343c281dd0abe315439988f301de1af41ae8c850afa1a1465b898706792b7697287850dbe2a3c346c47b06b917b671884630bda10942cd80150c3a268c3468c5509b22b4c2f684250d1a1b3456bce27159f0d341a88ab68d1b17b42128015123600444e7846318b6187431689ef0b36268c2ea85c90c1238d447d91850d1a) (ReplayFast.packedGroup 6 0x1a0421c414b813a396400b84f1013a273c00b841f014211942318c5b0f0e1b3c1ab862d029620d204ec91b002e028421180c7001a027419f83d5058a030c12e83510a761e1c07382db1a66316c3918d82813b005c0508423018e00340b382c512360f54061841f0846138c62d836105b6196c29d8f391b463cec04e8de886c30f54655832313f20d8429d8a7d10b62a021b0c0e71b11059e00b841f08ca005c278891b002e028421180c70c12273c20f800d0766138c0b38485090647040f381df0ea64efc1f983d31a660e941cb86cf06ae126417992f113ed059e4e7841f0186316c3678357093241442be85a9206a4bb426180aa818f38c40508167067e500406343218c9a36ba063c0a102ce0cfc00b8419058a107c1ea891b139e030c23284630f0e316c1e78feb27da1ce41078539018e321445686f90871031e3c383b30a06031a162c48506c2120a0b3ce31002e107c23281670142084c843801708321e1c19283d32402158a0b3c017083e119471389cf002e107c23186cf186602841ab84f10f0e106471589eb0c5a059a15bc30f1c79059e7f38e2b07e2208c41783b3018e2b5415b814b9fa2261417940c786421d6c059c59111f5028600b8423002e107c23280b3002e0cfc48d80a1010a0ca4231862b0c5a031c44a40ff84ba3a6a059c46f002e107c0598e590166246c050800d002e13c4194934908c603fc68140c780de01ac27880c9018e43ac160866913e503fe31680a1023e005c48d8085112a031e037806b2656413c27880c901fe083429c814b018e4144162857d051232249c040c789e213bc64584b9018e14640c2874f118d02d606488948167246c0508085001a005c271806106ba1b3c27883b70166048c01c8c5b186604d4995806b2692044c05380b501922e0c231851b2562059c0c4ce6d1d3e0c14723416791e2059c0c48b3282cf059c1029082831323c44d985c10ab221ac43987c3103e059c56c9313157902ce00b835d09e213bc361891b0142021427180b306524cac035806f08c606248e7833d097218b406382eb14b5062600b86cf26720d72059c01709e21b3c48d80a1001a0ca406c93490c8202cc68140c7876e009c0638189014e14e2059ce05170a02cc803916e8c83005c05086cf001a0d7419585259b7202ac97685ab0987196c44b44999c0a2e14059900712fa462a050c01708460284237cc69002d0eb625c88fa8143005c20f80a0816b0834361835d067a406c26187130c79028605a801708324d2427880a1123638c4147cacf1a05028605a8e270142005c3678fe701b204d40c782879c5627ac1f8882d0f5e000c6c340a1816a005c06c8e270d9e10641ae8fe71c5627ac1f888fb014220b419587af1b0e25cc0018299032a38a205ac01709e202d4718833f002e106448d8acf0186121424191c103d6417414288a709261fc209ccacf018502d6713891b002e13c4367835d08c61b0c20c801509c618ac71880b5050e121424181eb0eb626549df81390d220bb44758972850f146c2718a00816b3e6c28d8a00811f0a1c9278364802f005c044808e802f023c31a8017051e1054210932b27e602d41d690871656480415194010cde03144ce89870f0e084c1e9839726ca131c06c8467256211bc0f7876a88df473c5c280b327b6195c2928db8875b0a3c00b8421075a0a3c05a808f05460aa448d80f911290a3e05a808f002e105401d842112360a3c8438b2b240231bc3c3821307a60e04304932b27e60e5c1d1861d026a11bc24a94171061125605e866503dd11be3c385a32656413c54388050cbe1254642428f8c5a246c0478017084202d42d18085265611bc44a81198192046492589f313460a3a237c91b016a225400b8415084200ec48d85a3011e126405a932b27e6276c04290eb026a052c14f8be308dd1266828835d0afa321436f446f80a2264414f828b265621ec3a582ef101a1b243b5414b8192014414c83a91f320b144b1875b109902d600b8421011e052c8438b2b0c6a084ca00866f018a1e1c1e980b505460e5c4ce935b130e131c23392b111f5052e05a80170842052c1d6c77b05520eb423387370dbe179c346440980a22f8c17c43ad8e422a3a110c22100a20fd41a182f921d219042c542f988f61e2a0a5c0b5011e4cac00b841527e610840a58e3509320a8c15480f9269e00ec20a842126560364356833d08de36847d882f9075200840c7829503de17ac9e28d8700061ea43d7882f112225c48db8e38829702d4233808f002e0a8c15480f9269e4cac20a93f308420184113920121d20fd42bd857d25621a7436f8805067e0cac3b6876b075a0aa207cd0eb05120ea205ac08f002e105421080b5210e2cac9008666816b18b40a580170b46023c20a93490076108448d84091c6a116405a85e7265e1a7205ad32b27e6161c30e932b209e18d433d88491346197405a80f90d021cac52040f992361b7c1ae833d01f215dc50d467b817a24744a48957128608a41ae8eb88cbb187442489a308de12661ae8a4088df0cf417682ef129910260a580170b46023c995841527e610848278061044e27a434790e908b215f464286df0db20cfc3b68e35075a02d409a8a5c875b0e040f78769078220643f482628297005c2d18421011e4cac4de80c90232268c0a5924b13e60a3e2f388e50f45)) (q (ReplayFast.packedGroup 6 0x1bc03585d50d9a1b4c35683b7016a008406284470126029c4f780c902620cac47d40c9876e486c2d8833c816b17542ee86ad004e0424325844313de12cc24340a98086106c36686d30dae17241ae833f002e246c00a8011139e02a48e0843f021627bc6198da70d5a02d49e6855f03ba114c07740b5876e23ec238862f1c6a1da479788f7274e18244ae40a9802e0d7402186d70022273c00a85d50bba1b3436983b7067e04243258443063e27bc3178c3325d6246c20d8da70b9202a447d82ed016a18241408af0816b2a1467d8a27274e33646ee40a98a5e0eb469340439236010c042800d06ba0edc00b80a90d9e1b242128da70076169422780b5209e4cac03590bd13b61134a0b832b0c4204ec09a820d014e406c06484a50a6e1a7209dc03b004e04ec090843d1a4904ee01d83b7004e042409086830a1a088205ac91b139e125a054c043001a0d7400b891b016a00ec20f8a8f0bce2b746d38a31188e113c82789db282e1134195876b0fca02a205ac91b008602141ae83b7027601ac037814b026a02d4053414b8086003448d814b02af470444a414b8086003421284ef027601bc035891b002e052c01080c5088a024c25b835d0d5a055c19582c11129055e995833d0546021444a824121721d6c4a2414ba656413c00b835d0daa246c04280270212052c177832b010a225406489f30c56169a0a5c6d50d5a0cf409085050a0e12cc2358343109104ee021813392360ca2084c5791a3a11ea082c089217e1e1408c933d0895010e00b804309e21e142af844d008613c41ae8add0f0a157c00b8089139e43b47d993cd03be077400880150d5a0edc212805302ce11f4202872b094a180c38f85091856027638185ed067a43ec02e404386ba1ab41db8017013a00ec021896d18b64cac03581050b4a1b2409a8c33014e4354010811301920cf4874857b0afa0d0c22586f50d39041600b8c5b209e1f9420f8415151e179c623844f089a02a628a812e8087027420f835d082a369c19f80170086413c995806b123a04142d286c9089e113405484b90d0a1a7409d8109025f4a9415140a9a09e005c995891d0d5a0edc19e844f01521a9c1108721055102a62d2803b0d3a197c2be812121d202a40134109932a311a082c35d013a107c20a8da7002e246c22781050656073ca0b41059bc21dac79780c78ca238e2021c4151b4e00ec3568319002e246c4e780750086014493580c7089e17b2063d4170db2113c3b68e391c762a242c78bdb1c5a37f406388f7078e16ac43f8883102a20bc3f087911ff2226c119812f2275027600b835d076e027408c81092656413c0828133026a30cc10680211a0e1c6a099c6cf1fce052a08cc5ff0c0607c2082c09d0d9e0d74084932b123a01bc03580d909de005c0828135031e3f9c14341059fce413c06c80a108a61ee447d84b91b0e38ac48a88231052213c43e8119004e041471e8daf1c6e38cc0cb86750ac22c4c28e86968233245441687af2449042604e84ef08321b3c1ae80170022316c0508fe711f60cac25c8e2b1c720f6c1f888231c5a38f46d78dfd1c6620bc42785ab25660874084867508da170c43a40a193e200d40198d7e813b0274037932b084a014c1ae86ad002e02846198113022a04d419e90d512b102861ae932b123a413c06c84250d5a02843648119011611ac0998d871c560cf401983f1105a1ebc91286850d9210941db802705d612d40b3843d08fa101421f872b11de21e42c5413388d64cac48e904f076e400402e80c9014e04cc010844121da33e2099c91d004e04842828d25080604cc2bc8d1d0f2d046648e86ad076e17ec22985a1136e1ee40ab833d02321a146158b6b09f6241446984cd0e620a7a0abc5c520e230ac23e84a481430d747f380a1029723ec1958d871c56052c48a40a186ba1ab462685e7123a036422987b90142505c6c38e2b067a00cc48a882d0f5e055c912802682af0bac25a83a914b90286800805d138a377c0648f990a9e0a642bb8b12813b10940298017123600444e78075005200e404e80a102ad073e71c8a891e5d059e212858d18da142427d4157811638ac1f8814b904a1e4c063ce391512172c2d68dfc814311ac212835d076e1714800805d014210f423f847d087e23ec364872b11de129429c91270e05028667c874d0545027600a842506ba1ab41db833f08a60274a0b8d871c561aa41f8882910c2052c236843d08fa241c20284b70ed20eac47b8f2f274620540508e2b282e1aa41f8882910c2073c62680c71b5e38dc71988b90cfe13e40ab80dd0f39052e6c3941708a64fac27980c79b5e38dc2a79424813b00542e29001013a11f447d80a198561b24252409d8b8a005467c932d11f5005e050809d2802005c27881670142027400b841f1236108c063806108ca118c0a591cf058a18242718b630ace0e5c1d182f5153e2a0c54a88d115450bd628d833f09c60e5c1d186cf256220d4172832509de252c3ba8a2a82cf02740509401002e059c278891b002e028421180c7013a01bc20f84e308ca118c63786090f0e0c942b393d90a720e049588397106227dc543865b030a0bd436792ec858b1ce480c4167802e107c21180c702961b3c24c414b8142027484383252401027600b841f013a052c050833f07aa11942318c5b253a1ccc62a8c850f0e) (ReplayFast.packedGroup 6 0xbbc683820d0046005c48d82f7001a021462384250b6a1d7c3a9864308821b7499680270d0a4d8a17bc0170bf602cc177932b0c6a413c683820d217e11b406c802305ea0bdc229843d0632032c8648a4b1c690c6677a8eeb1dee27ac33f42f78b421cd434c81cd13de265448242f58dbe1acc50242ef81660bbc85e82e285df0bbc0598023265600349f990bd12360bc64ed8e5c85df02cc85e811885c7246c147421392562c8c46c418ba4723b32059c023123602cc04e818b0836470471385d50bba005400b843f1346162c62d82c50155062e0c5891b016602740118017084a11f4201821320561e1423d88f28427084c71a81ef069a1da2109cef51df20f7477d418b8166008c0c580170bf600542cd891b013a106c8e08e27134627bc2ea8213058b1a140a783468427246c04e841b1c4e273c008801507be1acc24481e703be10cc190418b802e008c05984531236027421284031876052e7138133959e2b4a059c133139e004400b814b0316316c3bf846b279a1e1441d852b03c217fc64781090165062e011891b02cf030c7138351069a283455e84911569052e00b845318760466011891b051e389a055c3211c4d028615186071339027600691c107c5010e01c8a390139008e02183b3002e1e1c1ab80a102ce003401186d70d9e107c27781190cde03141d9932b209e084c683844b210e0f4c11683a3026a0a8c22988e123461492011c91b002e010c1d98787262e0284109866f018a059c006908707a608b4995904f1a0e4fcc0c586c10bba175405589ab08960c7c37e8023092a30cc0a5418b850e10920b3c0a1008619bc06283b32656413c1098d07002e1e1c98b908706ae0f4c11681670232112c277841f0d9e1b5c06c82a309e6114c47091a311f630cc08a818a82cf031403580171236059c143c44f054508b61cb923482cf4cac8278d0702ce1b042ee85d5015626ac225831f26121bf20b3c425045a1b64055844b0482331423581670a0a4f3a120d32f094908ce8b38e388317361c71580330d520fac411882d109e1ebc91c8ed50cfa3b2a055c5ff0e5d0286021931706ae1e1c1d9833f002e246c00889cf0142003405584e30dae1b3c20f811918b6062c42192011a66267431681cf82fa04ec29282f3072e073c5b2885b16c1073e4fd83950aa9062e0558c5b00861b3c36b93170142273c1ab8787123603bc0bfc3b30b220bcc57582f681df4bb432d8cfa8157010c98b80a1001a004400a83570f0e005c48d80ef108602749008d33087e10f44ce844f0c5610944d186cd015605f409d81291b7e041e0f789fd1e5d02ae23680150f0e4fcc98c8cdb03ba00a496683d31b7202ac14c817d02760fb40948823105a36b441787af256646ac6be40ef80864c5c050800d139e004400a80171236030c62d80ef084200ec03a8a9700a2183c93740efa62e00541ab83b3084a1b3436085dd0baa192c18f85ff1a3a3fbc4f7912505e61dac34884ad160102864e7804306ae246c083846d1086480407786cf083e106404e817d01423f9c47d8e2b05e60fc40bf8823105e04ec0948dd72566371a09dcb15143e124c58940ef80860d5c0838843139e004400b8c5b01de1b3420d88fb05e63f4421f8cdb133a05fc229839714ba38d2077c04306ae041c4218011002e03bc20a813a81df316c0218357020e273c00a87870766005c212847d080a164421f843d11f603bc39584a511de1c0c61587c905c5041e4e7801100860d5c3c383b3002e246c08386d70d9e107c08c8c33089633ec00a88fb1c72164417982f71fa219449978645031615d44c18e3a820f246c021835718b6041c366841b11f605f467d8fd1003e38d450782ad0ad5041e00b80430f0e0d5c48d8c5b139e004400a8107082a00ec2278075152e01440e78a24820f02842128053045a1fb436c8e2b26c21aa41f88e39104636bc7128dfd109e0c0c08385ad1c522684662873527d622b433984f3095638ca0a5c9df1a0636fc391817d059e4c1209dc03b00ea013424485ff089e267205ac1ab09b502a6065866e813b273c1d98039026201d4107804d05e212243a9907680870d7435680171236027420d85dd00864cac035806f123a02d2021c09d08360d742e48043067e005c48d8011029602a48e08b29169a2d8c54d8a330c6645e4101827d22d24e9a04ec04306ba005c48d809d001a052c0ab90bd0275052e006801107c64704054409d80860d74356833f002e018404e932b00d601bc48e814b08823104013823309c6106462391c1277e0cf41758b41169a2a6c5ae8383111d08ce04e932b0296310402190bd15a5088625793ce8297027485e80430277246c681409d8086246c04e84f1019102761ae8043002e246c00880a9087a10fc4e786ad076e04ec9e68add0f0a157c3bf81dd03be114c226842508fa1cac252809c8277005c1ae80431236004405480ef1b4e2b4a077c40315a503265b08b63092628ca054c0c309e21e142af852b0211010e021835d0d5a005c48d841b0bba02a40428329265601ac03780b58276029e037806b2656413c2ea86cd0da61ab41db80b5018a111c04980a713de0324085832b21721d6c16f837f0f9a0a7a054c0430bba106c1ae86ad01524cac035806f123a03bc09dcc4723823de44ca810b004e0bbc19e40ef9236005c1ae932b123a))) (q (q (ReplayFast.packedGroup 6 0x273c619808b0022014403a802907e2209c3c88e9b1d3a47dc6de921d0bd60272004c06f00160cfca00800b067e005c011806f000e246c00a8011139e114c00480b5084632ac74b8dbd02ba15145038a8d05b62a0a005c00b002e114c021806f210e042c21180d9004600340038e791b1e3a1c74b8e0700660fb4411882d105e1ebc1f480031d2a063c2a284611b79010e0378017000e39e4229908701b23a6c6c78e990b2600cc1f8882d0f5e000c91c819b1c3608b4736400b800e3964004800b000e39e2005c91b00de010c211900b00460034003800b18b63a1c6de8e071d2e2084411882f1f9e12fc083400b80de010c21189cf0022008c0068007002e47049f5845309e630cc6c78e871b7a381c74b8e99006615144108823105a20a441787bd0f5e21847e780a30a4e002c677404386ae2002004c0071cf2005c003806f0046114c006800908da010c74d8d8f1d0e36f42c980330b5615141f88823105a20bc3d791a107fd00264e7801127d630cc22984f3001a3a6c64c8d8f1d0e36f474c8593006616ac2a283f1104620b4414882f0f5e218400180a30a4e14a406d8009001601ec3b88401211215fa042c0a1002d01be037842300f3008c006807726564fcc04480071236276c74b406f80de008c003800d01fe39e474d8d8f1d0e164c9068033242901de48d8329004501be0038e5900de005c48d8023010a0ca41ae800d02ae029a037c023001a001c00b8431123639641ae83b700de1b54367832901b239e474d8c991b1e239c7439007006616ac1f88823105a209441787af0f26027c0019239241a172c004807700f601e40c78e1b278a1964327889b0802041454284090de6436c37284cb222d01be49c80239c62001e0038023002e0464037812f0046001c0378635217a4cac20a8421026602ca037c0a9000e10542108023002e246c008806f07aa03e4227811fa382028208cc007002e046408f90bf089e0ddc20f81d4823f04640038017023e421c337844f018a028208fc1192656001c20f80a9000e1054011891b27e60bc208cc0a9000e00ec2108023002e246c03a8051023e113c7a28b628153001c20a8421004602a485e81190267311c3af8753240d04be84383cd045a0a1a059c4211236084c028841f07ea1e8436f902b05f21dec34e857d0d0a322c82840a9800e00ec20a84210046246c03a841f00a201344958e2700de0f5406187a1091101be0038023082a108401d807500a224ac026804f083e246c1f787a1164612241a484910fe1001e003842300de02a40119400815302a4059806f000e004400a800d00460f542718017123603e48e0843f064632ac05086090c561e1c38583cf02ce0e5c08f862705de27da07cc0c306a2097429d80e71b2502a603780f90152273c01180b3001a470465581310022005c050845302dd03e6011806f2802246c011806f07aa030c059800709c6005c09984531e8a0d82059c02300de02cc0548e2707aa246c16f40b5876604c410780b5207102ce011806f058a500401183d5123604e204ec71b0e4501be00384e30046005c48d8061013a18d4827932b0166003403790bf1a0e4704623820d17060b2c9df905d023e2ccc09788f101f23064955885a825f18b415182a9073e48d207cc8f118322d52037c0b3013a4cac0118017123603e40c5846b06ee084c0de806f08d64cac31a8017025e47dc028891b050a0a8c15486ad19162f8c4cc8727075104be4ef812e8317246c00b845324ba0a3a07cc91b0166021404e932b209e008c00b806b00de062c23582a30552181c04992a50e9a4ac4013852d0a8203e44ae418b88a6062c0b741bda5620aa20b7ce611b12394c2a1816e81670274059800700460b1431a932b209e341c10690bf002e10648e08c47026a1d7c2ff8643277e26fc82e892b127a10f404381bd08d50b160118e268167001c05984f105c5062e61981350042045445f863d126a331434540b3813a036400384e30046005c48d8eeb0d5227ac1f88823105a213c3d7818b0166106417040b3a54a13cc049822301b202cc01c806b004e1ed40898ef30cfa3b720c5c18b1b2d02ce6e88eeb1df2365c2298ef7032e269a04ec00700461064059891b013a47042788017058a20e416fcacf01910b164e78419186600542fd8e2706421aec0b381bd0c86161a0dec3210b420b142c54167a40643a42be81bd190902ce48d8329016504ce08f805120c201d4014898a8167001c011891b09e2059a003c13301660034003900b0046246c16f80a92382042c3c386271fd607749f981071cba20dc5b182ef8fe2124c59642df800e008ca00813301660034003900b0766008c00b891b002a004406187870baa17747f5864b03b607749f982ef05be0bd441b42df80a2042c16f82f885eb402c58042ef8bf6260c4d1932d0db904ce49c80b3800e402c01180b31c4e1e1c7f581dd188204ca059c00700465004003900b0046246c56b80c2800f02cc31a932b209e0bbc683820d217e005c17b82f5001a470421e846b05460aa4003923485eb0bdc05982ef01964cac8648635209e341c10690bf01b2008c00b82f5087e10f42358319083617548e08087021619ec71a431988da109418c8405010e252471a4087810e14e218cceeb1b2e3bec77c80330ca217ba17bc0b300de01ac31a932b209e) (ReplayFast.packedGroup 6 0x286212ec209156108b651b8a19147623445164213945e28dc57d8a3a841f4ddc9c68a1c841b4e2c232420b83d623220fdc76114dd078e3aa846a83ab1d642e341cf967e0e2c5aa41b183f6284a0d7c20903fe281a0d4c79b068d06362dc858b0b6e251a0c5c25b1a95056605c8040827340b409c815882df088c02d41679ebe38a20afcdff1caa0fa472d41599dea05646ee415d9a9a397412d8e3482af19ac711890e82ab34bc6b98ef0829716ec888413982be057469d413393de04c63008605056104be0448106823f038421641198d2a21d2085c5ad13a5042602c90e2820f1fb491693f280b71b1435c831d094a016a082c52114ed03fe1808e2481f3265424140f786f20dec149853c81eb2c4c5ea8385178103ae1f0895081b70e4460540d99172139401b405180a203163eb8afd176d008e0118aba8167295c1058bd4816302cc0588a7f09222fda058c48d092629a2027c927009e33ea044c4ef1b4d020e10a802680f33cbc156929280eb13bc9f9406b8db212a44f740519cd2385c70080831cd5013e2468ab8809b1cb41b3404b98163ffc600403b8c8e3d2a01bcc010a3a2fea011ca0d091e2ad2008cf9b18d9001e0088023000e025c2108c448047001c01180b70029008e0038023006e03dc07a825300d500de0118007006e022403a4023800e02dc02580070022246c20d8423006e01d4027805101621b1436693f300464c5c69983cf052e41fc03c4023800e00dc03a8051009e00443668b23009a167448d83e3147e009416080d90d3200ec14b8e510176008a058c007006e01d4028804f0022012c20d84230d9a4fcc591814b262e23ca025c007006e012c07b8075018a03ac0038037009603dc03a8051139e004420d8423123607749f983290f0e189c98b820f01b605fc8e0807980f202c206dc32902fa036c3b58835238228540f740eb800e00dc00884210846012c07b841b00ea01440ef891b1c6238d47f380bb01d6153461d8455090a38ac1f58823105220bc42b8ad509d2195409492fd09222c1a075c219027616bc0be40db912a01e43b5404b800e02dc003804b006e13f40f180110836108c003803700ea013c9f9805109fa012c48d80db279a0ca43c3862707a6046c14b876b0582041a06dc0110836108c003803700ea013c02884fd12364fcc9e68e311c6a02ec47d80db0f0e189c08d83d281b704ec79780c902da025c3b48777159e4d348a88129275903660038037051241fa062c1b11f4d02c60058dbe813f27d467d406b80d602c2025c1e701ea012a008c007016e0042042c6df0d5611240d7865e802303ac003803700c2273c03a8053009a004420f84f109de246c04287871a6604c404f87871a66189c0628323079e24ac14b829d0582002c6fa8ae716ce2a845b68b3d16e20d143c640c58f0e34cc31383b309c60cfc36780d9278a20d40bf8591090a47043ad845508ae002c92680c481b30ecc292817f0b2212148e0875b08aa49340e7409f800e1e1c69989cf0262246c04f86cf125602a60648e30810b001c01b89cf19aa246c04280eb000e00dc03a804f164623cc06c803b0049021600884f1000e0214367891b0652027e7188017027636bc14e8e3902522a245664017815238a2008c007006e01d400887871a663e9c003803700ea00443c38d331236402c0758053009e4fcc07c845108ba198404f8017282e1e5204fca25013e38e200bc1ef002e3cba044c0891f4d00460758007006e01d4027801116461e8402993f3123628c407c845b08ba30ec06d8e3481f3001c01b807500a61092008c35d000e00dc03a8053084a013c9f9804d139e004407583b70d5a0cf405d845108ba116c2a48c3b043207d407c82a106ea4a840c68a8f0a2103e61b88df90d4e0ea204fc1ef013e3cba079cb4d0192236c5b040eb800e00dc0288ac281c3038402e40db868e2a6479740d9800e00dc03a8051009a273c48d83e305820a2414d829705e624ac79f8b3d16a60a9c5a340c59bea271a05ac19901e502ce5408c1b091e2fe2054c2b71b5d029e0618e30814325e426e841909c1027e54493c4813b135c2698424811300dc0d481b109f9021605d800680f307bc79782cf00ef05f45c884e51719010e0218a9e80df1d8c3ab86da80872a0c54a87cb154500ee1a8849a804703ac57b839514bd005e01493db0ca6370a006c3a50551002e014808880130ecc1e4839702a9001e00b800b0c32001c0058017001a002420f8078800f008c00580090076108400380171236005400889cf00ea107c028804d239e0fd403b900b014227cc5b1840b03de3552006d0870141002e004844f002d0026005806f0cde031484380090109002e00b806f00460024008800b0142108c805800d000e047c0218e97013a027c2b985830c0e262204fc46b089622040f7409da01619b40f740439236005c03780230012004400580a1013a003462d811f000e1654400804308861e1c084409d9236001c0378023001200440058017001a047c2358c5b08460ecc04e8043089614b438d851b20160a8c892827d02fa2b845b28b4125ea04a41c64043808636f204ec5ff0c060c7a044c4d5152204a450c82d515b5010e38d80298caa0b6c391400b80460034008800900de001c00b891b023e39e400680290016473a014ce9b1b1e47dc3388e868017)) (q (ReplayFast.packedGroup 6 0x11f410d8299011e166c1ae86d3155e0ca400a86cd0b92186c4f7838106ba0edc304833f000611c431780d5113e1da447c8b4c81ab3cbc47c8b6280073f9c47d8e2b1b0e04d44f583f1031e20b43d7921900060fa4718408f84360a6400a802d08fa0d741db86d30d821b342cd832b060a16ec30a88fb1c5604d42a889eb031e06ac0d9843303ea042404780d50c95086e10d847d005a18b418286cd1c5200541ae86d3155e166c30d82f913dd0dd637d837a85f30be4176837e85f30be41ba8e28860b11f4194421b805a11f41ae832b0c5a1b3414f8329009a38ac6c38e2913d60fb4182882d0f5e12540c7821b000512560628fa70512438a23ec5e90059066e23e8648831b2e1c0c641998332066c6c042cd859a0b6c5cb8498856f18541b281088527109c37f874682cb0b0424a80cd0dfd00b6149802c808748ec26382bf122500b6999802d056e010c21483570fda42340644043856e00b40b283a3072e0e941ab84290fda04d4846804315c204a46de44ab82360dcc047923a856f0d6c0164165a666059405d802d085210bc1ad89010d9e1fb409a908d01920bba0b2c62d005a0cfc25584bf085210bc1fc84e312021e1c1ad84ef1a660f4c0fb84cd09a6130c565812924fe05943df885309aa0e5415b8dd289ab2ed48848c1289872b8457a84c31632019451a44d3892604ec0be885b18191336537813b02fa216c53944cb8926123c5de44c39516124c54644bf895612fa143c287141112fe21786cf05dd12de4c49049095d12d66f984a30ca912be47182c0895700b48b6813489473c846d480e31af1126616d82cd1731122e7f082c688ff29341074189826a0132016c42f09e200b2085c0c51c51023601780351a6d00b6999802d0bfa0a6c14c833f0c5a02340c4842f09c610a42de83190c920f8c02e847d211a118c085847f0a360a3c2508b53092628ba0c4c08d005a0a6411182bb0c8e09d484680c3085e1e64367800f09560bba046c429085e00b41118189011a48dc91a862b0daa1b0c0f88fd30bf21014952408d831210a4217802d05360a6411186d506320f8c02e908d0216030c20287e71092079c04683af24a90c662518274831310bc27184290c5a00b414d8299067e0ee414484b50c56114c18c8189211a46440618a5a831307c43678223067e171480086fd03120ca424c848a86330a241dc842f044609d411c905b0daa07c423886fd0d9e0624257831903f60dfc0738d8a896b00b431684b70536118c7cd8289077210bc271842905320cfc25a908d058e030c27781f102163f847b7852f123e0b1410944b5885212d421744b79f3610a42178275096b13bc83844af86fe38a224bc35d0c3607ba016c02d0176125a255c35d0d860f82254c32b2475125e016829d0c5a02dc24b80eb04ea4234194847e892f10bc24b842900ba128e1ac9228848f2edc1c48afe805b03f401686cf085d034e242848301a6091a24bc4290b8a126a016c02d085e125c13a8a750472126a24bc3e3092e15c424dc6ed0851035e82592750afa152a016c42f09c60cfc06b8e31005a146c4ff84619b0e03946a0402d9c623d647f38e371c560fc441687af1b0e38446a0802d1b5d035e14f842f026a06ec2a881ab0366126c13a82270002016423184a308c2035c3dd446184ea089c0008429080a1182251c62b044e000400a909f047221244c186d50f3212a224dc42f06ba481409a829f03760e9c0d981ab0aa20cfc718862b08c6125c24d843d01ae4234061449b9c62126671b81230693138c06488b9069213bc01b4497885213bc24a40d780b20cb406b4495939626242be8746891b0d744e5833c8917071c075886c82173c347918d6302163afa243c43d1edd11fe7838d611dfe042c75d43059aba0c146b544738582079c0f5872488df079c0ef81be88cb1b8c125446184ea0d642514439870a1114223843917aa43dc604444d958a285c55f87d915b1111e1c2844508722f5460482dd14dd10e694c8438888b2f9c5368bd30fb2301221ccab3156e2e8c56444339fce38ac6c383f122d620fa205c239046e212487f899088130b0c4c482c10ebe1d6c471811325a50ffe5b28b6116c628cc5a6941f15c10fce96f8e30846727ac11943ef91c63e621f4c0e51ab50f862a8813712f6044c19e431d9cce0c747398e011cea0f7e41287930a690f761ae833d11ba03121edc05d04864eec02a848a87a3148c2908c1717ba2fc43ec8a76879b124c239407d8b3201f2067c0cf13a10eb60da81ad03e90e3604a8978870f2c5457f8a1f0fb22c1a03ec07d07a10e165ec8c0d17da1f64539437fa7c62f641c18bc486f323345b043778c5e227a01bc8c3006e3f5c85287f486cf2f541b3838322862f021bac7690722012a06dc0db17a90dc60c0851286cf2f541c78b1286c31bdc263434997aa302c5378acb0ee60194885432596c2236c5a643218096036417a4319863239c208ec11d0a1d0c3e6e1830f1d650c76803918a8633259475742f99cde3aac1828e4885ef27e4511849116150bd65d48bfd178244cc60142f1972a012c5398c0b21423032177ce6d1d3e0c3c6de42e3870e3f7a170c6fd0a310b7e4088d1f0b150b2e4c0873c858b1c1c15bc0e701d234c2156cd991e0203946b042a78d564b3a149c4f1085d0a3e5a8839116dd0a1e51d8a3710b6) (q (ReplayFast.packedGroup 6 0x47c1f040398bd2000c3f28073070218b422e844f007e11640918609067e04d409b839d06e206ac0d9801b021e00e420f841104ea13c404f835909de019c8e093450905019e4618385088a0bd447b8066813f09d419f8a750daa1b0c2778f9b06ca1b9422380b10e5207ec29d8937118500e6001803f026e006c03985a30fca0a6430e844f002a027c05c8269082a179c54789a30b0e00e205cc3190859027e7cd840904d208e4216858b006e103a039c003007e1f94568809f0c3a18b4001845d089e11642d1803f0246005419f8135026e0dc47a78111038a084403984111c52121427788c31c620e440584073826a00fc09b81111e9e154405c827500e64954547837a817309a421685c50b1600dc8388f9b0fce49543ad8182813f18b4001845d089e11642d187e5013e09d409a8f4f14ea01ce4c78073058d027e113800104d20a7c01f8135026e0dc47a78253042229d4144837f058a07ec73840378d5e14c2001c003006e0256137800680a7262416081e7101100ee062828908fd00e601c8848806f000c003835b006e1b3c0cd40378006001c00180370076014c020824d0129014e13493be80a30dfc21c403b80a6000c0038269037e0084038806d0c5600dc0208015131a191c32285f7007618b4028845710b23474259898280a3118c14d829d017643fc06280511cd901ce3ad875f0071014e01d842509e200ec21286cf007610942718003000e09a40df862b006e010400a898d08a6061422f851b004201cc323875b0ebe18b419f87fd06b24e5401c8053140238c2029c60900a60e0422380b1016641ac17a405385de33ec32d8052806f000c003835b0006066c003807100da09a4126861d0c56010400a803b0d9e161c424803703aa027c14c82c30129027e23180b90daa0ebc14f9235012648dc8c8864b03e100de0018041002a00ec0cd800704d2161c42486cf09e200dc038806d049a18ac316845303ea14e404f829902f5027e04f809483eb005437e818503e2264453a8c7683ab0a6c22b817b858629d44b940b983ce122442c40378006001c1ad81230006066c003807100da09a4271861d0c56010400a803b0c5a018419f89a309e213bc36783590b0e04d456892090aa2212405d817b0d2217e437c80b903aa12248e08f4f14ea0e0471b88c3117200dc45840b9800e09a412692b101710756231893503aa260a0cdc03b084900e601c8c332412044c348418d8d6a0f8204fc2c3058e0a6c2374087819e1222029c30f1ce500ee00184190006010404f85f70ebe000c00382690c5600ec5c384b1037d00ee00a809f0b7a21243158003000e01c42fb805307f200ec7a5819b090207d43418287002a212400180070bee1d9c316835b010e0a6c14e80bb204a042a043c003000e0d641ad86930c5a0184304833f08c6146c11980870a66063471a87691e5e012c47b93a3072225da043c463002a21243418685010e4f340ed81dd024226ec86982150532042e53a810a850f10341704233826a30cc08783ac83eb179c04f41bf80e226ec14584ae813f000c020809e81c3009c06787ee816f14cc09a409f8006001c05b862d013e1b241ad80e0831b2a9451e9371099e2962070cc8514ea31dc252409f8006001c30e86bd0b4201c4134915b013d02de001800706b609a4126862d01c202dc04aca751fce38ac71c8e3d012a0faa05bc2c3058e0a2414c829b233e031405b40e18c56005430e89a3151e000c003835b04d2093431680e10006001c038824d002a04d49048c3314ea02ec0898e2b0d2208cc2d4884881c30b0c1448299053602e61bf80b7863a362a04fc9b50962122a04ac3df1bf901de25e81be80e701c425b9049051626ea035c1df1f4501060398006805b262487f84ae800700b436b80410a66000a020d333005a1b3400a862d000600b42f485d500d60104805884907c604d447d88dd0751010614c829d005a1754001859b0772127c4248427279a30ec09a874703b6077c2298041012a0632035c02d000618b4035901f0baa17a4360801500ee21249e681dd050d01de01680030c5a01ac80f85d50bd21b0400a859b1362162c9e681dd065207d2035d01f0bd21b043c280150b9218241138001093e109c9e68c3b00ba40040ed851b08a6117c2958f9b06ea0384062806b02ca0e14222862f06520c6c5384003800602dc00180bb00060a740e6829b0c5a00b42cd82ad07661b5c36686d30d820d6c2ea84c5109202bc05c818d052604d417780c900ee027a156c003053a073414d862d005a166c36b86d30d8217a42ea835d155e162c05780b9031a0a4c213897b13960a1e1f181f587ba38a20c6c5b70dfd000e999800282cb0b141564003805a1b5c00140779e5e04d40be804b144201dc0948395059e374a001c003084d042647c84ab0ed5027e09a8e35005236fa001c33f005a18b400181090766127c36686d30d820d5c0fa8d33026a010400a89ef0b361fb414386ff0962100c0c68299072e059417988fb013e20d20c6c3b3053e0f4c14581dd03190a1e3f688f9026a010400a8f2f050e0a640b2817d144201dc09482cf1fee34ea143c13502fa012c510821b82520e546da41f59a6604d4020801513de166c0fa81ef0dfe00842138403018605fc41a41f59a1a0a1a084c35b0005023e91a88ea800700b436b9333005a) (ReplayFast.packedGroup 6 0x1ce07082730b8a1092027c625000a16843048015067e000c227865f08ba323c642915b039211641fb86cf0d9a1a0434285cd1876013c1ad8359053e029c8df84d900e604dc2a8818324be23ac395862f01723cbc03c83211e0a3d1c32d8f4c80f3249c03c805081730dfc7374073a7ae24a479780eb1cda39cc32d857700e5029e36486cd0d9e089c13487f7085a0aec18c4077a7ae15dc06280738aa63c12027c6250006001400a84590d9e113c2d08c850d921b341fb8c8f08ba0a7c0398077009e06341ae404f800a1684312800308ba116436786cd0d923214227829f00e601dc61d8c8f27ae001c19f908d092e013a03bcc3b191e00548b683d3000e0774846819906f20862039c2270172354c3fb40678946046c03340058c5a1894002403984be34da002c073000a0054001802d0b461174227916d203e1e1c09a8459000e0f4c14f81db03be17f403b85d50826152c2428081007101de00a88050822121404082ee80e700141ad8625005901be356814f109600841f74005800a02c201cc0730aa612d2002c0150442250401c820f0106083c2a881350bd226fc3458005002a02ec2318f4f04f603bc14f806d00e21ed424486392549001600a8221000a17a44a080398652059a002c0b1026a1b7c03b800703e606b40378459085206d400284ef0a5e49d4229845f1282154401c834702aa28ca01cc29f0dbe001c0f9842909de0054315861d0e161a2c4d18b49044225040dc80390afa0bb42078f9b24a900e600a8849257e00e489580a683731a440dc879a80ef1b7c4df806f026a114c22f81b5035a09ec13980ef053e01b4241807705721c42110c61f0c2e178c4d1878284333a949db81ee842b1e1427886e08427114c170853881e70d1c2718c5b1a7e03ca108cc850d0a1e6c1a3837f1ca1083e2f486de83ef1e1415341f5829a08820f8c5810ba507560209332838b089433141c19236278a0d9c775077906be2ba86fe80af1e1c02b4049872a01220d5c7870f9d066e1128332833313bc4db41819a1a28ca040ccfb01021d72070c59b06c5021e0708407010d029e1f180a682f707940f5838c8103124c040407380e627520b2c1550caa083c6f1411b81d2039c69a40ef883203ba051d2af014503be20b827a80fb3bac6cb8ecd1abe3bf403e8ef081ab082c19c40d3840a06ba064c57d0d62053a059c8e3131a3e62056c0ad07f902c605880b3061a36d2059c30b06123712058c6891ca1027e72c8e9f061639b202fc05f22ea4be48bb87590ebe17f42f087ac8107107420f827a80bf45d411a828b04e20cec038897a80771ddc1e386ef1032075c5234039880a190c241402d813e000c316844f00760a6414e83810072182419f84590c3a0fdc0b280ef005a034c1ce811b00be02c447d82e51f6202cc1b887730782020c222405f9a42005419f80b9188223ec02f80c902f61724369842113de23e406a862308e20ddc3b4417ba11a179c20a848280bf348420f841100be211c242411b822223ec2548972822317a420a831881a703bc304803900760a643168003089e0e0422c816507520d7c865811101a602c2088c46d027604440fd9181079a300a088ced911763c6a016c0ef0c1200e401d82990c5a000c227838108b2059419f909f11f60b94016839d1f620dc422280b319f64a04041c815100e3f5452a84cb178100b601c803b01de0a643168003089e116447d83f70b460ea4088802d01060d72069c13b088a02cc06984d12239020e00a8219010503be304803900760a643168003089e11640b283f714ea427c0bd839d02363ec419485e901dd046e316800307ee182401c803b0532113c22c816502f629d42d180150c3a268c14e837103020ca41c08a75213e02c419f8359023607040fb81df058209a40cc872903f50666222892f0165060600a8329053211cc11c80831092077c675869082f700ec14c8a75000611642278039002a168c1d483290432020c01641659c620e0453a909f02ca0e7441a8fb106e2111a0b2c3810752432c84f8e9901a70e1c1e88384807700ec04fc165165d00ee001803902ca4f5c22e862d007615dc09d809e8077000c22e803902ca4f5c316833f0076138c20f80d28077000c30e80150b460ca42f488050c5a000c22e829f007205949eb803b089e18241ac8a7522563e6c177804d016239c48d183d103f60f3417b416588b2000a04fc09f1e01044619582ed1311035e3f68b3107b5034e07581650ec9020e3168299053a08e411b884913ce0ea420590ff057e020a04fc09f162d02e67cd805d01a5027e792870f1e4101ce0cc850a80cf359c0728d9e809f343410940398006168c316844f08ba00fc01c845902460054304833f00ce107420981350a661b4c360804f070206ac0d9835d0fca04dc2988513076e0f8400d90e3056e3e6c37283291c6202c471788c3088a23dc88f84f51c65013e00380151e9e3d8424293f3013e0dc409b811302220dd41948e31009e05940fd8f0480cf00e40038003007e168c30e862d089e11640918015067e04d44d1816900ce06ac1ae87e50a260f8408f83291c620d2471b40678006116401c845d089e18b409a816900ce1044039409fa4ea060406b40739e9e12141948e291c6202c471b870f1c79019e00185a30072113c30e803f002a268c003835d0fca))))) (q (q (q (ReplayFast.packedGroup 6 0x280c66b4003801617a4002829d05320054312861d0c56000c4d1827b042a01b40388011213e01e42c5802508a6216402788ad0d0a260c2a880030085013e84f870b0d1626fc7b3893507de12cc2254025800a0a74231861d0c56005431280030016004403c858b0532427c2f4827b00e2268c10a802525621a14021c08111f9009614e84630532427c3128003137e0fbc0c285390376013a008c00b000a17a4312800304f601c40368273053a0a6400a80250086004436f84250afa1a0c9148fb3101a32dc04890d280871894315802508a6002c00285e9000609cc113800104f601c403680150c3a268c10a80430d8e33148ad8241049611044064043802a268c0d5868b14ea02ac7138e371c6204d42a88ad12412349c42581fb050a124c21a4025800a0a74231800b0bd21894001827b00e201b400a862b0c3a09cc14c92b1004a00de662915b0d0a00dc1254025802a06ac53a80aa803f38f471380ab060200fc5688e24802318740398848801718b4003800b004a166c0088005053200542ea804307aa4f3429981db0c3a21244d1801f1691010e01285d500160044002829d002a010c424805b00ce1acc3428a3302aa34341a38fb903dd019e01280430bc6019c0618907001600942f180050532427c02d83e300862b4a033c05b000a0a6400880250016010c30e85e30b36019c161806f87c638c2033c5d50296019c09781ef1d2d016e002829d0022009400580430c3a00542cd89a30f0e474c36e81dd033207bc0c04043802a001414c8011004a002c2ea81570b36178c011861d1092057449f85c907021824021805b0c5e1acc342868325a21124797876905b20d3444f405b82ba055c49f85d50bc600540a58067084e04bc1fb8f2f0ed2016c0378ad105b202aa033d2d113960cc48c293ce8087005400282990022009400585d50b36268c2f187870dba1a1402d88ab2776427c04040239c62062c72c400b804a0044002829d0c120054271841d0846105c48d861d0baa27bc36586bf0da213bc278800b00860e8c1cb8135045a25bc39480aa80170a7414c815700160ca4718807d068e019c84f834d06a2008a033d0e3029e003c56880aa8017187414e8299074604d4005909f009f02044b7400b9fd6077c0ed813502ae166c2e48015208221c40a7932f230a4e7410982f1015605f409a800b12de2b3c09d815510b6379c8c08a76804b001c0128169000a0e8c00881f30c4a010e19480a8804b18b400880150c5618744d18215004a07cc31283fe804b004400281f3053a182400a839707aa1e1c7f584ff03b61874315870b22b622b40f782130141007e81383a88023001431280670d9a00b41d1801100ce10742098625000a113c003829d0532005401683b3072e0f241e5900b08b20fdc09a86c106ae010c00f8a331a1a07bc0bd93f2803f04d4016900b07960f241cb804f000e0cfc14e8109106600948d18fd1003e0c82012c835004a020464a81fa8087035c02180811069019e3128011000a013c2278007053a0a6400a8067074600b41ae86cf0d7a197c7d983f7085a331410586850919019e3128011000a013c2278007053a116403b865f0d921b3c08f855f211a019c5194077800a0044312804f08b2187422785a3000e0a743048015005a0e5c1e587e306ae20142718077014308b4033c37900cd01de84680d701020fca027c3a50e6a00b2012c8fb0e5220d2008c625000500163168025009e189400280770022113c0418f9b08b230ec642868501023d8a008c0250bd2013c4a0801500ee017c1dc8625000a168403c827b04e601b4038861d1092268c34186810d0a2f3c07b80a7053e0a2c15d80a10992004431c837f1cde1da4728837d01b239c2053c0bb018a38a47368e510d0e39ca03bc077004a013c00280150bd209ec1398071014e08f442485510475029e2f4827b00da09cc8ad824a80ef00940278625000a168400a80a7089e197c6478c8522b6072422e8459128217a434086850b9a2f3c14f827b017226ec6588a7500ed029e012804f0c4a00142d08c8f190a456c4a085e90d0a029c13d827300e2119419a823b03ba02bc65880ad0215029e01280050bd2323c00a85a10392456c6428625009e1b1c13d827301de01b403882270496000411d8f79050500de35680d48023114c0084025814e013c31280050b4200540038c8f115a32148ad81c912821a14012844f08b211741fb85cd1f360a7c145884b068e055401b8135026e05a400d81fb049220cc0618f3c806f4f5c0b24025800a321434080a70d0a22cc8ad8625000e0ee402785a1002a032409a80bb053e009401b879b0576016c2174037826a05a464286851282456c4568007068e00dc00782492322055c0618f62806f001c01b8137003609240ab81ef1cb9009609a81690246321434286811282001c1dc84e309de13243658647057607cc3cd80c3068e03cc7288025039e0a3c97d89188193001464780150b4207248ad8c85000e029c0ac80c901c20a6c057829281c3001c312800502b232140538685009e250464780150b42072414f828b10960d1c1948e268193001c002915b014e1b2c064829b093503260278005014e0ee4642868109921a144598941053e0aec10840b98042060c14a40a7809e18940028c8512821a1406483e311e501e62ec823904e5) (ReplayFast.packedGroup 6 0x37e47380de83b3239c3ea41cf91ce07620e3c8e70f390616473887682df218c7154153838a212a0a5c8fb065602aa07bc32b11bd038e7d692208143081c9ef408983aa0ca2024ca55149e29cc5378523264900b65218aa7005a0124594896b000e01943c38d3315da04d40948d368093012401681d521ea29d2024c049005a07545218aa704021e1c699835b042e13dc576832317220e5c0948b950a46038c5bc932509c62cac5ba40498bd200b40ea80490f0e34cc5768089172a0e5409a8aa7025236d41cb8b7914862ca40038065159e309469e80df06ae050c5ba408983aa00b40248a4306460e941ad892316520b6c5c9404992d6179453a402d805a2a9c0448049005a2a9c1a8893b165101263c3802d067e41e402480a1159e2ca2050caed172a028410b8b9081432a9c29190c710d213dc7f9839703562de2024caa7009202261a78b7e8093075452193171722124c2478b9307ca2e22016c1d5148601245c8802d0926123c5c980f7171100b60168aed154e04d43d9402d805a2dfc1d1802d0f022dfa024c02d262e2dfa016c02d03aa290c5538201039e0efc40e80a1154e05a457684f10fa230ec2958961171d00b655381d514862e4410081cf077e207442287d110321ffc05e8003005a2de4024816f171a1aac0448b950ef61bc4529818a81132a9c0ea8a4302de2e3427786ab000608040e783bf103a211440c87ff0dd602ec044910324f62e4c34988fe8113146c28e8b8f0112054c6908b750246052a0b7c1d5154e290c00181cf028a13943148185165243cc5c940899022075452180bd09de347c9f98c4116e60fe45c4846908623442024cb7907762a9c0ea8a43017a2bb409a816f025227340d58b8d1b6a2e3c28d86ab07521bd43bd873b03161a4c34c869b133e333431b8b8916ea2e4c62783f9011100b65c881d514862a9c10081cf077e20743e888190f8600b45768135025236d41cf8b9501ce148c02480e50d3d00b60ea8aa714862e440018201039e0efc40e884510de20643ff87c3073a46e45ca80bb03c21a4c0e3851b220609745c984e30059071e55381d51486071c7b081230fea2e3425384ef27e631045c983f9189e2e220f0d27d171e32b429782e5038e048c18a41cf871e0e4457691b9172907362e4816683930f9c56540418082470a0dcc3f9085906d61a78341155506ae1c48968829b1aac323900308062cc40a681ab089106ce7ea836b02e22c420d8c32b06e5059609a8db4800300040b240598002016202fc00100bd01460008050821700040854131800204c20d7c0010e5506b600084c88357000425d41a5800210da0ccc001063d064e00082b0831b000413b418b800208ba0c2c2dd09263f7a099c001044604ca0c0c5532302299c603413b871236d207dc0fb027634ea07dc25b049e34e2073c52301f5038e0948523072a038c4e180e7034905ee3e9827e82df05143bc84e5185d004e00982eb1095059e12680072119040617e83091b6103f601f803d08d5000648d80fd18ee000411383b90766040413a804114e9040648d8c7707720ecc44a40fd9236059c2108c7703da1d5c0f0876307720ecc209841d09be328c0808fa3110d02b607e80ac82cf311404b86350006311404b83b507720832067c0cf0909059619687c682bb18cc15a4159869608a4133415580ca0b5c885414b86820b9c188413b84aa371a097c15b0b0904462c181108187088c0614121808210ba01bc1ff006d047e10481b280770b6401d40098746002208dc36701b5045e1da88c4822316240d740578446015a059c9bd0165042e2ce816e81fb0aa407e829e81c7232c07187de81fb010407e40c5818a2d541c78ae881fb0a6c07e4109849a001a082c203071e4f041cc40f780062552079c0f1209a064a077c523020903b69c28c0881c3075400140d9801612e206ac2bd0545032653790b314ad01ce3ac8751068601ca062c39507222b7a02cc0592821030e4c6935a817307343bd85d70bbe0b2a057c8f7078d02b600182a88153081c07640a7a432450463940839fa247bc8d1406b810601aa050c51b165d01ae275840322f601ac244409193ae483a041c4030ea61d7c2758a5080fb0d448e4407985a64e6c386407784d2001a021c1e7008501ce197824480bf1dec02f83610d4501c65248e8a80cf002c08b405f8ea61d6c39e405b8ba24f42029ccc30dbd01462ea9351063d013e407900880971bd496d404383d60484067403783f206c2016c5e323e100963b8855c802323046a4400b9b4e1e22002c2352321000e316800b000a0a641c08609002a17a4001801104f6020c8de806d00e240ac3d08459279630ec22787490906009402f8f9903be07ac8ed93f301023a5c3b488f71cb210d41a0834f089a46c45564025800a002c00180110bd2020c22780150dbe09ec038806d04e60a7414c80368023000c2d1800b0bd2001414e82990c12005419f835b0c4a113c01686c90cbe1b3c30e8cc522b61a04342801108b20fdc28883b9213e157c252862f004a1d1c216826900a60204028402582f60662008c00b06b6005400280030c4a00b466286cf0cbe1b24349844f06b20cfc2f48299070218240888449085a01b4038826908b2157c4678a7512fe1da479788f72182205c44980110482121406790ff00960c8438c40118002)) (q (ReplayFast.packedGroup 6 0x2f5c6068467178610c421e8501180904865eb8055869e2b32004c1d500aa0bec1ad82170102002404e4055a62e2d8c0ea8a71159a01940f38007010204846af83571756210c01680550a7d04860ea833f07aa02040048acf16c500265668787067e3fac0ee8c4117fe05141ea8f2f181241e42f49387068a00245d5806106a903969fd802c81bb14747db8c04804b3034291877103aa29c41048acd10be265c0d3834f1032074407287c30395002656681d514e208242a681630f7e1f043e287c31fe63ddc43580dd17d602040f880c12662009448185570e8a1db46068bd70a3618b49268d33074a076427b80091a1e1bd45a18b1481bb21ac42981d514e208240698c05033630348dc8b151216147c0b987450aae067c06e81c681a721ac0ea8a710412434421e802d076202fc0ec816d212a30344e1825d162a146c07f8fb7192a47145ff409d826a4e1c6d940398bd20634277891703ee30245668039181a1a4c0e0915b069e49f416f8c0480732b3427785e9122e30340c68693205607dc60493210b4a217c1c8834f103a49f48588845120e0484602851b17d629c40fa9307231a10c44dd8d1107f200e204dc5e906b61fea04ccacd040a02642d291b9181a14746028d1f0d39010627182050a9a3cbc04c91b901360104040409b8d5617a462093270cbe027204cc5e90a9a179c0ea8099120e020204cc20f067e0d6c5eb85e9237230348ff881d108a21bc0ea8a7107222a3c2f391e52162301428d8907260e07d48c68beb086226ec06081b908e90076538806506a60b5c103801d18123f5c40c881d0fd21edc0f8809b013218a2054d1b91819026e538806509c63cbc4838c4125aa4fec9ae8bab005a07340ac409986a629c416b801d040e01946048fd7103a1edc0f8813d028a31045ff401d82d22c5404d809706a629c416b8207077602643b983932596207440b8813112603840548beb18a630140bf85210dd2007406940a986a64b2c03282d7075626e409e8143028a2eac5ff86b70259026e1a98a7105ae081c04d8f7710360e3c1df409b94e20b5c03280a903ae041204cca7100ca2f5c1a982d7049a30341d589e113ca026c04c862d179230247eb8e3101ba064409f81410f1e222430880071ad107c65388beb01023ff2096c1c109d6137424e812d180a14ac256846708d6110c5b940a582e20d3c0fe838f02860b9c19383c30e821d0c40580a483cf002404440d382fe4e4427a911c806f00dc0698850837f118471840b98ef602e449941b7826a19546d940a389223ff202ac24300aa028a0d4c0c10c6200320cdc51d04b905fe0bf90d680630fdc0188b72831b13bc36f41898c660cda0c0c2050ab23fd40d5417da61e05f203bc077037d05fe96390d882af0a840db82a2814f00ac053414798122fa49438bd4823b104c7bc402f805e350201dc353007502961c480a482230e5410f400183ca0002018c6af02210086445803080270084009402d83aa00b2089c593248900ee101803a820b0d3c0824103867e06a207fc7e70eb6437207dc0bb015903e601f818c81e7051c80a40ef8c0218140cc40cf9c4e03fc71e403d81c200f401f80cf0551035e60482dd17a9033e958846a81974d2400a80ce816f13c405b4019803235240158d8c806336340188db680bf017c0c440b38dd60b9c1c5836a814b05c48cd40a380ba4eec244408f8906033c0898a78810b31ac154404381f212143418685008501666da8e5105fe390202bc02b0f1e1ea4051404d826a33646d9403989de0214215402994222b3455b92871581008e32a8cd905ba4e1a00dc035247d003e8e0808e801b08240794009801a0934003800906ae3452004c009049a00340b380d7001e006c1d2878706860e5c243401b801200340b3824d0fda003c321878707a6077c244400f849a00340b3800910860912006c00d0f0e006c7f581df001e00241268007091201740ab400d8036003c004824d232216ec84f87871fd6077c0ee83cf10863db4455805708f61eac43c819b052e003200dc009049a0d5c48d884306ae0934820800f03321b5c00d80150012001c3c38d33262e17742ea8907134a1bf47e382cd01de0f5c419400f8036002431d824d0f0e34cc323802306ae410409a824d000e003a011c01b001218ec1268003002a18fc4f78fd9262e191c3c38d33000e3fac0ef8029026a008c02e939d030214e46e0402381f634f41288dc880370024126800701963f6a004c1d50f0e07cc0118357001209342f181f120f609140b34009849a001c3c380091a6604d401c40098f0e34cc09a8008803300cc0178d2c8013002412680070f0e34cc007c02903cd00262ee801500460d5c12694112082003c00d800913de0a34059400980461e1c1ab824d2822006c0bf8d331f4e1b3402680230f0e0d5c1269411003605fc8209125055634cc7d380190baa1e9c92786cd0d82177400a83c90012016427986fd03321a446a9811d0052384c0818dba804709340038787014a0f5468a85e30102008a0f3c1e71a6d00e601480391b8507ce126800700063fa414e8566833716ec2cd819a832301940fc8819103a1f0c3db81cf032205820f6c79f044e189a0f5c4490d064b8a077c23101de29ec28f8a7e83cf09446d541e182520e3c6da40c38d0a0dbc91e8021018502f615580bd1319) (ReplayFast.packedGroup 6 0x98a00ec00300262c4c00e8c0b07520094565401d80120054537801317aa000c5e08b1301ea035c7998819103a007401b8ba9012e1f443e187770c5a2b2c09a834f035604a428d8db306b22d840aa803b02c2138c384813d028a119c2358bfd088210fc0184037814a2b2a00ecbd51e6620743e8817114de081c0ce81291595000e009800914de2f543bb80d715960d3c05788151ff20074016901d04fa046c05f881d0fa20eac0018b13026a04a46d98db5073e302c0888c030e0200dc01c8359028a06445b0403785ca2c4c004801317aa1ddc53780d7069e02bc40e87d1181604446018135025236d440c880317523f448c78cdd006d000e001800914de004c5ea877701ae2b2c1a780af102a3fe400e802d203a09f41ce9136803b004c5ea801d071e036c81f8b12803b0074004801317aa1ddc53780d715960d3c057881d108a205410383ab13b2277401c814522e202040a38be90c621f6415280c11212313c23b83fb0b1e01fc01586ef038e416443f8f910f1e05dc21d403995962ff401b84ef25a90076144801d17fa13bc565801317aa0d3c08d80371882053420181e502a2019c3d240378012004c5ea877714de035c057881d108a02040a38be90fb203044848c4f0b1e1bbc048401d95962ea40a1800900262f543bb8a6f01ae0d3c057881910062054352918f23be089c00e8b13020a0184032812716c100761728bd50eee0eac1d08c0b003a34ac601401d8dd20614318917117d1004e020931707762adc8b68037001200740098039161e28840a293f910d61f0c024804715c10126032807c808f4fe44338ff910d6200c249877507762adc1ad804715e60d1497091df00c2012201cd31722da0eec55b8037008200740098135025200e2024c22704f1011e4518627005a089c31982d50f3d00e600484931b79004e09a83bb156e00245898129007236cc567834516c22ea4451802d01da18cc0f6813516260eec55b8129007236cc5678b61068a2ea4451802d017e0ec43568bfd028a1e1c3fc81cf02e205cc5e08c0300263f4c2f4850324c231e41cd85ff22b610f4324401da2da04d4020931707762adc00e8b13025200e46d98acf01362d8201cc12906b600e45b0401d80824c5c1dd8ab722da00dc3c38009008e007427b8ae103ce01942778049005a053458380a30f62210462783f9271201d2024c4930f0e012405f82d50c66124c032800d0b9213fa024c35b06ae2b844c98af2803b011c8b6813500824c5c1dd8ab7006e002400e8049005a24ec316812900ee36d41ab838900aa02fc16a849300ca455c4e48b9d0a36343a03bc3bb156e04a46da8db307122b3c02acb4112a6253c687851b01e5012600e8047008245b409a83bb156e24ec892804902fa04ec5a04049800e00240f38065007235840ca80b4803b011c8b6813500824c5c1dd8ab7006e002427b801d005a449403b805500722d9200ec3bb156e04d427b8493043604d41dd8ab700aa2d940328acf22ae00746d9404780824c5c1dd8ab722da00dc1cb8135008e0e9400484930eea0eec55b809b15c2079c03280830f6e227404c81a91fca012204cc4ef01361aac3c385c90db22cac8ad81070399020e0788ffd017e01260728b06808f012400483bb156e01dc02383a51789011e1c0800909261dd41dd8ab702e204a446b80470a36020c1d28bac81070eec55b812907020d140a182e71b66037c1ad80391b9e020c5af40778926431c43587c300922d3c5ce8129068a050c0b08db306b62d02024c35709de1f6a020d31707762adc8b68037001229bc50f877500ee29cc29181350caa01046da809914d60e5c52a804903020d5c27187da8133148c3ba83bb156e13940c0839714a901de03b86f722da1e1c09a865512764494519802d03ce2b3c0db8357149e237c9ff4077a2da295450f81350caa0e241d28db480ab04a458b4041872a287a01cc1e7007100761ab835b149e2cdc16d8038801300740048b6303aa29c40f38acd270e04d401cc065000e34ea012c135043500260128bd70012007458a893b042e13dc6068c09072e1f2c5e1402580aa01045ff83bb003a2c54566809900ee03ac9c38c0d004a217c3b98c09103a05e43c287d109c6044401c4099803a0272020c01d0082303404e8077959a007458a8359026a4e1c5d5838f014a36d41cf8bc28083007458a87052596009440b8c0911261e1427685e902d61a4c4548039a5d63012012cc0d003a2c5401280e6803b2b3400e8169181100768b68bd7069e075400e8b630ef229c40548beb0182153402091b9181a0e4442f90b12272207428d851d09c63cbc4228c050bd2026401c81f5000601dc0508909012e0184069407783aa29c453a80bb00ee034e234842b08620fe468840a9815245b45eb40a987760484054804101a6301428e83912161034e1dd854d00820754538852f219a43447db8bc317023cbc171404183aa29c48dc8c0d00122f5c0b48c0901022b3400e812101a62d8c5ff804127f62e04250851b01b9034e0ea8a7102d23024096808100122f5c8dc8c0d028a1394069812123921fd407481230942146c28e81c3180a10f407f40d383aa29c43df87c310a621ac069819b180904b60548acd00122f5c0ea854d010200745b18041073a04b45e1851b069e0aba096c1d501760e8c1d38003073a))) (q (q (ReplayFast.packedGroup 6 0x23c03d8ead08aa01c44158e9280f71fac1f585690be6209c70f8791052e159403d408f88461064070803300aa015e3f585690225015671d8eb11d1a47dc2d581128067108c019402188460084019c41f08320152010c0e1083e11ac20c84230066008402b8e38804306f4010867901063a32019c0e10066019c21180e123ee38e2033c65b151100ce070841f0832108c73c8d8f006638c473c91f700ce3a6a041c083193500e607a800901c200e2046d1f70011014608182bb00a1020e2b48676810338ec7188e390ca20022015c91b0055010648d80408007246c001407d92362d8a014c91b005101e648d929480eb246c0404037923600da034ce3d00220fc444688290ada4a4200ac0cb022a005202fc0e10119002648d800880b72b4406740539ca639646a2804d00a6108403e40538842194432b8ef8809b0384731404ba372008c02680e100960d6402f404d8096008c07080b8809746e407b8023026a005a024c0f71c61008e34d91b90ef6004c011804b00b61cdc02480530122091a024c05b0a362f24011877b0096004c0c981af08f646e4041804d0092023c88180fe80b7008c3bd804b002611ec04180130046012c0d680e10ef61cfc8dc8bc903161aac0d7847b1cba0e0409a804d009228846d9885d0252043c40c8ac710064d1c1cf810680a70244080404b97921a6c34c80d701c2008c3bd805b0a361cfc1c08013017a246c01b8009005a18bc3af91b90d261c14542808100061dd40258053078a062403c80ad103a20542c780bf22021edc7fc80f1014e0aca029c3811fbe138c28f90c3215a3d5c40e88150b92163c4228ff900a601a4057913f029244ea034c33f218620643ff80bf2202065c18b404b8d321a6c48d80090006016c28d8013017a00b406b80e123721c140508ee5179a01a44e08c4f08620fe403a804a80b7004c34c869b017a246c01b8009005a035c31791b90e0a016c06d8bc9150a020400190b3019201a43ba928313da428c5e689c1189e163c89485f120b2444c30940db80b6004c48d8009237202b457f910317922c4a02dc6990d36246c00480bd005a035c00991b90702016c056892d12622bfc583820702021ddc24880db225a2c4a06dc11f0ab5016e1c080130d321a6c05e891b001200b406b91b9071e26a412389ad01422f34248912d00b6000a048c47b0316045c14880da80b7047c4f640238dee004c8dc80230202091a011d1b90e42059400991b91792016c40388150dee1c840e480f310ba42dc01390f50045016e39080132372016c5e4810480270244009405b8dea1bdc39086e5237204d407981011b6a03ac08381b305fe016c79b8493001203743ee405ba3721bdc39080f302021c743ad86cd0efa016a079c13501e5043e99d8aaa820f2acc0948af8820b2f54589813503c22b2a080c383071e2be207fc77d001101be48d806e8003077400040fd83f2072a06fc03d026d01d6355807501be13bc0f2873b0a2e07aa07bc08901c7246c00940899236022203fc55126a604d2015cb63078a207440d87b7108a22645ab80a9216645344e088d500562d9403f851d01c610ea07ac5e9000d02360ab8134800b023400240f399b2091c6da406f83aa01ba001c1d50005023e0ea81b6802707540094015802a023a021c015008503b600a81e880530754014402383aa008a064c1d50191021e00a80868103075404040eb83aa1952074c01513dd039e0ea81a081cb00543da40df802a1bc206ec0150bb5036e00a89a281af00544ca40d383aa4bd205ac1d5142102ce0ea8a62815f075453040ad83aa287a054c1d5146502960ea8a4e8143075452b409d83aa29aa04dc1d5146d02660ea8a3a802b075400a4097836203da048d105074a248c1914083836a2adc1a28b9e80fb4414004405b80b6002203dce730226399a03bc20922aa3ff2033c6791d0d016602c81011b660c0c71f40578852001c87a80e123ee002202ace2b0852001c87a80e117760022028c3470ebe053c2df8102809304d40e48db2808f056c9c1885509cd010611180510df644d201dc2d911d100e68fb8e30806f075453a4031887e4d4a013cacf004b2a6c1a78b4c803b178c3c390130025006e63580ac801b124c0064005803636da001c00323720072001c01d01762b2c012801317aa29bc06b80031782302c4578817112620544038927003a00243bb80050a3614bc0dd91f51806182449290ee800b2b2c01285512486004c5ea8003124e302c00e818f178229bc06b80150012048c1a788af102a201c40c87c3000a1c24070846708d603f401c843f07ea009c60189a3021e25d46208ba917fa054c0a28036800b048c4578815100e27644ee803b16c200c40e980bf018202cc0168be9000a2ea2018c8af102a201c40e87b70dd6081c88080f10056018c01882e900ae05ec03d836c806347a41b4817502f500960098bd514de035c0018bc1181622bc40a8807103a1edc493801d031e081c4ee8009017600c40958125004a49941838c0323d20da429781d301c200e488080f100c605ea01cc1a30e1100961a788af102e224c40c87ff0fd21bac3bb87150a36348418982e505ce2ea43568025191500c61a788af10321ffc3f487c31b660c441738031175204f401bc35902c22d82018c2e505ce2ea4356802586b20cf45b0822700ca) (ReplayFast.packedGroup 5 0x4c5b084930151004e0128325031e00940018a9b03de01f401982032182206c44c805500262dbc04d895f12b600745ac401380fa080c3bb802b015201dc5ab40039536004c8dc8033069e01f45e480d301ee012c00193a3070220743e88ae10ef6038401189cd16bd000e5e48002804f0de480a401d809a007200fc209040a02d200ec631107900562f480070bd203dc00a80ab0d9604e455b85e901ee0eec0138e26802b17a401e80f700b61754070805f0262042c09a80bb01be0aa40d280d500fd002e2f484210016005420e80e10826167c00e801f1876116c151401f81ee04e41fb8e3101c201e405582a308a2010a00ec05f002b002c00a80f7003d005600a800b083a104c2cf84210baa03dc0858e310186007409a8e27027201448058397001e01e200ec0f71c6214cc1ce800f00e9005600580e1002a0a840998685010a016200ac00b003a17a420e84130b661acc01f801523824e5445991b3051200c40ed818705924f341fb80f9047e0d1c03a8de4802b167c2ea800b083a16cc01f81830d6617a400e80e105420a4407683f7010e1e1400a403f81c2104c01f800f054100fe005841d01c200fc7738c3a807f01d404f4031801602c420e800b0bd200740ef93cd002a0344066803f038a259a00ac07500dd002e00585e90091002e20e85e901ee38d40048413002a470400580b700e9002e2098015238210742f480f7084200c400580d91c5a010422d8c3b00e901060df8e3309820272018c5e901ee1b3447d4015802a00c420e85e901ee1b4c36684131c7a38b400b88fb001612e404b8dfd1c66151c6d7403181c204d42a8804102ad00562f480f70d9a107407084130b3e108402b803f002a04d408e84510061015e030845b1876015a030c2a3001e368447d40578006124c2a785f5016900ce01980490142124c00440338066000a02ac40300a500ce00480a1169a2adc032803318a601ac02a816915fe2f445e98145004e044485480fc806702245e680331c6101565e48bd880a74704037404d818218c43bb82dd040e0eac40e881510361edc4228899014611e4a0680630b561834305856f0b9e1b9c43f8185105e1a84200402380460a0201cc7770c660b443cf82610fe500d616d863310ca1c3412c879e804300846a2403389220282010ce27000e09340708e6300c2014c0108db3006a03d40198e608043001c72c806100a601342cb83eb104e1e44411882f00da09340108e5d1c4e195c4868fbb00ae395c70a8e610126106c13680e502bd00ce32980828043042420c842301c200cc01c8055004247dc06340218846107c20c80e1004200cc01c80550116)) (q (ReplayFast.packedGroup 4 0x38d4416804502b6494a000c01d0d9a000407b801680030cfc07b80330702039c40d88991032200c00e86d70d9a002c2e480e1009e38d471e8daf1c56350447d800702b60c1c0238829231e215c274877900120cac0008013005100262e48373033218bc004892101490076070808d01010006155800080274644016400d855600da003c16f07e238aa000c00901ee00b400f80030066003419f93a3103a205440d87b71ff2226400080b5092600d2000c00d0006000411381670d9a03dc0708e3b0016478c0038011005a002401783f110460f6471e822b043a01a430581188003000407b8033003e0024006833f274620643f4800301c2019c1324001805a03dc019801f0012003419f93a3102a3fe467486330f3e000c476803b09c613940e6805d000201cc26f8053016500360198003001a02d41a980f71c4d003601680090c6603dc00f8003092602fc006810d2746008412c88151ff20572006c0bf092618cc01c825504ae0032001c0a901ee000c03e8e3109262d82001d317003a000c06280131536000c5b28ae100fa00cc10180f721821e1427892eb16be20743e88110803b05a4009ca9b0006004c07b8b6100660d3c019820300fa4e8c40e886f004e02a2009c0f70006004c1478e31002600cc001807d09260e4404c401380fa) (q (ReplayFast.packedGroup 2 0x2001c001073a02ec00e800b01c20a8c0018417001e078a001c0e1000202ec151801d00161b340278003049a09ac002800d0026078a001c0e1000202ec151801d00161b34027818f06ba000c07785dd01ee052c008861b1b5e350447d8e35097204bc7194001803a17a40004005800a36bc6a080071bfa) (ReplayFast.packedGroup 1 0x7400a80e3003a0254000801b003a0004366800b01c2000c05d81bb02ae00642f480f701de38ec7158e3d01d2420433988a4800704d4000c00301f6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31834 : (runProg 6 (evenMask 217) (s31834,get4 s31834 0) p31834).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.H2 := by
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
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
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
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
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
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
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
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
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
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
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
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
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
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
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z745 := (m.upC 14 1 [15, 30] (by decide))
  have Z746 := (m.upC 14 1 [15, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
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
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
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
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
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
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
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
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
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
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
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
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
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
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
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
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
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
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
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
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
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
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2468 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2471 := (m.upC 47 0 [43, 39, 63] (by decide))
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
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2538 := (m.upC 48 1 [56, 16] (by decide))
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
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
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
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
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
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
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
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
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
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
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
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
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
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3189 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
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
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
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
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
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
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3907 := (m.poolC true [19] [16, 32] 1 0 (by decide))
  have Z3943 := (m.poolC true [38] [16, 32] 1 0 (by decide))
  have Z3959 := (m.poolC true [47] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 44] [16] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4161 := (m.poolC true [13, 41] [16] 0 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4225 := (m.poolC true [19, 41] [16] 0 0 (by decide))
  have Z4226 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [19, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4237 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4525 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4653 := (m.poolC true [41, 44] [16] 0 0 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4657 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4659 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4661 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4662 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4663 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5886 := (m.poolC false [17] [30, 46] 0 1 (by decide))
  have Z5922 := (m.poolC false [36] [30, 46] 0 1 (by decide))
  have Z5926 := (m.poolC false [39] [30, 46] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6179 := (m.poolC false [17, 23] [46] 0 0 (by decide))
  have Z6180 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6205 := (m.poolC false [17, 39] [30] 0 0 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6240 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6356 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6359 := (m.poolC false [23, 29] [46] 0 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6376 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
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
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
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
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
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
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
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
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [20, 23, 40] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [23, 24, 43] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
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
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [23, 34, 40] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  intro h18 h26 h42 h76 h82 h86 h88 h90 h100 h102 h104 h106 h124
  have u18 := negOk (f:=f) (i:=18) (fun eq => h18 ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u36 := (R u100 Z1818 100)
  have u38 := (R u102 Z1924 102)
  have u49 := Z2507
  have u113 := Z2508
  have u60 := (R u124 Z3071 124)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s31834 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3572,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u15 Z763 15),Z4718,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R Z1789 u36 36),(R (R Z5842 u42 42) u106 106),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u113 Z2739 113),(R (R Z7177 u18 18) u82 82),(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u1 Z211 1),Z3794,(R u1 Z211 1),(R u1 Z211 1)⟩,⟨Z1038,Z4902,Z1038,Z1038⟩,⟨Z2022,(R (R Z6186 u18 18) u82 82),Z2022,Z2022⟩,⟨(R u113 Z2943 113),(R (R Z7254 u18 18) u82 82),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R (R Z404 u88 88) u104 104),(R Z4078 u76 76),(R (R Z404 u88 88) u104 104),(R (R Z404 u88 88) u104 104)⟩,⟨(R u26 Z1292 26),Z5144,(R u26 Z1292 26),(R u26 Z1292 26)⟩,⟨Z2319,Z6580,Z2319,Z2319⟩,⟨(R u127 Z3166 127),(R (R Z7515 u88 88) u104 104),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u79 Z648 79),Z4450,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1500,Z5458,Z1500,Z1500⟩,⟨(R u113 Z2533 113),(R Z6894 u104 104),(R u113 Z2533 113),(R u113 Z2533 113)⟩,(R u127 Z3294 127)⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3620,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u113 (R u65 Z853 65) 113),Z4763,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u100 Z1860 100),(R Z5926 u104 104),(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨(R u102 Z2793 102),(R (R Z7200 u18 18) u82 82),(R u102 Z2793 102),(R u102 Z2793 102)⟩⟩,⟨⟨(R (R Z271 u22 22) u38 38),Z3842,(R (R Z271 u22 22) u38 38),(R (R Z271 u22 22) u38 38)⟩,⟨(R (R u86 (R Z1124 u82 82) 86) u88 88),(R Z4934 u76 76),(R (R u86 (R Z1124 u82 82) 86) u88 88),(R (R u86 (R Z1124 u82 82) 86) u88 88)⟩,⟨Z2096,(R (R Z6212 u18 18) u82 82),Z2096,Z2096⟩,⟨(R u63 Z3030 63),(R (R Z7278 u18 18) u82 82),(R u63 Z3030 63),(R u63 Z3030 63)⟩⟩,⟨⟨Z455,Z4140,Z455,Z455⟩,⟨Z1361,Z5191,Z1361,Z1361⟩,⟨Z2358,Z6656,Z2358,Z2358⟩,⟨Z3210,(R (R Z7548 u88 88) u104 104),Z3210,Z3210⟩⟩,⟨⟨Z694,Z4504,Z694,Z694⟩,⟨Z1536,Z5604,Z1536,Z1536⟩,⟨(R u113 Z2572 113),(R Z6975 u104 104),(R u113 Z2572 113),(R u113 Z2572 113)⟩,Z3351⟩⟩,⟨⟨⟨(R Z87 u82 82),Z3680,(R Z87 u82 82),(R Z87 u82 82)⟩,⟨Z961,Z4805,Z961,Z961⟩,⟨(R u102 Z1901 102),Z6023,(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨(R u127 Z2847 127),(R (R Z7216 u18 18) u82 82),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u15 Z309 15),Z3885,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R Z1176 u88 88),(R (R (R Z5029 u42 42) u76 76) u106 106),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2191,Z6256,Z2191,Z2191⟩,⟨(R u124 Z3106 124),(R Z7315 u88 88),(R u124 Z3106 124),(R u124 Z3106 124)⟩⟩,⟨⟨(R u15 Z517 15),Z4188,(R u15 Z517 15),(R u15 Z517 15)⟩,⟨(R u26 Z1395 26),(R (R Z5251 u42 42) u106 106),(R u26 Z1395 26),(R u26 Z1395 26)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R (R (R Z6750 u18 18) u82 82) u88 88),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u63 Z3232 63),(R Z7671 u104 104),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨Z719,Z4630,Z719,Z719⟩,⟨Z1628,(R (R Z5689 u42 42) u106 106),Z1628,Z1628⟩,⟨(R u113 Z2634 113),(R (R Z7049 u18 18) u82 82),(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3433⟩⟩,⟨⟨⟨Z141,Z3746,Z141,Z141⟩,⟨Z990,(R (R Z4876 u42 42) u106 106),Z990,Z990⟩,⟨(R (R u102 Z1971 102) u104 104),Z6132,(R (R u102 Z1971 102) u104 104),(R (R u102 Z1971 102) u104 104)⟩,⟨Z2883,(R (R Z7235 u18 18) u82 82),Z2883,Z2883⟩⟩,⟨⟨Z363,(R (R Z4024 u42 42) u106 106),Z363,Z363⟩,⟨(R Z1205 u22 22),(R (R Z5066 u42 42) u106 106),(R Z1205 u22 22),(R Z1205 u22 22)⟩,⟨Z2241,Z6460,Z2241,Z2241⟩,⟨(R u124 Z3122 124),(R (R Z7494 u88 88) u104 104),(R u124 Z3122 124),(R u124 Z3122 124)⟩⟩,⟨⟨Z586,Z4240,Z586,Z586⟩,⟨Z1452,(R (R Z5294 u42 42) u106 106),Z1452,Z1452⟩,⟨(R Z2502 u104 104),(R Z6795 u88 88),(R Z2502 u104 104),(R Z2502 u104 104)⟩,(R u127 Z3258 127)⟩,⟨⟨(R u79 Z745 79),(R (R Z4661 u42 42) u106 106),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5749,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u100 Z2689 100),(R Z7093 u88 88),(R u100 Z2689 100),(R u100 Z2689 100)⟩,Z3498⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3591,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u15 Z767 15),(R Z4734 u76 76),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u100 Z1799 100),(R (R Z5847 u42 42) u106 106),(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨Z2753,(R (R Z7183 u18 18) u82 82),Z2753,Z2753⟩⟩,⟨⟨(R u65 Z226 65),Z3810,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u86 Z1051 86),(R Z4916 u76 76),(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨(R Z2028 u104 104),(R (R Z6194 u18 18) u82 82),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u113 Z2953 113),(R (R Z7260 u18 18) u82 82),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u1 Z415 1),(R Z4098 u76 76),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u26 Z1300 26),Z5166,(R u26 Z1300 26),(R u26 Z1300 26)⟩,⟨Z2329,Z6596,Z2329,Z2329⟩,⟨Z3189,(R Z7520 u88 88),Z3189,Z3189⟩⟩,⟨⟨(R u79 Z659 79),Z4460,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u26 Z1506 26),(R (R Z5481 u42 42) u106 106),(R u26 Z1506 26),(R u26 Z1506 26)⟩,⟨(R u113 Z2538 113),(R (R Z6905 u18 18) u82 82),(R u113 Z2538 113),(R u113 Z2538 113)⟩,(R u127 Z3298 127)⟩⟩,⟨⟨⟨Z35,Z3637,Z35,Z35⟩,⟨Z922,Z4769,Z922,Z922⟩,⟨(R (R u100 Z1867 100) u104 104),(R (R Z5962 u18 18) u82 82),(R (R u100 Z1867 100) u104 104),(R (R u100 Z1867 100) u104 104)⟩,⟨(R u86 Z2797 86),(R (R (R Z7204 u18 18) u82 82) u88 88),(R u86 Z2797 86),(R u86 Z2797 86)⟩⟩,⟨⟨(R u86 Z276 86),Z3861,(R u86 Z276 86),(R u86 Z276 86)⟩,⟨(R (R u86 (R Z1128 u82 82) 86) u88 88),(R Z4963 u76 76),(R (R u86 (R Z1128 u82 82) 86) u88 88),(R (R u86 (R Z1128 u82 82) 86) u88 88)⟩,⟨(R Z2107 u42 42),(R (R Z6220 u18 18) u82 82),(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R u127 (R u124 Z3049 124) 127),(R (R Z7285 u18 18) u82 82),(R u127 (R u124 Z3049 124) 127),(R u127 (R u124 Z3049 124) 127)⟩⟩,⟨⟨(R u26 Z471 26),Z4158,(R u26 Z471 26),(R u26 Z471 26)⟩,⟨Z1366,(R (R Z5215 u42 42) u106 106),Z1366,Z1366⟩,⟨(R (R Z2373 u38 38) u42 42),Z6684,(R (R Z2373 u38 38) u42 42),(R (R Z2373 u38 38) u42 42)⟩,⟨Z3214,(R Z7557 u88 88),Z3214,Z3214⟩⟩,⟨⟨Z702,(R (R Z4525 u42 42) u106 106),Z702,Z702⟩,⟨(R Z1549 u90 90),(R (R Z5634 u42 42) u106 106),(R Z1549 u90 90),(R Z1549 u90 90)⟩,⟨Z2594,(R Z7018 u104 104),Z2594,Z2594⟩,Z3372⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3690,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z967,Z4810,Z967,Z967⟩,⟨Z1911,(R (R Z6036 u18 18) u82 82),Z1911,Z1911⟩,⟨Z2855,(R (R Z7222 u18 18) u82 82),Z2855,Z2855⟩⟩,⟨⟨(R u79 Z334 79),(R Z3974 u76 76),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1181,(R (R (R Z5037 u42 42) u76 76) u106 106),Z1181,Z1181⟩,⟨Z2204,(R Z6356 u88 88),Z2204,Z2204⟩,⟨(R u124 Z3110 124),Z7332,(R u124 Z3110 124),(R u124 Z3110 124)⟩⟩,⟨⟨(R u15 Z531 15),Z4208,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1400,Z5257,Z1400,Z1400⟩,⟨(R u127 (R u79 Z2446 79) 127),(R (R Z6754 u18 18) u82 82),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u63 Z3239 63),(R Z7715 u104 104),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨Z723,Z4640,Z723,Z723⟩,⟨Z1644,Z5702,Z1644,Z1644⟩,⟨Z2647,Z7056,Z2647,Z2647⟩,Z3451⟩⟩,⟨⟨⟨(R Z165 u36 36),Z3759,(R Z165 u36 36),(R Z165 u36 36)⟩,⟨Z1004,Z4882,Z1004,Z1004⟩,⟨(R u102 Z1975 102),Z6148,(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨(R Z2907 u88 88),(R (R Z7239 u18 18) u82 82),(R Z2907 u88 88),(R Z2907 u88 88)⟩⟩,⟨⟨Z372,Z4036,Z372,Z372⟩,⟨(R u26 Z1241 26),Z5072,(R u26 Z1241 26),(R u26 Z1241 26)⟩,⟨(R (R (R Z2268 u36 36) u42 42) u60 60),Z6476,(R (R (R Z2268 u36 36) u42 42) u60 60),(R (R (R Z2268 u36 36) u42 42) u60 60)⟩,⟨(R u63 Z3127 63),(R Z7501 u88 88),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z590,(R (R Z4342 u42 42) u106 106),Z590,Z590⟩,⟨Z1469,Z5302,Z1469,Z1469⟩,⟨(R u49 Z2514 49),(R Z6804 u88 88),(R u49 Z2514 49),(R u49 Z2514 49)⟩,(R u127 Z3262 127)⟩,⟨⟨(R u79 Z750 79),(R (R Z4670 u42 42) u106 106),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1712,(R (R Z5819 u42 42) u106 106),Z1712,Z1712⟩,⟨(R u124 (R u100 Z2693 100) 124),Z7115,(R u124 (R u100 Z2693 100) 124),(R u124 (R u100 Z2693 100) 124)⟩,Z3510⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3596,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u79 Z788 79),(R (R (R Z4744 u42 42) u76 76) u106 106),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R u100 Z1846 100),Z5857,(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨(R (R Z2777 u22 22) u38 38),(R (R (R Z7188 u18 18) u82 82) u88 88),(R (R Z2777 u22 22) u38 38),(R (R Z2777 u22 22) u38 38)⟩⟩,⟨⟨(R u65 Z238 65),Z3817,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u86 Z1058 86),(R Z4922 u76 76),(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨Z2040,(R (R Z6200 u18 18) u82 82),Z2040,Z2040⟩,⟨Z2961,(R (R Z7267 u18 18) u82 82),Z2961,Z2961⟩⟩,⟨⟨(R u65 Z437 65),(R Z4108 u76 76),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u26 (R Z1309 u18 18) 26),(R (R Z5173 u42 42) u106 106),(R u26 (R Z1309 u18 18) 26),(R u26 (R Z1309 u18 18) 26)⟩,⟨Z2342,Z6616,Z2342,Z2342⟩,⟨Z3197,(R (R Z7532 u88 88) u104 104),Z3197,Z3197⟩⟩,⟨⟨Z676,Z4482,Z676,Z676⟩,⟨(R u26 Z1513 26),(R (R Z5490 u42 42) u106 106),(R u26 Z1513 26),(R u26 Z1513 26)⟩,⟨(R u49 Z2543 49),(R (R Z6912 u18 18) u82 82),(R u49 Z2543 49),(R u49 Z2543 49)⟩,Z3318⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3644,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z941,Z4776,Z941,Z941⟩,⟨Z1871,Z5984,Z1871,Z1871⟩,⟨(R u63 Z2814 63),(R (R (R (R Z7208 u18 18) u82 82) u88 88) u104 104),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u86 Z285 86),Z3874,(R u86 Z285 86),(R u86 Z285 86)⟩,⟨Z1142,(R Z4988 u76 76),Z1142,Z1142⟩,⟨Z2125,(R (R Z6226 u18 18) u82 82),Z2125,Z2125⟩,⟨(R u127 Z3057 127),(R (R Z7290 u18 18) u82 82),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R (R Z506 u76 76) u90 90),(R (R Z4163 u42 42) u106 106),(R (R Z506 u76 76) u90 90),(R (R Z506 u76 76) u90 90)⟩,⟨Z1381,Z5221,Z1381,Z1381⟩,⟨(R u102 Z2388 102),Z6720,(R u102 Z2388 102),(R u102 Z2388 102)⟩,⟨Z3219,(R Z7566 u88 88),Z3219,Z3219⟩⟩,⟨⟨Z708,Z4530,Z708,Z708⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5640,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2609 49),(R (R Z7040 u18 18) u82 82),(R u49 Z2609 49),(R u49 Z2609 49)⟩,Z3392⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3703,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z976,Z4835,Z976,Z976⟩,⟨(R u102 Z1957 102),Z6084,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨Z2871,(R (R Z7227 u18 18) u82 82),Z2871,Z2871⟩⟩,⟨⟨(R u79 Z343 79),Z3992,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1190,(R Z5047 u76 76),Z1190,Z1190⟩,⟨Z2217,(R Z6368 u88 88),Z2217,Z2217⟩,⟨(R u124 Z3114 124),(R Z7403 u88 88),(R u124 Z3114 124),(R u124 Z3114 124)⟩⟩,⟨⟨(R u79 Z556 79),(R (R Z4226 u42 42) u106 106),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u26 Z1408 26),Z5264,(R u26 Z1408 26),(R u26 Z1408 26)⟩,⟨Z2468,(R (R Z6761 u18 18) u82 82),Z2468,Z2468⟩,⟨(R u127 Z3249 127),(R Z7751 u104 104),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u15 Z731 15),(R (R Z4652 u42 42) u106 106),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1655,(R (R Z5732 u42 42) u106 106),Z1655,Z1655⟩,⟨(R (R Z2673 u36 36) u60 60),(R Z7083 u88 88),(R (R Z2673 u36 36) u60 60),(R (R Z2673 u36 36) u60 60)⟩,Z3456⟩⟩,⟨⟨⟨(R u100 Z183 100),Z3763,(R u100 Z183 100),(R u100 Z183 100)⟩,⟨(R (R Z1017 u82 82) u88 88),(R (R Z4886 u42 42) u106 106),(R (R Z1017 u82 82) u88 88),(R (R Z1017 u82 82) u88 88)⟩,⟨Z1983,(R (R Z6172 u18 18) u82 82),Z1983,Z1983⟩,⟨(R (R Z2911 u88 88) u104 104),(R (R Z7244 u18 18) u82 82),(R (R Z2911 u88 88) u104 104),(R (R Z2911 u88 88) u104 104)⟩⟩,⟨⟨Z378,(R Z4050 u76 76),Z378,Z378⟩,⟨Z1280,Z5101,Z1280,Z1280⟩,⟨(R u124 (R u100 Z2285 100) 124),Z6548,(R u124 (R u100 Z2285 100) 124),(R u124 (R u100 Z2285 100) 124)⟩,⟨(R u127 Z3151 127),(R (R Z7505 u88 88) u104 104),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u15 Z621 15),Z4424,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1479,Z5311,Z1479,Z1479⟩,⟨(R u113 Z2525 113),Z6818,(R u113 Z2525 113),(R u113 Z2525 113)⟩,(R u63 Z3267 63)⟩,⟨⟨(R u79 Z754 79),Z4684,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R (R Z1736 u36 36) u42 42),Z5828,(R (R Z1736 u36 36) u42 42),(R (R Z1736 u36 36) u42 42)⟩,⟨(R u49 Z2706 49),Z7124,(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3525⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3616,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z810 u76 76),Z4751,(R Z810 u76 76),(R Z810 u76 76)⟩,⟨(R u100 Z1853 100),Z5867,(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨(R u102 Z2787 102),(R (R Z7192 u18 18) u82 82),(R u102 Z2787 102),(R u102 Z2787 102)⟩⟩,⟨⟨Z249,Z3829,Z249,Z249⟩,⟨(R u86 Z1111 86),(R Z4929 u76 76),(R u86 Z1111 86),(R u86 Z1111 86)⟩,⟨(R (R Z2053 u36 36) u38 38),(R (R (R Z6205 u18 18) u82 82) u104 104),(R (R Z2053 u36 36) u38 38),(R (R Z2053 u36 36) u38 38)⟩,⟨(R u124 Z2992 124),(R (R (R Z7274 u18 18) u82 82) u104 104),(R u124 Z2992 124),(R u124 Z2992 124)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4120 u76 76),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1341,Z5179,Z1341,Z1341⟩,⟨Z2347,(R Z6636 u104 104),Z2347,Z2347⟩,⟨Z3202,(R Z7541 u88 88),Z3202,Z3202⟩⟩,⟨⟨Z690,Z4496,Z690,Z690⟩,⟨Z1529,Z5503,Z1529,Z1529⟩,⟨(R u49 Z2549 49),(R Z6948 u88 88),(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3325⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3663,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z950,Z4781,Z950,Z950⟩,⟨(R Z1894 u38 38),Z6012,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u127 Z2837 127),(R (R (R Z7212 u18 18) u82 82) u88 88),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u102 (R u86 Z292 86) 102),Z3879,(R u102 (R u86 Z292 86) 102),(R u102 (R u86 Z292 86) 102)⟩,⟨Z1167,(R Z5006 u76 76),Z1167,Z1167⟩,⟨(R Z2133 u106 106),(R (R Z6231 u18 18) u82 82),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u124 Z3099 124),(R Z7308 u88 88),(R u124 Z3099 124),(R u124 Z3099 124)⟩⟩,⟨⟨(R (R Z510 u90 90) u106 106),Z4174,(R (R Z510 u90 90) u106 106),(R (R Z510 u90 90) u106 106)⟩,⟨Z1390,Z5241,Z1390,Z1390⟩,⟨(R Z2397 u106 106),Z6732,(R Z2397 u106 106),(R Z2397 u106 106)⟩,⟨Z3223,Z7649,Z3223,Z3223⟩⟩,⟨⟨Z715,Z4544,Z715,Z715⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5660,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2623 113),(R (R Z7044 u18 18) u82 82),(R u113 Z2623 113),(R u113 Z2623 113)⟩,Z3399⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3733,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z980,Z4853,Z980,Z980⟩,⟨(R u102 Z1967 102),(R (R Z6104 u18 18) u82 82),(R u102 Z1967 102),(R u102 Z1967 102)⟩,⟨Z2877,(R (R (R Z7231 u18 18) u82 82) u104 104),Z2877,Z2877⟩⟩,⟨⟨Z353,Z4006,Z353,Z353⟩,⟨Z1200,(R Z5055 u76 76),Z1200,Z1200⟩,⟨Z2236,(R (R Z6376 u88 88) u104 104),Z2236,Z2236⟩,⟨(R u124 Z3118 124),(R Z7407 u88 88),(R u124 Z3118 124),(R u124 Z3118 124)⟩⟩,⟨⟨Z579,Z4234,Z579,Z579⟩,⟨(R u124 Z1429 124),Z5288,(R u124 Z1429 124),(R u124 Z1429 124)⟩,⟨Z2477,Z6767,Z2477,Z2477⟩,(R u127 Z3253 127)⟩,⟨⟨(R u15 Z741 15),(R (R Z4657 u42 42) u106 106),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5737 u42 42) u106 106),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u100 Z2683 100),(R Z7087 u88 88),(R u100 Z2683 100),(R u100 Z2683 100)⟩,Z3463⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3769,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R Z1021 u88 88),Z4895,(R Z1021 u88 88),(R Z1021 u88 88)⟩,⟨Z2002,(R (R (R Z6179 u18 18) u82 82) u88 88),Z2002,Z2002⟩,⟨(R u49 Z2926 49),(R (R (R Z7250 u18 18) u82 82) u104 104),(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨(R Z400 u88 88),(R Z4064 u76 76),(R Z400 u88 88),(R Z400 u88 88)⟩,⟨(R Z1286 u90 90),(R (R Z5131 u42 42) u106 106),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2302,Z6571,Z2302,Z2302⟩,⟨(R u127 Z3162 127),(R Z7509 u88 88),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u15 Z634 15),(R (R Z4442 u42 42) u106 106),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1495,(R (R Z5447 u42 42) u106 106),Z1495,Z1495⟩,⟨(R u113 Z2529 113),(R Z6865 u104 104),(R u113 Z2529 113),(R u113 Z2529 113)⟩,(R u63 Z3274 63)⟩,⟨⟨(R u15 Z759 15),Z4698,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1765,Z5836,Z1765,Z1765⟩,⟨(R u113 Z2731 113),Z7170,(R u113 Z2731 113),(R u113 Z2731 113)⟩,Z3542⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3575,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u15 Z764 15),Z4720,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R u100 Z1796 100),(R (R Z5843 u42 42) u106 106),(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R u113 Z2743 113),(R (R Z7178 u18 18) u82 82),(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u1 Z213 1),Z3795,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1039,(R Z4904 u76 76),Z1039,Z1039⟩,⟨(R Z2024 u104 104),(R (R Z6188 u18 18) u82 82),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u113 Z2946 113),(R (R Z7255 u18 18) u82 82),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R (R Z405 u88 88) u104 104),(R Z4092 u76 76),(R (R Z405 u88 88) u104 104),(R (R Z405 u88 88) u104 104)⟩,⟨(R u26 Z1294 26),Z5145,(R u26 Z1294 26),(R u26 Z1294 26)⟩,⟨Z2321,Z6584,Z2321,Z2321⟩,⟨Z3175,(R Z7517 u88 88),Z3175,Z3175⟩⟩,⟨⟨(R u79 Z656 79),Z4454,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u26 Z1501 26),Z5460,(R u26 Z1501 26),(R u26 Z1501 26)⟩,⟨(R u113 Z2534 113),Z6898,(R u113 Z2534 113),(R u113 Z2534 113)⟩,(R u127 (R u124 Z3295 124) 127)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3632,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u113 (R u65 Z856 65) 113),Z4764,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u100 Z1864 100),Z5956,(R u100 Z1864 100),(R u100 Z1864 100)⟩,⟨(R u86 Z2794 86),(R (R Z7201 u18 18) u82 82),(R u86 Z2794 86),(R u86 Z2794 86)⟩⟩,⟨⟨(R (R Z272 u22 22) u38 38),Z3847,(R (R Z272 u22 22) u38 38),(R (R Z272 u22 22) u38 38)⟩,⟨(R (R u86 (R Z1125 u82 82) 86) u88 88),(R Z4936 u76 76),(R (R u86 (R Z1125 u82 82) 86) u88 88),(R (R u86 (R Z1125 u82 82) 86) u88 88)⟩,⟨Z2099,(R (R Z6214 u18 18) u82 82),Z2099,Z2099⟩,⟨(R u63 Z3031 63),(R (R Z7280 u18 18) u82 82),(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨Z459,Z4142,Z459,Z459⟩,⟨Z1362,Z5209,Z1362,Z1362⟩,⟨Z2364,Z6660,Z2364,Z2364⟩,⟨Z3211,(R (R Z7549 u88 88) u104 104),Z3211,Z3211⟩⟩,⟨⟨Z695,Z4510,Z695,Z695⟩,⟨(R u86 Z1540 86),Z5605,(R u86 Z1540 86),(R u86 Z1540 86)⟩,⟨(R u113 Z2573 113),Z6979,(R u113 Z2573 113),(R u113 Z2573 113)⟩,Z3355⟩⟩,⟨⟨⟨Z88,Z3682,Z88,Z88⟩,⟨Z964,(R (R Z4806 u42 42) u106 106),Z964,Z964⟩,⟨(R u102 Z1905 102),Z6024,(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u127 Z2849 127),(R (R Z7217 u18 18) u82 82),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u15 Z320 15),Z3907,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R Z1177 u88 88),(R Z5033 u76 76),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2197,(R Z6268 u104 104),Z2197,Z2197⟩,⟨(R u124 Z3107 124),(R Z7318 u88 88),(R u124 Z3107 124),(R u124 Z3107 124)⟩⟩,⟨⟨(R u15 Z518 15),Z4194,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R u26 Z1396 26),Z5253,(R u26 Z1396 26),(R u26 Z1396 26)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R (R Z6751 u18 18) u82 82),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u63 Z3233 63),(R Z7672 u104 104),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨Z720,Z4634,Z720,Z720⟩,⟨Z1629,(R (R Z5690 u42 42) u106 106),Z1629,Z1629⟩,⟨(R u113 Z2635 113),(R (R Z7050 u18 18) u82 82),(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3434⟩⟩,⟨⟨⟨Z146,Z3749,Z146,Z146⟩,⟨(R Z991 u18 18),Z4877,(R Z991 u18 18),(R Z991 u18 18)⟩,⟨(R (R u102 Z1972 102) u104 104),Z6136,(R (R u102 Z1972 102) u104 104),(R (R u102 Z1972 102) u104 104)⟩,⟨Z2884,(R (R Z7236 u18 18) u82 82),Z2884,Z2884⟩⟩,⟨⟨Z365,Z4028,Z365,Z365⟩,⟨(R Z1208 u22 22),Z5067,(R Z1208 u22 22),(R Z1208 u22 22)⟩,⟨Z2242,(R Z6468 u104 104),Z2242,Z2242⟩,⟨(R u124 Z3123 124),(R Z7496 u88 88),(R u124 Z3123 124),(R u124 Z3123 124)⟩⟩,⟨⟨Z587,Z4242,Z587,Z587⟩,⟨Z1464,(R (R Z5295 u42 42) u106 106),Z1464,Z1464⟩,⟨(R Z2504 u104 104),(R (R Z6799 u88 88) u104 104),(R Z2504 u104 104),(R Z2504 u104 104)⟩,(R u127 Z3259 127)⟩,⟨⟨(R u79 Z746 79),(R (R Z4662 u42 42) u106 106),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5751,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u124 (R u100 Z2690 100) 124),Z7107,(R u124 (R u100 Z2690 100) 124),(R u124 (R u100 Z2690 100) 124)⟩,Z3501⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3593,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u15 Z768 15),(R Z4736 u76 76),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R u100 Z1800 100),(R (R Z5849 u42 42) u106 106),(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨Z2755,(R (R Z7184 u18 18) u82 82),Z2755,Z2755⟩⟩,⟨⟨(R u65 Z227 65),Z3811,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u86 Z1052 86),(R Z4917 u76 76),(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨Z2029,(R (R Z6195 u18 18) u82 82),Z2029,Z2029⟩,⟨(R u113 Z2955 113),(R (R Z7262 u18 18) u82 82),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u1 Z424 1),(R Z4100 u76 76),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R u26 Z1301 26),Z5168,(R u26 Z1301 26),(R u26 Z1301 26)⟩,⟨Z2331,(R Z6604 u104 104),Z2331,Z2331⟩,⟨Z3194,(R Z7521 u88 88),Z3194,Z3194⟩⟩,⟨⟨(R u79 Z660 79),Z4466,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u26 Z1507 26),Z5484,(R u26 Z1507 26),(R u26 Z1507 26)⟩,⟨(R u113 Z2540 113),(R (R Z6906 u18 18) u82 82),(R u113 Z2540 113),(R u113 Z2540 113)⟩,(R u127 Z3299 127)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3639,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z924,Z4771,Z924,Z924⟩,⟨(R u100 Z1868 100),(R (R Z5963 u18 18) u82 82),(R u100 Z1868 100),(R u100 Z1868 100)⟩,⟨(R u102 (R u86 Z2798 86) 102),(R (R (R Z7205 u18 18) u82 82) u88 88),(R u102 (R u86 Z2798 86) 102),(R u102 (R u86 Z2798 86) 102)⟩⟩,⟨⟨(R u102 Z277 102),Z3866,(R u102 Z277 102),(R u102 Z277 102)⟩,⟨Z1129,(R (R (R Z4984 u42 42) u76 76) u106 106),Z1129,Z1129⟩,⟨(R Z2108 u42 42),(R (R Z6222 u18 18) u82 82),(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨(R u127 (R u124 Z3050 124) 127),(R (R Z7286 u18 18) u82 82),(R u127 (R u124 Z3050 124) 127),(R u127 (R u124 Z3050 124) 127)⟩⟩,⟨⟨(R u26 Z473 26),Z4160,(R u26 Z473 26),(R u26 Z473 26)⟩,⟨Z1369,Z5216,Z1369,Z1369⟩,⟨(R u102 Z2376 102),Z6696,(R u102 Z2376 102),(R u102 Z2376 102)⟩,⟨Z3216,(R Z7558 u88 88),Z3216,Z3216⟩⟩,⟨⟨Z703,(R (R Z4526 u42 42) u106 106),Z703,Z703⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R Z5635 u42 42) u106 106),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2597 49),(R (R Z7037 u18 18) u82 82),(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3373⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3691,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z969,Z4812,Z969,Z969⟩,⟨Z1923,Z6072,Z1923,Z1923⟩,⟨Z2859,(R (R Z7223 u18 18) u82 82),Z2859,Z2859⟩⟩,⟨⟨(R u79 Z335 79),(R Z3976 u76 76),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1187,(R (R (R Z5038 u42 42) u76 76) u106 106),Z1187,Z1187⟩,⟨Z2209,(R Z6359 u88 88),Z2209,Z2209⟩,⟨(R u124 Z3111 124),(R Z7398 u88 88),(R u124 Z3111 124),(R u124 Z3111 124)⟩⟩,⟨⟨(R u79 Z550 79),Z4210,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1402,Z5260,Z1402,Z1402⟩,⟨(R u127 (R u79 Z2447 79) 127),(R (R (R Z6757 u18 18) u82 82) u104 104),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u63 Z3241 63),(R Z7716 u104 104),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u15 Z726 15),Z4646,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1645,Z5706,Z1645,Z1645⟩,⟨(R (R Z2668 u36 36) u60 60),Z7057,(R (R Z2668 u36 36) u60 60),(R (R Z2668 u36 36) u60 60)⟩,Z3452⟩⟩,⟨⟨⟨(R u100 Z174 100),Z3760,(R u100 Z174 100),(R u100 Z174 100)⟩,⟨Z1005,(R (R Z4883 u42 42) u106 106),Z1005,Z1005⟩,⟨(R (R u102 Z1976 102) u104 104),Z6164,(R (R u102 Z1976 102) u104 104),(R (R u102 Z1976 102) u104 104)⟩,⟨(R (R Z2908 u88 88) u104 104),(R (R Z7240 u18 18) u82 82),(R (R Z2908 u88 88) u104 104),(R (R Z2908 u88 88) u104 104)⟩⟩,⟨⟨Z373,Z4038,Z373,Z373⟩,⟨Z1273,Z5091,Z1273,Z1273⟩,⟨(R u100 Z2273 100),Z6536,(R u100 Z2273 100),(R u100 Z2273 100)⟩,⟨(R u63 Z3128 63),(R Z7502 u88 88),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z591,(R (R Z4344 u42 42) u106 106),Z591,Z591⟩,⟨Z1470,Z5303,Z1470,Z1470⟩,⟨(R u49 Z2515 49),(R Z6805 u88 88),(R u49 Z2515 49),(R u49 Z2515 49)⟩,(R u127 Z3263 127)⟩,⟨⟨(R u79 Z751 79),(R (R Z4672 u42 42) u106 106),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R (R (R Z1733 u36 36) u38 38) u42 42),(R (R Z5820 u42 42) u106 106),(R (R (R Z1733 u36 36) u38 38) u42 42),(R (R (R Z1733 u36 36) u38 38) u42 42)⟩,⟨Z2700,Z7120,Z2700,Z2700⟩,Z3517⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3613,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u79 Z792 79),(R Z4747 u76 76),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R u100 Z1847 100),Z5859,(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨(R (R Z2778 u22 22) u38 38),(R (R Z7189 u18 18) u82 82),(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩⟩,⟨⟨(R u65 Z239 65),Z3823,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1063,(R Z4924 u76 76),Z1063,Z1063⟩,⟨Z2050,(R (R Z6202 u18 18) u82 82),Z2050,Z2050⟩,⟨Z2965,(R (R Z7269 u18 18) u82 82),Z2965,Z2965⟩⟩,⟨⟨(R u65 Z440 65),(R Z4110 u76 76),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u26 (R Z1310 u18 18) 26),(R (R Z5174 u42 42) u106 106),(R u26 (R Z1310 u18 18) 26),(R u26 (R Z1310 u18 18) 26)⟩,⟨Z2343,Z6624,Z2343,Z2343⟩,⟨Z3199,(R Z7533 u88 88),Z3199,Z3199⟩⟩,⟨⟨Z680,Z4484,Z680,Z680⟩,⟨Z1516,(R (R Z5491 u42 42) u106 106),Z1516,Z1516⟩,⟨(R u49 Z2544 49),(R (R Z6914 u18 18) u82 82),(R u49 Z2544 49),(R u49 Z2544 49)⟩,Z3320⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3647,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z943,(R (R Z4777 u42 42) u106 106),Z943,Z943⟩,⟨Z1885,Z6000,Z1885,Z1885⟩,⟨(R u63 Z2815 63),(R (R (R Z7209 u18 18) u82 82) u88 88),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u86 Z287 86),Z3875,(R u86 Z287 86),(R u86 Z287 86)⟩,⟨Z1153,(R (R (R Z4995 u42 42) u76 76) u106 106),Z1153,Z1153⟩,⟨Z2128,(R (R Z6227 u18 18) u82 82),Z2128,Z2128⟩,⟨(R u127 Z3061 127),(R (R Z7291 u18 18) u82 82),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R (R Z507 u76 76) u106 106),(R (R Z4164 u42 42) u106 106),(R (R Z507 u76 76) u106 106),(R (R Z507 u76 76) u106 106)⟩,⟨Z1382,Z5236,Z1382,Z1382⟩,⟨(R u102 Z2389 102),Z6726,(R u102 Z2389 102),(R u102 Z2389 102)⟩,⟨Z3220,Z7567,Z3220,Z3220⟩⟩,⟨⟨Z709,Z4534,Z709,Z709⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5647,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u49 Z2610 49),(R (R Z7041 u18 18) u82 82),(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3393⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3716,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z977,Z4838,Z977,Z977⟩,⟨(R u102 Z1958 102),Z6096,(R u102 Z1958 102),(R u102 Z1958 102)⟩,⟨Z2872,(R (R Z7228 u18 18) u82 82),Z2872,Z2872⟩⟩,⟨⟨(R u79 Z344 79),Z3998,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1191,(R Z5050 u76 76),Z1191,Z1191⟩,⟨Z2219,(R Z6370 u88 88),Z2219,Z2219⟩,⟨(R u124 Z3115 124),(R (R Z7404 u88 88) u104 104),(R u124 Z3115 124),(R u124 Z3115 124)⟩⟩,⟨⟨(R u79 Z557 79),(R (R Z4227 u42 42) u106 106),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1411,Z5265,Z1411,Z1411⟩,⟨Z2469,(R (R Z6762 u18 18) u82 82),Z2469,Z2469⟩,⟨(R u127 Z3250 127),(R Z7752 u104 104),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u15 Z732 15),(R (R Z4653 u42 42) u106 106),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R Z1656 u88 88),(R (R Z5733 u42 42) u106 106),(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R u124 Z2678 124),(R Z7084 u88 88),(R u124 Z2678 124),(R u124 Z2678 124)⟩,Z3458⟩⟩,⟨⟨⟨(R u100 Z186 100),Z3764,(R u100 Z186 100),(R u100 Z186 100)⟩,⟨(R (R Z1018 u82 82) u88 88),(R (R Z4888 u42 42) u106 106),(R (R Z1018 u82 82) u88 88),(R (R Z1018 u82 82) u88 88)⟩,⟨Z1984,(R (R Z6174 u18 18) u82 82),Z1984,Z1984⟩,⟨Z2912,(R (R Z7245 u18 18) u82 82),Z2912,Z2912⟩⟩,⟨⟨Z379,(R Z4052 u76 76),Z379,Z379⟩,⟨(R Z1282 u90 90),(R (R Z5120 u42 42) u106 106),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2295,Z6552,Z2295,Z2295⟩,⟨(R u127 Z3152 127),(R Z7506 u88 88),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u15 Z622 15),Z4426,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1480,Z5432,Z1480,Z1480⟩,⟨(R u113 Z2526 113),(R Z6822 u104 104),(R u113 Z2526 113),(R u113 Z2526 113)⟩,(R u63 Z3268 63)⟩,⟨⟨(R u79 Z755 79),Z4690,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R (R Z1737 u38 38) u42 42),Z5829,(R (R Z1737 u38 38) u42 42),(R (R Z1737 u38 38) u42 42)⟩,⟨(R u49 Z2707 49),(R Z7154 u104 104),(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3536⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3617,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z811,Z4756,Z811,Z811⟩,⟨(R u100 Z1854 100),Z5870,(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨(R u86 Z2788 86),(R (R (R Z7195 u18 18) u82 82) u104 104),(R u86 Z2788 86),(R u86 Z2788 86)⟩⟩,⟨⟨Z258,Z3830,Z258,Z258⟩,⟨(R u86 Z1112 86),(R (R (R Z4930 u42 42) u76 76) u106 106),(R u86 Z1112 86),(R u86 Z1112 86)⟩,⟨(R (R Z2056 u36 36) u38 38),(R (R (R Z6206 u18 18) u82 82) u104 104),(R (R Z2056 u36 36) u38 38),(R (R Z2056 u36 36) u38 38)⟩,⟨(R u124 Z3002 124),(R (R (R Z7275 u18 18) u82 82) u104 104),(R u124 Z3002 124),(R u124 Z3002 124)⟩⟩,⟨⟨(R u65 Z449 65),Z4122,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1355,Z5180,Z1355,Z1355⟩,⟨Z2348,(R Z6640 u104 104),Z2348,Z2348⟩,⟨Z3203,(R Z7542 u88 88),Z3203,Z3203⟩⟩,⟨⟨Z691,Z4498,Z691,Z691⟩,⟨Z1530,Z5507,Z1530,Z1530⟩,⟨(R u113 Z2568 113),(R Z6949 u88 88),(R u113 Z2568 113),(R u113 Z2568 113)⟩,Z3326⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3665,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z951,Z4783,Z951,Z951⟩,⟨(R Z1896 u38 38),Z6015,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u127 Z2840 127),(R (R (R Z7213 u18 18) u82 82) u88 88),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u102 (R u86 Z293 86) 102),Z3880,(R u102 (R u86 Z293 86) 102),(R u102 (R u86 Z293 86) 102)⟩,⟨Z1168,(R Z5008 u76 76),Z1168,Z1168⟩,⟨(R Z2134 u106 106),(R (R Z6232 u18 18) u82 82),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u124 Z3100 124),(R Z7309 u88 88),(R u124 Z3100 124),(R u124 Z3100 124)⟩⟩,⟨⟨(R (R (R Z511 u76 76) u90 90) u106 106),Z4176,(R (R (R Z511 u76 76) u90 90) u106 106),(R (R (R Z511 u76 76) u90 90) u106 106)⟩,⟨Z1392,Z5243,Z1392,Z1392⟩,⟨Z2401,(R Z6734 u88 88),Z2401,Z2401⟩,⟨Z3224,Z7664,Z3224,Z3224⟩⟩,⟨⟨Z716,Z4550,Z716,Z716⟩,⟨Z1606,Z5662,Z1606,Z1606⟩,⟨(R u113 Z2624 113),(R (R Z7045 u18 18) u82 82),(R u113 Z2624 113),(R u113 Z2624 113)⟩,Z3417⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3735,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z987,Z4855,Z987,Z987⟩,⟨(R u102 Z1968 102),Z6108,(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨Z2878,(R (R Z7232 u18 18) u82 82),Z2878,Z2878⟩⟩,⟨⟨Z356,Z4008,Z356,Z356⟩,⟨Z1201,Z5058,Z1201,Z1201⟩,⟨Z2237,(R Z6387 u88 88),Z2237,Z2237⟩,⟨(R u124 Z3119 124),Z7412,(R u124 Z3119 124),(R u124 Z3119 124)⟩⟩,⟨⟨Z580,Z4237,Z580,Z580⟩,⟨(R u124 Z1438 124),Z5289,(R u124 Z1438 124),(R u124 Z1438 124)⟩,⟨Z2478,(R Z6779 u88 88),Z2478,Z2478⟩,(R u127 Z3254 127)⟩,⟨⟨(R u79 Z742 79),(R (R Z4658 u42 42) u106 106),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5740,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u124 Z2684 124),(R (R Z7088 u88 88) u104 104),(R u124 Z2684 124),(R u124 Z2684 124)⟩,Z3464⟩⟩,⟨⟨⟨(R u1 Z199 1),Z3773,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R (R Z1022 u82 82) u88 88),Z4897,(R (R Z1022 u82 82) u88 88),(R (R Z1022 u82 82) u88 88)⟩,⟨Z2003,(R (R (R Z6180 u18 18) u82 82) u88 88),Z2003,Z2003⟩,⟨(R u49 Z2927 49),(R (R Z7251 u18 18) u82 82),(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R Z401 u104 104),(R Z4070 u76 76),(R Z401 u104 104),(R Z401 u104 104)⟩,⟨Z1287,Z5135,Z1287,Z1287⟩,⟨Z2303,Z6572,Z2303,Z2303⟩,⟨(R u127 Z3163 127),(R Z7510 u88 88),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u79 Z645 79),(R (R Z4444 u42 42) u106 106),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1496,Z5451,Z1496,Z1496⟩,⟨(R u113 Z2530 113),(R (R Z6884 u18 18) u82 82),(R u113 Z2530 113),(R u113 Z2530 113)⟩,(R u127 (R u124 Z3291 124) 127)⟩,⟨⟨(R u15 Z760 15),Z4706,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1783,(R (R Z5838 u42 42) u106 106),Z1783,Z1783⟩,⟨(R u113 Z2732 113),(R (R Z7173 u18 18) u82 82),(R u113 Z2732 113),(R u113 Z2732 113)⟩,Z3543⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3578,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u15 Z765 15),Z4726,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u100 Z1797 100),(R (R Z5844 u42 42) u106 106),(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R u113 Z2744 113),(R (R Z7180 u18 18) u82 82),(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3799,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z1046 u22 22),(R Z4910 u76 76),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨(R Z2025 u104 104),(R (R Z6190 u18 18) u82 82),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u113 Z2947 113),(R (R Z7256 u18 18) u82 82),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨Z406,(R (R (R Z4094 u42 42) u76 76) u106 106),Z406,Z406⟩,⟨(R u26 Z1295 26),Z5147,(R u26 Z1295 26),(R u26 Z1295 26)⟩,⟨Z2326,Z6587,Z2326,Z2326⟩,⟨Z3177,(R Z7518 u88 88),Z3177,Z3177⟩⟩,⟨⟨(R u79 Z657 79),Z4456,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1503,Z5461,Z1503,Z1503⟩,⟨(R u113 Z2535 113),(R (R Z6901 u18 18) u82 82),(R u113 Z2535 113),(R u113 Z2535 113)⟩,(R u127 (R u124 Z3296 124) 127)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3633,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u113 (R u65 Z857 65) 113),Z4765,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R (R u100 Z1865 100) u104 104),Z5959,(R (R u100 Z1865 100) u104 104),(R (R u100 Z1865 100) u104 104)⟩,⟨(R u102 (R u86 Z2795 86) 102),(R (R (R Z7202 u18 18) u82 82) u88 88),(R u102 (R u86 Z2795 86) 102),(R u102 (R u86 Z2795 86) 102)⟩⟩,⟨⟨(R (R Z273 u22 22) u38 38),Z3848,(R (R Z273 u22 22) u38 38),(R (R Z273 u22 22) u38 38)⟩,⟨(R (R u86 Z1126 86) u88 88),(R Z4955 u76 76),(R (R u86 Z1126 86) u88 88),(R (R u86 Z1126 86) u88 88)⟩,⟨Z2102,(R (R Z6216 u18 18) u82 82),Z2102,Z2102⟩,⟨(R u63 Z3037 63),(R (R Z7283 u18 18) u82 82),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u26 Z462 26),Z4144,(R u26 Z462 26),(R u26 Z462 26)⟩,⟨Z1363,Z5210,Z1363,Z1363⟩,⟨(R (R Z2369 u38 38) u42 42),Z6668,(R (R Z2369 u38 38) u42 42),(R (R Z2369 u38 38) u42 42)⟩,⟨Z3212,(R (R Z7551 u88 88) u104 104),Z3212,Z3212⟩⟩,⟨⟨Z696,Z4512,Z696,Z696⟩,⟨(R u86 Z1541 86),Z5629,(R u86 Z1541 86),(R u86 Z1541 86)⟩,⟨(R u113 Z2575 113),(R Z6985 u104 104),(R u113 Z2575 113),(R u113 Z2575 113)⟩,Z3357⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3686,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z965,Z4807,Z965,Z965⟩,⟨(R u102 Z1906 102),(R (R Z6034 u18 18) u82 82),(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R u127 Z2850 127),(R (R Z7218 u18 18) u82 82),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u79 Z328 79),Z3943,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R Z1179 u88 88),(R Z5035 u76 76),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2198,Z6280,Z2198,Z2198⟩,⟨(R u124 Z3108 124),(R Z7319 u88 88),(R u124 Z3108 124),(R u124 Z3108 124)⟩⟩,⟨⟨(R u15 Z519 15),Z4202,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R u26 Z1397 26),Z5254,(R u26 Z1397 26),(R u26 Z1397 26)⟩,⟨(R u127 (R u79 Z2437 79) 127),(R (R Z6752 u18 18) u82 82),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u63 Z3236 63),Z7685,(R u63 Z3236 63),(R u63 Z3236 63)⟩⟩,⟨⟨Z721,Z4636,Z721,Z721⟩,⟨Z1630,(R (R Z5692 u42 42) u106 106),Z1630,Z1630⟩,⟨(R u113 Z2636 113),(R (R Z7052 u18 18) u82 82),(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3436⟩⟩,⟨⟨⟨Z158,Z3756,Z158,Z158⟩,⟨(R Z992 u18 18),Z4878,(R Z992 u18 18),(R Z992 u18 18)⟩,⟨(R (R u102 Z1973 102) u104 104),Z6140,(R (R u102 Z1973 102) u104 104),(R (R u102 Z1973 102) u104 104)⟩,⟨Z2886,(R (R Z7237 u18 18) u82 82),Z2886,Z2886⟩⟩,⟨⟨Z366,Z4030,Z366,Z366⟩,⟨Z1235,Z5069,Z1235,Z1235⟩,⟨Z2249,Z6472,Z2249,Z2249⟩,⟨Z3124,(R Z7497 u88 88),Z3124,Z3124⟩⟩,⟨⟨Z588,Z4250,Z588,Z588⟩,⟨Z1465,(R (R Z5297 u42 42) u106 106),Z1465,Z1465⟩,⟨(R Z2505 u104 104),(R Z6801 u88 88),(R Z2505 u104 104),(R Z2505 u104 104)⟩,(R u127 Z3260 127)⟩,⟨⟨(R u79 Z747 79),(R (R Z4663 u42 42) u106 106),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5817 u42 42) u106 106),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u124 Z2691 124),(R Z7111 u104 104),(R u124 Z2691 124),(R u124 Z2691 124)⟩,Z3505⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3594,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u79 Z786 79),(R Z4740 u76 76),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1808,(R (R Z5851 u42 42) u106 106),Z1808,Z1808⟩,⟨Z2764,(R (R Z7185 u18 18) u82 82),Z2764,Z2764⟩⟩,⟨⟨(R u65 Z232 65),Z3813,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u86 Z1053 86),(R Z4918 u76 76),(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨Z2038,(R (R Z6196 u18 18) u82 82),Z2038,Z2038⟩,⟨(R u113 Z2956 113),(R (R Z7263 u18 18) u82 82),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u1 Z426 1),(R Z4102 u76 76),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u26 Z1304 26),Z5169,(R u26 Z1304 26),(R u26 Z1304 26)⟩,⟨Z2338,Z6608,Z2338,Z2338⟩,⟨Z3195,(R (R Z7524 u88 88) u104 104),Z3195,Z3195⟩⟩,⟨⟨Z669,Z4468,Z669,Z669⟩,⟨Z1510,(R (R Z5488 u42 42) u106 106),Z1510,Z1510⟩,⟨Z2541,(R (R Z6907 u18 18) u82 82),Z2541,Z2541⟩,(R u127 Z3300 127)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3641,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z925,Z4772,Z925,Z925⟩,⟨(R (R u100 Z1869 100) u104 104),(R (R Z5964 u18 18) u82 82),(R (R u100 Z1869 100) u104 104),(R (R u100 Z1869 100) u104 104)⟩,⟨(R u102 (R u86 Z2799 86) 102),(R (R (R Z7206 u18 18) u82 82) u88 88),(R u102 (R u86 Z2799 86) 102),(R u102 (R u86 Z2799 86) 102)⟩⟩,⟨⟨(R u86 Z281 86),Z3868,(R u86 Z281 86),(R u86 Z281 86)⟩,⟨Z1130,(R Z4986 u76 76),Z1130,Z1130⟩,⟨Z2121,(R (R Z6223 u18 18) u82 82),Z2121,Z2121⟩,⟨(R u127 (R u124 Z3051 124) 127),(R (R Z7287 u18 18) u82 82),(R u127 (R u124 Z3051 124) 127),(R u127 (R u124 Z3051 124) 127)⟩⟩,⟨⟨(R u26 Z476 26),(R (R Z4161 u42 42) u106 106),(R u26 Z476 26),(R u26 Z476 26)⟩,⟨Z1375,Z5218,Z1375,Z1375⟩,⟨(R u102 Z2382 102),(R (R Z6714 u18 18) u82 82),(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨Z3217,(R Z7560 u88 88),Z3217,Z3217⟩⟩,⟨⟨Z704,(R (R Z4527 u42 42) u106 106),Z704,Z704⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z5637 u42 42) u106 106),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2598 49),(R (R Z7038 u18 18) u82 82),(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3378⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3694,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z970,Z4827,Z970,Z970⟩,⟨(R u102 Z1955 102),(R Z6076 u104 104),(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨Z2865,(R (R Z7224 u18 18) u82 82),Z2865,Z2865⟩⟩,⟨⟨(R u79 Z340 79),Z3978,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1188,(R (R (R Z5039 u42 42) u76 76) u106 106),Z1188,Z1188⟩,⟨Z2211,(R Z6364 u88 88),Z2211,Z2211⟩,⟨(R u124 Z3112 124),(R Z7399 u88 88),(R u124 Z3112 124),(R u124 Z3112 124)⟩⟩,⟨⟨(R u79 Z551 79),Z4222,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u26 Z1405 26),(R (R Z5261 u42 42) u106 106),(R u26 Z1405 26),(R u26 Z1405 26)⟩,⟨Z2454,(R (R Z6759 u18 18) u82 82),Z2454,Z2454⟩,⟨(R u63 Z3247 63),Z7727,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u15 Z727 15),Z4648,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R Z1653 u88 88),(R (R Z5725 u42 42) u106 106),(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨(R Z2670 u36 36),Z7071,(R Z2670 u36 36),(R Z2670 u36 36)⟩,Z3454⟩⟩,⟨⟨⟨(R u100 Z177 100),Z3761,(R u100 Z177 100),(R u100 Z177 100)⟩,⟨Z1006,(R (R Z4884 u42 42) u106 106),Z1006,Z1006⟩,⟨Z1977,Z6168,Z1977,Z1977⟩,⟨(R (R Z2909 u88 88) u104 104),(R (R (R Z7241 u18 18) u82 82) u104 104),(R (R Z2909 u88 88) u104 104),(R (R Z2909 u88 88) u104 104)⟩⟩,⟨⟨Z374,Z4040,Z374,Z374⟩,⟨Z1274,(R (R Z5095 u42 42) u106 106),Z1274,Z1274⟩,⟨(R u124 Z2274 124),Z6540,(R u124 Z2274 124),(R u124 Z2274 124)⟩,⟨(R u63 Z3136 63),(R Z7503 u88 88),(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨Z618,Z4356,Z618,Z618⟩,⟨Z1471,Z5307,Z1471,Z1471⟩,⟨(R u49 Z2518 49),Z6807,(R u49 Z2518 49),(R u49 Z2518 49)⟩,Z3264⟩,⟨⟨(R u79 Z752 79),Z4680,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R (R (R Z1734 u36 36) u38 38) u42 42),(R (R Z5822 u42 42) u106 106),(R (R (R Z1734 u36 36) u38 38) u42 42),(R (R (R Z1734 u36 36) u38 38) u42 42)⟩,⟨(R u49 Z2701 49),(R Z7121 u104 104),(R u49 Z2701 49),(R u49 Z2701 49)⟩,Z3521⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3614,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u79 Z793 79),(R Z4748 u76 76),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R u100 Z1848 100),Z5861,(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R (R Z2779 u22 22) u38 38),(R (R Z7190 u18 18) u82 82),(R (R Z2779 u22 22) u38 38),(R (R Z2779 u22 22) u38 38)⟩⟩,⟨⟨Z244,Z3826,Z244,Z244⟩,⟨Z1075,(R Z4925 u76 76),Z1075,Z1075⟩,⟨(R (R Z2051 u36 36) u38 38),(R (R Z6203 u18 18) u82 82),(R (R Z2051 u36 36) u38 38),(R (R Z2051 u36 36) u38 38)⟩,⟨(R u26 Z2972 26),(R (R (R Z7272 u18 18) u82 82) u104 104),(R u26 Z2972 26),(R u26 Z2972 26)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4112 u76 76),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u26 Z1311 26),(R (R Z5175 u42 42) u106 106),(R u26 Z1311 26),(R u26 Z1311 26)⟩,⟨Z2344,Z6628,Z2344,Z2344⟩,⟨Z3200,(R Z7534 u88 88),Z3200,Z3200⟩⟩,⟨⟨Z688,(R (R Z4486 u42 42) u106 106),Z688,Z688⟩,⟨(R u26 Z1519 26),(R (R Z5493 u42 42) u106 106),(R u26 Z1519 26),(R u26 Z1519 26)⟩,⟨(R u49 Z2546 49),(R (R Z6915 u18 18) u82 82),(R u49 Z2546 49),(R u49 Z2546 49)⟩,Z3321⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3649,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z948,Z4778,Z948,Z948⟩,⟨Z1886,(R Z6004 u104 104),Z1886,Z1886⟩,⟨(R u63 Z2826 63),(R (R (R Z7210 u18 18) u82 82) u88 88),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u102 Z288 102),Z3876,(R u102 Z288 102),(R u102 Z288 102)⟩,⟨Z1154,(R Z5004 u76 76),Z1154,Z1154⟩,⟨(R Z2130 u106 106),(R (R Z6228 u18 18) u82 82),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u127 Z3062 127),(R (R Z7292 u18 18) u82 82),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R (R (R Z508 u76 76) u90 90) u106 106),Z4170,(R (R (R Z508 u76 76) u90 90) u106 106),(R (R (R Z508 u76 76) u90 90) u106 106)⟩,⟨Z1388,Z5239,Z1388,Z1388⟩,⟨Z2390,Z6727,Z2390,Z2390⟩,⟨Z3221,Z7574,Z3221,Z3221⟩⟩,⟨⟨Z710,Z4538,Z710,Z710⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5649,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2621 113),(R (R Z7042 u18 18) u82 82),(R u113 Z2621 113),(R u113 Z2621 113)⟩,Z3395⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3726,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z978,(R (R Z4842 u42 42) u106 106),Z978,Z978⟩,⟨(R u102 Z1959 102),(R (R Z6102 u18 18) u82 82),(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨Z2874,(R (R Z7229 u18 18) u82 82),Z2874,Z2874⟩⟩,⟨⟨(R u79 Z346 79),Z4000,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1192,(R Z5051 u76 76),Z1192,Z1192⟩,⟨Z2229,(R Z6372 u88 88),Z2229,Z2229⟩,⟨(R u124 Z3116 124),(R Z7405 u88 88),(R u124 Z3116 124),(R u124 Z3116 124)⟩⟩,⟨⟨(R Z562 u76 76),(R (R Z4228 u42 42) u106 106),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1425,Z5267,Z1425,Z1425⟩,⟨Z2471,(R (R Z6763 u18 18) u82 82),Z2471,Z2471⟩,⟨(R u127 Z3251 127),Z7766,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u15 Z734 15),(R (R Z4654 u42 42) u106 106),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R Z1657 u88 88),(R (R Z5734 u42 42) u106 106),(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R u124 (R u100 Z2681 100) 124),(R Z7085 u88 88),(R u124 (R u100 Z2681 100) 124),(R u124 (R u100 Z2681 100) 124)⟩,Z3460⟩⟩,⟨⟨⟨(R Z188 u76 76),Z3765,(R Z188 u76 76),(R Z188 u76 76)⟩,⟨(R (R Z1019 u82 82) u88 88),Z4891,(R (R Z1019 u82 82) u88 88),(R (R Z1019 u82 82) u88 88)⟩,⟨Z1999,(R (R Z6176 u18 18) u82 82),Z1999,Z1999⟩,⟨(R u49 Z2920 49),(R (R Z7247 u18 18) u82 82),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨Z380,(R Z4054 u76 76),Z380,Z380⟩,⟨(R Z1283 u90 90),Z5123,(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2300,Z6556,Z2300,Z2300⟩,⟨(R u127 Z3153 127),(R Z7507 u88 88),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u15 Z630 15),Z4438,(R u15 Z630 15),(R u15 Z630 15)⟩,⟨Z1490,(R (R Z5436 u42 42) u106 106),Z1490,Z1490⟩,⟨(R u113 Z2527 113),(R Z6832 u104 104),(R u113 Z2527 113),(R u113 Z2527 113)⟩,(R u63 Z3272 63)⟩,⟨⟨(R u79 Z757 79),Z4694,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u102 (R u100 Z1750 100) 102),Z5832,(R u102 (R u100 Z1750 100) 102),(R u102 (R u100 Z1750 100) 102)⟩,⟨(R u49 Z2719 49),(R Z7155 u104 104),(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3539⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3618,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u49 (R u1 Z827 1) 49),Z4757,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u100 Z1858 100),(R (R Z5886 u18 18) u82 82),(R u100 Z1858 100),(R u100 Z1858 100)⟩,⟨(R u102 (R u86 Z2789 86) 102),(R (R Z7197 u18 18) u82 82),(R u102 (R u86 Z2789 86) 102),(R u102 (R u86 Z2789 86) 102)⟩⟩,⟨⟨(R Z269 u38 38),Z3831,(R Z269 u38 38),(R Z269 u38 38)⟩,⟨(R u86 Z1122 86),(R Z4931 u76 76),(R u86 Z1122 86),(R u86 Z1122 86)⟩,⟨Z2083,(R (R (R Z6207 u18 18) u82 82) u104 104),Z2083,Z2083⟩,⟨(R (R Z3016 u90 90) u106 106),(R (R (R Z7276 u18 18) u82 82) u104 104),(R (R Z3016 u90 90) u106 106),(R (R Z3016 u90 90) u106 106)⟩⟩,⟨⟨(R u65 Z450 65),Z4124,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1356,Z5184,Z1356,Z1356⟩,⟨Z2351,(R Z6648 u104 104),Z2351,Z2351⟩,⟨Z3208,(R (R Z7546 u88 88) u104 104),Z3208,Z3208⟩⟩,⟨⟨Z692,Z4500,Z692,Z692⟩,⟨(R u86 Z1534 86),(R (R Z5591 u42 42) u106 106),(R u86 Z1534 86),(R u86 Z1534 86)⟩,⟨(R u113 Z2569 113),(R Z6954 u88 88),(R u113 Z2569 113),(R u113 Z2569 113)⟩,Z3327⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3668,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z952,Z4800,Z952,Z952⟩,⟨(R u102 Z1899 102),Z6016,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u127 Z2841 127),(R (R (R Z7214 u18 18) u82 82) u88 88),(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨Z300,Z3881,Z300,Z300⟩,⟨Z1171,(R Z5009 u76 76),Z1171,Z1171⟩,⟨Z2135,(R Z6240 u88 88),Z2135,Z2135⟩,⟨(R u124 Z3101 124),(R Z7312 u88 88),(R u124 Z3101 124),(R u124 Z3101 124)⟩⟩,⟨⟨Z512,Z4180,Z512,Z512⟩,⟨Z1393,Z5244,Z1393,Z1393⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6736,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3225,(R Z7669 u104 104),Z3225,Z3225⟩⟩,⟨⟨Z717,(R (R Z4622 u42 42) u106 106),Z717,Z717⟩,⟨Z1617,Z5684,Z1617,Z1617⟩,⟨(R u113 Z2632 113),(R (R (R Z7046 u18 18) u82 82) u104 104),(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3420⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3739,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z988,Z4856,Z988,Z988⟩,⟨(R u102 Z1969 102),(R Z6116 u88 88),(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨Z2880,(R (R Z7233 u18 18) u82 82),Z2880,Z2880⟩⟩,⟨⟨Z357,Z4018,Z357,Z357⟩,⟨Z1202,Z5061,Z1202,Z1202⟩,⟨Z2238,(R Z6391 u88 88),Z2238,Z2238⟩,⟨(R u124 Z3120 124),(R Z7489 u88 88),(R u124 Z3120 124),(R u124 Z3120 124)⟩⟩,⟨⟨Z581,Z4238,Z581,Z581⟩,⟨(R (R Z1441 u76 76) u90 90),(R (R Z5292 u42 42) u106 106),(R (R Z1441 u76 76) u90 90),(R (R Z1441 u76 76) u90 90)⟩,⟨Z2479,(R Z6793 u88 88),Z2479,Z2479⟩,(R u127 Z3255 127)⟩,⟨⟨(R u79 Z743 79),(R (R Z4659 u42 42) u106 106),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5743,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u124 (R u100 Z2687 100) 124),(R Z7090 u88 88),(R u124 (R u100 Z2687 100) 124),(R u124 (R u100 Z2687 100) 124)⟩,Z3465⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3774,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1023,Z4898,Z1023,Z1023⟩,⟨Z2015,(R (R Z6182 u18 18) u82 82),Z2015,Z2015⟩,⟨(R u49 Z2932 49),(R (R Z7252 u18 18) u82 82),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),(R Z4072 u76 76),(R (R Z402 u88 88) u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨(R u26 Z1289 26),Z5137,(R u26 Z1289 26),(R u26 Z1289 26)⟩,⟨Z2304,(R Z6576 u104 104),Z2304,Z2304⟩,⟨(R u127 Z3164 127),(R Z7511 u88 88),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u79 Z646 79),Z4446,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1497,Z5456,Z1497,Z1497⟩,⟨(R u113 Z2531 113),Z6885,(R u113 Z2531 113),(R u113 Z2531 113)⟩,(R u127 Z3292 127)⟩,⟨⟨(R u15 Z761 15),Z4710,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R Z1787 u36 36),(R (R Z5839 u42 42) u106 106),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u113 Z2733 113),(R (R (R Z7174 u18 18) u82 82) u88 88),(R u113 Z2733 113),(R u113 Z2733 113)⟩,Z3551⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3589,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u15 Z766 15),(R Z4733 u76 76),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u100 Z1798 100),(R (R Z5846 u42 42) u106 106),(R u100 Z1798 100),(R u100 Z1798 100)⟩,⟨(R u113 Z2745 113),(R (R (R Z7181 u18 18) u82 82) u104 104),(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u65 Z225 65),Z3800,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R Z1048 u22 22),(R (R (R Z4914 u42 42) u76 76) u106 106),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨(R Z2027 u104 104),(R (R Z6192 u18 18) u82 82),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u113 Z2952 113),(R (R (R Z7258 u18 18) u82 82) u104 104),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u1 Z414 1),(R (R (R Z4096 u42 42) u76 76) u106 106),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u26 Z1298 26),(R (R Z5165 u42 42) u106 106),(R u26 Z1298 26),(R u26 Z1298 26)⟩,⟨Z2327,Z6588,Z2327,Z2327⟩,⟨Z3185,(R Z7519 u88 88),Z3185,Z3185⟩⟩,⟨⟨(R u79 Z658 79),Z4458,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1504,Z5463,Z1504,Z1504⟩,⟨(R u113 Z2537 113),(R (R (R Z6903 u18 18) u82 82) u88 88),(R u113 Z2537 113),(R u113 Z2537 113)⟩,(R u127 (R u124 Z3297 124) 127)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3635,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z917,Z4767,Z917,Z917⟩,⟨(R (R u100 Z1866 100) u104 104),Z5960,(R (R u100 Z1866 100) u104 104),(R (R u100 Z1866 100) u104 104)⟩,⟨(R u102 Z2796 102),(R (R (R Z7203 u18 18) u82 82) u88 88),(R u102 Z2796 102),(R u102 Z2796 102)⟩⟩,⟨⟨Z275,Z3854,Z275,Z275⟩,⟨(R u86 (R Z1127 u82 82) 86),(R (R (R Z4959 u42 42) u76 76) u106 106),(R u86 (R Z1127 u82 82) 86),(R u86 (R Z1127 u82 82) 86)⟩,⟨(R Z2104 u42 42),(R (R Z6218 u18 18) u82 82),(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨(R u127 (R u124 Z3045 124) 127),(R (R Z7284 u18 18) u82 82),(R u127 (R u124 Z3045 124) 127),(R u127 (R u124 Z3045 124) 127)⟩⟩,⟨⟨(R u26 Z465 26),Z4146,(R u26 Z465 26),(R u26 Z465 26)⟩,⟨Z1364,Z5211,Z1364,Z1364⟩,⟨(R (R Z2370 u38 38) u42 42),Z6676,(R (R Z2370 u38 38) u42 42),(R (R Z2370 u38 38) u42 42)⟩,⟨Z3213,(R Z7555 u88 88),Z3213,Z3213⟩⟩,⟨⟨Z697,Z4522,Z697,Z697⟩,⟨(R u86 Z1546 86),(R (R Z5633 u42 42) u106 106),(R u86 Z1546 86),(R u86 Z1546 86)⟩,⟨(R Z2593 u82 82),(R Z7017 u104 104),(R Z2593 u82 82),(R Z2593 u82 82)⟩,Z3359⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3688,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z966,Z4809,Z966,Z966⟩,⟨(R u102 Z1907 102),(R (R Z6035 u18 18) u82 82),(R u102 Z1907 102),(R u102 Z1907 102)⟩,⟨(R u127 Z2852 127),(R (R (R Z7220 u18 18) u82 82) u104 104),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u79 Z331 79),Z3959,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R Z1180 u88 88),(R (R (R Z5036 u42 42) u76 76) u106 106),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2203,(R Z6294 u88 88),Z2203,Z2203⟩,⟨(R u124 Z3109 124),Z7321,(R u124 Z3109 124),(R u124 Z3109 124)⟩⟩,⟨⟨(R u15 Z524 15),Z4206,(R u15 Z524 15),(R u15 Z524 15)⟩,⟨Z1399,Z5255,Z1399,Z1399⟩,⟨(R u127 (R u79 Z2443 79) 127),(R (R Z6753 u18 18) u82 82),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u63 Z3237 63),(R Z7714 u104 104),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z722,Z4638,Z722,Z722⟩,⟨Z1631,Z5695,Z1631,Z1631⟩,⟨Z2645,(R Z7054 u88 88),Z2645,Z2645⟩,Z3437⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3758,(R Z164 u36 36),(R Z164 u36 36)⟩,⟨Z995,Z4880,Z995,Z995⟩,⟨(R (R u102 Z1974 102) u104 104),(R Z6144 u104 104),(R (R u102 Z1974 102) u104 104),(R (R u102 Z1974 102) u104 104)⟩,⟨(R Z2906 u104 104),(R (R Z7238 u18 18) u82 82),(R Z2906 u104 104),(R Z2906 u104 104)⟩⟩,⟨⟨Z369,Z4034,Z369,Z369⟩,⟨(R u26 Z1236 26),Z5070,(R u26 Z1236 26),(R u26 Z1236 26)⟩,⟨(R (R (R Z2266 u36 36) u42 42) u60 60),Z6474,(R (R (R Z2266 u36 36) u42 42) u60 60),(R (R (R Z2266 u36 36) u42 42) u60 60)⟩,⟨(R u63 Z3125 63),(R Z7499 u88 88),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨Z589,Z4328,Z589,Z589⟩,⟨Z1468,Z5300,Z1468,Z1468⟩,⟨(R u49 Z2510 49),(R Z6802 u88 88),(R u49 Z2510 49),(R u49 Z2510 49)⟩,(R u127 Z3261 127)⟩,⟨⟨(R u79 Z748 79),(R (R Z4664 u42 42) u106 106),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5818 u42 42) u106 106),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u100 Z2692 100),Z7114,(R u100 Z2692 100),(R u100 Z2692 100)⟩,Z3506⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3595,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u79 Z787 79),(R Z4743 u76 76),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z1817,Z5853,Z1817,Z1817⟩,⟨(R (R Z2776 u22 22) u38 38),(R (R Z7186 u18 18) u82 82),(R (R Z2776 u22 22) u38 38),(R (R Z2776 u22 22) u38 38)⟩⟩,⟨⟨(R u65 Z237 65),Z3816,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u86 Z1057 86),(R Z4920 u76 76),(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨Z2039,(R (R Z6198 u18 18) u82 82),Z2039,Z2039⟩,⟨(R u113 Z2958 113),(R (R Z7264 u18 18) u82 82),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4106 u76 76),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u26 Z1307 26),(R (R Z5172 u42 42) u106 106),(R u26 Z1307 26),(R u26 Z1307 26)⟩,⟨Z2339,Z6612,Z2339,Z2339⟩,⟨Z3196,(R Z7526 u88 88),Z3196,Z3196⟩⟩,⟨⟨Z671,Z4470,Z671,Z671⟩,⟨(R u26 Z1512 26),(R (R Z5489 u42 42) u106 106),(R u26 Z1512 26),(R u26 Z1512 26)⟩,⟨(R u49 Z2542 49),(R (R (R Z6910 u18 18) u82 82) u104 104),(R u49 Z2542 49),(R u49 Z2542 49)⟩,Z3317⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3642,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z940,Z4773,Z940,Z940⟩,⟨(R (R u100 Z1870 100) u104 104),(R Z5976 u88 88),(R (R u100 Z1870 100) u104 104),(R (R u100 Z1870 100) u104 104)⟩,⟨Z2806,(R (R (R Z7207 u18 18) u82 82) u88 88),Z2806,Z2806⟩⟩,⟨⟨(R u102 (R u86 Z283 86) 102),Z3873,(R u102 (R u86 Z283 86) 102),(R u102 (R u86 Z283 86) 102)⟩,⟨Z1135,(R Z4987 u76 76),Z1135,Z1135⟩,⟨Z2122,(R (R Z6224 u18 18) u82 82),Z2122,Z2122⟩,⟨(R u127 Z3056 127),(R (R Z7289 u18 18) u82 82),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R Z481 u42 42),(R (R Z4162 u42 42) u106 106),(R Z481 u42 42),(R Z481 u42 42)⟩,⟨Z1376,Z5219,Z1376,Z1376⟩,⟨(R u102 Z2383 102),Z6719,(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨Z3218,(R Z7563 u88 88),Z3218,Z3218⟩⟩,⟨⟨Z707,(R (R Z4528 u42 42) u106 106),Z707,Z707⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5639,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2608 49),(R (R (R Z7039 u18 18) u82 82) u88 88),(R u49 Z2608 49),(R u49 Z2608 49)⟩,Z3380⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3697,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z975,(R (R Z4831 u42 42) u106 106),Z975,Z975⟩,⟨(R u102 Z1956 102),Z6080,(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨Z2866,(R (R Z7226 u18 18) u82 82),Z2866,Z2866⟩⟩,⟨⟨(R u79 Z341 79),Z3982,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1189,(R (R (R Z5041 u42 42) u76 76) u106 106),Z1189,Z1189⟩,⟨Z2214,(R Z6366 u88 88),Z2214,Z2214⟩,⟨(R u124 Z3113 124),(R Z7400 u88 88),(R u124 Z3113 124),(R u124 Z3113 124)⟩⟩,⟨⟨(R u79 Z555 79),(R (R Z4225 u42 42) u106 106),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u26 Z1406 26),Z5262,(R u26 Z1406 26),(R u26 Z1406 26)⟩,⟨Z2465,(R (R Z6760 u18 18) u82 82),Z2465,Z2465⟩,⟨(R u127 Z3248 127),Z7730,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u15 Z730 15),(R (R Z4650 u42 42) u106 106),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R Z1654 u88 88),Z5729,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R (R Z2671 u36 36) u60 60),(R Z7082 u88 88),(R (R Z2671 u36 36) u60 60),(R (R Z2671 u36 36) u60 60)⟩,Z3455⟩⟩,⟨⟨⟨(R u100 Z180 100),Z3762,(R u100 Z180 100),(R u100 Z180 100)⟩,⟨Z1016,(R (R Z4885 u42 42) u106 106),Z1016,Z1016⟩,⟨Z1978,(R (R Z6170 u18 18) u82 82),Z1978,Z1978⟩,⟨(R (R Z2910 u88 88) u104 104),(R (R Z7243 u18 18) u82 82),(R (R Z2910 u88 88) u104 104),(R (R Z2910 u88 88) u104 104)⟩⟩,⟨⟨Z377,Z4046,Z377,Z377⟩,⟨Z1277,Z5099,Z1277,Z1277⟩,⟨(R u124 (R u100 Z2276 100) 124),(R Z6544 u104 104),(R u124 (R u100 Z2276 100) 124),(R u124 (R u100 Z2276 100) 124)⟩,⟨(R u63 Z3140 63),(R Z7504 u88 88),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u15 Z619 15),Z4360,(R u15 Z619 15),(R u15 Z619 15)⟩,⟨Z1478,Z5309,Z1478,Z1478⟩,⟨(R u49 Z2524 49),(R Z6811 u104 104),(R u49 Z2524 49),(R u49 Z2524 49)⟩,(R u63 Z3266 63)⟩,⟨⟨(R u79 Z753 79),Z4682,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R (R Z1735 u36 36) u38 38),Z5825,(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R u49 Z2705 49),Z7122,(R u49 Z2705 49),(R u49 Z2705 49)⟩,Z3524⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3615,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u79 Z794 79),(R Z4750 u76 76),(R u79 Z794 79),(R u79 Z794 79)⟩,⟨(R u100 Z1852 100),Z5863,(R u100 Z1852 100),(R u100 Z1852 100)⟩,⟨(R u86 Z2783 86),(R (R Z7191 u18 18) u82 82),(R u86 Z2783 86),(R u86 Z2783 86)⟩⟩,⟨⟨Z247,Z3827,Z247,Z247⟩,⟨(R u86 Z1110 86),(R Z4926 u76 76),(R u86 Z1110 86),(R u86 Z1110 86)⟩,⟨(R (R Z2052 u36 36) u38 38),(R (R Z6204 u18 18) u82 82),(R (R Z2052 u36 36) u38 38),(R (R Z2052 u36 36) u38 38)⟩,⟨(R (R Z2986 u42 42) u60 60),(R (R (R Z7273 u18 18) u82 82) u104 104),(R (R Z2986 u42 42) u60 60),(R (R Z2986 u42 42) u60 60)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4118 u76 76),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u26 (R Z1314 u18 18) 26),(R (R Z5177 u42 42) u106 106),(R u26 (R Z1314 u18 18) 26),(R u26 (R Z1314 u18 18) 26)⟩,⟨Z2345,(R Z6632 u104 104),Z2345,Z2345⟩,⟨Z3201,(R Z7537 u88 88),Z3201,Z3201⟩⟩,⟨⟨Z689,(R (R Z4488 u42 42) u106 106),Z689,Z689⟩,⟨(R u86 Z1528 86),Z5496,(R u86 Z1528 86),(R u86 Z1528 86)⟩,⟨(R u49 Z2547 49),(R Z6947 u88 88),(R u49 Z2547 49),(R u49 Z2547 49)⟩,Z3324⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3661,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z949,Z4780,Z949,Z949⟩,⟨(R Z1892 u38 38),Z6008,(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u127 Z2834 127),(R (R (R Z7211 u18 18) u82 82) u88 88),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u102 (R u86 Z289 86) 102),Z3878,(R u102 (R u86 Z289 86) 102),(R u102 (R u86 Z289 86) 102)⟩,⟨Z1155,(R (R (R Z5005 u42 42) u76 76) u106 106),Z1155,Z1155⟩,⟨(R Z2131 u106 106),(R (R Z6230 u18 18) u82 82),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u127 Z3063 127),(R Z7307 u88 88),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R (R (R Z509 u76 76) u90 90) u106 106),Z4172,(R (R (R Z509 u76 76) u90 90) u106 106),(R (R (R Z509 u76 76) u90 90) u106 106)⟩,⟨Z1389,(R (R Z5240 u42 42) u106 106),Z1389,Z1389⟩,⟨(R u102 Z2394 102),(R (R Z6731 u18 18) u82 82),(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨Z3222,(R Z7636 u104 104),Z3222,Z3222⟩⟩,⟨⟨Z714,Z4542,Z714,Z714⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z5656 u42 42) u106 106),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2622 113),(R (R Z7043 u18 18) u82 82),(R u113 Z2622 113),(R u113 Z2622 113)⟩,Z3397⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3729,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z979,(R (R Z4852 u42 42) u106 106),Z979,Z979⟩,⟨(R u102 Z1960 102),(R (R Z6103 u18 18) u82 82),(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨Z2875,(R (R Z7230 u18 18) u82 82),Z2875,Z2875⟩⟩,⟨⟨Z349,Z4002,Z349,Z349⟩,⟨Z1199,(R Z5053 u76 76),Z1199,Z1199⟩,⟨Z2230,(R (R Z6374 u88 88) u104 104),Z2230,Z2230⟩,⟨(R u124 Z3117 124),(R Z7406 u88 88),(R u124 Z3117 124),(R u124 Z3117 124)⟩⟩,⟨⟨Z569,Z4230,Z569,Z569⟩,⟨(R u124 Z1427 124),(R (R Z5285 u42 42) u106 106),(R u124 Z1427 124),(R u124 Z1427 124)⟩,⟨Z2476,(R Z6765 u88 88),Z2476,Z2476⟩,(R u127 Z3252 127)⟩,⟨⟨(R u15 Z735 15),(R (R Z4656 u42 42) u106 106),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1659,(R (R Z5735 u42 42) u106 106),Z1659,Z1659⟩,⟨(R u124 Z2682 124),(R Z7086 u88 88),(R u124 Z2682 124),(R u124 Z2682 124)⟩,Z3462⟩⟩,⟨⟨⟨Z194,Z3767,Z194,Z194⟩,⟨(R Z1020 u82 82),Z4894,(R Z1020 u82 82),(R Z1020 u82 82)⟩,⟨Z2001,(R (R (R Z6178 u18 18) u82 82) u88 88),Z2001,Z2001⟩,⟨(R u49 Z2921 49),(R (R Z7249 u18 18) u82 82),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨Z390,(R Z4056 u76 76),Z390,Z390⟩,⟨(R Z1285 u90 90),Z5127,(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2301,Z6564,Z2301,Z2301⟩,⟨(R u127 Z3154 127),(R Z7508 u88 88),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u15 Z631 15),Z4440,(R u15 Z631 15),(R u15 Z631 15)⟩,⟨Z1494,Z5440,Z1494,Z1494⟩,⟨(R u113 Z2528 113),(R Z6864 u104 104),(R u113 Z2528 113),(R u113 Z2528 113)⟩,(R u63 Z3273 63)⟩,⟨⟨Z758,Z4696,Z758,Z758⟩,⟨(R u102 (R u100 Z1751 100) 102),Z5834,(R u102 (R u100 Z1751 100) 102),(R u102 (R u100 Z1751 100) 102)⟩,⟨(R u113 Z2727 113),(R Z7156 u104 104),(R u113 Z2727 113),(R u113 Z2727 113)⟩,Z3540⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3619,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u49 (R u1 Z830 1) 49),(R (R Z4761 u42 42) u106 106),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u100 Z1859 100),Z5922,(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨(R u86 Z2792 86),(R (R Z7199 u18 18) u82 82),(R u86 Z2792 86),(R u86 Z2792 86)⟩⟩,⟨⟨(R (R Z270 u22 22) u38 38),Z3832,(R (R Z270 u22 22) u38 38),(R (R Z270 u22 22) u38 38)⟩,⟨(R (R u86 (R Z1123 u82 82) 86) u88 88),(R Z4933 u76 76),(R (R u86 (R Z1123 u82 82) 86) u88 88),(R (R u86 (R Z1123 u82 82) 86) u88 88)⟩,⟨Z2095,(R (R (R Z6208 u18 18) u82 82) u104 104),Z2095,Z2095⟩,⟨Z3018,(R (R (R Z7277 u18 18) u82 82) u104 104),Z3018,Z3018⟩⟩,⟨⟨(R u65 Z452 65),Z4138,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1357,Z5187,Z1357,Z1357⟩,⟨Z2352,(R Z6652 u104 104),Z2352,Z2352⟩,⟨Z3209,(R (R Z7547 u88 88) u104 104),Z3209,Z3209⟩⟩,⟨⟨Z693,Z4502,Z693,Z693⟩,⟨(R u86 Z1535 86),(R (R Z5601 u42 42) u106 106),(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨(R u113 Z2570 113),(R Z6955 u88 88),(R u113 Z2570 113),(R u113 Z2570 113)⟩,Z3328⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3670,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z960,Z4802,Z960,Z960⟩,⟨(R u102 Z1900 102),Z6019,(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R u127 Z2846 127),(R (R Z7215 u18 18) u82 82),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u15 Z308 15),Z3882,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1174,(R Z5011 u76 76),Z1174,Z1174⟩,⟨Z2189,Z6248,Z2189,Z2189⟩,⟨(R u124 Z3105 124),(R (R Z7313 u88 88) u104 104),(R u124 Z3105 124),(R u124 Z3105 124)⟩⟩,⟨⟨(R u15 Z513 15),Z4186,(R u15 Z513 15),(R u15 Z513 15)⟩,⟨Z1394,Z5247,Z1394,Z1394⟩,⟨(R u63 (R u15 Z2417 15) 63),(R (R Z6748 u18 18) u82 82),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3227,(R Z7670 u104 104),Z3227,Z3227⟩⟩,⟨⟨Z718,(R (R Z4624 u42 42) u106 106),Z718,Z718⟩,⟨Z1627,(R (R Z5688 u42 42) u106 106),Z1627,Z1627⟩,⟨(R u113 Z2633 113),(R (R Z7048 u18 18) u82 82),(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3432⟩⟩,⟨⟨⟨Z139,Z3741,Z139,Z139⟩,⟨Z989,Z4858,Z989,Z989⟩,⟨(R u102 Z1970 102),Z6124,(R u102 Z1970 102),(R u102 Z1970 102)⟩,⟨Z2881,(R (R Z7234 u18 18) u82 82),Z2881,Z2881⟩⟩,⟨⟨Z359,(R (R Z4022 u42 42) u106 106),Z359,Z359⟩,⟨(R Z1204 u22 22),Z5062,(R Z1204 u22 22),(R Z1204 u22 22)⟩,⟨Z2240,Z6456,Z2240,Z2240⟩,⟨(R u124 Z3121 124),(R Z7490 u88 88),(R u124 Z3121 124),(R u124 Z3121 124)⟩⟩,⟨⟨Z585,Z4239,Z585,Z585⟩,⟨Z1447,(R (R Z5293 u42 42) u106 106),Z1447,Z1447⟩,⟨(R Z2501 u104 104),(R Z6794 u88 88),(R Z2501 u104 104),(R Z2501 u104 104)⟩,(R u127 Z3257 127)⟩,⟨⟨(R u79 Z744 79),(R (R Z4660 u42 42) u106 106),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5747,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u124 Z2688 124),(R Z7091 u88 88),(R u124 Z2688 124),(R u124 Z2688 124)⟩,Z3467⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3793,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1037,Z4900,Z1037,Z1037⟩,⟨Z2016,(R (R Z6184 u18 18) u82 82),Z2016,Z2016⟩,⟨(R u113 Z2940 113),(R (R Z7253 u18 18) u82 82),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R (R Z403 u88 88) u104 104),(R Z4076 u76 76),(R (R Z403 u88 88) u104 104),(R (R Z403 u88 88) u104 104)⟩,⟨(R u26 Z1291 26),(R (R Z5141 u42 42) u106 106),(R u26 Z1291 26),(R u26 Z1291 26)⟩,⟨Z2318,Z6579,Z2318,Z2318⟩,⟨(R u127 Z3165 127),(R Z7512 u88 88),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u79 Z647 79),Z4448,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1499,(R (R Z5457 u42 42) u106 106),Z1499,Z1499⟩,⟨(R u113 Z2532 113),(R Z6887 u88 88),(R u113 Z2532 113),(R u113 Z2532 113)⟩,(R u127 Z3293 127)⟩,⟨⟨(R u15 Z762 15),Z4712,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R Z1788 u36 36),(R (R Z5840 u42 42) u106 106),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u113 Z2738 113),(R (R Z7176 u18 18) u82 82),(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3566⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31834 ok31834)
